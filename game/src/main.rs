//! daggerfall: a window over the Engine, the game played. It starts as
//! the original's main does (Engine::restart: the title menu, a game
//! loaded or a new character made), then runs a turn each BIOS tick
//! (about 18 a second) on the window's input: every key as its scan code
//! (the game's own bindings decide what it does), the mouse's buttons,
//! cursor and motion. The game's own 320x200 screen is shown, scaled to
//! the window, in the colours it last sent the DAC: the view and the icon
//! bar the Engine draws, and every screen, box and movie (the frames a
//! modal loop shows inside a turn come through the engine's feed and take
//! the window's input the same way). Save slots the game writes go out to
//! the install's SAVEn directories (or --saves DIR's), and those there are
//! put on its disk at the start for the load screen.
//!   daggerfall [--intro] [--quick | --class N | --quiz ABC.. | --start R,L,t|d] [--name NAME]
//!               [--saves DIR] [--load N] [--fullscreen] [--mute] [--plot] [--fixes | --fix A,B..] [--list-fixes] [--fps N]
//!               [--enhanced | --far KM] [--terrain] [--gpu [--gpu-near] [--gpu-crisp] [--gpu-narrow] [--gpu-no-grass]]
//!   daggerfall --play SCRIPT [--out DIR] ...    (headless: script.rs)
//!   daggerfall --shot OUT.ppm [--turns N] [--press SCAN,...] [--wav OUT.wav] (and the above)
//! The game is looked for in --game FOLDER, DAGGER_EXE (its FALL.EXE), ../ESdagger
//! and Steam's folder (find.rs). --quick, --class or --quiz skip the title menu
//! with a made character (--class: standard class N; --quiz the
//! questionnaire's answers), --start with one starting at region R,
//! location L (hex) outdoors (t) or in its dungeon (d); --shot runs N turns of that headless (the
//! n-th --press key held on turn n) and writes the frame. --quest FILE
//! starts one of the game's quests with the new game (S0000977.QBN: the
//! ghosts of Daggerfall's nights). --load N goes straight into save slot N;
//! after --shot or --play, --save N writes one (to --saves DIR), and --gpu-size WxH is
//! the picture's or the window's size. Built with the
//! "audio" feature the game has sound (the Engine's OPL writes through an
//! OPL3 emulator, its voices mixed: audio.rs), played through aplay or
//! pw-play, or with --shot written to --wav (--song NAME: that song alone);
//! --mute turns it off. --plot
//! shows the old top-down plot of the world's objects in place of the
//! view. --fixes turns on every optional fix of the original's own bugs,
//! --fix the ones named (--list-fixes lists them; docs/fixes.md); without
//! either the game plays the original's bugs as they are. The window draws
//! about 73 frames a second, each moving the game's timer on by its share
//! (the original's time step scales the motion, as on a fast machine);
//! --fps N asks for another pace (18: a BIOS tick a frame, the harness's).
//! --gpu draws the window with the modern renderer (gpu.rs; --play and
//! --shot take --gpu N, a scale). --enhanced is the special graphics mode (daggerfall::farview, not the
//! original's): outdoors the whole town about the player, the trees out to
//! 800 m and the world's terrain out to 4 km (--far KM another reach). The
//! game played is the original's to the byte either way (tests/farview.rs).
//! --terrain is a change to the game itself (daggerfall::relief): regions'
//! ground reshaped to their lore and walked on (so far the Wrothgarian
//! Mountains' ranges).
use std::num::NonZeroU32;
use std::rc::Rc;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use daggerfall::engine::{Creation, Engine, Input, Options};
use daggerfall::exe::Image;
use daggerfall::machine::Machine;
use winit::application::ApplicationHandler;
use winit::event::{ElementState, KeyEvent, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop, EventLoopBuilder};
use winit::keyboard::{KeyCode, PhysicalKey};
use winit::window::{Window, WindowId};

#[cfg(feature = "audio")]
mod audio;
mod find;
mod gpu;
mod script;

const W: usize = 320;
const H: usize = 200;
const SCALE: u32 = 3;
/// --shot's turn: a BIOS tick (its sound taken by that).
#[cfg(feature = "audio")]
const TICK: Duration = Duration::from_millis(55);
/// XnGine's timer counts the window's frame moves on (Defaults'
/// `frame_counts`; --fps): 8 a BIOS tick, as --play and --shot keep.
static COUNTS: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(8);
/// The window's frames come at about 73 a second unless --fps says: the
/// original's own pace on a machine fast enough for the VGA's 70 Hz.
const FPS: f64 = 73.0;

/// A frame's time: its timer counts (a BIOS tick, 54.925 ms, is 8).
fn tick() -> Duration {
    Duration::from_micros(COUNTS.load(std::sync::atomic::Ordering::Relaxed) as u64 * 54_925 / 8)
}
/// World units a framebuffer pixel covers.
const UNITS: i32 = 32;

/// The game's palette (PAL.PAL: an 8-byte header, then 256 RGB triples).
fn palette(exe: &std::path::Path) -> [u32; 256] {
    let mut pal = [0u32; 256];
    let file = exe.parent().map(|d| d.join("ARENA2").join("PAL.PAL"));
    let bytes = file.and_then(|f| std::fs::read(f).ok()).filter(|b| b.len() >= 8 + 768);
    if let Some(b) = bytes {
        for (i, c) in b[8..8 + 768].chunks(3).enumerate() {
            pal[i] = (c[0] as u32) << 16 | (c[1] as u32) << 8 | c[2] as u32;
        }
    } else {
        for (i, p) in pal.iter_mut().enumerate() {
            *p = (i as u32) * 0x01_0101;
        }
    }
    pal
}

/// The palette the game last sent the VGA DAC (`Defaults::dac`: 6-bit
/// values, scaled to 8 here), where it has sent one: the travel map's own
/// colours, say.
fn dac_palette(dac: &[u8]) -> Option<[u32; 256]> {
    if dac.len() != 768 {
        return None;
    }
    let mut pal = [0u32; 256];
    for (i, c) in dac.chunks(3).enumerate() {
        let v = |b: u8| (b as u32 * 255 / 63).min(255);
        pal[i] = v(c[0]) << 16 | v(c[1]) << 8 | v(c[2]);
    }
    Some(pal)
}

/// The game's mode byte: 0 in the world, else a screen is up (3 the
/// character sheet, 0Eh the logbook ...); and XnGine's screen pointer.
const MODE: u32 = 0x19_6274;
const SCREEN: u32 = 0x14_3550;
/// --plot: the old top-down plot in the world instead of the view.
static PLOT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The frame shown: the game's own 320x200 screen (the Engine draws the
/// view, the HUD and every screen for real); the placeholder plot only
/// before XnGine has a screen, or with --plot in the world.
fn show(m: &Machine, out: &mut [u8; W * H]) {
    let at = m.r32(SCREEN) as usize;
    let plotted = PLOT.load(std::sync::atomic::Ordering::Relaxed) && m.r8(MODE) == 0 && !daggerfall::vid::playing(m);
    if !plotted && at != 0 && at + W * H <= m.mem.len() {
        out.copy_from_slice(&m.mem[at..at + W * H]);
    } else {
        plot(m, out);
    }
}

/// The placeholder frame: palette indices, the world's objects plotted
/// top-down around the player.
fn plot(m: &Machine, out: &mut [u8; W * H]) {
    out.fill(0);
    let pe = m.r32(0x19_5AA4);
    let (px, pz) = (m.r32(pe + 7) as i32, m.r32(pe + 0xF) as i32);
    let mut stack = vec![m.r32(0x19_5AC4)];
    let mut seen = 0;
    while let Some(o) = stack.pop() {
        if o == 0 || o as usize + 0x47 > m.mem.len() || seen > 200_000 {
            continue;
        }
        seen += 1;
        let (x, z) = (m.r32(o + 7) as i32, m.r32(o + 0xF) as i32);
        let sx = W as i32 / 2 + (x - px) / UNITS;
        let sy = H as i32 / 2 - (z - pz) / UNITS;
        if (0..W as i32).contains(&sx) && (0..H as i32).contains(&sy) {
            // a colour per kind from the palette's middle rows
            out[sy as usize * W + sx as usize] = 0x60u8.wrapping_add(m.r8(o).wrapping_mul(7));
        }
        stack.push(m.r32(o + 0x37));
        stack.push(m.r32(o + 0x3F));
    }
    out[H / 2 * W + W / 2] = 0xFF;
}

/// Window keys to the game's scan codes (set 1): the whole PC keyboard,
/// the right-hand twins of shift, control and alt as the left (the game's
/// bindings, Z.CFG's controls file, decide what each does).
fn scan(k: KeyCode) -> Option<u8> {
    use KeyCode::*;
    Some(match k {
        Escape => 0x01,
        Digit1 => 0x02,
        Digit2 => 0x03,
        Digit3 => 0x04,
        Digit4 => 0x05,
        Digit5 => 0x06,
        Digit6 => 0x07,
        Digit7 => 0x08,
        Digit8 => 0x09,
        Digit9 => 0x0A,
        Digit0 => 0x0B,
        Minus => 0x0C,
        Equal => 0x0D,
        Backspace => 0x0E,
        Tab => 0x0F,
        KeyQ => 0x10,
        KeyW => 0x11,
        KeyE => 0x12,
        KeyR => 0x13,
        KeyT => 0x14,
        KeyY => 0x15,
        KeyU => 0x16,
        KeyI => 0x17,
        KeyO => 0x18,
        KeyP => 0x19,
        BracketLeft => 0x1A,
        BracketRight => 0x1B,
        Enter | NumpadEnter => 0x1C,
        ControlLeft | ControlRight => 0x1D,
        KeyA => 0x1E,
        KeyS => 0x1F,
        KeyD => 0x20,
        KeyF => 0x21,
        KeyG => 0x22,
        KeyH => 0x23,
        KeyJ => 0x24,
        KeyK => 0x25,
        KeyL => 0x26,
        Semicolon => 0x27,
        Quote => 0x28,
        Backquote => 0x29,
        ShiftLeft => 0x2A,
        Backslash => 0x2B,
        KeyZ => 0x2C,
        KeyX => 0x2D,
        KeyC => 0x2E,
        KeyV => 0x2F,
        KeyB => 0x30,
        KeyN => 0x31,
        KeyM => 0x32,
        Comma => 0x33,
        Period => 0x34,
        Slash => 0x35,
        ShiftRight => 0x36,
        NumpadMultiply => 0x37,
        AltLeft | AltRight => 0x38,
        Space => 0x39,
        CapsLock => 0x3A,
        F1 => 0x3B,
        F2 => 0x3C,
        F3 => 0x3D,
        F4 => 0x3E,
        F5 => 0x3F,
        F6 => 0x40,
        F7 => 0x41,
        F8 => 0x42,
        F9 => 0x43,
        F10 => 0x44,
        NumLock => 0x45,
        ScrollLock => 0x46,
        Numpad7 | Home => 0x47,
        Numpad8 | ArrowUp => 0x48,
        Numpad9 | PageUp => 0x49,
        NumpadSubtract => 0x4A,
        Numpad4 | ArrowLeft => 0x4B,
        Numpad5 => 0x4C,
        Numpad6 | ArrowRight => 0x4D,
        NumpadAdd => 0x4E,
        Numpad1 | End => 0x4F,
        Numpad2 | ArrowDown => 0x50,
        Numpad3 | PageDown => 0x51,
        Numpad0 | Insert => 0x52,
        NumpadDecimal | Delete => 0x53,
        F11 => 0x57,
        F12 => 0x58,
        _ => return None,
    })
}

/// What the game's thread and the window share: the input held now, the
/// last frame shown, and whether the game has stopped.
struct Shared {
    input: Input,
    frame: Box<[u8; W * H]>,
    /// The game's DAC palette, once it has sent one (else PAL.PAL's).
    pal: Option<[u32; 256]>,
    /// The frame (`shown`) the window took last.
    taken: u64,
    /// The window's event loop, woken when a frame is published.
    wake: Option<winit::event_loop::EventLoopProxy<()>>,
    /// Counts the frames published.
    shown: u64,
    stopped: bool,
    /// The cursor's last window position, for the mouse's motion.
    last: Option<(f64, f64)>,
    /// The frame's world for the modern renderer (--gpu): the turn's own
    /// when it drew its view, else none (a screen: the frame is shown as
    /// it is).
    scene: Option<Arc<daggerfall::scene::Scene>>,
}

type Link = Arc<Mutex<Shared>>;

/// The frame `m` shows, into the shared frame, with the palette `dac`
/// holds where the game has sent one.
fn publish(link: &Link, m: &Machine, dac: &[u8]) {
    publish_scene(link, m, dac, None);
}

/// `publish` with the turn's world for the modern renderer.
fn publish_scene(link: &Link, m: &Machine, dac: &[u8], scene: Option<daggerfall::scene::Scene>) {
    let mut s = link.lock().unwrap();
    s.scene = scene.map(Arc::new);
    show(m, &mut s.frame);
    s.shown += 1;
    // the window told at once (its own clock would now and then just miss a
    // frame and show it a whole one late)
    if let Some(w) = &s.wake {
        let _ = w.send_event(());
    }
    if let Some(p) = dac_palette(dac) {
        s.pal = Some(p);
    }
}

/// The save slots kept under `root` (ROOT/DAGGER/SAVEn, the install's
/// own by default) put on the game's disk, so its load screen lists them
/// (a --saves directory's as well as the install's).
fn load_saves(engine: &mut Engine, root: &std::path::Path) {
    let Some(install) = Image::path().parent().and_then(|p| p.file_name()).map(|n| n.to_owned()) else { return };
    for slot in 0..6 {
        let dir = root.join(&install).join(format!("SAVE{slot}"));
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        let files: Vec<(String, Vec<u8>)> = entries
            .flatten()
            .filter(|e| e.path().is_file())
            .filter_map(|e| Some((e.file_name().to_string_lossy().to_ascii_uppercase(), std::fs::read(e.path()).ok()?)))
            .collect();
        if !files.is_empty() {
            if let Err(e) = engine.put_save_files(slot, &files) {
                eprintln!("{}: {e}", dir.display());
            }
        }
    }
}

/// --load N: save slot N (of --saves DIR or the install) loaded at once.
fn load_slot(engine: &mut Engine) {
    let args: Vec<String> = std::env::args().collect();
    let slot = args.iter().position(|a| a == "--load").and_then(|i| args.get(i + 1)).and_then(|v| v.parse::<u32>().ok());
    if let Some(n) = slot.filter(|n| *n < 6) {
        if let Err(e) = engine.load(n) {
            eprintln!("slot {n}: {e}");
        }
    }
}

/// --save N, after a --shot or --play: the game as it now stands written to
/// slot N of --saves DIR (never into the install unasked).
fn save_slot(engine: &mut Engine, opt: &dyn Fn(&str) -> Option<String>) {
    let slot = opt("--save").and_then(|v| v.parse::<u32>().ok()).filter(|n| *n < 6);
    if let (Some(n), Some(root)) = (slot, opt("--saves")) {
        engine.h.feed = None;
        match engine.save(n, &opt("--name").unwrap_or_else(|| format!("slot {n}"))) {
            Ok(()) => flush_saves(engine, std::path::Path::new(&root), &mut Default::default()),
            Err(e) => eprintln!("slot {n}: {e}"),
        }
    }
}

/// Every region's weather forced to kind `k` (--weather), and every
/// climate class's own (80h: overcast), the sky picture loaded again for it.
fn force_weather(engine: &mut Engine, k: u8) {
    for r in 0..62u32 {
        engine.m.w8(0x18_F08C + r * 0x50, k.wrapping_add(1));
    }
    for c in 0..16u32 {
        engine.m.w8(0x19_5E2A + c, k);
    }
    engine.m.w32(0x19_5D48, u32::MAX);
}

/// Where the saves live: --saves DIR (DIR/DAGGER/SAVEn), else the install.
fn saves_root(opt: &dyn Fn(&str) -> Option<String>) -> Option<std::path::PathBuf> {
    opt("--saves").map(std::path::PathBuf::from).or_else(|| daggerfall::dos::root_for(&Image::path()))
}

/// The DAC the Engine copies out before each fed frame.
type Tap = Arc<Mutex<Vec<u8>>>;

/// Save slots the game wrote this run, out to the install's SAVEn
/// directories as the original writes them (the DOS model keeps writes in
/// memory); `done` the contents already written, by DOS path.
fn flush_saves(engine: &Engine, root: &std::path::Path, done: &mut std::collections::HashMap<String, Vec<u8>>) {
    for (key, bytes) in engine.m.dos.written_files() {
        let parts: Vec<&str> = key.split('\\').collect();
        let is_save = parts.len() >= 2 && parts[parts.len() - 2].starts_with("SAVE");
        if !is_save || done.get(key).is_some_and(|b| b == bytes) {
            continue;
        }
        let mut path = root.to_path_buf();
        for p in &parts {
            path.push(p);
        }
        let ok = path.parent().is_some_and(|d| std::fs::create_dir_all(d).is_ok()) && std::fs::write(&path, bytes).is_ok();
        if !ok {
            eprintln!("couldn't write {}", path.display());
            continue;
        }
        done.insert(key.to_string(), bytes.to_vec());
    }
}

/// GPU_FRAMES=FILE: when each frame of the --gpu window was handed over
/// (CLOCK_MONOTONIC seconds, a line each).
fn log_frame() {
    use std::io::Write;
    static OUT: std::sync::OnceLock<Option<Mutex<std::io::BufWriter<std::fs::File>>>> = std::sync::OnceLock::new();
    static ZERO: std::sync::OnceLock<(Instant, f64)> = std::sync::OnceLock::new();
    let out = OUT.get_or_init(|| std::env::var_os("GPU_FRAMES").and_then(|p| std::fs::File::create(p).ok()).map(|f| Mutex::new(std::io::BufWriter::new(f))));
    let Some(out) = out else { return };
    // (the clock since the start of the machine, as other tools log it)
    let (t0, base) = *ZERO.get_or_init(|| {
        let up = std::fs::read_to_string("/proc/uptime").ok().and_then(|s| s.split(' ').next()?.parse().ok());
        (Instant::now(), up.unwrap_or(0.0))
    });
    let mut out = out.lock().unwrap();
    let _ = writeln!(out, "{:.6}", base + t0.elapsed().as_secs_f64());
    let _ = out.flush();
}

/// GPU_UNCAPPED=1, for measuring: the --gpu window's frames as fast as they
/// come, each a turn of the game (which so runs fast), with no vsync.
fn uncapped() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("GPU_UNCAPPED").is_some() && std::env::args().any(|a| a == "--gpu"))
}

/// Wait for the next tick; the input held then (its motion taken).
fn next_input(link: &Link, next: &mut Instant) -> Input {
    if uncapped() {
        // no pace but the window's: the last frame taken to be drawn first
        while { let s = link.lock().unwrap(); s.taken < s.shown } {
            std::thread::sleep(Duration::from_micros(20));
        }
        *next = Instant::now();
    }
    let now = Instant::now();
    if *next > now {
        std::thread::sleep(*next - now);
    }
    *next = (*next + tick()).max(Instant::now());
    let mut s = link.lock().unwrap();
    let inp = s.input.clone();
    s.input.dx = 0;
    s.input.dy = 0;
    inp
}

/// The engine's feed: each frame a modal loop (or creation's screens)
/// shows is published, and the window's input taken a tick later.
fn feed(link: &Link, tap: &Tap) -> daggerfall::engine::Feed {
    let feed_link = link.clone();
    let tap = tap.clone();
    let mut feed_next = Instant::now();
    Box::new(move |m| {
        let dac = tap.lock().unwrap().clone();
        publish(&feed_link, m, &dac);
        next_input(&feed_link, &mut feed_next)
    })
}

/// The game's thread: a turn a frame (`tick()`) with the input held, the frame
/// published after each; the frames a modal loop shows inside a turn (a
/// message box) go through the engine's feed the same way.
fn run_game(mut engine: Engine, link: Link, root: Option<std::path::PathBuf>) {
    let mut saved = std::collections::HashMap::new();
    #[cfg(feature = "audio")]
    let mut sound = engine.h.audio.is_some().then(|| {
        let (tx, rx) = std::sync::mpsc::channel::<audio::Batch>();
        std::thread::spawn(move || {
            let Some(mut player) = audio::Player::spawn() else {
                eprintln!("no aplay or pw-play: no sound");
                return;
            };
            let mut mixer = audio::Mixer::default();
            for b in rx {
                if !player.play(&mixer.render(&b)) {
                    return;
                }
            }
        });
        (audio::Taker::default(), tx)
    });
    let mut next = Instant::now();
    loop {
        let inp = next_input(&link, &mut next);
        let ok = engine.turn(&inp).is_some();
        #[cfg(feature = "audio")]
        if let Some((taker, tx)) = sound.as_mut() {
            if let Some(b) = taker.take(&mut engine, tick().as_secs_f64()) {
                let _ = tx.send(b);
            }
        }
        for msg in engine.h.messages.drain(..).filter(|s| !s.is_empty()) {
            println!("{msg}");
        }
        let scene = engine.h.scene.take();
        publish_scene(&link, &engine.m, &engine.h.dac, scene);
        if let Some(root) = &root {
            flush_saves(&engine, root, &mut saved);
        }
        if !ok {
            eprintln!("the game stopped: exit {:?}, {:?}", engine.m.exit_code, engine.h.errors);
            link.lock().unwrap().stopped = true;
            return;
        }
    }
}

struct App {
    link: Link,
    pal: [u32; 256],
    window: Option<Arc<Window>>,
    surface: Option<softbuffer::Surface<Arc<Window>, Arc<Window>>>,
    /// --gpu: the modern renderer drawing the window (gpu.rs).
    gpu: Option<gpu::Windowed>,
    use_gpu: bool,
    next: Instant,
    /// The frame drawn last (Shared's `shown`) and its copy, taken out
    /// of the lock so the game's thread never waits on the scaling.
    drawn: u64,
    frame: Box<[u8; W * H]>,
    /// The surface's size and each window column's frame column.
    size: (u32, u32),
    cols: Vec<usize>,
}

impl App {
    fn draw(&mut self) {
        if let (Some(window), Some(g)) = (&self.window, self.gpu.as_mut()) {
            let size = window.inner_size();
            let (scene, dac) = {
                let mut s = self.link.lock().unwrap();
                self.frame.copy_from_slice(&s.frame[..]);
                self.drawn = s.shown;
                s.taken = s.shown;
                let pal = s.pal.unwrap_or(self.pal);
                let dac: Vec<u8> = pal.iter().flat_map(|&c| [(c >> 18) as u8 & 63, (c >> 10) as u8 & 63, (c >> 2) as u8 & 63]).collect();
                (s.scene.clone(), dac)
            };
            g.present(scene.as_deref(), &dac, &self.frame[..], size.width, size.height);
            log_frame();
            return;
        }
        let (Some(window), Some(surface)) = (&self.window, &mut self.surface) else { return };
        let size = window.inner_size();
        let (Some(nw), Some(nh)) = (NonZeroU32::new(size.width), NonZeroU32::new(size.height)) else { return };
        let (w, h) = (size.width as usize, size.height as usize);
        if self.size != (size.width, size.height) {
            if surface.resize(nw, nh).is_err() {
                return;
            }
            self.size = (size.width, size.height);
            self.cols = (0..w).map(|x| (x * W / w).min(W - 1)).collect();
        }
        let pal = {
            let s = self.link.lock().unwrap();
            self.frame.copy_from_slice(&s.frame[..]);
            self.drawn = s.shown;
            s.pal.unwrap_or(self.pal)
        };
        let Ok(mut buf) = surface.buffer_mut() else { return };
        // a frame row scaled once, the window rows it covers copied
        let mut last = usize::MAX;
        for y in 0..h {
            let fy = (y * H / h).min(H - 1);
            if fy == last {
                buf.copy_within((y - 1) * w..y * w, y * w);
                continue;
            }
            last = fy;
            let src = &self.frame[fy * W..fy * W + W];
            for (d, &fx) in buf[y * w..y * w + w].iter_mut().zip(&self.cols) {
                *d = pal[src[fx] as usize];
            }
        }
        let _ = buf.present();
    }
}

impl ApplicationHandler for App {
    fn resumed(&mut self, el: &ActiveEventLoop) {
        if self.window.is_some() {
            return;
        }
        let attrs = Window::default_attributes()
            .with_title("Daggerfall (port)")
            .with_inner_size(winit::dpi::LogicalSize::new(W as u32 * SCALE, H as u32 * SCALE));
        // --gpu-size WxH: the window's size in the screen's own pixels
        let args: Vec<String> = std::env::args().collect();
        let opt = |n: &str| args.iter().position(|a| a == n).and_then(|i| args.get(i + 1)).cloned();
        let attrs = match gpu_size(&opt) {
            Some((w, h)) => attrs.with_inner_size(winit::dpi::PhysicalSize::new(w, h)).with_decorations(false),
            None => attrs,
        };
        // --fullscreen: borderless over the whole screen
        let attrs = if args.iter().any(|a| a == "--fullscreen") {
            attrs.with_fullscreen(Some(winit::window::Fullscreen::Borderless(None)))
        } else {
            attrs
        };
        let window = Arc::new(el.create_window(attrs).expect("window"));
        if self.use_gpu {
            self.gpu = gpu::Windowed::new(window.clone());
            if let Some(g) = self.gpu.as_mut() {
                g.set_smooth(gpu_smooth());
                g.set_wide(gpu_wide() > 1.0);
            }
            if self.gpu.is_none() {
                eprintln!("no GPU for --gpu: the original's renderer");
            }
        }
        if self.gpu.is_none() {
            let context = softbuffer::Context::new(window.clone()).expect("softbuffer context");
            self.surface = Some(softbuffer::Surface::new(&context, window.clone()).expect("surface"));
        }
        self.window = Some(window);
        self.next = Instant::now();
    }

    fn window_event(&mut self, el: &ActiveEventLoop, _: WindowId, ev: WindowEvent) {
        match ev {
            WindowEvent::CloseRequested => el.exit(),
            WindowEvent::RedrawRequested => self.draw(),
            WindowEvent::KeyboardInput { event: KeyEvent { physical_key: PhysicalKey::Code(k), state, .. }, .. } => {
                if let Some(c) = scan(k) {
                    let mut s = self.link.lock().unwrap();
                    s.input.keys.retain(|&x| x != c);
                    if state == ElementState::Pressed {
                        s.input.keys.push(c);
                    }
                }
            }
            WindowEvent::MouseInput { state, button, .. } => {
                let down = state == ElementState::Pressed;
                let mut s = self.link.lock().unwrap();
                match button {
                    winit::event::MouseButton::Left => s.input.left = down,
                    winit::event::MouseButton::Right => s.input.right = down,
                    _ => {}
                }
            }
            // the cursor on the game's 320x200 screen
            WindowEvent::CursorMoved { position, .. } => {
                let Some(window) = &self.window else { return };
                let size = window.inner_size();
                if size.width == 0 || size.height == 0 {
                    return;
                }
                let x = (position.x * W as f64 / size.width as f64) as i32;
                let y = (position.y * H as f64 / size.height as f64) as i32;
                let mut s = self.link.lock().unwrap();
                s.input.at = Some((x.clamp(0, W as i32 - 1), y.clamp(0, H as i32 - 1)));
                // the motion in the game's 320x200 pixels, taken each tick
                if let Some((lx, ly)) = s.last {
                    s.input.dx += ((position.x - lx) * W as f64 / size.width as f64).round() as i32;
                    s.input.dy += ((position.y - ly) * H as f64 / size.height as f64).round() as i32;
                }
                s.last = Some((position.x, position.y));
            }
            _ => {}
        }
    }

    fn user_event(&mut self, _: &ActiveEventLoop, _: ()) {
        if let Some(w) = self.window.as_ref().filter(|_| self.link.lock().unwrap().shown != self.drawn) {
            w.request_redraw();
        }
    }

    fn about_to_wait(&mut self, el: &ActiveEventLoop) {
        let now = Instant::now();
        if now >= self.next || uncapped() {
            self.next = now + tick();
            // only a new frame: the system's own redraws (an expose, a
            // resize) come as RedrawRequested regardless
            if let Some(w) = self.window.as_ref().filter(|_| self.link.lock().unwrap().shown != self.drawn) {
                w.request_redraw();
            }
        }
        if self.link.lock().unwrap().stopped {
            el.exit();
        }
        el.set_control_flow(if uncapped() { ControlFlow::Poll } else { ControlFlow::WaitUntil(self.next) });
    }
}

/// The new game through the title menu and creation's screens on the
/// window's input (the original's start): unless --quick, --class or
/// --quiz asks for the made character.
fn create() -> bool {
    !std::env::args().any(|a| ["--quick", "--class", "--quiz", "--start", "--load"].contains(&a.as_str()))
}

/// The game as the original's main starts it: the world set up (a made
/// character standing in), then on `feed` the intro movie where asked and
/// main's restart into the title menu (Engine::restart) unless --quick,
/// --class or --quiz started the game already.
/// --enhanced, the special graphics mode: the long view (farview.rs) at
/// 4 km; --far KM sets its reach (and turns it on).
fn long_view(engine: &mut Engine) {
    let args: Vec<String> = std::env::args().collect();
    let far = args.iter().position(|a| a == "--far").and_then(|i| args.get(i + 1)).and_then(|v| v.parse::<f32>().ok());
    let km = far.or(args.iter().any(|a| a == "--enhanced").then_some(4.0));
    if let Some(km) = km {
        let mut far = daggerfall::farview::FarView::new(km);
        // --relief R: the distant heights R times the world file's
        if let Some(r) = args.iter().position(|a| a == "--relief").and_then(|i| args.get(i + 1)).and_then(|v| v.parse().ok()) {
            far.relief = r;
        }
        engine.h.far = Some(Box::new(far));
    }
}

/// --gpu-size WxH: the shots' size.
fn gpu_size(opt: &dyn Fn(&str) -> Option<String>) -> Option<(u32, u32)> {
    let v = opt("--gpu-size")?;
    let (a, b) = v.split_once('x')?;
    Some((a.parse().ok()?, b.parse().ok()?))
}

/// The modern renderer's reach for the game's own objects (world units):
/// the whole of the location about the player (8000h, a city's size)
/// unless --gpu-near keeps the original's cut-off.
fn gpu_reach() -> u32 {
    if std::env::args().any(|a| a == "--gpu-near") { 0 } else { 0x8000 }
}

/// How many times the original's view across the modern renderer may show
/// (its picture widened to the window's shape): 2 unless --gpu-narrow
/// (the original's own framing).
fn gpu_wide() -> f32 {
    if std::env::args().any(|a| a == "--gpu-narrow") { 1.0 } else { 2.0 }
}

/// The modern renderer's textures blended between their texels (in linear
/// light), unless --gpu-crisp asks for the original's crisp pixels.
fn gpu_smooth() -> bool {
    !std::env::args().any(|a| a == "--gpu-crisp")
}

/// The modern renderer's coarse land (kilometres): 12 unless --gpu-near.
fn gpu_land() -> f32 {
    if std::env::args().any(|a| a == "--gpu-near") { 0.0 } else { 12.0 }
}

fn start(img: &Image, opts: &Options, feed: daggerfall::engine::Feed, tap: &Tap, intro: bool, saves: Option<&std::path::Path>) -> Engine {
    let mut engine = Engine::new_game(img, opts).unwrap_or_else(|s| panic!("new game: {s}"));
    if let Some(root) = saves {
        load_saves(&mut engine, root);
    }
    engine.h.feed = Some(feed);
    // a turn's own clicks reach the view and the HUD (tests/turns.rs's
    // `feed view`)
    engine.h.feed_view = true;
    // the mouse as the driver gives it, at the turn's first read: a click's
    // press and release both seen (the icons)
    engine.h.mouse_at_read = true;
    engine.h.dac_tap = Some(tap.clone());
    engine.h.frame_counts = COUNTS.load(std::sync::atomic::Ordering::Relaxed);
    long_view(&mut engine);
    // --intro: the intro movie (ANIM0001.VID from the CD's ARENA2) first;
    // a click or a key skips it
    if intro && engine.intro().is_none() {
        eprintln!("the intro stopped: {:?}", engine.h.errors);
    }
    if create() && engine.restart().is_none() {
        eprintln!("the title menu stopped: {:?}", engine.h.errors);
    }
    load_slot(&mut engine);
    // --quest FILE: one of the game's quests started (S0000977.QBN: the
    // ghosts of Daggerfall's nights, which the tutorial starts)
    let args: Vec<String> = std::env::args().collect();
    if let Some(q) = args.iter().position(|a| a == "--quest").and_then(|i| args.get(i + 1)) {
        if !engine.start_quest(q) {
            eprintln!("no quest {q}: {:?}", engine.h.errors);
        }
    }
    engine
}

fn write_ppm(path: &str, frame: &[u8; W * H], pal: &[u32; 256]) -> std::io::Result<()> {
    let mut out = format!("P6\n{W} {H}\n255\n").into_bytes();
    for &i in frame.iter() {
        let c = pal[i as usize];
        out.extend_from_slice(&[(c >> 16) as u8, (c >> 8) as u8, c as u8]);
    }
    std::fs::write(path, out)
}

/// The new game's options: --class N makes the character through
/// creation's ported pieces (standard class N, the questionnaire at
/// random); --quiz ABC... answers the class questionnaire (a, b or c a
/// question; its class replaces --class); --name the character's name;
/// otherwise the title menu and intro.c's screens on the window's input
/// (`create`); --quick the fixed character.
fn options(opt: &dyn Fn(&str) -> Option<String>) -> Options {
    let quiz: Option<Vec<u8>> = opt("--quiz").map(|s| s.bytes().filter_map(|b| match b.to_ascii_lowercase() {
        b'a' => Some(1),
        b'b' => Some(2),
        b'c' => Some(3),
        _ => None,
    }).collect());
    let class = opt("--class").and_then(|s| s.parse().ok());
    let creation = if class.is_some() || quiz.is_some() {
        Some(Creation { class: class.unwrap_or(0), answers: None, quiz, screens: None, intro: None })
    } else {
        None
    };
    let sound = cfg!(feature = "audio") && opt("--mute").is_none() && !std::env::args().any(|a| a == "--mute");
    // --fixes: every optional fix of the original's bugs; --fix A,B: those
    // (docs/fixes.md); neither: the original's bugs as they are
    let mut fixes = if std::env::args().any(|a| a == "--fixes") { daggerfall::fixes::all() } else { 0 };
    if let Some(list) = opt("--fix") {
        fixes |= daggerfall::fixes::parse(&list).unwrap_or_else(|e| {
            eprintln!("{e} (daggerfall --list-fixes)");
            std::process::exit(2)
        });
    }
    // --start REGION,LOCATION,t|d (hex region and location): the new game
    // starts there instead of in its dungeon
    let mut start = Options::default();
    if let Some(s) = opt("--start") {
        let p: Vec<&str> = s.split(',').collect();
        let hex = |i: usize| u32::from_str_radix(p.get(i).copied().unwrap_or("0"), 16).unwrap_or(0);
        start.region = Some(hex(0) as u8);
        start.location = Some(hex(1));
        start.dungeon = Some(p.get(2).is_some_and(|k| k.starts_with('d')));
    }
    let terrain = std::env::args().any(|a| a == "--terrain");
    // --date DAY[,MINUTE]: the new game started on that day of its year
    // (0 to 359, thirty a month; 180 midsummer), at that minute (noon)
    if let Some(d) = opt("--date") {
        let mut p = d.split(',').map(|v| v.trim().parse::<u32>().ok());
        let day = p.next().flatten().unwrap_or(0).min(359);
        start.clock = Some(0x7_E900 + day * 0x5A0 + p.next().flatten().unwrap_or(0x2D0).min(0x59F));
    }
    Options { creation, name: opt("--name").unwrap_or_default(), sound, fixes, terrain, ..start }
}

/// The Android entry: the system's NativeActivity calls `android_main`
/// with the app; the window runs over the same `App` the desktop `main`
/// runs (no engine: the smoke shows the window and takes its input).
#[cfg(target_os = "android")]
#[unsafe(no_mangle)]
fn android_main(app: winit::platform::android::activity::AndroidApp) {
    use winit::platform::android::EventLoopBuilderExtAndroid;
    let link: Link = Arc::new(Mutex::new(Shared {
        input: Input::default(),
        frame: Box::new([0; W * H]),
        pal: None,
        shown: 0,
        stopped: false,
        last: None,
        taken: 0,
        wake: None,
        scene: None,
    }));
    let el = EventLoopBuilder::new().with_android_app(app).build().expect("event loop");
    link.lock().unwrap().wake = Some(el.create_proxy());
    let mut app = App {
        link,
        pal: [0; 256],
        window: None,
        surface: None,
        gpu: None,
        use_gpu: false,
        next: Instant::now(),
        drawn: 0,
        frame: Box::new([0; W * H]),
        size: (0, 0),
        cols: Vec::new(),
    };
    el.run_app(&mut app).expect("run");
}

fn main() {
    // the Vulkan loader told to leave out Mesa's software renderer (its
    // LLVM alone some 45 MB, loaded just to be listed) unless asked for;
    // set before any thread starts
    if std::env::var_os("VK_LOADER_DRIVERS_DISABLE").is_none() {
        // SAFETY: the process's only thread, before anything reads the
        // environment
        unsafe { std::env::set_var("VK_LOADER_DRIVERS_DISABLE", "*lvp*") };
    }
    let args: Vec<String> = std::env::args().collect();
    let opt = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    if args.iter().any(|a| a == "--list-fixes") {
        if daggerfall::fixes::ALL.is_empty() {
            println!("no fixes yet");
        }
        for f in daggerfall::fixes::ALL {
            println!("{:<24} {}", f.name, f.summary);
        }
        return;
    }
    // the player's game, named to everything after through DAGGER_EXE
    let exe = find::game(opt("--game").as_deref());
    // SAFETY: as above, still the only thread
    unsafe { std::env::set_var("DAGGER_EXE", &exe) };
    let opts = options(&opt);
    let pal = palette(&exe);
    PLOT.store(args.iter().any(|a| a == "--plot"), std::sync::atomic::Ordering::Relaxed);
    if let Some(path) = opt("--play") {
        // (a BIOS tick a turn, unless --fps says otherwise: a film's 73)
        if let Some(fps) = opt("--fps").and_then(|s| s.parse::<f64>().ok()).filter(|f| *f > 0.0) {
            COUNTS.store((8.0 * 1000.0 / 54.925 / fps).round().clamp(1.0, 8.0) as u32, std::sync::atomic::Ordering::Relaxed);
        }
        let out = std::path::PathBuf::from(opt("--out").unwrap_or_else(|| "play".into()));
        let img = Image::load(&exe).expect("FALL.EXE (set DAGGER_EXE)");
        let tap: Tap = Arc::default();
        let driver = Rc::new(std::cell::RefCell::new(
            script::Driver::new(&path, &out, pal, tap.clone()).unwrap_or_else(|e| panic!("script: {e}")),
        ));
        let root = saves_root(&opt);
        let mut engine = start(&img, &opts, script::fed(&driver), &tap, args.iter().any(|a| a == "--intro"), root.as_deref());
        // --gpu N: the script's shots drawn by the modern renderer
        if let Some(k) = opt("--gpu").and_then(|s| s.parse::<u32>().ok()) {
            driver.borrow_mut().gpu = gpu::headless().map(|mut g| {
                g.smooth = gpu_smooth();
                g.wide = gpu_wide() > 1.0;
                let (w, h) = gpu_size(&opt).unwrap_or((320 * k, 200 * k));
                (g, w, h)
            });
            engine.h.scene_capture = true;
            engine.h.scene_reach = gpu_reach();
            engine.h.scene_land = gpu_land();
            engine.h.scene_wide = gpu_wide();
        }
        // --weather K: as for a shot
        if let Some(k) = opt("--weather").and_then(|v| v.parse::<u8>().ok()) {
            force_weather(&mut engine, k);
        }
        let mut saved = std::collections::HashMap::new();
        script::play(&mut engine, &driver, &mut |e: &Engine| {
            *tap.lock().unwrap() = e.h.dac.clone();
            if let Some(root) = &root {
                flush_saves(e, root, &mut saved);
            }
        });
        save_slot(&mut engine, &opt);
        println!("{:?}", engine.state());
        return;
    }
    if let Some(shot) = opt("--shot") {
        let img = Image::load(&exe).expect("FALL.EXE (set DAGGER_EXE)");
        // --start REGION,LOCATION,t|d (hex region and location): the new
        // game starts there instead of in its dungeon
        let mut engine = Engine::new_game(&img, &opts).unwrap_or_else(|s| panic!("new game: {s}"));
        long_view(&mut engine);
        if let Some(root) = opt("--load").and_then(|_| saves_root(&opt)) {
            load_saves(&mut engine, &root);
            load_slot(&mut engine);
        }
        // --fps N: a turn is a frame of the window's at that pace, not a tick
        if let Some(fps) = opt("--fps").and_then(|s| s.parse::<f64>().ok()).filter(|f| *f > 0.0) {
            engine.h.frame_counts = (8.0 * 1000.0 / 54.925 / fps).round().clamp(1.0, 8.0) as u32;
        }
        let turns: u32 = opt("--turns").and_then(|s| s.parse().ok()).unwrap_or(10);
        // --intro: the intro played instead, clicked away at frame --turns;
        // the shot is that frame
        if args.iter().any(|a| a == "--intro") {
            let mut n = 0;
            let held = Rc::new(std::cell::RefCell::new(Box::new([0u8; W * H])));
            let into = held.clone();
            engine.h.feed = Some(Box::new(move |m| {
                n += 1;
                if n == turns {
                    show(m, &mut into.borrow_mut());
                }
                Input { left: n == turns, ..Input::default() }
            }));
            if engine.intro().is_none() {
                eprintln!("the intro stopped: {:?}", engine.h.errors);
            }
            engine.h.feed = None;
            let frame = held.borrow();
            let pal = dac_palette(&engine.h.dac).unwrap_or(pal);
            write_ppm(&shot, &frame, &pal).expect("write the shot");
            return;
        }
        // --press SCAN[,SCAN...] (hex): the n-th key held for turn n
        let press: Vec<u8> =
            opt("--press").map(|s| s.split(',').filter_map(|k| u8::from_str_radix(k, 16).ok()).collect()).unwrap_or_default();
        #[cfg(feature = "audio")]
        let (mut taker, mut mixer, mut pcm) = (audio::Taker::default(), audio::Mixer::default(), Vec::new());
        // --song NAME: only that song of the game's (30FM.HMI, ..), as long as
        // the turns, into --wav
        #[cfg(feature = "audio")]
        if let (Some(song), Some(wav)) = (opt("--song"), opt("--wav")) {
            engine.play_song(&song);
            for _ in 0..turns {
                if let Some(mut b) = taker.take(&mut engine, TICK.as_secs_f64()) {
                    b.voices.clear();
                    pcm.extend(mixer.render(&b));
                }
            }
            audio::write_wav(&wav, &pcm).expect("write the sound");
            return;
        }
        // --gpu N: the shot drawn by the modern renderer (gpu.rs) at N times
        // 320 x 200
        let gpu_scale: Option<u32> = opt("--gpu").and_then(|s| s.parse().ok());
        // --weather K: every region's weather forced to kind K (4 rain, 5
        // snow, 3 fog; 80h more overcast) first
        if let Some(k) = opt("--weather").and_then(|v| v.parse::<u8>().ok()) {
            force_weather(&mut engine, k);
        }
        // --minute M (hex): the clock set to minute M of the day first
        if let Some(minute) = opt("--minute").and_then(|v| u32::from_str_radix(&v, 16).ok()) {
            let clock = engine.m.r32(0x19_5BF4);
            engine.m.w32(0x19_5BF4, clock - clock % 0x5A0 + minute % 0x5A0);
        }
        if gpu_scale.is_some() {
            engine.h.scene_capture = true;
            engine.h.scene_reach = gpu_reach();
            engine.h.scene_land = gpu_land();
            engine.h.scene_wide = gpu_wide();
        }
        // GPU_TRACE=FILE: each turn's game time and, with --gpu, a whole GPU
        // frame's (drawn at --gpu-size, or 1920 x 1200, and waited for), to FILE (ms)
        let trace = std::env::var("GPU_TRACE").ok();
        let mut tracer = trace.as_ref().and(gpu_scale).and_then(|_| gpu::headless());
        let mut times = String::new();
        for t in 0..turns {
            let inp = Input { keys: press.get(t as usize).copied().into_iter().collect(), ..Input::default() };
            let t0 = Instant::now();
            let ok = engine.turn(&inp).is_some();
            let game = t0.elapsed().as_secs_f64() * 1000.0;
            if trace.is_some() {
                let mut draw = 0.0;
                if let (Some(g), Some(sc)) = (tracer.as_mut(), engine.h.scene.as_ref()) {
                    let mut frame = Box::new([0; W * H]);
                    show(&engine.m, &mut frame);
                    let t1 = Instant::now();
                    let (w, h) = gpu_size(&opt).unwrap_or((1920, 1200));
                    g.draw_wait(sc, &frame[..], w, h);
                    draw = t1.elapsed().as_secs_f64() * 1000.0;
                }
                times.push_str(&format!("{t} {game:.3} {draw:.3}\n"));
            }
            if !ok {
                eprintln!("the game stopped: exit {:?}, {:?}", engine.m.exit_code, engine.h.errors);
                break;
            }
            #[cfg(feature = "audio")]
            if let Some(b) = taker.take(&mut engine, TICK.as_secs_f64()) {
                pcm.extend(mixer.render(&b));
            }
            for msg in engine.h.messages.drain(..).filter(|s| !s.is_empty()) {
                println!("{msg}");
            }
        }
        if let Some(f) = &trace {
            std::fs::write(f, &times).expect("write the trace");
        }
        save_slot(&mut engine, &opt);
        let mut frame = Box::new([0; W * H]);
        show(&engine.m, &mut frame);
        let pal = dac_palette(&engine.h.dac).unwrap_or(pal);
        match (gpu_scale, engine.h.scene.as_ref()) {
            (Some(k), Some(sc)) => {
                // GPU_CAM_UP=U: the shot's camera U units higher (a look over
                // the trees; the game itself is where it was)
                let mut sc = sc.clone();
                if let Some(up) = std::env::var("GPU_CAM_UP").ok().and_then(|v| v.parse::<f64>().ok()) {
                    sc.camera.pos[1] -= up;
                }
                let sc = &sc;
                let mut g = gpu::headless().expect("a GPU for --gpu");
                g.smooth = gpu_smooth();
                g.wide = gpu_wide() > 1.0;
                // --gpu-size WxH: the shot's size (else N times 320 x 200)
                let (w, h) = gpu_size(&opt).unwrap_or((320 * k, 200 * k));
                let rgba = g.shot(sc, &frame[..], w, h);
                // GPU_BENCH=N: the frame drawn N times more, timed
                if let Some(n) = std::env::var("GPU_BENCH").ok().and_then(|v| v.parse::<u32>().ok()) {
                    let t = Instant::now();
                    for _ in 0..n {
                        let _ = g.shot(sc, &frame[..], w, h);
                    }
                    eprintln!("{w}x{h}: {:.2} ms a frame (with its read-back)", t.elapsed().as_secs_f64() * 1000.0 / n as f64);
                }
                let mut out = format!("P6\n{w} {h}\n255\n").into_bytes();
                for p in rgba.chunks(4) {
                    out.extend_from_slice(&p[..3]);
                }
                std::fs::write(&shot, out).expect("write the shot");
            }
            _ => write_ppm(&shot, &frame, &pal).expect("write the shot"),
        }
        #[cfg(feature = "audio")]
        if let Some(wav) = opt("--wav") {
            audio::write_wav(&wav, &pcm).expect("write the sound");
            let peak = pcm.iter().map(|s| s.unsigned_abs()).max().unwrap_or(0);
            println!("sound: {} samples, peak {peak}", pcm.len() / 2);
        }
        println!("{:?}", engine.state());
        return;
    }
    // --fps N: each frame N's share of the timer's ~145.6 counts a second
    // (8 at most, a BIOS tick: --fps 18 is the harness's turn)
    let fps = opt("--fps").and_then(|s| s.parse::<f64>().ok()).filter(|f| *f > 0.0).unwrap_or(FPS);
    COUNTS.store((8.0 * 1000.0 / 54.925 / fps).round().clamp(1.0, 8.0) as u32, std::sync::atomic::Ordering::Relaxed);
    let link: Link = Arc::new(Mutex::new(Shared {
        input: Input::default(),
        frame: Box::new([0; W * H]),
        pal: None,
        shown: 0,
        stopped: false,
        last: None,
        taken: 0,
        wake: None,
        scene: None,
    }));
    let el = EventLoop::new().expect("event loop");
    link.lock().unwrap().wake = Some(el.create_proxy());
    let game = link.clone();
    let intro = args.iter().any(|a| a == "--intro");
    let root = saves_root(&opt);
    std::thread::spawn(move || {
        let img = Image::load(&exe).expect("FALL.EXE (set DAGGER_EXE)");
        let tap: Tap = Arc::default();
        let mut engine = start(&img, &opts, feed(&game, &tap), &tap, intro, root.as_deref());
        engine.h.scene_capture = std::env::args().any(|a| a == "--gpu");
        engine.h.scene_reach = gpu_reach();
        engine.h.scene_land = gpu_land();
        engine.h.scene_wide = gpu_wide();
        run_game(engine, game, root);
    });
    let use_gpu = args.iter().any(|a| a == "--gpu");
    let mut app = App {
        link,
        pal,
        window: None,
        surface: None,
        gpu: None,
        use_gpu,
        next: Instant::now(),
        drawn: 0,
        frame: Box::new([0; W * H]),
        size: (0, 0),
        cols: Vec::new(),
    };
    el.run_app(&mut app).expect("run");
}
