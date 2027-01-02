use djinn::djinn;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Flag {
    Off,
    On,
}

djinn! {
    pub fn flip(f: &mut Flag) {
        match old(f) {
            Flag::Off => { f == Flag::On; }
            Flag::On => { f == Flag::Off; }
        }
    }
}
