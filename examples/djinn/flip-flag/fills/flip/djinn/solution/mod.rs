pub fn flip(f: &mut crate::spec::Flag) {
    match *f {
        crate::spec::Flag::Off => { *f = crate::spec::Flag::On; }
        crate::spec::Flag::On => { *f = crate::spec::Flag::Off; }
    }
}
