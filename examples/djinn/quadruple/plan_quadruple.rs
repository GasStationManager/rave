// Plan for `quadruple`: call `double` twice.
pub fn quadruple(x: u32) -> u32 {
    let y = double(x);
    double(y)
}
