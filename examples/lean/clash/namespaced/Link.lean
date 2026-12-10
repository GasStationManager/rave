import P1
import P2
/-! The same two contributions, each inside its own namespace.
Expected: compiles and prints 3. -/
def linked := Contrib.X.P1.fill + Contrib.X.P2.fill
#eval linked
