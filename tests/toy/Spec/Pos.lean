/-- ROOT: a positive number. Small on purpose: the adversarial tests offer
many wrong ways to provide it. -/
def Spec.Pos : Type := { n : Nat // 0 < n }
