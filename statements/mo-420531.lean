import Mathlib

open Polynomial

namespace OMA.S_mo_420531

-- Source https://mathoverflow.net/questions/420531.
-- For fixed P and Q, this characterizes the moduli R. The gcd is normalized
-- to be monic when nonzero. At R = 0 the remainder is the input polynomial.
theorem main : ∀ (K : Type) [Field K] [Finite K] [DecidableEq K] (P Q R : K[X]),
    let d := (gcd P Q) % R
    let p := P % R
    let q := Q % R
    d = gcd p q ↔
      (R ∣ P ∧ R ∣ Q) ∨
        (d.Monic ∧ d ∣ p ∧ d ∣ q ∧ IsCoprime (p / d) (q / d)) := by sorry

end OMA.S_mo_420531
