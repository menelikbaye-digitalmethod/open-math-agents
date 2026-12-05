import Mathlib

namespace OMA.S_mo_252465

/-!
MathOverflow 252465, "Complexity of finding d-th roots modulo n"
(https://mathoverflow.net/questions/252465).

"Supposing the product form n = ∏ p_i^{e_i} is given ... and given d ∈ ℤ and h ∈ ℤ_n with
g^d = h ... what is the complexity of finding g? ... Can we use ad + bφ(n) = 1? Then
h^a = c mod n ⟹ c^d = h^{ad} = h^{1−bφ(n)} = h mod n and so g = c holds. Am I right? ...
Update: By comments below it looks like trick I mention will work iff gcd(d, φ(n)) = 1"

Formalization: `main` is the asker's explicit claim about the trick, for every modulus n ≥ 1 and
every h in the unit group (ℤ/nℤ)ˣ (where h^{1−bφ(n)} makes sense for negative exponents):
(1) whenever integers a, b satisfy ad + bφ(n) = 1, c = h^a satisfies c^d = h; and
(2) such a, b exist exactly when gcd(d, φ(n)) = 1.
-/

theorem main : ∀ n : ℕ, 0 < n →
    (∀ (d a b : ℤ), a * d + b * (Nat.totient n : ℤ) = 1 →
      ∀ h : (ZMod n)ˣ, (h ^ a) ^ d = h) ∧
    (∀ d : ℤ, (∃ a b : ℤ, a * d + b * (Nat.totient n : ℤ) = 1) ↔
      Int.gcd d (Nat.totient n : ℤ) = 1) := by
  sorry

end OMA.S_mo_252465
