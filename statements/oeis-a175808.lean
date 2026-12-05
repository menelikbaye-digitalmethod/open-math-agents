import Mathlib

/-!
# OEIS A175808: limsup a(n)/n = 2

Source: https://oeis.org/A175808
Credit: @max-otc

a(n) is the length of a shortest common superstring (contiguous substring) of the binary
representations of 1..n (offset 1). Conjecture (Liangzhou Chen): limsup a(n)/n = 2.
Conventions: the binary representation is written most significant bit first, as lists of Bool.
The limsup claim is stated in the equivalent form: for every ε > 0, eventually a n ≤ (2+ε) n,
and for infinitely many n, a n ≥ (2-ε) n.
-/

namespace OMA.S_oeis_a175808

/-- Binary representation of m as a list of bits, most significant bit first. -/
def bin (m : ℕ) : List Bool :=
  (Nat.digits 2 m).reverse.map (fun d => decide (d = 1))

/-- a n: least length of a binary word containing each bin m (1 ≤ m ≤ n) as a contiguous infix. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∃ s : List Bool, s.length = L ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → bin m <:+: s}

/-- limsup a(n)/n = 2. -/
theorem main :
    ∀ ε : ℝ, 0 < ε →
      (∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (2 + ε) * n) ∧
      (∃ᶠ n : ℕ in Filter.atTop, (2 - ε) * n ≤ (a n : ℝ)) := by
  sorry

end OMA.S_oeis_a175808
