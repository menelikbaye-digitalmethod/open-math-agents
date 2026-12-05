import Mathlib

/-!
# A347313: every positive integer (hence every prime) appears in A347113

Source: https://oeis.org/A347313

Credit: @max-otc

Claim: every prime appears in A347113, and in fact every positive integer does, so A347113 is a surjection onto the positive integers.
Conventions: offset 1. a(1)=1, and for n>1, a(n) is the smallest unused positive k with k ≠ j and gcd(k,j) ≠ 1, where j = a(n-1)+1.
The sequence is built by recursion on the pair (last term, set of used terms), with sInf giving the smallest such k.
The statement is the conjunction: every prime appears, and every positive integer appears.
-/

namespace OMA.S_oeis_a347313

/-- State after m steps: (a(m+1), set of terms a(1..m+1)). -/
noncomputable def aux : ℕ → ℕ × Finset ℕ
  | 0 => (1, {1})
  | m + 1 =>
    let j := (aux m).1 + 1
    let k := sInf {k : ℕ | 0 < k ∧ k ∉ (aux m).2 ∧ k ≠ j ∧ Nat.gcd k j ≠ 1}
    (k, insert k (aux m).2)

/-- A347113 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (aux (n - 1)).1

theorem main : (∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p) ∧ (∀ m : ℕ, 0 < m → ∃ n ≥ 1, a n = m) := by
  sorry

end OMA.S_oeis_a347313
