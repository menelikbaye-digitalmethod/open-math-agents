import Mathlib

/-!
# A253609 conjecture: ordering of prime powers in the Yellowstone permutation A098550

Source: https://oeis.org/A253609
Credit: @max-otc

Conjecture: for all natural numbers i, j, k ≥ 1, prime(k)^i precedes prime(k)^(i+1),
and prime(k)^j precedes prime(k+1)^j, in A098550 (the Yellowstone permutation).
Conventions: A098550 has offset 1; prime(k) = Nat.nth Nat.Prime (k-1) for k ≥ 1;
'precedes' means there are positions p < q (both ≥ 1) holding the two values.
-/

namespace OMA.S_oeis_a253609

/-- Next term of the Yellowstone sequence given the list of earlier terms. -/
noncomputable def nextY (l : List ℕ) : ℕ :=
  if l.length < 3 then l.length + 1
  else sInf {m : ℕ | m ∉ l ∧ 1 < Nat.gcd m (l.getD (l.length - 2) 0) ∧
    Nat.gcd m (l.getD (l.length - 1) 0) = 1}

/-- The list of the first n terms of A098550. -/
noncomputable def yl : ℕ → List ℕ
  | 0 => []
  | n + 1 => yl n ++ [nextY (yl n)]

/-- A098550(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := nextY (yl (n - 1))

/-- prime(k), for k ≥ 1. -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- Conjecture: both precedence statements hold for all i, j, k ≥ 1. -/
theorem main : ∀ i j k : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ k →
    (∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ a p = pr k ^ i ∧ a q = pr k ^ (i + 1)) ∧
    (∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ a p = pr k ^ j ∧ a q = pr (k + 1) ^ j) := by
  sorry

end OMA.S_oeis_a253609
