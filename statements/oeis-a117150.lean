import Mathlib

/-!
# OEIS A117150: retrograde trajectory of 4 under A094077

Source: https://oeis.org/A117150
Credit: @max-otc

Claim: the sequence a(0)=4, a(n+1)=the k with A094077(k)=a(n) (A094077 is a permutation of the positive integers), is not periodic.
Conventions: A094077 has offset 1: a(1)=1, a(n)=a(n-1)+n for n even, and for n odd a(n) is the smallest positive integer not yet appeared. A117150 has offset 0 and starts 4,5,7,9,13,8,...
Periodic is stated as: there is p>0 with a(n+p)=a(n) for all n >= 0. (Since the map is a bijection, this is equivalent to eventual periodicity.)
-/

namespace OMA.S_oeis_a117150

/-- Append the next term of A094077 to the list of its first terms (list length m, new index m+1). -/
noncomputable def step (L : List ℕ) : List ℕ :=
  if (L.length + 1) % 2 = 0 then L ++ [L.getLastD 0 + (L.length + 1)]
  else L ++ [sInf {m : ℕ | 0 < m ∧ m ∉ L}]

/-- build n is the list of the first n+1 terms of A094077. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => step (build n)

/-- A094077(n) for n ≥ 1. -/
noncomputable def A094077 (n : ℕ) : ℕ := (build (n - 1)).getLastD 0

/-- A117150: retrograde trajectory of 4 under A094077, offset 0. -/
noncomputable def a : ℕ → ℕ
  | 0 => 4
  | n + 1 => sInf {k : ℕ | 0 < k ∧ A094077 k = a n}

theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, a (n + p) = a n := by
  sorry

end OMA.S_oeis_a117150
