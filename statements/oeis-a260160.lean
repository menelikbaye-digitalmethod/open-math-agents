import Mathlib

/-!
# OEIS A260160 vs A264041: A264041(n) = a(n) + n(n+1)/2

Source: https://oeis.org/A260160

Credit: @max-otc

Claim: for all n ≥ 1, A264041(n) = A260160(n) + n(n+1)/2. The site proves this for 0 < n ≤ 26 and conjectures it for n > 26. Both ranges are stated together here.
Conventions: A260160 has offset 1 and is defined by its recurrence over ℤ. A264041(n) is the maximum number of diagonals in an n × n grid, at most one per unit square, with no two diagonals sharing an endpoint. Diagonals in different squares can only meet at endpoints, so this condition also rules out crossings.
-/

namespace OMA.S_oeis_a260160

/-- A260160 with the recurrence a(n)=a(n-2)+a(n-6)-a(n-8) for n>8; the first eight terms are 0 except a(5)=a(7)=1. The value at index 0 is an unused dummy. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | n + 9 => a (n + 7) + a (n + 3) - a (n + 1)

/-- Endpoints (lattice points) of the diagonal in cell (i,j): `false` is (i,j)-(i+1,j+1), `true` is (i,j+1)-(i+1,j). -/
def ends (p : ℕ × ℕ × Bool) : Finset (ℕ × ℕ) :=
  if p.2.2 then {(p.1, p.2.1 + 1), (p.1 + 1, p.2.1)}
  else {(p.1, p.2.1), (p.1 + 1, p.2.1 + 1)}

/-- A264041: the maximum size of a valid set of diagonals in an n × n grid (cells distinct, endpoints pairwise disjoint). -/
noncomputable def A264041 (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (ℕ × ℕ × Bool),
    (∀ p ∈ S, p.1 < n ∧ p.2.1 < n) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1) ∧ Disjoint (ends p) (ends q)) ∧
    S.card = k}

theorem main : ∀ n : ℕ, 0 < n → (A264041 n : ℤ) = a n + ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  sorry

end OMA.S_oeis_a260160
