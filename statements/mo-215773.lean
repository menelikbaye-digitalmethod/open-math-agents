import Mathlib

/-! # System of congruences
https://mathoverflow.net/questions/215773

A polynomial-size binary/integer linear feasibility formulation. The second
cross sum uses the summation index on y. A positive binary z variable selects
a candidate; w linearizes simultaneous selection of two candidates.
-/
namespace OMA.S_mo_215773
open Finset
noncomputable abbrev primeAt {n : ℕ} (i : Fin n) := Nat.nth Nat.Prime i.val
noncomputable abbrev C {n : ℕ} (i : Fin n) := Fin (primeAt i - 1)
noncomputable def P (n : ℕ) : ℤ := ∏ i : Fin n, (primeAt i : ℤ)
noncomputable def Q {n : ℕ} (i : Fin n) : ℤ := ∏ j ∈ (univ.erase i), (primeAt j : ℤ)
noncomputable def localTerm {n : ℕ} (a b : ℤ) (i : Fin n) (x y : ℤ) := Q i ^ 2 * x * y - P n * Q i * (b*x+a*y)
noncomputable def crossTerm {n : ℕ} (i j : Fin n) (x y u v : ℤ) := Q i * Q j * (u*y+x*v)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (a b : ℤ) (rhs : Fin n → ℤ)
    (X Y : (i : Fin n) → C i → ℤ),
    (∃ s : (i : Fin n) → C i, ∀ i, (primeAt i : ℤ)^2 ∣
      localTerm a b i (X i (s i)) (Y i (s i)) +
      (∑ j ∈ univ.erase i, crossTerm i j (X i (s i)) (Y i (s i)) (X j (s j)) (Y j (s j))) - rhs i) ↔
    ∃ (z : (i : Fin n) → C i → ℤ) (w : (i j : Fin n) → C i → C j → ℤ) (k : Fin n → ℤ),
      (∀ i t, 0 ≤ z i t ∧ z i t ≤ 1) ∧ (∀ i, ∑ t, z i t = 1) ∧
      (∀ i j t u, 0 ≤ w i j t u ∧ w i j t u ≤ z i t ∧ w i j t u ≤ z j u ∧ z i t + z j u - 1 ≤ w i j t u) ∧
      ∀ i, (∑ t, localTerm a b i (X i t) (Y i t) * z i t) +
        (∑ j ∈ univ.erase i, ∑ t, ∑ u, crossTerm i j (X i t) (Y i t) (X j u) (Y j u) * w i j t u) - rhs i = (primeAt i : ℤ)^2 * k i := by sorry
end OMA.S_mo_215773
