import Mathlib

/-!
# A330607: the counts T(n,1) are the ratios of consecutive terms of A071304

Source: https://oeis.org/A330607
Credit: @ivillar

Status: open conjecture (Petros Hadjicostas, Dec 2019), as listed in the entry.

A330607 (offset 0): array read by rows, T(n,k) is the number of solutions of
Sum_{i=1..n} x_i^2 == k (mod 5) with x_i in 0..4, for n ≥ 0 and 0 ≤ k ≤ 4;
rows 1,0,0,0,0; 1,2,0,0,2; 9,4,4,4,4; 25,30,20,20,30; ...

A071304 (offset 1): a(n) = (1/2) * (number of n X n 0..4 matrices M with MM' mod 5 = I, where M' is
the transpose of M and I is the n X n identity matrix); data 1, 4, 120, 14400, 9360000, ...

Conjecture (in the formula section of A330607): T(n,k=1) = A071304(n)/A071304(n-1) for n ≥ 2.

Formalization: `T n k` counts the maps x : Fin n → Fin 5 (the values 0..4) with
(Sum_i x_i^2) mod 5 = k. `A071304 n` is half the number of n X n matrices M over ZMod 5 (entries
0..4, arithmetic mod 5) with M * Mᵀ = 1, as a rational number. `main` states
T(n,1) = A071304(n)/A071304(n-1) in ℚ for every n ≥ 2.
-/

namespace OMA.S_oeis_a330607

/-- T(n,k): the number of x ∈ {0..4}^n with Sum_i x_i^2 ≡ k (mod 5). -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 5 => (∑ i, ((x i : ℕ)) ^ 2) % 5 = k)).card

/-- A071304(n): half the number of n X n matrices M over ZMod 5 with M Mᵀ = I. -/
noncomputable def A071304 (n : ℕ) : ℚ :=
  ({M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard : ℚ) / 2

/-- T(n,1) = A071304(n)/A071304(n-1) for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (T n 1 : ℚ) = A071304 n / A071304 (n - 1) := by
  sorry

end OMA.S_oeis_a330607
