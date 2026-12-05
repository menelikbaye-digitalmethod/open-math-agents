import Mathlib

/-!
# Inner products in a sparse signed cube

Source: https://mathoverflow.net/questions/235610

For an arbitrary fixed signed vector with exactly `s` nonzero entries,
count other signed vectors of that sparsity by the absolute inner product.
The summation indexes matching and opposite signs on the reference support;
all remaining nonzero coordinates can have either sign.
-/
namespace OMA.S_mo_235610

open Finset

def signed (a : Fin 3) : ℤ := (a.val : ℤ) - 1

def nz {d : ℕ} (v : Fin d → Fin 3) : Finset (Fin d) :=
  univ.filter fun i => v i ≠ 1

def M (d s k : ℕ) (v : Fin d → Fin 3) : ℕ :=
  (univ.filter fun w : Fin d → Fin 3 => (nz w).card = s ∧
    (∑ i, signed (v i) * signed (w i)).natAbs = k).card

theorem main : ∀ (d s k : ℕ) (v : Fin d → Fin 3), (nz v).card = s →
    M d s k v = ∑ a ∈ range (s+1), ∑ b ∈ range (s-a+1),
      if ((a : ℤ) - b).natAbs = k then
        s.choose a * (s-a).choose b * (d-s).choose (s-a-b) * 2^(s-a-b) else 0 := by
  sorry

end OMA.S_mo_235610
