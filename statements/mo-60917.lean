import Mathlib

/-!
# Linear projections of bounded capacitated network-flow polytopes

Source: https://mathoverflow.net/questions/60917
Credit: @strickvl

With the vertices given, parallel arcs of capacity one between two nodes give
an explicit representation. With inequalities given, the family below needs
exponentially many arcs in every representation, even with real data and any
number of nodes. Self-loops are allowed in the lower bound.
-/
namespace OMA.S_mo_60917

open Set

def flow {n m : ℕ} (tail head : Fin m → Fin n) (s : Fin n → ℝ) (u : Fin m → ℝ) :
    Set (Fin m → ℝ) :=
  {x | Matrix.mulVec (fun i e => (if i = head e then 1 else 0 : ℝ) - (if i = tail e then 1 else 0) :
    Matrix (Fin n) (Fin m) ℝ) x = s ∧ ∀ e, 0 ≤ x e ∧ x e ≤ u e}

def cube (d : ℕ) : Set (ℝ × (Fin d → ℝ)) :=
  {y | (∀ i, 0 ≤ y.2 i ∧ y.2 i ≤ y.1) ∧
    ((2^d)^2 : ℕ) * y.1 + ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * y.2 i = 1}

theorem main :
    (∀ (d m : ℕ) (v : Fin m → Fin d → ℝ),
      ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ),
        L '' flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1,1] (fun _ => 1) =
          convexHull ℝ (range v)) ∧
    (∀ (d n m : ℕ), 0 < d → ∀ (tail head : Fin m → Fin n) (s : Fin n → ℝ) (u : Fin m → ℝ)
      (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ))),
      cube d = L '' flow tail head s u → 2^d + 1 ≤ 12 * m^2) := by
  sorry

end OMA.S_mo_60917
