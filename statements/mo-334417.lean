import Mathlib

/-!
# Can entropy of a network be written as a polynomial?

Source: https://mathoverflow.net/questions/334417
Credit: @marcusbuffett

The vertices and edges of the finite graph are indexed by `Fin n` and `Fin m`.
Each edge is listed once, oriented from its smaller to its larger endpoint.
The polynomial is required to agree with the entropy on positive weights
where the determinant is positive, the domain of the real logarithm.
-/

namespace OMA.S_mo_334417

/-- The incidence matrix, with a positive entry at the tail of each edge. -/
def incidence {n m : ℕ} (tail head : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℝ :=
  fun v e => if v = tail e then 1 else if v = head e then -1 else 0

/-- The determinant in the definition of the weighted network entropy. -/
noncomputable def entropyDet {n m : ℕ} (tail head : Fin m → Fin n) (γ : ℝ)
    (w : Fin m → ℝ) : ℝ :=
  let D := incidence tail head
  (D * Matrix.diagonal w * D.transpose + Matrix.of (fun _ _ => γ)).det

/-- Is the entropy always polynomial in the edge weights? -/
theorem main : ∀ (n m : ℕ) (tail head : Fin m → Fin n),
    (∀ e, tail e < head e) → Function.Injective (fun e => (tail e, head e)) →
    ∀ γ : ℝ, 0 < γ → ∃ P : MvPolynomial (Fin m) ℝ,
      ∀ w : Fin m → ℝ, (∀ e, 0 < w e) → 0 < entropyDet tail head γ w →
        MvPolynomial.eval w P = -Real.log (entropyDet tail head γ w) := by
  sorry

end OMA.S_mo_334417
