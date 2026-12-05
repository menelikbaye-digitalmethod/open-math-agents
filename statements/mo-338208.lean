import Mathlib

namespace OMA.S_mo_338208

abbrev V (n : ℕ) := Fin n → ℝ

noncomputable def rowStep {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    V n →ₗ[ℝ] V n := by
  classical
  exact if h : ∃ i : Fin n, a (P (Pi.basisFun ℝ (Fin n) i)) ≠ 0 then
    let u := P (Pi.basisFun ℝ (Fin n) h.choose)
    P - ((a u)⁻¹ • (a.comp P)).smulRight u
  else P

noncomputable def kernelColumns {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ)) :
    V n →ₗ[ℝ] V n :=
  rows.foldl rowStep LinearMap.id

/-- A single pass over the rows suffices to produce a spanning set for the
real matrix kernel. Each nonredundant row uses one column as a pivot and
updates the column map by a rank-one correction. -/
theorem main :
    ∀ (n : ℕ) (rows : List (V n →ₗ[ℝ] ℝ)),
      Submodule.span ℝ (Set.range (fun i : Fin n =>
        kernelColumns rows (Pi.basisFun ℝ (Fin n) i))) =
        ⨅ a : {a // a ∈ rows}, LinearMap.ker a.val := by
  sorry

end OMA.S_mo_338208
