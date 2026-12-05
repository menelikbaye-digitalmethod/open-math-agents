import OMAStatements.S_mo_488480
import Mathlib
open OMA.S_mo_488480 Matrix
theorem OMA.solution : type_of% @OMA.S_mo_488480.main := by
  classical
  intro p n hp A B
  constructor
  · exact IsNoetherian.noetherian _
  intro k E hE
  let f := (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have mapSum (a : Fin k → ℤ_[p]) : (∑ i, a i • E i).map f = ∑ i, f (a i) • (E i).map f := by
    ext x y
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨U,hU⟩
    have hm : (U : Mat p n) ∈ Submodule.span ℤ_[p] (Set.range E) := by
      rw [hE]; change _ * A = B * _; rw [← hU]; simp [mul_assoc]
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp hm
    refine ⟨fun i => f (a i), ?_⟩
    rw [← mapSum, ha]
    change (f.mapMatrix (U : Mat p n)).det ≠ 0
    rw [← f.map_det]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit).map f).ne_zero
  · rintro ⟨c,hc⟩
    let a : Fin k → ℤ_[p] := fun i => ((c i).val : ℤ_[p])
    have hac (i) : f (a i) = c i := by simp [f,a]
    let X := ∑ i, a i • E i
    have hn : f X.det ≠ 0 := by
      rw [f.map_det]; change (X.map f).det ≠ 0
      simpa only [X,mapSum,hac] using hc
    have hu : IsUnit X := (Matrix.isUnit_iff_isUnit_det _).mpr (by
      by_contra h
      apply hn
      change X.det ∈ RingHom.ker PadicInt.toZMod
      rw [PadicInt.ker_toZMod]; exact h)
    have hm : X ∈ intertw p n A B := by rw [← hE]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    refine ⟨hu.unit, ?_⟩
    change X * A * _ = B
    rw [show X * A = B * X from hm, mul_assoc, hu.mul_val_inv, mul_one]
