import OMAStatements.S_mo_235432
import Mathlib

open OMA.S_mo_235432

theorem OMA.solution : type_of% @OMA.S_mo_235432.main := by
  refine ⟨by norm_num [euler], by norm_num [euler], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i _ _ => ![(1, 0), (0, 1)] i, fun i => continuous_const,
      by simp, by simp, fun x y => ?_⟩
    rw [LinearIndependent.pair_iff]
    intro s t h
    constructor
    · simpa using congrArg Prod.fst h
    · simpa using congrArg Prod.snd h
  · rintro ⟨v, _, _, _, h⟩
    have hh := (h 0 0).fintype_card_le_finrank
    simpa [Module.finrank_prod] using hh
  · refine ⟨fun _ _ _ => (1, 0), fun _ => continuous_const, by simp, by simp, ?_⟩
    intro x y
    rw [linearIndependent_unique_iff]
    simp
  · rintro ⟨v, hc, _, ht, hi⟩
    let d (x : ℝ) := (v 0 x 0).1 * (v 1 x 0).2 - (v 1 x 0).1 * (v 0 x 0).2
    have cv (i : Fin 2) : Continuous (fun x : ℝ => v i x 0) :=
      (hc i).comp (continuous_id.prodMk continuous_const)
    have cd : Continuous d := ((cv 0).fst.mul (cv 1).snd).sub ((cv 1).fst.mul (cv 0).snd)
    have flip : d 1 = -d 0 := by
      have hh (i : Fin 2) : v i 1 0 = ((v i 0 0).1, -(v i 0 0).2) := by simpa using ht i 0 0
      simp only [d, hh]
      ring
    have hn (x : ℝ) : d x ≠ 0 := by
      let f : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ := LinearMap.pi ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ]
      have hf : Function.Injective f := by
        intro a b h
        exact Prod.ext (congrFun h 0) (congrFun h 1)
      let A : Matrix (Fin 2) (Fin 2) ℝ := fun i => f (v i x 0)
      have hA : LinearIndependent ℝ A.row := (hi x 0).map' f (LinearMap.ker_eq_bot.mpr hf)
      have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hA
      have hd := ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
      rw [Matrix.det_fin_two] at hd
      simpa [A, f, d, mul_comm] using hd
    have hz : (0 : ℝ) ∈ Set.range d := by
      by_cases h : d 0 ≤ 0
      · apply intermediate_value_univ 0 1 cd
        constructor <;> linarith
      · apply intermediate_value_univ 1 0 cd
        constructor <;> linarith
    obtain ⟨x, hx⟩ := hz
    exact hn x hx
