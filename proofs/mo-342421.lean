import OMAStatements.S_mo_342421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342421.main := by
  intro X _ Ω A hΩ hc hA hfr f
  set K : Set Ω := {z | (z : X) ∉ A} with hKdef
  have himg : Subtype.val '' K = closure Ω \ A := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨subset_closure z.2, hz⟩
    · rintro ⟨hx1, hx2⟩
      have hx3 : x ∈ Ω := by
        by_contra hn
        apply hx2
        apply hfr
        rw [frontier, hΩ.interior_eq]
        exact ⟨hx1, hn⟩
      exact ⟨⟨x, hx3⟩, hx2, rfl⟩
  have hK : IsCompact K := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
    exact hc.diff hA
  have hg : Continuous (fun z : Ω => ‖((f z : Metric.ball (0:ℂ) 1) : ℂ)‖) := by fun_prop
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1/2, by norm_num, by norm_num, fun z _ => ?_⟩
    by_contra hz
    have : z ∈ K := hz
    rw [he] at this
    exact this
  · obtain ⟨z0, hz0, hmax⟩ := hK.exists_isMaxOn hne hg.continuousOn
    have hr : ‖((f z0 : Metric.ball (0:ℂ) 1) : ℂ)‖ < 1 := by
      exact mem_ball_zero_iff.mp (f z0).2
    refine ⟨(1 - ‖((f z0 : Metric.ball (0:ℂ) 1) : ℂ)‖)/2, by linarith [norm_nonneg ((f z0 : Metric.ball (0:ℂ) 1) : ℂ)], by linarith [norm_nonneg ((f z0 : Metric.ball (0:ℂ) 1) : ℂ)], fun z hz => ?_⟩
    by_contra hzA
    have : ‖((f z : Metric.ball (0:ℂ) 1) : ℂ)‖ ≤ ‖((f z0 : Metric.ball (0:ℂ) 1) : ℂ)‖ :=
      hmax (show z ∈ K from hzA)
    linarith
