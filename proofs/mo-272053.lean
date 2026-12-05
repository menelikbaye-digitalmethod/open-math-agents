import OMAStatements.S_mo_272053
import Mathlib

open Set MeasureTheory OMA.S_mo_272053
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_272053.main := by
  classical
  intro m k V C hV hC hCV J S φ hJ hS hφ hz h
  let A := amplitude V J S φ h
  have hex : ∀ z ∉ C, A z = 0 := by
    intro z hc
    by_cases hv : z ∈ V
    · simp [A, amplitude, hv, hz z ⟨hv, hc⟩]
    · simp [A, amplitude, hv]
  have hsupp : tsupport A ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro z hz'
    by_contra hc
    exact hz' (hex z hc)
  have hloc : ContDiffOn ℝ ∞ A V := by
    have hh : ContDiffOn ℝ ∞ (fun z => h * S z) V := contDiffOn_const.mul hS
    have hc : ContDiffOn ℝ ∞ (fun z => (Complex.ofRealCLM) (h * S z)) V :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hh
    have he : ContDiffOn ℝ ∞ (fun z => Complex.exp (Complex.I * (↑(h * S z) : ℂ))) V := by
      exact (contDiffOn_const.mul hc).cexp
    exact ((hJ.mul he).mul hφ).congr (fun z hz' => by simp [A, amplitude, hz'])
  have hsm : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hv : z ∈ V
    · exact hloc.contDiffAt (hV.mem_nhds hv)
    · have hc : z ∈ Cᶜ := fun hc => hv (hCV hc)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Cᶜ, hC.isClosed.isOpen_compl.mem_nhds hc, fun y hy => hex y hy⟩)
  refine ⟨hsm, hsupp, ?_⟩
  intro a b
  have hp : Continuous (fun p : E k => (a,p)) := continuous_const.prodMk continuous_id
  have hk : Continuous (kernel b h) := by
    unfold kernel
    fun_prop
  have hf : Continuous (fun p => A (a,p) * kernel b h p) := (hsm.continuous.comp hp).mul hk
  have hK : IsCompact ({p : E k | (a,p) ∈ C}) := by
    have heq : {p : E k | (a,p) ∈ C} = Prod.snd '' (C ∩ {z | z.1 = a}) := by
      ext p
      constructor
      · intro hp'
        exact ⟨(a,p), ⟨hp', rfl⟩, rfl⟩
      · rintro ⟨⟨x,y⟩, ⟨hc, hx⟩, rfl⟩
        simpa [show x = a from hx] using hc
    rw [heq]
    exact (hC.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  have hcs : HasCompactSupport (fun p => A (a,p) * kernel b h p) := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro p hp'
    by_contra hn
    exact hp' (by simp [hex (a,p) hn])
  refine ⟨hf.integrable_of_hasCompactSupport hcs, ?_⟩
  have hset : {p : E k | (a,p) ∈ V} = (fun p => (a,p)) ⁻¹' V := rfl
  rw [hset, ← integral_indicator (hV.measurableSet.preimage hp.measurable)]
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hv : (a,p) ∈ V
  · simp [A, amplitude, Set.indicator, hv]
  · simp [A, amplitude, Set.indicator, hv]
