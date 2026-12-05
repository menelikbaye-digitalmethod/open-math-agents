import OMAStatements.S_wp_spectral_gap_conjecture
import Mathlib

/-! The two-generator zero–one law reduces the question to showing
that the set of gapped pairs has positive Haar measure. -/

-- Credit: @perturbedmuffin

namespace OMA.R_wp_spectral_gap_conjecture_R1

open Filter MeasureTheory OMA.S_wp_spectral_gap_conjecture
open scoped Matrix

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2

local instance : BorelSpace SU2 := ⟨rfl⟩

local instance : IsTopologicalGroup SU2 where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

private theorem abs_entry_le_one {A : (Matrix (Fin 2) (Fin 2) ℂ)} (hA : A ∈ SU2) (i j : Fin 2) :
    ‖A i j‖ ≤ 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  have h := congrArg (fun B : (Matrix (Fin 2) (Fin 2) ℂ) => B i i) hu
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_two] at h
  have h' : Complex.normSq (A i 0) + Complex.normSq (A i 1) = 1 := by
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj, starRingEnd_apply] using h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h'
  fin_cases j
  · change ‖A i 0‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 1‖, norm_nonneg (A i 0)]
  · change ‖A i 1‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 0‖, norm_nonneg (A i 1)]

private theorem compact_su2 : IsCompact (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hc : IsClosed (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    change IsClosed ((Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∩
      (fun A : (Matrix (Fin 2) (Fin 2) ℂ) => A.det) ⁻¹' {1})
    exact isClosed_unitary.inter (isClosed_singleton.preimage (by fun_prop))
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hc
  intro A hA i j
  simpa [Metric.mem_closedBall, dist_zero_right] using abs_entry_le_one hA i j

local instance : CompactSpace SU2 := isCompact_iff_compactSpace.mp compact_su2

private theorem haar_su2 : ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by
  let full : TopologicalSpace.PositiveCompacts SU2 :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }
  exact ⟨Measure.haarMeasure full, inferInstance, ⟨Measure.haarMeasure_self⟩⟩

private theorem gap_of_subtuple {m n : ℕ} {μ : Measure SU2} {U : Fin n → SU2}
    (ι : Fin m ↪ Fin n) (h : HasSpectralGap μ (U ∘ ι)) : HasSpectralGap μ U := by
  obtain ⟨δ, hδ, hgap⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro f hf
  refine (hgap f hf).trans ?_
  let energy (j : Fin n) : ℝ := ∫ x, (f (U j * x) - f x) ^ 2 ∂μ
  change ∑ j, energy (ι j) ≤ ∑ j, energy j
  calc
    (∑ j : Fin m, energy (ι j)) = ∑ j ∈ Finset.univ.map ι, energy j := by
      rw [Finset.sum_map]
    _ ≤ ∑ j, energy j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro j _ _
      exact integral_nonneg fun _ => sq_nonneg _

private theorem ae_of_positive_of_zero_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} (hp : 0 < μ {x | P x})
    (hzeroOne : (∀ᵐ x ∂μ, P x) ∨ (∀ᵐ x ∂μ, ¬ P x)) :
    ∀ᵐ x ∂μ, P x := by
  rcases hzeroOne with h | h
  · exact h
  · have hz : μ {x | P x} = 0 := by
      simpa only [ae_iff, not_not] using h
    exact (hp.ne' hz).elim


private theorem measurePreserving_iid_precompose
    {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (e : κ ↪ ι) :
    MeasurePreserving (fun (u : ι → α) j => u (e j))
      (Measure.pi (fun _ : ι => μ)) (Measure.pi (fun _ : κ => μ)) := by
  classical
  have hm : Measurable (fun (u : ι → α) j => u (e j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let I : Finset ι := Finset.univ.map e
  let t (i : ι) : Set α := if h : ∃ j, e j = i then s (Classical.choose h) else Set.univ
  have ht (j : κ) : t (e j) = s j := by
    let h : ∃ k, e k = e j := ⟨j, rfl⟩
    simpa only [t, dif_pos h] using congrArg s (e.injective (Classical.choose_spec h))
  have hpre :
      (fun (u : ι → α) j => u (e j)) ⁻¹' (Set.univ.pi s) = (I : Set ι).pi t := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hu i hi
      change i ∈ I at hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      simpa only [ht] using hu j
    · intro hu j
      have hj : e j ∈ I := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      simpa only [ht] using hu (e j) hj
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi_finset]
  change (∏ i ∈ Finset.univ.map e, μ (t i)) = ∏ j, μ (s j)
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun j _ => congrArg μ (ht j))

private theorem ae_first_two_iid {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {P : (Fin 2 → α) → Prop} (hP : ∀ᵐ u ∂Measure.pi (fun _ : Fin 2 => μ), P u) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin n => μ), P (fun j => u (Fin.castLE hn j)) :=
  (measurePreserving_iid_precompose μ (Fin.castLEEmb hn)).quasiMeasurePreserving.tendsto_ae.eventually hP

/-- The set of gapped pairs has positive measure for normalized Haar measure. -/
def H1 : Prop :=
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    0 < (Measure.pi (fun _ : Fin 2 => μ)) {U | HasSpectralGap μ U}

/-- The zero–one law for the pair-gap property of Pikhurko and Sakamoto. -/
def H2 : Prop :=
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    (∀ᵐ U ∂(Measure.pi (fun _ : Fin 2 => μ)), HasSpectralGap μ U) ∨
      (∀ᵐ U ∂(Measure.pi (fun _ : Fin 2 => μ)), ¬ HasSpectralGap μ U)

theorem main : H1 → H2 → type_of% @OMA.S_wp_spectral_gap_conjecture.main := by
  intro positive zeroOne
  obtain ⟨μ, hHaar, hProb⟩ := haar_su2
  let _ : IsProbabilityMeasure μ := hProb
  have hpair : ∀ᵐ U ∂Measure.pi (fun _ : Fin 2 => μ), HasSpectralGap μ U :=
    ae_of_positive_of_zero_one (positive μ hHaar hProb) (zeroOne μ hHaar hProb)
  refine ⟨μ, hHaar, hProb, ?_⟩
  intro n hn
  filter_upwards [ae_first_two_iid μ hn hpair] with U hU
  exact gap_of_subtuple (Fin.castLEEmb hn) hU

end

end OMA.R_wp_spectral_gap_conjecture_R1
