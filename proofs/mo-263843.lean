import OMAStatements.S_mo_263843

/-!
Disproof. Take `Ω = Fin 3` with the uniform measure and let `ξ_1, ξ_2, ξ_3` be a uniformly
random arrangement of `(1, 0, 0)` (here `true, false, false` in `Bool`), sequence length `3`.
This sequence is exchangeable, so the empirical measures form a reverse martingale. With
`f_1 = f_2 = 1_{true}`, `f_3 = 1` and `p = (1 3)`, the two sides are `1/6` and `1/9`.
-/

namespace P263843

open MeasureTheory OMA.S_mo_263843

noncomputable def μ0 : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure

instance : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance

def ξ0 : ℕ → Fin 3 → Bool := fun i k => decide (i = k.val)

lemma int_emp (g : Bool → ℝ) (n : ℕ) (ω : Fin 3) :
    ∫ x, g x ∂(empirical ξ0 n ω) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ξ0 i ω) := by
  unfold empirical
  rw [integral_smul_measure, integral_finset_sum_measure (fun i _ => Integrable.of_finite)]
  simp [ENNReal.toReal_inv]

lemma real_single (ω : Fin 3) : μ0.real {ω} = 1 / 3 := by
  simp [μ0, measureReal_def, PMF.toMeasure_apply_singleton]

lemma int_om (F : Fin 3 → ℝ) : ∫ ω, F ω ∂μ0 = (F 0 + F 1 + F 2) / 3 := by
  rw [integral_fintype Integrable.of_finite]
  simp [real_single, Fin.sum_univ_three]
  ring

lemma setint_om (F : Fin 3 → ℝ) (s : Set (Fin 3)) :
    ∫ ω in s, F ω ∂μ0 = (s.indicator F 0 + s.indicator F 1 + s.indicator F 2) / 3 := by
  rw [integral_indicator (DiscreteMeasurableSpace.forall_measurableSet s) |>.symm, int_om]

lemma emp3_const (ω : Fin 3) : empirical ξ0 3 ω = empirical ξ0 3 0 := by
  unfold empirical
  fin_cases ω <;> simp [Finset.sum_range_succ, ξ0] <;> abel

def g0 : Fin 3 → Bool := fun k => decide (k = 2)

lemma emp2_fac (ω : Fin 3) :
    empirical ξ0 2 ω = (fun b : Bool => empirical ξ0 2 (if b then 2 else 0)) (g0 ω) := by
  unfold empirical
  fin_cases ω <;> simp [Finset.sum_range_succ, ξ0, g0] <;> abel

lemma filt3 : revFiltration ξ0 3 3 = ⊥ := by
  apply le_bot_iff.mp
  apply iSup₂_le
  intro m hm
  have : m = 3 := by
    obtain ⟨h1, h2⟩ := hm
    have : m ≤ 3 := by exact_mod_cast h2
    omega
  subst this
  rw [show empirical ξ0 3 = fun _ => empirical ξ0 3 0 from funext emp3_const]
  simp

lemma filt2 : revFiltration ξ0 3 2 ≤ MeasurableSpace.comap g0 ⊤ := by
  apply iSup₂_le
  intro m hm
  obtain ⟨h1, h2⟩ := hm
  have : m ≤ 3 := by exact_mod_cast h2
  rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
  · rw [show empirical ξ0 2 = (fun b : Bool => empirical ξ0 2 (if b then 2 else 0)) ∘ g0 from
      funext emp2_fac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  · rw [show empirical ξ0 3 = fun _ => empirical ξ0 3 0 from funext emp3_const]
    simp

end P263843

open MeasureTheory OMA.S_mo_263843 P263843 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263843.main) := by
  intro h
  have hξ : ∀ i, Measurable (ξ0 i) := fun i => measurable_of_finite _
  have hrm : IsEmpiricalReverseMartingale μ0 3 ξ0 := by
    intro f hf hf0
    refine ⟨fun n _ _ => Integrable.of_finite, ?_⟩
    intro n hn1 hn2
    have : n + 1 ≤ 3 := by exact_mod_cast hn2
    have hn3 : n ≤ 2 := by omega
    interval_cases n
    · simp only [Nat.reduceAdd]
      have hm : revFiltration ξ0 3 2 ≤ (inferInstance : MeasurableSpace (Fin 3)) :=
        fun s _ => DiscreteMeasurableSpace.forall_measurableSet s
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
        (fun s _ _ => Integrable.of_finite.integrableOn) ?_ ?_).symm
      · intro s hs _
        obtain ⟨t, -, rfl⟩ := filt2 s hs
        rw [setint_om, setint_om]
        simp only [Set.indicator, Set.mem_preimage, int_emp]
        by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;>
          simp [g0, ht, hf, Finset.sum_range_succ, ξ0] <;> ring
      · let G : Measure Bool → ℝ := fun ν => ∑ b, (ν {b}).toReal * f b
        have hG : Measurable G := by
          apply Finset.measurable_sum
          intro b _
          exact ((Measure.measurable_coe (measurableSet_singleton b)).ennreal_toReal).mul_const _
        have heq : (fun ω => ∫ x, f x ∂(empirical ξ0 2 ω)) = G ∘ empirical ξ0 2 := by
          funext ω
          rw [int_emp]
          simp only [G, Function.comp_apply, empirical]
          have h2 : ((2 : ENNReal)⁻¹ * 2).toReal = 1 := by
            rw [ENNReal.inv_mul_cancel] <;> norm_num
          fin_cases ω <;>
            simp [Finset.sum_range_succ, ξ0, Fintype.sum_bool, ENNReal.toReal_mul,
              ENNReal.toReal_inv, h2, ENNReal.inv_two_add_inv_two] <;> ring
        rw [heq]
        refine Measurable.aestronglyMeasurable ?_
        exact (hG.comp (comap_measurable _)).mono
          (le_iSup₂_of_le (f := fun (m : ℕ) (_ : 2 ≤ m ∧ (m : ℕ∞) ≤ 3) =>
            MeasurableSpace.comap (empirical ξ0 m) inferInstance) 2 ⟨le_rfl, by norm_num⟩ le_rfl)
          le_rfl
    · rw [filt3, condExp_bot]
      refine Filter.Eventually.of_forall (fun ω => ?_)
      simp only [int_emp, int_om]
      fin_cases ω <;> simp [Finset.sum_range_succ, ξ0] <;> ring
  have key := h (Fin 3) μ0 Bool 3 ξ0 hξ hrm 3 le_rfl
    (fun k => if k = 2 then fun _ => 1 else fun b => if b then 1 else 0)
    (fun k => measurable_of_finite _)
    (fun k => ⟨1, fun x => by fin_cases k <;> cases x <;> simp⟩)
    (Equiv.swap 0 2)
  simp only [int_emp, int_om, Fin.prod_univ_three] at key
  simp [Finset.sum_range_succ, ξ0, Equiv.swap_apply_of_ne_of_ne] at key
  norm_num at key
