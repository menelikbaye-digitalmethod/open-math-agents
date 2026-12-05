import OMAStatements.S_mo_218849

open OMA.S_mo_218849
open MeasureTheory
open scoped ENNReal BigOperators

private theorem domain_mono {m n : ℕ} (ε : ℝ) {τ υ : Fin (n + 1)} (h : τ ≤ υ) :
    domain (m := m) ε τ ⊆ domain ε υ := by
  intro p hp
  have he : tailSq υ p.2 ≤ tailSq τ p.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hj).2⟩
  exact he.trans_lt hp

private theorem continuous_tailSq {m n : ℕ} (τ : Fin (n + 1)) :
    Continuous (fun p : Sample m n => tailSq τ p.2) := by
  unfold tailSq
  fun_prop

private theorem domain_open {m n : ℕ} (ε : ℝ) (τ : Fin (n + 1)) :
    IsOpen (domain (m := m) ε τ) :=
  isOpen_lt (continuous_tailSq τ) continuous_const

private theorem tail_single {n : ℕ} (τ i : Fin (n + 1)) (x : ℂ) :
    tailSq τ (Pi.single i x : Fin (n + 1) → ℂ) = if τ ≤ i then ‖x‖ ^ 2 else 0 := by
  unfold tailSq
  by_cases h : τ ≤ i
  · rw [if_pos h, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp [h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun e => h (e ▸ (Finset.mem_filter.mp hj).2)
    simp [hji]

private theorem positive_strip {m n : ℕ} (ε : ℝ) (hε : 0 < ε)
    {τ υ : Fin (n + 1)} (h : τ < υ) :
    0 < volume (domain (m := m) ε υ \ domain ε τ) := by
  let U : Set (Sample m n) := {p | tailSq υ p.2 < ε ∧ ε < tailSq τ p.2}
  have hU : IsOpen U := (domain_open ε υ).inter (isOpen_lt continuous_const (continuous_tailSq τ))
  have hne : U.Nonempty := by
    let x : ℂ := ((Real.sqrt ε + 1 : ℝ) : ℂ)
    refine ⟨(0, Pi.single τ x), ?_⟩
    change tailSq υ (Pi.single τ x : Fin (n + 1) → ℂ) < ε ∧
      ε < tailSq τ (Pi.single τ x : Fin (n + 1) → ℂ)
    rw [tail_single, tail_single, if_neg (not_le_of_gt h), if_pos le_rfl]
    refine ⟨hε, ?_⟩
    have hs := Real.sq_sqrt hε.le
    have hp := Real.sqrt_nonneg ε
    simp only [x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt ε + 1)]
    nlinarith
  exact (hU.measure_pos volume hne).trans_le (measure_mono fun _ hp => ⟨hp.1, hp.2.not_gt⟩)

private theorem measurable_weight {m n : ℕ} (c : Fin m → ℂ) (σ : Fin (n + 1) → ℝ)
    (C : Matrix (XIndex m n) (XIndex m n) ℂ) :
    Measurable (gaussianWeight c σ C) := by
  unfold gaussianWeight
  fun_prop

private theorem positive_weight {m n : ℕ} (c : Fin m → ℂ) (σ : Fin (n + 1) → ℝ)
    (C : Matrix (XIndex m n) (XIndex m n) ℂ) (p : Sample m n) :
    0 < gaussianWeight c σ C p := by
  unfold gaussianWeight
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem OMA.solution : type_of% @OMA.S_mo_218849.main := by
  intro m n c σ C ε
  have hmono : Monotone (cutoffValue c σ C ε) := by
    intro τ υ h
    exact lintegral_mono_set (domain_mono ε h)
  refine ⟨hmono, (fun τ => hmono (Fin.le_last τ)), ?_⟩
  intro τ υ h hε hf
  let A := domain (m := m) ε τ
  let B := domain (m := m) ε υ
  have hsub : A ⊆ B := domain_mono ε h.le
  have hadd :
      cutoffValue c σ C ε υ = cutoffValue c σ C ε τ + (∫⁻ p in B \ A, gaussianWeight c σ C p) := by
    have hU : A ∪ (B \ A) = B := Set.union_sdiff_cancel hsub
    have hm : MeasurableSet (B \ A) := (domain_open ε υ).measurableSet.diff (domain_open ε τ).measurableSet
    have hd : Disjoint A (B \ A) := Set.disjoint_sdiff_right
    calc
      _ = ∫⁻ p in A ∪ (B \ A), gaussianWeight c σ C p := by rw [hU]; rfl
      _ = _ := lintegral_union hm hd
  rw [hadd]
  apply ENNReal.lt_add_right hf
  rw [← pos_iff_ne_zero, setLIntegral_pos_iff (measurable_weight c σ C)]
  have hs : Function.support (gaussianWeight c σ C) = Set.univ := by
    exact Set.eq_univ_of_forall (fun p => (positive_weight c σ C p).ne')
  rw [hs, Set.univ_inter]
  exact positive_strip ε hε h
