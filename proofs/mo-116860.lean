import OMAStatements.S_mo_116860

namespace MO116860Proof

open OMA.S_mo_116860

section Helpers

lemma union_of_disjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : SpectralMeasure H) {s t : Set ℂ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    E.meas (s ∪ t) = E.meas s + E.meas t := by
  let f : ℕ → Set ℂ := fun n => match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hf : ∀ n, MeasurableSet (f n) := by
    intro n
    rcases n with _ | _ | n
    · exact hs
    · exact ht
    · exact MeasurableSet.empty
  have hpair : Pairwise (fun m n => Disjoint (f m) (f n)) := by
    intro m n hmn
    rcases m with _ | _ | m <;> rcases n with _ | _ | n
    · exact absurd rfl hmn
    · exact hd
    · simp [f]
    · exact hd.symm
    · exact absurd rfl hmn
    · simp [f]
    · simp [f]
    · simp [f]
    · simp [f]
  have hunion : (⋃ n, f n) = s ∪ t := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | n
      · exact Or.inl hn
      · exact Or.inr hn
      · simp [f] at hn
    · rintro (hz | hz)
      · exact ⟨0, hz⟩
      · exact ⟨1, hz⟩
  ext x
  have hsum1 := E.countable_union f hf hpair x
  rw [hunion] at hsum1
  have hsum2 : HasSum (fun n => E.meas (f n) x) (∑ b ∈ Finset.range 2, E.meas (f b) x) := by
    refine hasSum_sum_of_ne_finset_zero (fun n hn => ?_)
    have hn2 : 2 ≤ n := by
      rw [Finset.mem_range] at hn
      omega
    rcases n with _ | _ | n
    · omega
    · omega
    · simp [f, E.empty]
  have heq := hsum1.unique hsum2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at heq
  simpa [f] using heq

lemma mono_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : SpectralMeasure H) {s t : Set ℂ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) (ht0 : E.meas t = 0) :
    E.meas s = 0 := by
  have hcap : s = s ∩ t := (Set.inter_eq_left.mpr hst).symm
  rw [hcap, E.inter s t hs ht, ht0, mul_zero]

lemma countable_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : SpectralMeasure H) (f : ℕ → Set ℂ)
    (hf : ∀ n, MeasurableSet (f n)) (hf0 : ∀ n, E.meas (f n) = 0) :
    E.meas (⋃ n, f n) = 0 := by
  let g := disjointed f
  have hg_meas : ∀ n, MeasurableSet (g n) := MeasurableSet.disjointed hf
  have hg_pair : Pairwise (fun m n => Disjoint (g m) (g n)) := disjoint_disjointed f
  have hg_union : (⋃ n, g n) = ⋃ n, f n := iUnion_disjointed
  have hg0 : ∀ n, E.meas (g n) = 0 := fun n =>
    mono_zero E (hg_meas n) (hf n) (disjointed_subset f n) (hf0 n)
  ext x
  have hsum := E.countable_union g hg_meas hg_pair x
  rw [hg_union] at hsum
  have h0 : HasSum (fun n : ℕ => E.meas (g n) x) 0 := by
    simp [hg0, hasSum_zero]
  exact hsum.unique h0

lemma local_vanish {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : SpectralMeasure H) (A : H →L[ℂ] H)
    (K : Set ℂ) (hK : IsCompact K) (hKc : E.meas Kᶜ = 0)
    (hInt : IsSpectralIntegral E A) {z₀ : ℂ} (hz₀ : z₀ ∉ spectrum ℂ A) :
    ∃ r : ℝ, 0 < r ∧ E.meas (Metric.ball z₀ r) = 0 := by
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) z₀ - A) :=
    not_not.mp ((spectrum.mem_iff).not.mp hz₀)
  obtain ⟨u, hu⟩ := hunit
  let uinv : H →L[ℂ] H := ↑u⁻¹
  let r : ℝ := (2 * (‖uinv‖ + 1))⁻¹
  have hr : 0 < r := by positivity
  refine ⟨r, hr, ?_⟩
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hK_one : E.meas K = 1 := by
    have huniv := E.univ
    rw [← Set.union_compl_self K,
      union_of_disjoint E hK_meas hK_meas.compl disjoint_compl_right, hKc, add_zero] at huniv
    exact huniv
  have hK_rem : IsCompact (K \ Metric.ball z₀ r) := hK.diff Metric.isOpen_ball
  obtain ⟨t, ht⟩ := hK_rem.elim_finite_subcover (fun w : ℂ => Metric.ball w r)
    (fun _ => Metric.isOpen_ball) (fun w _ => Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self hr⟩)
  let N : ℕ := Fintype.card t
  let e : t ≃ Fin N := Fintype.equivFin t
  let w : Fin N → ℂ := fun j => (e.symm j).1
  let B : Fin (N + 1) → Set ℂ := Fin.cases
    (Metric.ball z₀ r ∩ K)
    (fun j => (Metric.ball (w j) r \ Metric.ball z₀ r) \
      ⋃ l : Fin j.1, Metric.ball (w ⟨l.1, by omega⟩) r)
  let c : Fin (N + 1) → ℂ := Fin.cases z₀ w
  have hB_meas : ∀ i, MeasurableSet (B i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Metric.isOpen_ball.measurableSet.inter hK_meas
    · exact (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet).diff
        (MeasurableSet.iUnion (fun _ => Metric.isOpen_ball.measurableSet))
  have hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    have hlt : ∀ {i j : Fin (N + 1)}, i < j → Disjoint (B i) (B j) := by
      intro i j hij
      refine Fin.cases (fun hj => ?_) (fun i' hi' => ?_) i hij
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt hj)
        rw [Set.disjoint_left]
        intro z hz0 hzj
        exact hzj.1.2 hz0.1
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr
          (Fin.ne_of_gt (lt_trans (Fin.succ_pos i') hi'))
        have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hi'
        rw [Set.disjoint_left]
        intro z hzi hzj
        dsimp only [B, Fin.cases_succ] at hzi hzj
        exact hzj.2 (Set.mem_iUnion.mpr ⟨⟨i'.1, hij'⟩, hzi.1.1⟩)
    intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hB_cov : K ⊆ ⋃ i, B i := by
    classical
    intro z hzK
    by_cases hzb : z ∈ Metric.ball z₀ r
    · exact Set.mem_iUnion.mpr ⟨0, ⟨hzb, hzK⟩⟩
    · have hz_rem : z ∈ K \ Metric.ball z₀ r := ⟨hzK, hzb⟩
      have hcov_t := ht hz_rem
      simp only [Set.mem_iUnion, exists_prop] at hcov_t
      obtain ⟨wt, hwt_mem, hz_wt⟩ := hcov_t
      let j₀ : Fin N := e ⟨wt, hwt_mem⟩
      have hex_j : ∃ j : Fin N, z ∈ Metric.ball (w j) r := by
        refine ⟨j₀, ?_⟩
        simpa [w, j₀] using hz_wt
      let S : Finset (Fin N) := Finset.univ.filter (fun j => z ∈ Metric.ball (w j) r)
      have hS_ne : S.Nonempty := by
        obtain ⟨j, hj⟩ := hex_j
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let jmin : Fin N := S.min' hS_ne
      have hjmin_mem : jmin ∈ S := Finset.min'_mem S hS_ne
      have hjmin_ball : z ∈ Metric.ball (w jmin) r := (Finset.mem_filter.mp hjmin_mem).2
      refine Set.mem_iUnion.mpr ⟨Fin.succ jmin, ⟨⟨hjmin_ball, hzb⟩, ?_⟩⟩
      simp only [Set.mem_iUnion, not_exists]
      intro l hzl
      have hl_mem : (⟨l.1, by omega⟩ : Fin N) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzl⟩
      have hle : jmin ≤ ⟨l.1, by omega⟩ := Finset.min'_le S _ hl_mem
      have hlt : (⟨l.1, by omega⟩ : Fin N) < jmin := l.2
      exact absurd hle (not_le_of_gt hlt)
  have hB_rad : ∀ i, ∀ z ∈ B i ∩ K, ‖z - c i‖ ≤ r := by
    intro i z hzi
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i hzi
    · dsimp only [c, Fin.cases_zero]
      exact le_of_lt (by simpa [Complex.dist_eq] using h.1.1)
    · dsimp only [c, Fin.cases_succ]
      exact le_of_lt (by simpa [Complex.dist_eq] using h.1.1.1)
  have hnorm_approx := hInt K hK hKc r hr (N + 1) B c hB_meas hB_disj hB_cov hB_rad
  let Pball : H →L[ℂ] H := E.meas (Metric.ball z₀ r)
  have hB0_mul : E.meas (B 0) * Pball = Pball := by
    dsimp only [B, Fin.cases_zero, Pball]
    rw [← E.inter (Metric.ball z₀ r ∩ K) (Metric.ball z₀ r) (hB_meas 0) Metric.isOpen_ball.measurableSet]
    have hinter : (Metric.ball z₀ r ∩ K) ∩ Metric.ball z₀ r = Metric.ball z₀ r ∩ K := by
      ext z; simp only [Set.mem_inter_iff]; tauto
    rw [hinter, E.inter (Metric.ball z₀ r) K Metric.isOpen_ball.measurableSet hK_meas, hK_one, mul_one]
  have hBsucc_mul : ∀ j : Fin N, E.meas (B (Fin.succ j)) * Pball = 0 := by
    intro j
    dsimp only [Pball]
    rw [← E.inter (B (Fin.succ j)) (Metric.ball z₀ r) (hB_meas (Fin.succ j))
      Metric.isOpen_ball.measurableSet]
    have hinter : B (Fin.succ j) ∩ Metric.ball z₀ r = ∅ := by
      ext z
      simp only [B, Fin.cases_succ, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h hz
      exact h.1.2 hz
    rw [hinter, E.empty]
  ext x
  simp only [zero_apply]
  let v : H := Pball x
  have hsum_v : (∑ i : Fin (N + 1), c i • E.meas (B i)) v = z₀ • v := by
    rw [Fin.sum_univ_succ]
    simp only [add_apply, sum_apply, smul_apply]
    have h0 : E.meas (B 0) v = v := by
      change (E.meas (B 0) * Pball) x = Pball x
      rw [hB0_mul]
    have hsucc : ∀ j : Fin N, E.meas (B (Fin.succ j)) v = 0 := by
      intro j
      change (E.meas (B (Fin.succ j)) * Pball) x = 0
      rw [hBsucc_mul j, zero_apply]
    simp [c, h0, hsucc]
  have hAv : ‖A v - z₀ • v‖ ≤ r * ‖v‖ := by
    rw [← hsum_v, ← sub_apply]
    exact le_trans ((A - ∑ i : Fin (N + 1), c i • E.meas (B i)).le_opNorm v)
      (mul_le_mul_of_nonneg_right hnorm_approx (norm_nonneg v))
  have hzAv : ‖(z₀ • (1 : H →L[ℂ] H) - A) v‖ ≤ r * ‖v‖ := by
    rw [sub_apply, smul_apply, one_apply_eq_self, ← neg_sub (A v) (z₀ • v), norm_neg]
    exact hAv
  have hv_eq : v = uinv ((z₀ • (1 : H →L[ℂ] H) - A) v) := by
    have hmul : uinv * (z₀ • (1 : H →L[ℂ] H) - A) = 1 := by
      rw [← Algebra.algebraMap_eq_smul_one z₀, ← hu]
      exact Units.inv_mul u
    change v = (uinv * (z₀ • (1 : H →L[ℂ] H) - A)) v
    rw [hmul, one_apply_eq_self]
  have hv_le : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    calc ‖v‖ = ‖uinv ((z₀ • (1 : H →L[ℂ] H) - A) v)‖ := by rw [← hv_eq]
      _ ≤ ‖uinv‖ * ‖(z₀ • (1 : H →L[ℂ] H) - A) v‖ := uinv.le_opNorm _
      _ ≤ ‖uinv‖ * (r * ‖v‖) := mul_le_mul_of_nonneg_left hzAv (norm_nonneg uinv)
      _ = (‖uinv‖ * r) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          dsimp only [r]
          have hpos : 0 < ‖uinv‖ + 1 := by positivity
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hv0 : ‖v‖ = 0 := by linarith [norm_nonneg v]
  exact norm_eq_zero.mp hv0

end Helpers

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (E : SpectralMeasure H) (A : H →L[ℂ] H),
      (∃ K : Set ℂ, IsCompact K ∧ E.meas Kᶜ = 0) →
      IsSpectralIntegral E A →
      E.meas (spectrum ℂ A) = 1 := by
  intro H _ _ _ E A ⟨K, hK, hKc⟩ hInt
  let U : Set ℂ := (spectrum ℂ A)ᶜ
  have hspec_closed : IsClosed (spectrum ℂ A) := spectrum.isClosed A
  have hspec_meas : MeasurableSet (spectrum ℂ A) := hspec_closed.measurableSet
  have hU_meas : MeasurableSet U := hspec_meas.compl
  have hU_zero : E.meas U = 0 := by
    have hrad : ∀ z : U, ∃ r : ℝ, 0 < r ∧ E.meas (Metric.ball z.1 r) = 0 :=
      fun z => local_vanish E A K hK hKc hInt z.2
    choose r hr_pos hr_zero using hrad
    let s : U → Set ℂ := fun z => Metric.ball z.1 (r z)
    have hs_open : ∀ z : U, IsOpen (s z) := fun _ => Metric.isOpen_ball
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable s hs_open
    have hU_sub_all : U ⊆ ⋃ z : U, s z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
    by_cases hT_ne : T.Nonempty
    · obtain ⟨φ, hφ⟩ := hT_count.exists_eq_range hT_ne
      have hU_sub : U ⊆ ⋃ n : ℕ, s (φ n) := by
        intro z hz
        have h1 := hU_sub_all hz
        rw [← hT_eq, hφ] at h1
        simp only [Set.mem_iUnion, Set.mem_range] at h1
        obtain ⟨_, ⟨n, rfl⟩, hzn⟩ := h1
        exact Set.mem_iUnion.mpr ⟨n, hzn⟩
      have hU_meas_cov : E.meas (⋃ n : ℕ, s (φ n)) = 0 :=
        countable_zero E (fun n => s (φ n)) (fun _ => Metric.isOpen_ball.measurableSet)
          (fun n => hr_zero (φ n))
      exact mono_zero E hU_meas (MeasurableSet.iUnion (fun _ => Metric.isOpen_ball.measurableSet))
        hU_sub hU_meas_cov
    · rw [Set.not_nonempty_iff_eq_empty] at hT_ne
      have hU_empty : U = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        have h1 := hU_sub_all hz
        rw [← hT_eq, hT_ne] at h1
        simp at h1
      rw [hU_empty, E.empty]
  have huniv := E.univ
  rw [← Set.union_compl_self (spectrum ℂ A),
    union_of_disjoint E hspec_meas hU_meas disjoint_compl_right, hU_zero, add_zero] at huniv
  exact huniv

end MO116860Proof

theorem OMA.solution : type_of% @OMA.S_mo_116860.main := @MO116860Proof.main
