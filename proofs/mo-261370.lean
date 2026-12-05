import OMAStatements.S_mo_261370

open Filter Topology
open scoped ENNReal Classical

namespace OMA.P_mo_261370

open OMA.S_mo_261370

private abbrev Linfty : Type := lp (fun _ : ℕ => ℂ) ∞

private lemma memℓp_indicator (S : Set ℕ) :
    Memℓp (fun k : ℕ => if k ∈ S then (1 : ℂ) else 0) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  split_ifs <;> simp

private noncomputable def indicatorLinfty (S : Set ℕ) : Linfty :=
  ⟨fun k : ℕ => if k ∈ S then (1 : ℂ) else 0, memℓp_indicator S⟩

private lemma one_le_dist_indicator {S₁ S₂ : Set ℕ} (hne : S₁ ≠ S₂) :
    1 ≤ dist (indicatorLinfty S₁) (indicatorLinfty S₂) := by
  have hk : ∃ k : ℕ, (k ∈ S₁) ≠ (k ∈ S₂) := by
    by_contra h
    push Not at h
    exact hne (Set.ext fun k => eq_iff_iff.mp (h k))
  obtain ⟨k, hk⟩ := hk
  rw [dist_eq_norm]
  have hle : ‖(indicatorLinfty S₁ - indicatorLinfty S₂ : Linfty) k‖ ≤
      ‖indicatorLinfty S₁ - indicatorLinfty S₂‖ :=
    lp.norm_apply_le_norm (by simp) (indicatorLinfty S₁ - indicatorLinfty S₂) k
  have hval : ‖(indicatorLinfty S₁ - indicatorLinfty S₂ : Linfty) k‖ = 1 := by
    change ‖(if k ∈ S₁ then (1 : ℂ) else 0) - (if k ∈ S₂ then (1 : ℂ) else 0)‖ = 1
    by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂
    · exact absurd (propext ⟨fun _ => h2, fun _ => h1⟩) hk
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩) hk
  linarith

private lemma part1 :
    ∃ (A : Type) (_ : CStarAlgebra A) (α : A →⋆ₙₐ[ℂ] A) (A_σ : NonUnitalStarSubalgebra ℂ A)
      (_ : IsClosed (A_σ : Set A)),
      IsZ2Grading α ∧
      IsGradedCStarSubalgebra α A_σ ∧
      IsSigmaUnital A_σ ∧
      ∀ A_s : NonUnitalStarSubalgebra ℂ A,
        A_σ ≤ A_s → ¬ TopologicalSpace.SeparableSpace A_s := by
  have htop_closed : IsClosed ((⊤ : NonUnitalStarSubalgebra ℂ Linfty) : Set Linfty) := by
    simp
  refine ⟨Linfty, inferInstance, NonUnitalStarAlgHom.id ℂ Linfty, ⊤, htop_closed, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · exact ⟨htop_closed, fun _ _ => trivial⟩
  · let _ : PartialOrder (⊤ : NonUnitalStarSubalgebra ℂ Linfty) :=
      CStarAlgebra.spectralOrder (⊤ : NonUnitalStarSubalgebra ℂ Linfty)
    have _ : StarOrderedRing (⊤ : NonUnitalStarSubalgebra ℂ Linfty) :=
      CStarAlgebra.spectralOrderedRing (⊤ : NonUnitalStarSubalgebra ℂ Linfty)
    let e : (⊤ : NonUnitalStarSubalgebra ℂ Linfty) := ⟨(1 : Linfty), trivial⟩
    refine ⟨fun _ => e, monotone_const, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · have he : e = star e * e := by
          apply Subtype.ext
          change (1 : Linfty) = star (1 : Linfty) * (1 : Linfty)
          simp
        rw [he]
        exact star_mul_self_nonneg e
      · change ‖(1 : Linfty)‖ ≤ 1
        exact lp.norm_le_of_forall_le zero_le_one fun _ => by
          change ‖(1 : ℂ)‖ ≤ 1
          simp
    · intro b
      have hmul_l : e * b = b := Subtype.ext (one_mul (b : Linfty))
      have hmul_r : b * e = b := Subtype.ext (mul_one (b : Linfty))
      simp only [hmul_l, hmul_r]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · intro A_s h_le hsep
    have hmem : ∀ S : Set ℕ, indicatorLinfty S ∈ A_s := fun S => h_le trivial
    let e : Set ℕ → A_s := fun S => ⟨indicatorLinfty S, hmem S⟩
    have _ : Nonempty A_s := ⟨0⟩
    obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq A_s
    have hex : ∀ S : Set ℕ, ∃ n : ℕ, dist (f n) (e S) < 1 / 2 := by
      intro S
      have hopen : IsOpen (Metric.ball (e S) (1 / 2)) := Metric.isOpen_ball
      have hne : (Metric.ball (e S) (1 / 2)).Nonempty :=
        ⟨e S, Metric.mem_ball_self (by norm_num)⟩
      obtain ⟨n, hn⟩ := hf.exists_mem_open hopen hne
      exact ⟨n, Metric.mem_ball.mp hn⟩
    let g : Set ℕ → ℕ := fun S => Classical.choose (hex S)
    have hg : ∀ S : Set ℕ, dist (f (g S)) (e S) < 1 / 2 := fun S => Classical.choose_spec (hex S)
    have hg_inj : Function.Injective g := by
      intro S₁ S₂ hEq
      by_contra hne
      have h1 : 1 ≤ dist (e S₁) (e S₂) := one_le_dist_indicator hne
      have h2 : dist (e S₁) (e S₂) ≤ dist (e S₁) (f (g S₁)) + dist (f (g S₁)) (e S₂) :=
        dist_triangle (e S₁) (f (g S₁)) (e S₂)
      have h3 : dist (e S₁) (f (g S₁)) < 1 / 2 := by
        rw [dist_comm]
        exact hg S₁
      have h4 : dist (f (g S₁)) (e S₂) < 1 / 2 := by
        rw [hEq]
        exact hg S₂
      linarith
    let T : Set ℕ := {n : ℕ | ∃ S : Set ℕ, g S = n ∧ n ∉ S}
    by_cases hT : g T ∈ T
    · have hT' : g T ∈ T := hT
      obtain ⟨S, hSg, hSn⟩ := hT'
      have hST : S = T := hg_inj hSg
      exact hSn (hST ▸ hT)
    · exact hT ⟨T, rfl, hT⟩

private lemma real_smul_nonneg_starOrdered {B : Type} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {c : ℝ} (hc : 0 ≤ c) {x : B} (hx : 0 ≤ x) :
    0 ≤ (c : ℂ) • x := by
  rw [StarOrderedRing.nonneg_iff] at hx ⊢
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    apply AddSubmonoid.subset_closure
    refine ⟨((Real.sqrt c : ℝ) : ℂ) • s, ?_⟩
    dsimp only
    rw [star_smul, smul_mul_smul_comm]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    exact Real.mul_self_sqrt hc
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [smul_add]
    exact add_mem hy hz

private lemma real_smul_le_real_smul_starOrdered {B : Type} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {c : ℝ} (hc : 0 ≤ c) {x y : B} (hxy : x ≤ y) :
    (c : ℂ) • x ≤ (c : ℂ) • y := by
  rw [← sub_nonneg] at hxy ⊢
  rw [← smul_sub]
  exact real_smul_nonneg_starOrdered hc hxy

private lemma approx_unit_step {B : Type} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (a : ℕ → B) (n : ℕ) (x₀ : B)
    (hx₀_nonneg : 0 ≤ x₀) (hx₀_norm : ‖x₀‖ < 1) :
    ∃ x : B, 0 ≤ x ∧ ‖x‖ < 1 ∧ x₀ ≤ x ∧
      ∀ i ≤ n, ‖x * a i - a i‖ < 1 / ((n : ℝ) + 1) ∧ ‖a i * x - a i‖ < 1 / ((n : ℝ) + 1) := by
  let l : Filter B := CStarAlgebra.approximateUnit B
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit B
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbase : {x : B | x₀ ≤ x} ∩ Metric.closedBall 0 1 ∈ l :=
    (CStarAlgebra.hasBasis_approximateUnit B).mem_of_mem ⟨hx₀_nonneg, hx₀_norm⟩
  have hfin : ∀ᶠ x in l, ∀ i ∈ Finset.range (n + 1),
      ‖x * a i - a i‖ < 1 / ((n : ℝ) + 1) ∧ ‖a i * x - a i‖ < 1 / ((n : ℝ) + 1) := by
    rw [Filter.eventually_all_finset]
    intro i _
    have hR : ∀ᶠ x in l, ‖x * a i - a i‖ < 1 / ((n : ℝ) + 1) := by
      have ht := hl.tendsto_mul_right (a i)
      have hmem := ht (Metric.ball_mem_nhds (a i) hε)
      filter_upwards [hmem] with x hx
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hL : ∀ᶠ x in l, ‖a i * x - a i‖ < 1 / ((n : ℝ) + 1) := by
      have ht := hl.tendsto_mul_left (a i)
      have hmem := ht (Metric.ball_mem_nhds (a i) hε)
      filter_upwards [hmem] with x hx
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact hR.and hL
  have hcomb : ∀ᶠ x in l, (x₀ ≤ x ∧ x ∈ Metric.closedBall 0 1) ∧
      ∀ i ∈ Finset.range (n + 1),
        ‖x * a i - a i‖ < 1 / ((n : ℝ) + 1) ∧ ‖a i * x - a i‖ < 1 / ((n : ℝ) + 1) :=
    Filter.Eventually.and hbase hfin
  obtain ⟨x, ⟨hx_nonneg, hx_norm⟩, hsub⟩ :=
    (CStarAlgebra.hasBasis_approximateUnit B).mem_iff.mp hcomb
  have hx_in : x ∈ {y : B | x ≤ y} ∩ Metric.closedBall 0 1 :=
    ⟨le_rfl, by simp [Metric.mem_closedBall, dist_zero_right, hx_norm.le]⟩
  have hx_prop := hsub hx_in
  refine ⟨x, hx_nonneg, hx_norm, hx_prop.1.1, ?_⟩
  intro i hi
  exact hx_prop.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private lemma part2 (B : Type) [NonUnitalCStarAlgebra B] (α : B →⋆ₙₐ[ℂ] B)
    (hα : IsZ2Grading α) (hsep : TopologicalSpace.SeparableSpace B) :
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    ∃ u : ℕ → B, Monotone u ∧
      (∀ n : ℕ, 0 ≤ u n ∧ ‖u n‖ ≤ 1 ∧ α (u n) = u n) ∧
      ∀ b : B,
        Tendsto (fun n => u n * b) atTop (𝓝 b) ∧ Tendsto (fun n => b * u n) atTop (𝓝 b) := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have _ : TopologicalSpace.SeparableSpace B := hsep
  have _ : Nonempty B := ⟨0⟩
  obtain ⟨a, ha_dense⟩ := TopologicalSpace.exists_dense_seq B
  let P : Type := {x : B // 0 ≤ x ∧ ‖x‖ < 1}
  let step : ℕ → P → P := fun n p =>
    let hex := approx_unit_step a n p.1 p.2.1 p.2.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩
  have hstep_le : ∀ (n : ℕ) (p : P), p.1 ≤ (step n p).1 := fun n p =>
    (Classical.choose_spec (approx_unit_step a n p.1 p.2.1 p.2.2)).2.2.1
  have hstep_approx : ∀ (n : ℕ) (p : P) (i : ℕ), i ≤ n →
      ‖(step n p).1 * a i - a i‖ < 1 / ((n : ℝ) + 1) ∧
      ‖a i * (step n p).1 - a i‖ < 1 / ((n : ℝ) + 1) := fun n p i hi =>
    (Classical.choose_spec (approx_unit_step a n p.1 p.2.1 p.2.2)).2.2.2 i hi
  let p0 : P := ⟨0, le_rfl, by simp⟩
  let seqP : ℕ → P := Nat.rec (step 0 p0) (fun n prev => step (n + 1) prev)
  let w : ℕ → B := fun n => (seqP n).1
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n => (seqP n).2.1
  have hw_norm : ∀ n : ℕ, ‖w n‖ ≤ 1 := fun n => (seqP n).2.2.le
  have hw_mono : Monotone w := by
    refine monotone_nat_of_le_succ fun n => ?_
    exact hstep_le (n + 1) (seqP n)
  have hw_approx : ∀ (n i : ℕ), i ≤ n →
      ‖w n * a i - a i‖ < 1 / ((n : ℝ) + 1) ∧ ‖a i * w n - a i‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      intro i hi
      exact hstep_approx 0 p0 i hi
    | succ k =>
      intro i hi
      exact hstep_approx (k + 1) (seqP k) i hi
  have hw_tendsto : ∀ b : B,
      Tendsto (fun n => w n * b) atTop (𝓝 b) ∧ Tendsto (fun n => b * w n) atTop (𝓝 b) := by
    intro b
    have hR : Tendsto (fun n => w n * b) atTop (𝓝 b) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hopen : IsOpen (Metric.ball b (ε / 3)) := Metric.isOpen_ball
      have hne : (Metric.ball b (ε / 3)).Nonempty :=
        ⟨b, Metric.mem_ball_self (by positivity)⟩
      obtain ⟨i, hi⟩ := ha_dense.exists_mem_open hopen hne
      have hba : ‖a i - b‖ < ε / 3 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hi
      have hba' : ‖b - a i‖ < ε / 3 := by
        rwa [norm_sub_rev]
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
      refine ⟨max i M, fun n hn => ?_⟩
      have hin : i ≤ n := le_trans (le_max_left i M) hn
      have hMn : M ≤ n := le_trans (le_max_right i M) hn
      have hdiv : 1 / ((n : ℝ) + 1) < ε / 3 := by
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hMn)
        exact lt_of_le_of_lt hle hM
      have hwa : ‖w n * a i - a i‖ < ε / 3 := lt_trans (hw_approx n i hin).1 hdiv
      rw [dist_eq_norm]
      have hsplit : w n * b - b = w n * (b - a i) + (w n * a i - a i) + (a i - b) := by
        rw [mul_sub]
        abel
      rw [hsplit]
      calc ‖w n * (b - a i) + (w n * a i - a i) + (a i - b)‖
          ≤ ‖w n * (b - a i) + (w n * a i - a i)‖ + ‖a i - b‖ := norm_add_le _ _
        _ ≤ ‖w n * (b - a i)‖ + ‖w n * a i - a i‖ + ‖a i - b‖ := by
            linarith [norm_add_le (w n * (b - a i)) (w n * a i - a i)]
        _ ≤ ‖w n‖ * ‖b - a i‖ + ‖w n * a i - a i‖ + ‖a i - b‖ := by
            linarith [norm_mul_le (w n) (b - a i)]
        _ ≤ 1 * ‖b - a i‖ + ‖w n * a i - a i‖ + ‖a i - b‖ := by
            have h1 : ‖w n‖ * ‖b - a i‖ ≤ 1 * ‖b - a i‖ :=
              mul_le_mul_of_nonneg_right (hw_norm n) (norm_nonneg _)
            linarith
        _ < ε := by linarith
    have hL : Tendsto (fun n => b * w n) atTop (𝓝 b) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hopen : IsOpen (Metric.ball b (ε / 3)) := Metric.isOpen_ball
      have hne : (Metric.ball b (ε / 3)).Nonempty :=
        ⟨b, Metric.mem_ball_self (by positivity)⟩
      obtain ⟨i, hi⟩ := ha_dense.exists_mem_open hopen hne
      have hba : ‖a i - b‖ < ε / 3 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hi
      have hba' : ‖b - a i‖ < ε / 3 := by
        rwa [norm_sub_rev]
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
      refine ⟨max i M, fun n hn => ?_⟩
      have hin : i ≤ n := le_trans (le_max_left i M) hn
      have hMn : M ≤ n := le_trans (le_max_right i M) hn
      have hdiv : 1 / ((n : ℝ) + 1) < ε / 3 := by
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hMn)
        exact lt_of_le_of_lt hle hM
      have hwa : ‖a i * w n - a i‖ < ε / 3 := lt_trans (hw_approx n i hin).2 hdiv
      rw [dist_eq_norm]
      have hsplit : b * w n - b = (b - a i) * w n + (a i * w n - a i) + (a i - b) := by
        rw [sub_mul]
        abel
      rw [hsplit]
      calc ‖(b - a i) * w n + (a i * w n - a i) + (a i - b)‖
          ≤ ‖(b - a i) * w n + (a i * w n - a i)‖ + ‖a i - b‖ := norm_add_le _ _
        _ ≤ ‖(b - a i) * w n‖ + ‖a i * w n - a i‖ + ‖a i - b‖ := by
            linarith [norm_add_le ((b - a i) * w n) (a i * w n - a i)]
        _ ≤ ‖b - a i‖ * ‖w n‖ + ‖a i * w n - a i‖ + ‖a i - b‖ := by
            linarith [norm_mul_le (b - a i) (w n)]
        _ ≤ ‖b - a i‖ * 1 + ‖a i * w n - a i‖ + ‖a i - b‖ := by
            have h1 : ‖b - a i‖ * ‖w n‖ ≤ ‖b - a i‖ * 1 :=
              mul_le_mul_of_nonneg_left (hw_norm n) (norm_nonneg _)
            linarith
        _ < ε := by linarith
    exact ⟨hR, hL⟩
  have hα_inj : Function.Injective α := Function.LeftInverse.injective hα
  have hα_norm : ∀ x : B, ‖α x‖ = ‖x‖ := NonUnitalStarAlgHom.norm_map α hα_inj
  have hα_cont : Continuous α := (NonUnitalStarAlgHom.isometry α hα_inj).continuous
  have hα_mono : Monotone α := OrderHomClass.mono α
  let u : ℕ → B := fun n => (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (w n + α (w n))
  refine ⟨u, ?_, ?_, ?_⟩
  · intro m n hmn
    apply real_smul_le_real_smul_starOrdered (by positivity)
    exact add_le_add (hw_mono hmn) (hα_mono (hw_mono hmn))
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · apply real_smul_nonneg_starOrdered (by positivity)
      have hα0 : 0 ≤ α (w n) := by
        simpa using hα_mono (hw_nonneg n)
      exact add_nonneg (hw_nonneg n) hα0
    · dsimp only [u]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (2 : ℝ)⁻¹ * ‖w n + α (w n)‖
          ≤ (2 : ℝ)⁻¹ * (‖w n‖ + ‖α (w n)‖) := by
            gcongr
            exact norm_add_le _ _
        _ = (2 : ℝ)⁻¹ * (‖w n‖ + ‖w n‖) := by rw [hα_norm]
        _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by linarith [hw_norm n]
        _ = 1 := by norm_num
    · dsimp only [u]
      rw [map_smul, map_add, hα (w n), add_comm]
  · intro b
    have hhalf : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (b + b) = b := by
      rw [← two_smul ℂ b, smul_smul]
      norm_num
    refine ⟨?_, ?_⟩
    · have hrew : (fun n => u n * b) =
          fun n => (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (w n * b + α (w n * α b)) := by
        ext n
        dsimp only [u]
        rw [smul_mul_assoc, add_mul, map_mul, hα b]
      rw [hrew]
      have h1 : Tendsto (fun n => w n * b) atTop (𝓝 b) := (hw_tendsto b).1
      have h2 : Tendsto (fun n => α (w n * α b)) atTop (𝓝 b) := by
        have hcomp := (hα_cont.tendsto (α b)).comp (hw_tendsto (α b)).1
        rw [hα b] at hcomp
        exact hcomp
      have h3 := (h1.add h2).const_smul (((2 : ℝ)⁻¹ : ℝ) : ℂ)
      rwa [hhalf] at h3
    · have hrew : (fun n => b * u n) =
          fun n => (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (b * w n + α (α b * w n)) := by
        ext n
        dsimp only [u]
        rw [mul_smul_comm, mul_add, map_mul, hα b]
      rw [hrew]
      have h1 : Tendsto (fun n => b * w n) atTop (𝓝 b) := (hw_tendsto b).2
      have h2 : Tendsto (fun n => α (α b * w n)) atTop (𝓝 b) := by
        have hcomp := (hα_cont.tendsto (α b)).comp (hw_tendsto (α b)).2
        rw [hα b] at hcomp
        exact hcomp
      have h3 := (h1.add h2).const_smul (((2 : ℝ)⁻¹ : ℝ) : ℂ)
      rwa [hhalf] at h3

private def gaussianRatSet : Set ℂ :=
  Set.range fun q : ℚ × ℚ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private lemma dense_gaussianRatSet : Dense gaussianRatSet := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨q1, hq1⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.re (r / 2) (by positivity)
  obtain ⟨q2, hq2⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.im (r / 2) (by positivity)
  refine ⟨(q1 : ℂ) + (q2 : ℂ) * Complex.I, ?_, ⟨(q1, q2), rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : ((q1 : ℂ) + (q2 : ℂ) * Complex.I) - z =
      (((q1 : ℝ) - z.re : ℝ) : ℂ) + (((q2 : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hdiff]
  calc ‖(((q1 : ℝ) - z.re : ℝ) : ℂ) + (((q2 : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((q1 : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((q2 : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |(q1 : ℝ) - z.re| + |(q2 : ℝ) - z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ < r / 2 + r / 2 := by
        have h1 : |(q1 : ℝ) - z.re| < r / 2 := by
          rw [abs_sub_comm]
          simpa [Real.dist_eq] using hq1
        have h2 : |(q2 : ℝ) - z.im| < r / 2 := by
          rw [abs_sub_comm]
          simpa [Real.dist_eq] using hq2
        linarith
    _ = r := by ring

private def stepGen {A : Type} [NonUnitalCStarAlgebra A] (T : Set A) : Set A :=
  T ∪ (star '' T) ∪ Set.image2 (· + ·) T T ∪ Set.image2 (· * ·) T T ∪
    Set.image2 (· • ·) gaussianRatSet T

private def genSeq {A : Type} [NonUnitalCStarAlgebra A] (S' : Set A) : ℕ → Set A
  | 0 => {0} ∪ S'
  | n + 1 => stepGen (genSeq S' n)

private lemma genSeq_countable {A : Type} [NonUnitalCStarAlgebra A] {S' : Set A}
    (hS' : S'.Countable) (n : ℕ) : (genSeq S' n).Countable := by
  induction n with
  | zero => exact (Set.countable_singleton 0).union hS'
  | succ k ih =>
    have hQ : gaussianRatSet.Countable := Set.countable_range _
    exact ((((ih.union (ih.image star)).union (ih.image2 ih _)).union
      (ih.image2 ih _)).union (hQ.image2 ih _))

private lemma genSeq_mono {A : Type} [NonUnitalCStarAlgebra A] (S' : Set A) :
    Monotone (genSeq S') := by
  refine monotone_nat_of_le_succ fun n x hx => ?_
  exact Or.inl (Or.inl (Or.inl (Or.inl hx)))

private lemma genSeq_alpha {A : Type} [NonUnitalCStarAlgebra A] (α : A →⋆ₙₐ[ℂ] A)
    {S' : Set A} (hS' : ∀ x ∈ S', α x ∈ S') :
    ∀ (n : ℕ) (x : A), x ∈ genSeq S' n → α x ∈ genSeq S' n := by
  intro n
  induction n with
  | zero =>
    rintro x (rfl | hx)
    · exact Or.inl (map_zero α)
    · exact Or.inr (hS' x hx)
  | succ k ih =>
    rintro x ((((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, z, hz, rfl⟩) |
        ⟨y, hy, z, hz, rfl⟩) | ⟨q, hq, y, hy, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (ih x hx))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨α y, ih y hy, (map_star α y).symm⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨α y, ih y hy, α z, ih z hz, (map_add α y z).symm⟩))
    · exact Or.inl (Or.inr ⟨α y, ih y hy, α z, ih z hz, (map_mul α y z).symm⟩)
    · exact Or.inr ⟨q, hq, α y, ih y hy, (map_smul α q y).symm⟩

private lemma part3 (A : Type) [NonUnitalCStarAlgebra A] (α : A →⋆ₙₐ[ℂ] A)
    (hα : IsZ2Grading α) (S : Set A) (hS : S.Countable) :
    ∃ A_s : NonUnitalStarSubalgebra ℂ A,
      IsGradedCStarSubalgebra α A_s ∧
      TopologicalSpace.SeparableSpace A_s ∧
      S ⊆ (A_s : Set A) := by
  let S' : Set A := S ∪ α '' S
  have hS'_count : S'.Countable := hS.union (hS.image α)
  have hS'_alpha : ∀ x ∈ S', α x ∈ S' := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
    · rw [hα y]
      exact Or.inl hy
  let D : Set A := ⋃ n : ℕ, genSeq S' n
  have hD_count : D.Countable := Set.countable_iUnion (genSeq_countable hS'_count)
  have hD_zero : (0 : A) ∈ D := Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
  have hD_star : ∀ x ∈ D, star x ∈ D := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hn, rfl⟩)))⟩
  have hD_add : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D := by
    intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
    let n := max m k
    have hxm : x ∈ genSeq S' n := genSeq_mono S' (le_max_left m k) hm
    have hyk : y ∈ genSeq S' n := genSeq_mono S' (le_max_right m k) hk
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inr ⟨x, hxm, y, hyk, rfl⟩))⟩
  have hD_mul : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D := by
    intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
    let n := max m k
    have hxm : x ∈ genSeq S' n := genSeq_mono S' (le_max_left m k) hm
    have hyk : y ∈ genSeq S' n := genSeq_mono S' (le_max_right m k) hk
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨x, hxm, y, hyk, rfl⟩)⟩
  have hD_qsmul : ∀ q ∈ gaussianRatSet, ∀ x ∈ D, q • x ∈ D := by
    intro q hq x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨q, hq, x, hn, rfl⟩⟩
  have hD_alpha : ∀ x ∈ D, α x ∈ D := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, genSeq_alpha α hS'_alpha n x hn⟩
  let A_s : NonUnitalStarSubalgebra ℂ A :=
    { carrier := closure D
      zero_mem' := subset_closure hD_zero
      add_mem' := fun hx hy => map_mem_closure₂ continuous_add hx hy hD_add
      mul_mem' := fun hx hy => map_mem_closure₂ continuous_mul hx hy hD_mul
      smul_mem' := fun c _ hx =>
        map_mem_closure₂ continuous_smul (dense_gaussianRatSet c) hx hD_qsmul
      star_mem' := fun hx => map_mem_closure continuous_star hx hD_star }
  have hα_inj : Function.Injective α := Function.LeftInverse.injective hα
  have hα_cont : Continuous α := (NonUnitalStarAlgHom.isometry α hα_inj).continuous
  refine ⟨A_s, ⟨isClosed_closure, fun x hx => map_mem_closure hα_cont hx hD_alpha⟩, ?_, ?_⟩
  · let Ds : Set A_s := {x : A_s | (x : A) ∈ D}
    have hDs_count : Ds.Countable := hD_count.preimage Subtype.val_injective
    have hDs_dense : Dense Ds := by
      rw [Metric.dense_iff]
      intro x r hr
      have hx : (x : A) ∈ closure D := x.2
      obtain ⟨y, hyD, hyball⟩ := Metric.mem_closure_iff.mp hx r hr
      refine ⟨⟨y, subset_closure hyD⟩, ?_, hyD⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]
      exact hyball
    exact ⟨⟨Ds, hDs_count, hDs_dense⟩⟩
  · intro x hx
    exact subset_closure (Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl hx)⟩)

end OMA.P_mo_261370

theorem OMA.solution : type_of% @OMA.S_mo_261370.main :=
  ⟨OMA.P_mo_261370.part1, OMA.P_mo_261370.part2, OMA.P_mo_261370.part3⟩
