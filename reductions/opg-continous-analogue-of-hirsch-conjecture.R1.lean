import OMAStatements.S_opg_continous_analogue_of_hirsch_conjecture

-- Reduction opg-continous-analogue-of-hirsch-conjecture.R1 of Continous analogue of Hirsch conjecture
-- Credit: @pmcao
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_continous_analogue_of_hirsch_conjecture_R1

open scoped BigOperators

/-- Step 1 (Convex barrier existence): On any compact polytope in `Space d` with nonempty strict
interior, the logarithmic barrier objective admits a primal central path `IsPrimalPath A b c path`
for every linear objective `c`. -/
def H1 : Prop :=
  ∀ (d n : ℕ)
    (A : Fin n → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d)
    (b : Fin n → ℝ)
    (c : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d),
    IsCompact {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
      ∀ i : Fin n, inner ℝ (A i) x ≤ b i} →
    (OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b).Nonempty →
    ∃ path : ℝ → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d,
      OMA.S_opg_continous_analogue_of_hirsch_conjecture.IsPrimalPath A b c path

/-- Step 2 (Polygonal staircase curvature bound, Allamigeon-Benchimol-Gaubert-Joswig Lemmas 22-23
and Proposition 24): Any polygonal trajectory in `Space n` whose consecutive chords alternate
`(1/5)`-dominantly between two distinct coordinate axes `i₀ ≠ i₁` has distinct consecutive sample
points and total turning angle at least `m * (π / 3)`. -/
def H2 : Prop :=
  ∀ (n m : ℕ)
    (z : Fin (m + 2) → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n)
    (i₀ i₁ : Fin n),
    i₀ ≠ i₁ →
    (∀ k : Fin (m + 1),
      let j : Fin n := if k.val % 2 = 0 then i₀ else i₁
      let v := z k.succ - z k.castSucc
      0 < v.ofLp j ∧
        ‖v - (v.ofLp j) • EuclideanSpace.single j (1 : ℝ)‖ ≤ (1 / 5 : ℝ) * v.ofLp j) →
    (∀ k : Fin (m + 1), z k.castSucc ≠ z k.succ) ∧
      (m : ℝ) * (Real.pi / 3) ≤
        OMA.S_opg_continous_analogue_of_hirsch_conjecture.turningSum z

/-- Step 3 (Tropical primal-dual slack central-path family, Allamigeon-Benchimol-Gaubert-Joswig
arXiv:1708.01544 Section 4.3 and Theorem 25): For every `r ≥ 3`, in ambient slack dimension
`n = 5 * r - 1` with `m = 2 ^ (r - 2) - 1` turns, there exists a compact nonnegative affine slice
`{w | w - z₀ ∈ U ∧ w ≥ 0}` with non-constant linear objective `c₀`, strictly increasing positive
barrier parameters `time`, primal-dual trajectories `z, s` satisfying the exact central-path KKT
equations, and distinct coordinate axes `i₀ ≠ i₁` witnessing alternating `(1/5)`-dominant steps. -/
def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    ∃ (z₀ c₀ : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space (5 * r - 1))
      (U : Submodule ℝ (OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space (5 * r - 1)))
      (time : Fin ((2 ^ (r - 2) - 1) + 2) → ℝ)
      (z s : Fin ((2 ^ (r - 2) - 1) + 2) →
        OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space (5 * r - 1))
      (i₀ i₁ : Fin (5 * r - 1)),
      IsCompact {w : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space (5 * r - 1) |
        w - z₀ ∈ U ∧ ∀ i : Fin (5 * r - 1), 0 ≤ w.ofLp i} ∧
      (∃ u ∈ U, inner ℝ c₀ u ≠ 0) ∧
      StrictMono time ∧
      (∀ k, 0 < time k) ∧
      (∀ k : Fin ((2 ^ (r - 2) - 1) + 2),
        z k - z₀ ∈ U ∧
        (∀ i : Fin (5 * r - 1), 0 < (z k).ofLp i) ∧
        (∀ u ∈ U, inner ℝ (s k - c₀) u = 0) ∧
        (∀ i : Fin (5 * r - 1), (z k).ofLp i * (s k).ofLp i = time k)) ∧
      i₀ ≠ i₁ ∧
      (∀ k : Fin ((2 ^ (r - 2) - 1) + 1),
        let j : Fin (5 * r - 1) := if k.val % 2 = 0 then i₀ else i₁
        let v := z k.succ - z k.castSucc
        0 < v.ofLp j ∧
          ‖v - (v.ofLp j) • EuclideanSpace.single j (1 : ℝ)‖ ≤ (1 / 5 : ℝ) * v.ofLp j)

lemma isMinOn_barrier_of_kkt {d n : ℕ}
    {A : Fin n → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d}
    {b : Fin n → ℝ}
    {c x₀ : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d}
    {μ : ℝ} (hμ : 0 < μ)
    (hx₀ : x₀ ∈ OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b)
    (hkkt : c + μ • ∑ i : Fin n, (b i - inner ℝ (A i) x₀)⁻¹ • A i = 0) :
    IsMinOn (fun x => inner ℝ c x - μ * ∑ i, Real.log (b i - inner ℝ (A i) x))
      (OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b) x₀ := by
  intro x hx
  change inner ℝ c x₀ - μ * ∑ i, Real.log (b i - inner ℝ (A i) x₀) ≤
      inner ℝ c x - μ * ∑ i, Real.log (b i - inner ℝ (A i) x)
  have hlog_sum : ∑ i : Fin n, Real.log (b i - inner ℝ (A i) x) -
      ∑ i : Fin n, Real.log (b i - inner ℝ (A i) x₀) ≤
      ∑ i : Fin n, (b i - inner ℝ (A i) x₀)⁻¹ * inner ℝ (A i) (x₀ - x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hs₀ : 0 < b i - inner ℝ (A i) x₀ := sub_pos.mpr (hx₀ i)
    have hs : 0 < b i - inner ℝ (A i) x := sub_pos.mpr (hx i)
    have hquot : 0 < (b i - inner ℝ (A i) x) / (b i - inner ℝ (A i) x₀) := div_pos hs hs₀
    have hle := Real.log_le_sub_one_of_pos hquot
    rw [Real.log_div hs.ne' hs₀.ne'] at hle
    have hrew : (b i - inner ℝ (A i) x) / (b i - inner ℝ (A i) x₀) - 1 =
        (b i - inner ℝ (A i) x₀)⁻¹ * inner ℝ (A i) (x₀ - x) := by
      rw [inner_sub_right]
      field_simp [hs₀.ne']
      ring
    linarith
  have hbal : inner ℝ c (x₀ - x) +
      μ * ∑ i : Fin n, (b i - inner ℝ (A i) x₀)⁻¹ * inner ℝ (A i) (x₀ - x) = 0 := by
    have h0 : inner ℝ (c + μ • ∑ i : Fin n, (b i - inner ℝ (A i) x₀)⁻¹ • A i) (x₀ - x) = 0 := by
      rw [hkkt, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, sum_inner] at h0
    convert h0 using 2
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
  have hcx : inner ℝ c (x₀ - x) = inner ℝ c x₀ - inner ℝ c x := inner_sub_right c x₀ x
  nlinarith

lemma slack_inj_of_compact {d n : ℕ}
    {A : Fin n → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d}
    {b : Fin n → ℝ}
    (hcomp : IsCompact {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
      ∀ i, inner ℝ (A i) x ≤ b i})
    {x₁ x₂ : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d}
    (hx₁ : x₁ ∈ OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b)
    (heq : ∀ i, inner ℝ (A i) x₁ = inner ℝ (A i) x₂) : x₁ = x₂ := by
  by_contra hne
  have hv : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall
    (0 : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d)
  let t : ℝ := (|R| + ‖x₁‖ + 1) / ‖x₁ - x₂‖
  have hmem : x₁ + t • (x₁ - x₂) ∈
      {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
        ∀ i, inner ℝ (A i) x ≤ b i} := by
    intro i
    have h0 : inner ℝ (A i) (x₁ - x₂) = 0 := by rw [inner_sub_right, heq i, sub_self]
    rw [inner_add_right, inner_smul_right, h0, mul_zero, add_zero]
    exact (hx₁ i).le
  have hball : ‖x₁ + t • (x₁ - x₂)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have htri : t * ‖x₁ - x₂‖ - ‖x₁‖ ≤ ‖x₁ + t • (x₁ - x₂)‖ := by
    have h1 : ‖t • (x₁ - x₂)‖ - ‖x₁‖ ≤ ‖x₁ + t • (x₁ - x₂)‖ := by
      have := norm_sub_norm_le (t • (x₁ - x₂)) (-x₁)
      simpa [sub_eq_add_neg, add_comm] using this
    have ht_pos : 0 ≤ t := div_nonneg (by positivity) hv.le
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos] using h1
  have ht_mul : t * ‖x₁ - x₂‖ = |R| + ‖x₁‖ + 1 := div_mul_cancel₀ _ hv.ne'
  have hRle : R ≤ |R| := le_abs_self R
  linarith

lemma eq_of_isMinOn_barrier {d n : ℕ}
    {A : Fin n → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d}
    {b : Fin n → ℝ}
    {c x₁ x₂ : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d}
    {μ : ℝ}
    (hcomp : IsCompact {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
      ∀ i, inner ℝ (A i) x ≤ b i})
    (hμ : 0 < μ)
    (hx₁ : x₁ ∈ OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b)
    (hx₂ : x₂ ∈ OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b)
    (hmin₁ : IsMinOn (fun x => inner ℝ c x - μ * ∑ i, Real.log (b i - inner ℝ (A i) x))
      (OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b) x₁)
    (hmin₂ : IsMinOn (fun x => inner ℝ c x - μ * ∑ i, Real.log (b i - inner ℝ (A i) x))
      (OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b) x₂) : x₁ = x₂ := by
  by_contra hne
  have hex : ∃ i₀ : Fin n, inner ℝ (A i₀) x₁ ≠ inner ℝ (A i₀) x₂ := by
    by_contra! hall
    exact hne (slack_inj_of_compact hcomp hx₁ hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let mid : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d :=
    (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hmid : mid ∈ OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b := by
    intro i
    have h1 := hx₁ i
    have h2 := hx₂ i
    simp only [mid, inner_add_right, inner_smul_right]
    linarith
  have hterm_le : ∀ i : Fin n,
      (1 / 2 : ℝ) * Real.log (b i - inner ℝ (A i) x₁) +
      (1 / 2 : ℝ) * Real.log (b i - inner ℝ (A i) x₂) ≤
      Real.log (b i - inner ℝ (A i) mid) := by
    intro i
    have hs₁ : b i - inner ℝ (A i) x₁ ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr (hx₁ i)
    have hs₂ : b i - inner ℝ (A i) x₂ ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr (hx₂ i)
    have hsmid : b i - inner ℝ (A i) mid =
        (1 / 2 : ℝ) * (b i - inner ℝ (A i) x₁) + (1 / 2 : ℝ) * (b i - inner ℝ (A i) x₂) := by
      simp only [mid, inner_add_right, inner_smul_right]
      ring
    rw [hsmid]
    exact strictConcaveOn_log_Ioi.concaveOn.2 hs₁ hs₂ (by norm_num) (by norm_num) (by norm_num)
  have hterm_lt :
      (1 / 2 : ℝ) * Real.log (b i₀ - inner ℝ (A i₀) x₁) +
      (1 / 2 : ℝ) * Real.log (b i₀ - inner ℝ (A i₀) x₂) <
      Real.log (b i₀ - inner ℝ (A i₀) mid) := by
    have hs₁ : b i₀ - inner ℝ (A i₀) x₁ ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr (hx₁ i₀)
    have hs₂ : b i₀ - inner ℝ (A i₀) x₂ ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr (hx₂ i₀)
    have hsne : b i₀ - inner ℝ (A i₀) x₁ ≠ b i₀ - inner ℝ (A i₀) x₂ :=
      fun h => hi₀ (by linarith)
    have hsmid : b i₀ - inner ℝ (A i₀) mid =
        (1 / 2 : ℝ) * (b i₀ - inner ℝ (A i₀) x₁) + (1 / 2 : ℝ) * (b i₀ - inner ℝ (A i₀) x₂) := by
      simp only [mid, inner_add_right, inner_smul_right]
      ring
    rw [hsmid]
    exact strictConcaveOn_log_Ioi.2 hs₁ hs₂ hsne (by norm_num) (by norm_num) (by norm_num)
  have hsum_lt :
      ∑ i : Fin n, ((1 / 2 : ℝ) * Real.log (b i - inner ℝ (A i) x₁) +
        (1 / 2 : ℝ) * Real.log (b i - inner ℝ (A i) x₂)) <
      ∑ i : Fin n, Real.log (b i - inner ℝ (A i) mid) :=
    Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
  have hsum_split :
      ∑ i : Fin n, ((1 / 2 : ℝ) * Real.log (b i - inner ℝ (A i) x₁) +
        (1 / 2 : ℝ) * Real.log (b i - inner ℝ (A i) x₂)) =
      (1 / 2 : ℝ) * ∑ i, Real.log (b i - inner ℝ (A i) x₁) +
      (1 / 2 : ℝ) * ∑ i, Real.log (b i - inner ℝ (A i) x₂) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcmid : inner ℝ c mid = (1 / 2 : ℝ) * inner ℝ c x₁ + (1 / 2 : ℝ) * inner ℝ c x₂ := by
    simp only [mid, inner_add_right, inner_smul_right]
  have hm₁ : inner ℝ c x₁ - μ * ∑ i, Real.log (b i - inner ℝ (A i) x₁) ≤
      inner ℝ c mid - μ * ∑ i, Real.log (b i - inner ℝ (A i) mid) := hmin₁ hmid
  have hm₂ : inner ℝ c x₂ - μ * ∑ i, Real.log (b i - inner ℝ (A i) x₂) ≤
      inner ℝ c mid - μ * ∑ i, Real.log (b i - inner ℝ (A i) mid) := hmin₂ hmid
  nlinarith

lemma slack_subspace_to_primal_polytope {n m : ℕ}
    {z₀ c₀ : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n}
    {U : Submodule ℝ (OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n)}
    {time : Fin (m + 2) → ℝ}
    {z s : Fin (m + 2) → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n}
    (hexist_path : H1)
    (hcomp_slack : IsCompact {w : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n |
      w - z₀ ∈ U ∧ ∀ i : Fin n, 0 ≤ w.ofLp i})
    (hc₀ : ∃ u ∈ U, inner ℝ c₀ u ≠ 0)
    (hpos_time : ∀ k, 0 < time k)
    (hkkt_slack : ∀ k : Fin (m + 2),
      z k - z₀ ∈ U ∧
      (∀ i : Fin n, 0 < (z k).ofLp i) ∧
      (∀ u ∈ U, inner ℝ (s k - c₀) u = 0) ∧
      (∀ i : Fin n, (z k).ofLp i * (s k).ofLp i = time k))
    (hneq_z : ∀ k : Fin (m + 1), z k.castSucc ≠ z k.succ) :
    ∃ (d : ℕ)
      (A : Fin n → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d)
      (b : Fin n → ℝ)
      (c : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d)
      (path : ℝ → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d),
      IsCompact {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
        ∀ i, inner ℝ (A i) x ≤ b i} ∧
      (OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b).Nonempty ∧
      c ≠ 0 ∧
      OMA.S_opg_continous_analogue_of_hirsch_conjecture.IsPrimalPath A b c path ∧
      (∀ k : Fin (m + 1), path (time k.castSucc) ≠ path (time k.succ)) ∧
      OMA.S_opg_continous_analogue_of_hirsch_conjecture.turningSum (path ∘ time) =
        OMA.S_opg_continous_analogue_of_hirsch_conjecture.turningSum z := by
  let d : ℕ := Module.finrank ℝ U
  let e : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d ≃ₗᵢ[ℝ] U :=
    (stdOrthonormalBasis ℝ U).repr.symm
  let emb : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d →ₗᵢ[ℝ]
      OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n :=
    U.subtypeₗᵢ.comp e.toLinearIsometry
  let L : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d →L[ℝ]
      OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n :=
    emb.toContinuousLinearMap
  let A : Fin n → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d :=
    fun i => -L.adjoint (EuclideanSpace.single i (1 : ℝ))
  let b : Fin n → ℝ := fun i => z₀.ofLp i
  let c : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d := L.adjoint c₀
  have hinner_A : ∀ (i : Fin n) (x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d),
      inner ℝ (A i) x = -(emb x).ofLp i := by
    intro i x
    simp only [A, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, L,
      LinearIsometry.coe_toContinuousLinearMap]
    simp [EuclideanSpace.inner_single_left]
  have hslack_eq : ∀ (i : Fin n) (x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d),
      b i - inner ℝ (A i) x = (z₀ + emb x).ofLp i := by
    intro i x
    rw [hinner_A]
    simp [b, sub_neg_eq_add]
  have hinner_c : ∀ x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d,
      inner ℝ c x = inner ℝ c₀ (emb x) := by
    intro x
    simp only [c, ContinuousLinearMap.adjoint_inner_left, L,
      LinearIsometry.coe_toContinuousLinearMap]
  have hcomp : IsCompact {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
      ∀ i, inner ℝ (A i) x ≤ b i} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
          ∀ i, inner ℝ (A i) x ≤ b i} =
          ⋂ i : Fin n, {x : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d |
            inner ℝ (A i) x ≤ b i} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · obtain ⟨R, hR⟩ := hcomp_slack.isBounded.subset_closedBall
        (0 : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n)
      refine (Metric.isBounded_closedBall
        (x := (0 : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d))
        (r := R + ‖z₀‖)).subset fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hw_mem : z₀ + emb x ∈
          {w : OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space n |
            w - z₀ ∈ U ∧ ∀ i : Fin n, 0 ≤ w.ofLp i} := by
        refine ⟨?_, fun i => ?_⟩
        · simp [emb, (e x).2]
        · have hbi := sub_nonneg.mpr (hx i)
          rwa [hslack_eq] at hbi
      have hw_norm : ‖z₀ + emb x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hw_mem
      calc
        ‖x‖ = ‖emb x‖ := (emb.norm_map x).symm
        _ = ‖(z₀ + emb x) - z₀‖ := by simp
        _ ≤ ‖z₀ + emb x‖ + ‖z₀‖ := norm_sub_le _ _
        _ ≤ R + ‖z₀‖ := by linarith
  let xPt : Fin (m + 2) → OMA.S_opg_continous_analogue_of_hirsch_conjecture.Space d :=
    fun k => e.symm ⟨z k - z₀, (hkkt_slack k).1⟩
  have hemb_xPt : ∀ k : Fin (m + 2), z₀ + emb (xPt k) = z k := by
    intro k
    simp [emb, xPt]
  have hxPt_strict : ∀ k : Fin (m + 2),
      xPt k ∈ OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b := by
    intro k i
    rw [← sub_pos, hslack_eq, hemb_xPt]
    exact (hkkt_slack k).2.1 i
  have hnonempty :
      (OMA.S_opg_continous_analogue_of_hirsch_conjecture.strictRegion A b).Nonempty :=
    ⟨xPt 0, hxPt_strict 0⟩
  have hc_ne : c ≠ 0 := by
    obtain ⟨u, huU, hcu⟩ := hc₀
    intro hc0_eq
    apply hcu
    have hex : emb (e.symm ⟨u, huU⟩) = u := by simp [emb]
    rw [← hex, ← hinner_c, hc0_eq, inner_zero_left]
  obtain ⟨path, hpath⟩ := hexist_path d n A b c hcomp hnonempty
  have hpath_eq : ∀ k : Fin (m + 2), path (time k) = xPt k := by
    intro k
    obtain ⟨hp_mem, hp_min⟩ := hpath (time k) (hpos_time k)
    have hkkt_x : c + time k • ∑ i : Fin n, (b i - inner ℝ (A i) (xPt k))⁻¹ • A i = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_zero_left, inner_add_left, real_inner_smul_left, sum_inner, hinner_c]
      have hsum_eq : ∑ i : Fin n, inner ℝ ((b i - inner ℝ (A i) (xPt k))⁻¹ • A i) v =
          -∑ i : Fin n, ((z k).ofLp i)⁻¹ * (emb v).ofLp i := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left, hslack_eq, hemb_xPt, hinner_A]
        ring
      rw [hsum_eq]
      have htime_mul : time k * (-∑ i : Fin n, ((z k).ofLp i)⁻¹ * (emb v).ofLp i) =
          -inner ℝ (s k) (emb v) := by
        rw [mul_neg, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have hzi : (z k).ofLp i ≠ 0 := ((hkkt_slack k).2.1 i).ne'
        have hzsi : time k * ((z k).ofLp i)⁻¹ = (s k).ofLp i := by
          rw [← (hkkt_slack k).2.2.2 i]
          field_simp [hzi]
        change time k * (((z k).ofLp i)⁻¹ * (emb v).ofLp i) = (emb v).ofLp i * star ((s k).ofLp i)
        rw [star_trivial]
        calc
          time k * (((z k).ofLp i)⁻¹ * (emb v).ofLp i) =
              (time k * ((z k).ofLp i)⁻¹) * (emb v).ofLp i := by ring
          _ = (s k).ofLp i * (emb v).ofLp i := by rw [hzsi]
          _ = (emb v).ofLp i * (s k).ofLp i := by ring
      rw [htime_mul]
      have horth : inner ℝ (s k - c₀) (emb v) = 0 := (hkkt_slack k).2.2.1 (emb v) (e v).2
      rw [inner_sub_left] at horth
      linarith
    have hx_min := isMinOn_barrier_of_kkt (hpos_time k) (hxPt_strict k) hkkt_x
    exact eq_of_isMinOn_barrier hcomp (hpos_time k) hp_mem (hxPt_strict k) hp_min hx_min
  have hemb_diff : ∀ k₁ k₂ : Fin (m + 2),
      emb (path (time k₂) - path (time k₁)) = z k₂ - z k₁ := by
    intro k₁ k₂
    rw [hpath_eq k₁, hpath_eq k₂, map_sub]
    have h₁ := hemb_xPt k₁
    have h₂ := hemb_xPt k₂
    calc
      emb (xPt k₂) - emb (xPt k₁) = (z₀ + emb (xPt k₂)) - (z₀ + emb (xPt k₁)) := by abel
      _ = z k₂ - z k₁ := by rw [h₁, h₂]
  have hneq_path : ∀ k : Fin (m + 1), path (time k.castSucc) ≠ path (time k.succ) := by
    intro k heq
    apply hneq_z k
    have hd := hemb_diff k.castSucc k.succ
    rw [heq, sub_self, map_zero] at hd
    exact (sub_eq_zero.mp hd.symm).symm
  have hturn :
      OMA.S_opg_continous_analogue_of_hirsch_conjecture.turningSum (path ∘ time) =
        OMA.S_opg_continous_analogue_of_hirsch_conjecture.turningSum z := by
    unfold OMA.S_opg_continous_analogue_of_hirsch_conjecture.turningSum
    apply Finset.sum_congr rfl
    intro k _
    simp only [Function.comp_apply]
    rw [← emb.angle_map, hemb_diff, hemb_diff]
  exact ⟨d, A, b, c, path, hcomp, hnonempty, hc_ne, hpath, hneq_path, hturn⟩

lemma two_pow_ge_quad (k : ℕ) : k * k + 2 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : 2 * k + 1 ≤ k * k + 2 := by nlinarith
    calc
      (k + 1) * (k + 1) + 2 = (k * k + 2) + (2 * k + 1) := by ring
      _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := add_le_add ih (hk.trans ih)
      _ = 2 ^ (k + 1 + 2) := by ring

lemma exp_gt_linear_hirsch (C : ℝ) (hC : 0 < C) :
    ∃ r : ℕ, 3 ≤ r ∧
      C * ((5 * r - 1 : ℕ) : ℝ) < ((2 ^ (r - 2) - 1 : ℕ) : ℝ) * (Real.pi / 3) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (15 * C + 20)
  refine ⟨K + 4, by omega, ?_⟩
  have hpi : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hr2 : (K + 4) - 2 = K + 2 := by omega
  rw [hr2]
  have hpow_nat : K * K + 1 ≤ 2 ^ (K + 2) - 1 := by
    have hq := two_pow_ge_quad K
    omega
  have hr1 : 1 ≤ 5 * (K + 4) := by omega
  have hcast_lhs : ((5 * (K + 4) - 1 : ℕ) : ℝ) = 5 * ((K : ℝ) + 4) - 1 := by
    rw [Nat.cast_sub hr1]
    push_cast
    ring
  have hpow_real : (K : ℝ) * (K : ℝ) + 1 ≤ ((2 ^ (K + 2) - 1 : ℕ) : ℝ) := by
    have hcast : ((K * K + 1 : ℕ) : ℝ) ≤ ((2 ^ (K + 2) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hpow_nat
    push_cast at hcast
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hquad : C * (5 * ((K : ℝ) + 4) - 1) < (K : ℝ) * (K : ℝ) + 1 := by
    nlinarith
  rw [hcast_lhs]
  nlinarith

theorem main :
    H1 → H2 → H3 → type_of% @OMA.S_opg_continous_analogue_of_hirsch_conjecture.main := by
  intro h1 h2 h3 C hC
  obtain ⟨r, hr, hgrowth⟩ := exp_gt_linear_hirsch C hC
  obtain ⟨z₀, c₀, U, time, z, s, i₀, i₁, hcomp_slack, hc₀, hmono_time, hpos_time,
    hkkt_slack, hne_idx, hdom⟩ := h3 r hr
  obtain ⟨hneq_z, hturn_lb⟩ := h2 (5 * r - 1) (2 ^ (r - 2) - 1) z i₀ i₁ hne_idx hdom
  obtain ⟨d, A, b, c, path, hcomp, hnonempty, hc_ne, hpath, hneq_path, hturn_eq⟩ :=
    slack_subspace_to_primal_polytope h1 hcomp_slack hc₀ hpos_time hkkt_slack hneq_z
  refine ⟨d, 5 * r - 1, 2 ^ (r - 2) - 1, A, b, c, path, time,
    hcomp, hnonempty, hc_ne, hpath, hmono_time, hpos_time, hneq_path, ?_⟩
  rw [hturn_eq]
  exact hgrowth.trans_le hturn_lb

end OMA.R_opg_continous_analogue_of_hirsch_conjecture_R1
