import OMAStatements.S_mo_239768
import Mathlib

namespace MO239768Proof

open Filter Topology
open scoped ENNReal

/-- The real Banach space `ℓ∞(ℕ)`. -/
abbrev LInf := lp (fun _ : ℕ => ℝ) ⊤

/-- The real Banach space `ℓ¹(ℕ)`. -/
abbrev L1 := lp (fun _ : ℕ => ℝ) 1

/-- The subspace `c₀(ℕ)` of `ℓ∞(ℕ)` consisting of sequences tending to `0`. -/
def c0Sub : Subspace ℝ LInf where
  carrier := {x : LInf | Tendsto (x : ℕ → ℝ) atTop (nhds 0)}
  zero_mem' := by
    show Tendsto (fun n : ℕ => ((0 : LInf) n)) atTop (nhds 0)
    simp
  add_mem' {x y} hx hy := by
    show Tendsto (fun n : ℕ => (x + y) n) atTop (nhds 0)
    have h : Tendsto (fun n : ℕ => x n + y n) atTop (nhds (0 + 0)) := hx.add hy
    simpa using h
  smul_mem' c {x} hx := by
    show Tendsto (fun n : ℕ => (c • x) n) atTop (nhds 0)
    have h : Tendsto (fun n : ℕ => c * x n) atTop (nhds (c * 0)) := hx.const_mul c
    simpa using h

lemma isClosed_c0Sub : IsClosed (c0Sub : Set LInf) := by
  refine closure_subset_iff_isClosed.mp fun x hx => ?_
  rw [Metric.mem_closure_iff] at hx
  show Tendsto (x : ℕ → ℝ) atTop (nhds 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : dist (x n) (y n) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n
  have h2 : dist (y n) 0 < ε / 2 := hN n hn
  calc
    dist (x n) 0 ≤ dist (x n) (y n) + dist (y n) 0 := dist_triangle _ _ _
    _ ≤ dist x y + dist (y n) 0 := by gcongr
    _ < ε / 2 + ε / 2 := add_lt_add hxy h2
    _ = ε := add_halves ε

/-- The Banach space `c₀(ℕ)` as a standalone type. -/
def c0 : Type := c0Sub

noncomputable instance : NormedAddCommGroup c0 := inferInstanceAs (NormedAddCommGroup c0Sub)

noncomputable instance : NormedSpace ℝ c0 := inferInstanceAs (NormedSpace ℝ c0Sub)

instance : CompleteSpace c0 := isClosed_c0Sub.completeSpace_coe

/-- Coercion from `c₀(ℕ)` to `ℓ∞(ℕ)`. -/
def c0ToLInf (x : c0) : LInf := Subtype.val (p := fun y : LInf => y ∈ c0Sub) x

/-- Standard basis vector `e_n` in `c₀(ℕ)`. -/
noncomputable def eC0 (n : ℕ) : c0 :=
  (⟨lp.single (E := fun _ : ℕ => ℝ) ⊤ n (1 : ℝ), by
    show Tendsto (fun k : ℕ => lp.single (E := fun _ : ℕ => ℝ) ⊤ n (1 : ℝ) k) atTop (nhds 0)
    refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk => ?_
    have hne : k ≠ n := by omega
    simp [lp.single_apply, Pi.single_eq_of_ne hne]⟩ : c0Sub)

lemma eC0_apply (n k : ℕ) : c0ToLInf (eC0 n) k = if k = n then 1 else 0 := by
  by_cases h : k = n
  · subst h
    simp [c0ToLInf, eC0, lp.single_apply]
  · simp [c0ToLInf, eC0, lp.single_apply, h]

lemma sum_smul_eC0_apply (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    c0ToLInf (∑ n ∈ s, a n • eC0 n) k = if k ∈ s then a k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c0ToLInf]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    change (a i • c0ToLInf (eC0 i) + c0ToLInf (∑ n ∈ s, a n • eC0 n)) k = _
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih,
      eC0_apply]
    by_cases hki : k = i
    · subst hki
      simp [hi]
    · simp [hki]

lemma linearIndependent_eC0 : LinearIndependent ℝ eC0 := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h0 : c0ToLInf (∑ n ∈ s, g n • eC0 n) j = 0 := by
    rw [hg]
    rfl
  rw [sum_smul_eC0_apply, if_pos hj] at h0
  exact h0

lemma not_finiteDimensional_c0 : ¬ FiniteDimensional ℝ c0 := by
  intro hfin
  have h1 : Cardinal.aleph0 ≤ Module.rank ℝ c0 := by
    simpa [Cardinal.mk_nat] using linearIndependent_eC0.cardinal_le_rank
  exact not_lt_of_ge h1 (Module.rank_lt_aleph0 ℝ c0)

lemma norm_sum_smul_eC0_le (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ n ∈ s, |a n| ≤ 1) :
    ‖∑ n ∈ s, a n • eC0 n‖ ≤ 1 := by
  change ‖c0ToLInf (∑ n ∈ s, a n • eC0 n)‖ ≤ 1
  refine lp.norm_le_of_forall_le zero_le_one fun k => ?_
  rw [sum_smul_eC0_apply]
  split_ifs with hk
  · simpa [Real.norm_eq_abs] using ha k hk
  · simp

lemma tendsto_partial_sum_c0 (x : c0) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n) atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx : Tendsto (c0ToLInf x : ℕ → ℝ) atTop (nhds 0) :=
    Subtype.property (p := fun y : LInf => y ∈ c0Sub) x
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n) - x‖ ≤ ε / 2 := by
    change ‖c0ToLInf (∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n) - c0ToLInf x‖ ≤ ε / 2
    refine lp.norm_le_of_forall_le (by positivity) fun k => ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, sum_smul_eC0_apply, Finset.mem_range]
    split_ifs with hk
    · simp; positivity
    · have hk' : N₀ ≤ k := le_trans hN (not_lt.mp hk)
      have hdist := hN₀ k hk'
      simp only [Real.dist_eq, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at hdist ⊢
      exact hdist.le
  linarith

lemma sum_abs_dual_eC0_le (φ : StrongDual ℝ c0) (s : Finset ℕ) :
    ∑ n ∈ s, ‖φ (eC0 n)‖ ^ (1 : ℝ≥0∞).toReal ≤ ‖φ‖ := by
  let a : ℕ → ℝ := fun n => if 0 ≤ φ (eC0 n) then 1 else -1
  have ha : ∀ n ∈ s, |a n| ≤ 1 := fun n _ => by
    dsimp only [a]
    by_cases h : 0 ≤ φ (eC0 n)
    · rw [if_pos h]; norm_num
    · rw [if_neg h]; norm_num
  have hsum : ∑ n ∈ s, ‖φ (eC0 n)‖ ^ (1 : ℝ≥0∞).toReal =
      φ (∑ n ∈ s, a n • eC0 n) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, a]
    by_cases h : 0 ≤ φ (eC0 n)
    · rw [if_pos h, abs_of_nonneg h, one_mul]
    · rw [if_neg h, abs_of_neg (not_le.mp h), neg_one_mul]
  rw [hsum]
  calc
    φ (∑ n ∈ s, a n • eC0 n) ≤ ‖φ (∑ n ∈ s, a n • eC0 n)‖ := Real.le_norm_self _
    _ ≤ ‖φ‖ * ‖∑ n ∈ s, a n • eC0 n‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * 1 := by gcongr; exact norm_sum_smul_eC0_le s a ha
    _ = ‖φ‖ := mul_one _

lemma memℓp_dual_eC0 (φ : StrongDual ℝ c0) : Memℓp (fun n => φ (eC0 n)) 1 :=
  memℓp_gen' (C := ‖φ‖) (sum_abs_dual_eC0_le φ)

/-- The canonical linear isometry from `StrongDual ℝ c₀` into `ℓ¹(ℕ)`. -/
noncomputable def c0DualToL1 : StrongDual ℝ c0 →ₗᵢ[ℝ] L1 where
  toLinearMap :=
    { toFun := fun φ => ⟨fun n => φ (eC0 n), memℓp_dual_eC0 φ⟩
      map_add' := fun φ ψ => by ext n; rfl
      map_smul' := fun c φ => by ext n; rfl }
  norm_map' φ := by
    let y : L1 := ⟨fun n => φ (eC0 n), memℓp_dual_eC0 φ⟩
    change ‖y‖ = ‖φ‖
    apply le_antisymm
    · refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg φ) fun s => ?_
      rw [ENNReal.toReal_one, Real.rpow_one]
      simpa [y] using sum_abs_dual_eC0_le φ s
    · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg y) fun x => ?_
      have htend : Tendsto (fun N => ‖φ (∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n)‖)
          atTop (nhds ‖φ x‖) :=
        (φ.continuous.tendsto x |>.comp (tendsto_partial_sum_c0 x)).norm
      refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
      rw [map_sum]
      calc
        ‖∑ n ∈ Finset.range N, φ ((c0ToLInf x n) • eC0 n)‖
          ≤ ∑ n ∈ Finset.range N, ‖φ ((c0ToLInf x n) • eC0 n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖c0ToLInf x n‖ * ‖y n‖ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [map_smul, norm_smul]
        _ ≤ ∑ n ∈ Finset.range N, ‖x‖ * ‖y n‖ := by
            refine Finset.sum_le_sum fun n _ => ?_
            gcongr
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero (c0ToLInf x) n
        _ = ‖x‖ * ∑ n ∈ Finset.range N, ‖y n‖ ^ (1 : ℝ≥0∞).toReal := by
            rw [← Finset.mul_sum]
            simp
        _ ≤ ‖x‖ * ‖y‖ ^ (1 : ℝ≥0∞).toReal := by
            gcongr
            exact lp.sum_rpow_le_norm_rpow (by simp) y (Finset.range N)
        _ = ‖y‖ * ‖x‖ := by simp [mul_comm]

/-- Transfer reflexivity across a linear isometry equivalence. -/
lemma isReflexive_of_linearIsometryEquiv {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃ₗᵢ[ℝ] Z) (hY : OMA.S_mo_239768.IsReflexive Y) :
    OMA.S_mo_239768.IsReflexive Z := by
  intro Ψ
  let eCLM : Y →L[ℝ] Z := e.toLinearIsometry.toContinuousLinearMap
  let eSymmCLM : Z →L[ℝ] Y := e.symm.toLinearIsometry.toContinuousLinearMap
  let compSymm : StrongDual ℝ Y →L[ℝ] StrongDual ℝ Z :=
    LinearMap.mkContinuous
      { toFun := fun f => f.comp eSymmCLM
        map_add' := fun f₁ f₂ => by ext z; simp
        map_smul' := fun c f => by ext z; simp }
      1
      fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun z => ?_
        calc
          ‖f (eSymmCLM z)‖ ≤ ‖f‖ * ‖eSymmCLM z‖ := f.le_opNorm _
          _ = ‖f‖ * ‖z‖ := by rw [show ‖eSymmCLM z‖ = ‖z‖ from e.symm.norm_map z]
  let Φ : StrongDual ℝ (StrongDual ℝ Y) := Ψ.comp compSymm
  obtain ⟨y, hy⟩ := hY Φ
  refine ⟨e y, ?_⟩
  ext g
  have h1 := congrArg (fun T : StrongDual ℝ (StrongDual ℝ Y) => T (g.comp eCLM)) hy
  change (g.comp eCLM) y = Ψ (compSymm (g.comp eCLM)) at h1
  have hcomp : compSymm (g.comp eCLM) = g := by
    ext z
    simp [compSymm, eCLM, eSymmCLM]
  rw [hcomp] at h1
  exact h1

lemma norm_L1_eq_tsum (x : L1) : ‖x‖ = ∑' n, |x n| := by
  have h := lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) x
  simpa [Real.norm_eq_abs] using h

lemma summable_abs_L1 (x : L1) : Summable (fun n => |x n|) := by
  simpa [Real.norm_eq_abs] using (lp.memℓp x).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

lemma L1_tail_eq (x : L1) (N : ℕ) :
    ∑' n, (if N ≤ n then |x n| else 0) = ‖x‖ - ∑ n ∈ Finset.range N, |x n| := by
  have hs := summable_abs_L1 x
  have h1 : Summable (fun n => if n < N then |x n| else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
      simp [Finset.mem_range] at hn
      rw [if_neg (not_lt.mpr hn)]
  have h2 : Summable (fun n => if N ≤ n then |x n| else 0) :=
    hs.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> simp [abs_nonneg])
  have hsum : (∑' n, if n < N then |x n| else 0) + (∑' n, if N ≤ n then |x n| else 0) = ‖x‖ := by
    rw [← h1.tsum_add h2, norm_L1_eq_tsum]
    congr 1
    ext n
    by_cases hn : n < N
    · simp [hn, not_le.mpr hn]
    · simp [hn, not_lt.mp hn]
  have hfin : (∑' n, if n < N then |x n| else 0) = ∑ n ∈ Finset.range N, |x n| := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [if_pos (Finset.mem_range.mp hn)]
    · intro n hn
      rw [if_neg (by simpa [Finset.mem_range] using hn)]
  linarith

/-- Embed finitely supported rational sequences into `ℓ¹(ℕ)`. -/
noncomputable def ratFinsuppToL1 (q : ℕ →₀ ℚ) : L1 :=
  ⟨fun n => (q n : ℝ), by
    refine memℓp_gen (summable_of_ne_finset_zero (s := q.support) fun n hn => ?_)
    have hq : q n = 0 := Finsupp.notMem_support_iff.mp hn
    simp [hq]⟩

instance : TopologicalSpace.SeparableSpace L1 := by
  refine ⟨⟨Set.range ratFinsuppToL1, Set.countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hs := summable_abs_L1 x
  have htend := hs.hasSum.tendsto_sum_nat
  rw [← norm_L1_eq_tsum] at htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (by positivity)
  have htail : ‖x‖ - ∑ n ∈ Finset.range N, |x n| < ε / 2 := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq] at hdist
    have hle : ∑ n ∈ Finset.range N, |x n| ≤ ‖x‖ := by
      rw [norm_L1_eq_tsum]
      exact hs.sum_le_tsum (Finset.range N) (fun n _ => abs_nonneg _)
    linarith [abs_lt.mp hdist]
  have hchoose : ∀ n : ℕ, ∃ q : ℚ, |x n - (q : ℝ)| < ε / (2 * (N + 1 : ℝ)) := fun n => by
    have hδ : 0 < ε / (2 * (N + 1 : ℝ)) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x n - ε / (2 * (N + 1 : ℝ)) <
      x n + ε / (2 * (N + 1 : ℝ)) by linarith)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qf hqf using hchoose
  let q : ℕ →₀ ℚ := Finsupp.onFinset (Finset.range N) (fun n => if n < N then qf n else 0)
    (fun n hn => by
      by_contra h
      simp only [Finset.mem_range] at h
      exact hn (if_neg h))
  refine ⟨ratFinsuppToL1 q, ?_, Set.mem_range_self q⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_L1_eq_tsum]
  have hsplit : ∑' n, |(x - ratFinsuppToL1 q) n| =
      (∑ n ∈ Finset.range N, |x n - (qf n : ℝ)|) + ∑' n, (if N ≤ n then |x n| else 0) := by
    have hsub := summable_abs_L1 (x - ratFinsuppToL1 q)
    have h1 : Summable (fun n => if n < N then |(x - ratFinsuppToL1 q) n| else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
        rw [if_neg (by simpa [Finset.mem_range] using hn)]
    have h2 : Summable (fun n => if N ≤ n then |(x - ratFinsuppToL1 q) n| else 0) :=
      hsub.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> simp [abs_nonneg])
    have heq : (fun n => |(x - ratFinsuppToL1 q) n|) =
        (fun n => (if n < N then |(x - ratFinsuppToL1 q) n| else 0) +
          (if N ≤ n then |(x - ratFinsuppToL1 q) n| else 0)) := by
      ext n
      by_cases hn : n < N
      · simp [hn, not_le.mpr hn]
      · simp [hn, not_lt.mp hn]
    rw [heq, h1.tsum_add h2]
    congr 1
    · rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : n < N := Finset.mem_range.mp hn
        rw [if_pos hlt, lp.coeFn_sub, Pi.sub_apply]
        simp [ratFinsuppToL1, q, hlt]
      · intro n hn
        rw [if_neg (by simpa [Finset.mem_range] using hn)]
    · congr 1
      ext n
      split_ifs with hn
      · have hnotlt : ¬ n < N := not_lt.mpr hn
        rw [lp.coeFn_sub, Pi.sub_apply]
        simp [ratFinsuppToL1, q, hnotlt]
      · rfl
  rw [hsplit, L1_tail_eq]
  have hfront : ∑ n ∈ Finset.range N, |x n - (qf n : ℝ)| ≤ (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) := by
    calc
      ∑ n ∈ Finset.range N, |x n - (qf n : ℝ)|
        ≤ ∑ _n ∈ Finset.range N, (ε / (2 * (N + 1 : ℝ))) :=
          Finset.sum_le_sum fun n _ => (hqf n).le
      _ = (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) := by simp
  have hfront_lt : (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) < ε / 2 := by
    have hpos : (0 : ℝ) < N + 1 := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- If the strong dual of a real normed space `E` is separable, then `E` is separable. -/
lemma separableSpace_of_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace E := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  have hex : ∀ n : ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ‖d n‖ / 2 ≤ ‖d n x‖ := fun n => by
    by_cases h0 : d n = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have hpos : 0 < ‖d n‖ := norm_pos_iff.mpr h0
      by_contra hnot
      push Not at hnot
      have hle : ‖d n‖ ≤ ‖d n‖ / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound (d n) (by positivity) fun y => ?_
        by_cases hy : y = 0
        · simp [hy]
        · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
          have hunit : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hypos.ne']
          have hlt := hnot (‖y‖⁻¹ • y) hunit
          rw [map_smul, norm_smul, norm_inv, norm_norm] at hlt
          have := (inv_mul_lt_iff₀ hypos).mp hlt
          linarith
      linarith
  choose x hxnorm hxval using hex
  let F : Subspace ℝ E := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hFtop : F = ⊤ := by
    by_contra hne
    have hex_out : ∃ e : E, e ∉ F := by
      by_contra hall
      push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨e, he⟩ := hex_out
    obtain ⟨Φ, u, hFu, hue⟩ := geometric_hahn_banach_closed_point F.convex
      (Submodule.span ℝ (Set.range x)).isClosed_topologicalClosure he
    have hFzero : ∀ y ∈ F, Φ y = 0 := by
      intro y hy
      by_contra hnz
      have hmem : ((u + 1) / Φ y) • y ∈ F := F.smul_mem _ hy
      have hlt := hFu _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnz] at hlt
      linarith
    have hu_pos : 0 < u := by
      have := hFu 0 F.zero_mem
      simpa using this
    have hΦne : Φ ≠ 0 := by
      intro hzero
      rw [hzero] at hue
      simp at hue
      linarith
    have hΦpos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦne
    let Ψ : StrongDual ℝ E := ‖Φ‖⁻¹ • Φ
    have hΨnorm : ‖Ψ‖ = 1 := by
      simp [Ψ, norm_smul, inv_mul_cancel₀ hΦpos.ne']
    have hΨF : ∀ y ∈ F, Ψ y = 0 := fun y hy => by
      simp [Ψ, hFzero y hy]
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd Ψ (1 / 4) (by norm_num)
    rw [dist_eq_norm] at hn
    have hdn_gt : 3 / 4 < ‖d n‖ := by
      have h1 : ‖Ψ‖ - ‖d n‖ ≤ ‖Ψ - d n‖ := abs_sub_le_iff.mp (abs_norm_sub_norm_le Ψ (d n)) |>.1
      linarith
    have hval_gt : 3 / 8 < ‖d n (x n)‖ := by
      linarith [hxval n]
    have hxF : x n ∈ F :=
      Submodule.le_topologicalClosure (Submodule.span ℝ (Set.range x))
        (Submodule.subset_span (Set.mem_range_self n))
    have hval_lt : ‖d n (x n)‖ < 1 / 4 := by
      have hsub : d n (x n) = (d n - Ψ) (x n) := by simp [hΨF (x n) hxF]
      rw [hsub]
      calc
        ‖(d n - Ψ) (x n)‖ ≤ ‖d n - Ψ‖ * ‖x n‖ := (d n - Ψ).le_opNorm _
        _ ≤ ‖d n - Ψ‖ * 1 := by gcongr; exact hxnorm n
        _ = ‖Ψ - d n‖ := by rw [mul_one, norm_sub_rev]
        _ < 1 / 4 := hn
    linarith
  let linComb : (ℕ →₀ ℚ) → E := fun c => c.sum fun n q => (q : ℝ) • x n
  refine ⟨⟨Set.range linComb, Set.countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro e ε hε
  have he_mem : e ∈ closure (Submodule.span ℝ (Set.range x) : Set E) := by
    have : e ∈ (F : Set E) := by rw [hFtop]; trivial
    exact this
  obtain ⟨y, hy, hey⟩ := Metric.mem_closure_iff.mp he_mem (ε / 2) (by positivity)
  change y ∈ Submodule.span ℝ (Set.range x) at hy
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
  obtain ⟨r, rfl⟩ := hy
  have hchoose : ∀ n : ℕ, ∃ q : ℚ,
      |r n - (q : ℝ)| < ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1)) := fun n => by
    let δ : ℝ := ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r n - δ < r n + δ by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qf hqf using hchoose
  let c : ℕ →₀ ℚ := Finsupp.onFinset r.support (fun n => if n ∈ r.support then qf n else 0)
    (fun n hn => by
      by_contra h
      exact hn (if_neg h))
  refine ⟨linComb c, ?_, Set.mem_range_self c⟩
  rw [Metric.mem_ball]
  have hdist2 : dist (r.sum fun n a => a • x n) (linComb c) < ε / 2 := by
    rw [dist_eq_norm]
    have hcsupp : c.support ⊆ r.support := by
      intro n hn
      rw [Finsupp.mem_support_iff] at hn
      by_contra h
      have hr0 : r n = 0 := Finsupp.notMem_support_iff.mp h
      exact hn (by simp [c, hr0])
    have hsum_eq : (r.sum fun n a => a • x n) - linComb c =
        ∑ n ∈ r.support, (r n - (qf n : ℝ)) • x n := by
      dsimp [linComb]
      rw [Finsupp.sum_of_support_subset c hcsupp _ (fun _ _ => by simp)]
      rw [Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [sub_smul]
      have hrne : r n ≠ 0 := Finsupp.mem_support_iff.mp hn
      simp [c, hrne]
    rw [hsum_eq]
    calc
      ‖∑ n ∈ r.support, (r n - (qf n : ℝ)) • x n‖
        ≤ ∑ n ∈ r.support, ‖(r n - (qf n : ℝ)) • x n‖ := norm_sum_le _ _
      _ = ∑ n ∈ r.support, |r n - (qf n : ℝ)| * ‖x n‖ := by
          refine Finset.sum_congr rfl fun n _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _n ∈ r.support, ε / (2 * (r.support.card + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have h1 : |r n - (qf n : ℝ)| * ‖x n‖ ≤
              (ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1))) * (‖x n‖ + 1) := by
            have hle1 : |r n - (qf n : ℝ)| ≤
                ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1)) := (hqf n).le
            have hle2 : ‖x n‖ ≤ ‖x n‖ + 1 := by linarith
            exact mul_le_mul hle1 hle2 (norm_nonneg _) (by positivity)
          have h2 : (ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1))) * (‖x n‖ + 1) =
              ε / (2 * (r.support.card + 1 : ℝ)) := by
            have hpos : (0 : ℝ) < ‖x n‖ + 1 := by positivity
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hpos.ne']
          linarith
      _ = (r.support.card : ℝ) * (ε / (2 * (r.support.card + 1 : ℝ))) := by simp
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc
    dist (linComb c) e = dist e (linComb c) := dist_comm _ _
    _ ≤ dist e (r.sum fun n a => a • x n) + dist (r.sum fun n a => a • x n) (linComb c) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hey hdist2
    _ = ε := add_halves ε

/-- Riesz's lemma produces a `1/2`-separated sequence on the unit sphere of any
infinite-dimensional normed space. -/
lemma exists_separated_unit_seq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hinf : ¬ FiniteDimensional ℝ Y) :
    ∃ v : ℕ → Y, (∀ k, ‖v k‖ = 1) ∧ ∀ i j, i ≠ j → (1 / 2 : ℝ) ≤ ‖v i - v j‖ := by
  have hex_next : ∀ l : List Y, ∃ x : Y, ‖x‖ = 1 ∧ ∀ y ∈ l, (1 / 2 : ℝ) ≤ ‖x - y‖ := by
    intro l
    let F : Subspace ℝ Y := Submodule.span ℝ {y : Y | y ∈ l}
    have hFfin : FiniteDimensional ℝ F :=
      FiniteDimensional.span_of_finite ℝ (List.finite_toSet l)
    have hFclosed : IsClosed (F : Set Y) := F.closed_of_finiteDimensional
    have hFproper : ∃ w : Y, w ∉ F := by
      by_contra hall
      push Not at hall
      have htop : F = ⊤ := Submodule.eq_top_iff'.mpr hall
      have : FiniteDimensional ℝ Y :=
        Module.Finite.equiv (LinearEquiv.ofTop F htop)
      exact hinf this
    obtain ⟨x₀, _, hxnorm, hxdist⟩ := riesz_lemma_of_lt_one hFclosed hFproper (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨x₀, hxnorm, fun y hy => hxdist y (Submodule.subset_span hy)⟩
  choose nextVec hnext_norm hnext_dist using hex_next
  let seq : ℕ → List Y := Nat.rec [] fun _ l => nextVec l :: l
  let v : ℕ → Y := fun k => nextVec (seq k)
  have hmem : ∀ k i, i < k → v i ∈ seq k := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      change v i ∈ v k :: seq k
      by_cases hik : i = k
      · subst hik
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih i (by omega))
  refine ⟨v, fun k => hnext_norm (seq k), fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [norm_sub_rev]
    exact hnext_dist (seq j) (v i) (hmem j i hlt)
  · exact hnext_dist (seq i) (v j) (hmem i j hgt)

/-- A bounded sequence in a reflexive space with separable dual has a weakly convergent
subsequence. -/
lemma exists_weakly_tendsto_subseq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ Y)]
    (hRefl : OMA.S_mo_239768.IsReflexive Y)
    (v : ℕ → Y) (hv : ∀ k, ‖v k‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (w : Y), StrictMono φ ∧
      ∀ g : StrongDual ℝ Y, Tendsto (fun k => g (v (φ k))) atTop (nhds (g w)) := by
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ Y)
  let K := ∀ m : ℕ, Set.Icc (-‖f m‖) ‖f m‖
  let g : ℕ → K := fun k m =>
    ⟨f m (v k), by
      have h1 : |f m (v k)| ≤ ‖f m‖ := by
        calc
          |f m (v k)| = ‖f m (v k)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f m‖ * ‖v k‖ := (f m).le_opNorm _
          _ ≤ ‖f m‖ * 1 := by gcongr; exact hv k
          _ = ‖f m‖ := mul_one _
      exact abs_le.mp h1⟩
  obtain ⟨L, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := g) (fun k => Set.mem_univ (g k))
  have hconv_f : ∀ m : ℕ, Tendsto (fun k => f m (v (φ k))) atTop (nhds (L m : ℝ)) := by
    intro m
    have h1 := (tendsto_pi_nhds.mp hφ_tendsto m)
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hcauchy : ∀ h : StrongDual ℝ Y, CauchySeq (fun k => h (v (φ k))) := by
    intro h
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hf h (ε / 3) (by positivity)
    rw [dist_eq_norm] at hm
    have hcm := (hconv_f m).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcm (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have hkm : dist (h (v (φ k))) (f m (v (φ k))) < ε / 3 := by
      rw [Real.dist_eq]
      calc
        |h (v (φ k)) - f m (v (φ k))| = ‖(h - f m) (v (φ k))‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖h - f m‖ * ‖v (φ k)‖ := (h - f m).le_opNorm _
        _ ≤ ‖h - f m‖ * 1 := by gcongr; exact hv (φ k)
        _ = ‖h - f m‖ := mul_one _
        _ < ε / 3 := hm
    have hlm : dist (f m (v (φ l))) (h (v (φ l))) < ε / 3 := by
      rw [dist_comm, Real.dist_eq]
      calc
        |h (v (φ l)) - f m (v (φ l))| = ‖(h - f m) (v (φ l))‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖h - f m‖ * ‖v (φ l)‖ := (h - f m).le_opNorm _
        _ ≤ ‖h - f m‖ * 1 := by gcongr; exact hv (φ l)
        _ = ‖h - f m‖ := mul_one _
        _ < ε / 3 := hm
    have hkl : dist (f m (v (φ k))) (f m (v (φ l))) < ε / 3 := hN k hk l hl
    calc
      dist (h (v (φ k))) (h (v (φ l)))
        ≤ dist (h (v (φ k))) (f m (v (φ k))) + dist (f m (v (φ k))) (h (v (φ l))) :=
          dist_triangle _ _ _
      _ ≤ dist (h (v (φ k))) (f m (v (φ k))) +
            (dist (f m (v (φ k))) (f m (v (φ l))) + dist (f m (v (φ l))) (h (v (φ l)))) := by
          gcongr
          exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  have hex_lim : ∀ h : StrongDual ℝ Y, ∃ l : ℝ, Tendsto (fun k => h (v (φ k))) atTop (nhds l) :=
    fun h => cauchySeq_tendsto_of_complete (hcauchy h)
  choose limVal hlimVal using hex_lim
  let Λlin : StrongDual ℝ Y →ₗ[ℝ] ℝ :=
    { toFun := limVal
      map_add' := fun h₁ h₂ => by
        have h1 : Tendsto (fun k => (h₁ + h₂) (v (φ k))) atTop (nhds (limVal h₁ + limVal h₂)) :=
          (hlimVal h₁).add (hlimVal h₂)
        exact tendsto_nhds_unique (hlimVal (h₁ + h₂)) h1
      map_smul' := fun c h => by
        have h1 : Tendsto (fun k => (c • h) (v (φ k))) atTop (nhds (c * limVal h)) :=
          (hlimVal h).const_mul c
        simpa using tendsto_nhds_unique (hlimVal (c • h)) h1 }
  let Λ : StrongDual ℝ (StrongDual ℝ Y) :=
    Λlin.mkContinuous 1 fun h => by
      have ht : Tendsto (fun k => ‖h (v (φ k))‖) atTop (nhds ‖limVal h‖) := (hlimVal h).norm
      have hle : ‖limVal h‖ ≤ ‖h‖ := by
        refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
        calc
          ‖h (v (φ k))‖ ≤ ‖h‖ * ‖v (φ k)‖ := h.le_opNorm _
          _ ≤ ‖h‖ * 1 := by gcongr; exact hv (φ k)
          _ = ‖h‖ := mul_one _
      simpa [Λlin] using hle
  obtain ⟨w, hw⟩ := hRefl Λ
  refine ⟨φ, w, hφ_mono, fun h => ?_⟩
  have hweq : h w = limVal h := by
    have := congrArg (fun T : StrongDual ℝ (StrongDual ℝ Y) => T h) hw
    simpa [NormedSpace.dual_def, Λ, Λlin] using this
  rw [hweq]
  exact hlimVal h

lemma summable_mul_L1 (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) (z : L1) :
    Summable (fun n => ‖b n * z n‖) := by
  refine (summable_abs_L1 z).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |b n| * |z n| ≤ 1 * |z n| := by gcongr; exact hb n
    _ = |z n| := one_mul _

/-- Every bounded sequence `b : ℕ → ℝ` (with `|b n| ≤ 1`) defines a continuous linear functional
on `ℓ¹(ℕ)` via `z ↦ ∑' n, b n * z n`. -/
noncomputable def l1DualOfBounded (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun z => ∑' n, b n * z n
      map_add' := fun z₁ z₂ => by
        have h1 : Summable (fun n => b n * z₁ n) := (summable_mul_L1 b hb z₁).of_norm
        have h2 : Summable (fun n => b n * z₂ n) := (summable_mul_L1 b hb z₂).of_norm
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact h1.tsum_add h2
      map_smul' := fun c z => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have heq : (fun n => b n * (c * z n)) = fun n => c * (b n * z n) := by
          ext n; ring
        rw [heq, tsum_mul_left] }
    1
    fun z => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hz := summable_abs_L1 z
      have hbz := summable_mul_L1 b hb z
      calc
        ‖∑' n, b n * z n‖ ≤ ∑' n, ‖b n * z n‖ := norm_tsum_le_tsum_norm hbz
        _ ≤ ∑' n, |z n| := by
          refine hbz.tsum_le_tsum (fun n => ?_) hz
          rw [Real.norm_eq_abs, abs_mul]
          calc
            |b n| * |z n| ≤ 1 * |z n| := by gcongr; exact hb n
            _ = |z n| := one_mul _
        _ = ‖z‖ := (norm_L1_eq_tsum z).symm

/-- Schur's theorem for `ℓ¹(ℕ)`: any weakly null sequence in `ℓ¹(ℕ)` converges to `0` in norm. -/
lemma schur_L1 (u : ℕ → L1)
    (hweak : ∀ ψ : StrongDual ℝ L1, Tendsto (fun k => ψ (u k)) atTop (nhds 0)) :
    Tendsto (fun k => ‖u k‖) atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ K : ℕ, ∃ k ≥ K, ε ≤ ‖u k‖ := by
    intro K
    obtain ⟨k, hk, hdist⟩ := hfreq K
    refine ⟨k, hk, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist
  have hcoord : ∀ n : ℕ, Tendsto (fun k => u k n) atTop (nhds 0) := by
    intro n
    let b : ℕ → ℝ := fun m => if m = n then 1 else 0
    have hb : ∀ m, |b m| ≤ 1 := fun m => by by_cases h : m = n <;> simp [b, h]
    have h1 := hweak (l1DualOfBounded b hb)
    have heq : (fun k => l1DualOfBounded b hb (u k)) = fun k => u k n := by
      ext k
      change (∑' m, b m * u k m) = u k n
      rw [tsum_eq_single n]
      · simp [b]
      · intro m hm
        simp [b, hm]
    rwa [heq] at h1
  have hprefix : ∀ M : ℕ, Tendsto (fun k => ∑ n ∈ Finset.range M, |u k n|) atTop (nhds 0) := by
    intro M
    have h1 : Tendsto (fun k => ∑ n ∈ Finset.range M, |u k n|) atTop
        (nhds (∑ _n ∈ Finset.range M, |(0 : ℝ)|)) :=
      tendsto_finsetSum (Finset.range M) fun n _ => (hcoord n).abs
    simpa using h1
  have hstep : ∀ (prevK M : ℕ), ∃ p : ℕ × ℕ,
      prevK < p.1 ∧ M < p.2 ∧ ε ≤ ‖u p.1‖ ∧
      ∑ n ∈ Finset.range M, |u p.1 n| < ε / 5 ∧
      ‖u p.1‖ - ∑ n ∈ Finset.range p.2, |u p.1 n| < ε / 5 := by
    intro prevK M
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (hprefix M) (ε / 5) (by positivity)
    obtain ⟨k, hk, hnorm⟩ := hfreq' (max K₀ (prevK + 1))
    have hk_gt : prevK < k := by omega
    have hfront : ∑ n ∈ Finset.range M, |u k n| < ε / 5 := by
      have hdist := hK₀ k (le_trans (le_max_left _ _) hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hdist
      exact hdist
    have hs := summable_abs_L1 (u k)
    have htend := hs.hasSum.tendsto_sum_nat
    rw [← norm_L1_eq_tsum] at htend
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (ε / 5) (by positivity)
    let N := max N₀ (M + 1)
    have hN_gt : M < N := by omega
    have htail : ‖u k‖ - ∑ n ∈ Finset.range N, |u k n| < ε / 5 := by
      have hdist := hN₀ N (le_max_left _ _)
      rw [Real.dist_eq] at hdist
      have hle : ∑ n ∈ Finset.range N, |u k n| ≤ ‖u k‖ := by
        rw [norm_L1_eq_tsum]
        exact hs.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _)
      linarith [abs_lt.mp hdist]
    exact ⟨(k, N), hk_gt, hN_gt, hnorm, hfront, htail⟩
  choose nextStep hnextStep using hstep
  let steps : ℕ → ℕ × ℕ := Nat.rec (nextStep 0 0) fun _ p => nextStep p.1 p.2
  let k : ℕ → ℕ := fun j => (steps j).1
  let N : ℕ → ℕ := fun j => (steps j).2
  let M : ℕ → ℕ := fun j => if j = 0 then 0 else N (j - 1)
  have hprops : ∀ j, M j < N j ∧ ε ≤ ‖u (k j)‖ ∧
      ∑ n ∈ Finset.range (M j), |u (k j) n| < ε / 5 ∧
      ‖u (k j)‖ - ∑ n ∈ Finset.range (N j), |u (k j) n| < ε / 5 := by
    intro j
    cases j with
    | zero => exact (hnextStep 0 0).2
    | succ j => exact (hnextStep (steps j).1 (steps j).2).2
  have hk_strict : StrictMono k := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    exact (hnextStep (steps j).1 (steps j).2).1
  have hN_strict : StrictMono N := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    exact (hnextStep (steps j).1 (steps j).2).2.1
  have hN_gt : ∀ j, j < N j := by
    intro j
    induction j with
    | zero => exact (hprops 0).1
    | succ j ih =>
      have h1 : N j < N (j + 1) := hN_strict (Nat.lt_succ_self j)
      omega
  have hex_N : ∀ n : ℕ, ∃ j, n < N j := fun n => ⟨n, hN_gt n⟩
  let idx : ℕ → ℕ := fun n => Nat.find (hex_N n)
  have hidx_eq : ∀ j n, M j ≤ n → n < N j → idx n = j := by
    intro j n hMn hnN
    have hle : idx n ≤ j := Nat.find_min' (hex_N n) hnN
    by_contra hne
    have hlt : idx n < j := lt_of_le_of_ne hle hne
    cases j with
    | zero => omega
    | succ j =>
      have h1 : idx n ≤ j := Nat.lt_succ_iff.mp hlt
      have h2 : N (idx n) ≤ N j := hN_strict.monotone h1
      have h3 : n < N (idx n) := Nat.find_spec (hex_N n)
      have h4 : M (j + 1) = N j := rfl
      omega
  let b : ℕ → ℝ := fun n => if 0 ≤ u (k (idx n)) n then 1 else -1
  have hb : ∀ n, |b n| ≤ 1 := fun n => by by_cases h : 0 ≤ u (k (idx n)) n <;> simp [b, h]
  let ψ : StrongDual ℝ L1 := l1DualOfBounded b hb
  have hψ_tend : Tendsto (fun j => ψ (u (k j))) atTop (nhds 0) :=
    (hweak ψ).comp hk_strict.tendsto_atTop
  have hψ_lower : ∀ j, ε / 5 < ψ (u (k j)) := by
    intro j
    change ε / 5 < ∑' n, b n * u (k j) n
    have hz := summable_abs_L1 (u (k j))
    have h1 : Summable (fun n => if n < M j then b n * u (k j) n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (M j)) fun n hn => by
        rw [if_neg (by simpa [Finset.mem_range] using hn)]
    have h2 : Summable (fun n => if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) :=
      summable_of_ne_finset_zero (s := Finset.Ico (M j) (N j)) fun n hn => by
        rw [if_neg (by simpa [Finset.mem_Ico] using hn)]
    have h3 : Summable (fun n => if N j ≤ n then b n * u (k j) n else 0) := by
      refine Summable.of_norm_bounded hz fun n => ?_
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        calc
          |b n| * |u (k j) n| ≤ 1 * |u (k j) n| := by gcongr; exact hb n
          _ = |u (k j) n| := one_mul _
      · simp [abs_nonneg]
    have hsplit : (∑' n, b n * u (k j) n) =
        (∑' n, if n < M j then b n * u (k j) n else 0) +
        (∑' n, if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) +
        (∑' n, if N j ≤ n then b n * u (k j) n else 0) := by
      rw [← h1.tsum_add h2, ← (h1.add h2).tsum_add h3]
      congr 1
      ext n
      have hMN : M j < N j := (hprops j).1
      by_cases hn1 : n < M j
      · have hn2 : ¬ (M j ≤ n ∧ n < N j) := by omega
        have hn3 : ¬ N j ≤ n := by omega
        simp [hn1, hn2, hn3]
      · by_cases hn2 : n < N j
        · have hge : M j ≤ n := not_lt.mp hn1
          have hn3 : ¬ N j ≤ n := not_le.mpr hn2
          simp [hn1, hge, hn2, hn3]
        · have hge : N j ≤ n := not_lt.mp hn2
          simp [hn1, hn2, hge]
    have hpart1 : -(∑ n ∈ Finset.range (M j), |u (k j) n|) ≤
        ∑' n, if n < M j then b n * u (k j) n else 0 := by
      rw [tsum_eq_sum (s := Finset.range (M j))]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun n hn => ?_
        rw [if_pos (Finset.mem_range.mp hn)]
        have habs : |b n * u (k j) n| ≤ |u (k j) n| := by
          rw [abs_mul]
          calc
            |b n| * |u (k j) n| ≤ 1 * |u (k j) n| := by gcongr; exact hb n
            _ = |u (k j) n| := one_mul _
        linarith [(abs_le.mp habs).1]
      · intro n hn
        rw [if_neg (by simpa [Finset.mem_range] using hn)]
    have hpart2 : (∑' n, if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) =
        (∑ n ∈ Finset.range (N j), |u (k j) n|) - ∑ n ∈ Finset.range (M j), |u (k j) n| := by
      rw [tsum_eq_sum (s := Finset.Ico (M j) (N j))]
      · have hcongr : ∑ n ∈ Finset.Ico (M j) (N j),
            (if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) =
            ∑ n ∈ Finset.Ico (M j) (N j), |u (k j) n| := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hmem := Finset.mem_Ico.mp hn
          rw [if_pos hmem]
          have hidx : idx n = j := hidx_eq j n hmem.1 hmem.2
          simp only [b, hidx]
          by_cases hnn : 0 ≤ u (k j) n
          · rw [if_pos hnn, abs_of_nonneg hnn, one_mul]
          · rw [if_neg hnn, abs_of_neg (not_le.mp hnn), neg_one_mul]
        rw [hcongr]
        have hMN_le : M j ≤ N j := (hprops j).1.le
        have hadd := Finset.sum_range_add_sum_Ico (fun n => |u (k j) n|) hMN_le
        linarith
      · intro n hn
        rw [if_neg (by simpa [Finset.mem_Ico] using hn)]
    have hpart3 : -(∑' n, if N j ≤ n then |u (k j) n| else 0) ≤
        ∑' n, if N j ≤ n then b n * u (k j) n else 0 := by
      have h3norm : Summable (fun n => ‖if N j ≤ n then b n * u (k j) n else 0‖) := by
        refine hz.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul]
          calc
            |b n| * |u (k j) n| ≤ 1 * |u (k j) n| := by gcongr; exact hb n
            _ = |u (k j) n| := one_mul _
        · simp [abs_nonneg]
      have htail_sum : Summable (fun n => if N j ≤ n then |u (k j) n| else 0) :=
        hz.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> simp [abs_nonneg])
      have habs : |∑' n, if N j ≤ n then b n * u (k j) n else 0| ≤
          ∑' n, if N j ≤ n then |u (k j) n| else 0 := by
        calc
          |∑' n, if N j ≤ n then b n * u (k j) n else 0|
            = ‖∑' n, if N j ≤ n then b n * u (k j) n else 0‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' n, ‖if N j ≤ n then b n * u (k j) n else 0‖ := norm_tsum_le_tsum_norm h3norm
          _ ≤ ∑' n, if N j ≤ n then |u (k j) n| else 0 := by
              refine h3norm.tsum_le_tsum (fun n => ?_) htail_sum
              split_ifs
              · rw [Real.norm_eq_abs, abs_mul]
                calc
                  |b n| * |u (k j) n| ≤ 1 * |u (k j) n| := by gcongr; exact hb n
                  _ = |u (k j) n| := one_mul _
              · simp
      linarith [(abs_le.mp habs).1]
    rw [L1_tail_eq] at hpart3
    obtain ⟨_, hnorm_j, hfront_j, htail_j⟩ := hprops j
    linarith
  have hle0 : ε / 5 ≤ 0 :=
    ge_of_tendsto hψ_tend (Eventually.of_forall fun j => (hψ_lower j).le)
  linarith

/-- `ℓ¹(ℕ)` contains no infinite-dimensional reflexive subspace. -/
lemma no_infdim_reflexive_subspace_L1 (Y : Subspace ℝ L1)
    (hinf : ¬ FiniteDimensional ℝ Y)
    (hRefl : OMA.S_mo_239768.IsReflexive Y) : False := by
  have h2nd : SecondCountableTopology L1 := UniformSpace.secondCountable_of_separable L1
  have hSepY : TopologicalSpace.SeparableSpace Y := inferInstance
  have hSepBidual : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Y)) := by
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
    have hd' : DenseRange (NormedSpace.inclusionInDoubleDual ℝ Y ∘ d) :=
      hRefl.denseRange.comp hd (NormedSpace.inclusionInDoubleDual ℝ Y).continuous
    exact ⟨⟨Set.range (NormedSpace.inclusionInDoubleDual ℝ Y ∘ d), Set.countable_range _, hd'⟩⟩
  have hSepDual : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) :=
    separableSpace_of_strongDual (E := StrongDual ℝ Y)
  obtain ⟨v, hv_norm, hv_sep⟩ := exists_separated_unit_seq hinf
  obtain ⟨φ, w, hφ_mono, hweak⟩ :=
    exists_weakly_tendsto_subseq hRefl v (fun k => (hv_norm k).le)
  let u : ℕ → L1 := fun k => (v (φ k) : L1) - (w : L1)
  have hweak_u : ∀ ψ : StrongDual ℝ L1, Tendsto (fun k => ψ (u k)) atTop (nhds 0) := by
    intro ψ
    let g : StrongDual ℝ Y := ψ.comp Y.subtypeL
    have h1 := hweak g
    have h2 : Tendsto (fun k => g (v (φ k)) - g w) atTop (nhds (g w - g w)) :=
      h1.sub tendsto_const_nhds
    simpa [u, g, map_sub] using h2
  have hnorm_u : Tendsto (fun k => ‖u k‖) atTop (nhds 0) := schur_L1 u hweak_u
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnorm_u (1 / 4) (by norm_num)
  have hK0 : ‖u K‖ < 1 / 4 := by
    have h := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hK1 : ‖u (K + 1)‖ < 1 / 4 := by
    have h := hK (K + 1) (Nat.le_succ K)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hsep : (1 / 2 : ℝ) ≤ ‖u K - u (K + 1)‖ := by
    have hne : φ K ≠ φ (K + 1) := (hφ_mono (Nat.lt_succ_self K)).ne
    have h1 := hv_sep (φ K) (φ (K + 1)) hne
    have heq : (u K - u (K + 1) : L1) = ((v (φ K) - v (φ (K + 1)) : Y) : L1) := by
      simp [u]
    rw [heq]
    exact h1
  have htri : ‖u K - u (K + 1)‖ ≤ ‖u K‖ + ‖u (K + 1)‖ := norm_sub_le _ _
  linarith

lemma no_infdim_reflexive_dual_c0 (Y : Subspace ℝ (StrongDual ℝ c0))
    (hinf : ¬ FiniteDimensional ℝ Y)
    (hRefl : OMA.S_mo_239768.IsReflexive Y) : False := by
  let f : Y →ₗᵢ[ℝ] L1 :=
    { toLinearMap := c0DualToL1.toLinearMap.comp Y.subtype
      norm_map' := fun y => c0DualToL1.norm_map y.1 }
  let Y1 : Subspace ℝ L1 := LinearMap.range f.toLinearMap
  let e : Y ≃ₗᵢ[ℝ] Y1 :=
    { LinearEquiv.ofInjective f.toLinearMap
        (fun _ _ hxy => Subtype.ext (c0DualToL1.injective hxy)) with
      norm_map' := f.norm_map }
  have hinf1 : ¬ FiniteDimensional ℝ Y1 := by
    intro hfin1
    exact hinf (Module.Finite.equiv e.symm.toLinearEquiv)
  have hRefl1 : OMA.S_mo_239768.IsReflexive Y1 :=
    isReflexive_of_linearIsometryEquiv e hRefl
  exact no_infdim_reflexive_subspace_L1 Y1 hinf1 hRefl1

end MO239768Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239768.main) := by
  intro hmain
  obtain ⟨Y, hinf, hRefl⟩ := hmain MO239768Proof.c0 MO239768Proof.not_finiteDimensional_c0
  exact MO239768Proof.no_infdim_reflexive_dual_c0 Y hinf hRefl
