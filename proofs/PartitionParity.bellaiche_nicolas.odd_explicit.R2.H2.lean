import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic.LinearCombination

/-!
# Odd partition values from a prime pair (Proposition 3.1(2) of arXiv:2611.10899)

Analytic part: for primes l at least 5, the level-one function `h = E4/eta^8` (weight 0, cubic
character) satisfies the Hecke/Faber identity `T_l h = P_l(h)`; the difference is a weight-0 level-one
form (after cubing) vanishing at the cusp, hence zero (`Dser_eq_zero`). Reduced modulo 2 this gives the
identity `(U_l + V_l) M = P_l(M)` for `M = 1/C`, `C = q E(q^24)`. The final part pairs the identities for
`d` and `s` against `C^16` and uses uniqueness of `d = 4u^2 + v^2`.

The q-expansion infrastructure (`NiceQ`, `HasIntQ`, `shiftSum`, Eisenstein coefficients) is reused from
upstream `proofs/OeisA179524.conjecture2.lean`; Euler product coefficients from upstream
`reductions/CongruentNumber.Tunnell_even.R1.lean`.
-/

namespace OMA.Q4

section Infra
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma

/-- Elementary product bound: $\left|\prod_{i \in s} (1 + a_i) - 1\right| \le \exp(\sum_{i \in s} |a_i|) - 1$. -/
private lemma norm_finset_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖a i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Real.exp_add]
    set P := ∏ i ∈ s, (1 + a i)
    set S := ∑ i ∈ s, ‖a i‖
    have hsplit : (1 + a x) * P - 1 = (P - 1) + a x * (P - 1) + a x := by ring
    have h1 : ‖(1 + a x) * P - 1‖ ≤ ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ := by
      rw [hsplit]
      calc ‖(P - 1) + a x * (P - 1) + a x‖
          ≤ ‖(P - 1) + a x * (P - 1)‖ + ‖a x‖ := norm_add_le _ _
        _ ≤ ‖P - 1‖ + ‖a x * (P - 1)‖ + ‖a x‖ := by gcongr; exact norm_add_le _ _
        _ = ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ := by rw [norm_mul]
    have h2 : ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ = (1 + ‖a x‖) * (‖P - 1‖ + 1) - 1 := by ring
    have hexp : 1 + ‖a x‖ ≤ Real.exp ‖a x‖ := by linarith [Real.add_one_le_exp ‖a x‖]
    have hP : ‖P - 1‖ + 1 ≤ Real.exp S := by linarith
    have hmul : (1 + ‖a x‖) * (‖P - 1‖ + 1) ≤ Real.exp ‖a x‖ * Real.exp S :=
      mul_le_mul hexp hP (by positivity) (Real.exp_pos _).le
    linarith

/-- If $f$ is analytic at $0$ and $f(q) = O(\|q\|^{m+1})$ as $q \to 0$, then `iteratedDeriv j f 0 = 0`
for all $j \le m$. -/
private lemma iteratedDeriv_eq_zero_of_isBigO_pow {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f 0)
    (hO : ∃ C > 0, ∀ᶠ q in 𝓝 (0 : ℂ), ‖f q‖ ≤ C * ‖q‖ ^ (m + 1)) :
    ∀ j ≤ m, iteratedDeriv j f 0 = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n f 0 / n.factorial)
  obtain ⟨r, hball⟩ := hf.hasFPowerSeriesAt
  have hr0 : 0 < r := hball.r_pos
  have hcoeff : ∀ j, (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0 = p.coeff j := fun j => by
    simp [p, FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul]
  obtain ⟨r0, hr0pos, hr0lt⟩ : ∃ r0 : ℝ, 0 < r0 ∧ ENNReal.ofReal r0 < r := by
    rcases eq_or_ne r ⊤ with rfl | hrtop
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · refine ⟨r.toReal / 2, half_pos (ENNReal.toReal_pos hr0.ne' hrtop), ?_⟩
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hr0.ne' hrtop
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjm
    have hzero_lt : ∀ i < j, p.coeff i = 0 := fun i hi => by
      rw [← hcoeff i, ih i hi (by omega), mul_zero]
    suffices hpj : p.coeff j = 0 by
      have hc := hcoeff j
      rw [hpj] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
    obtain ⟨C, hCpos, hOev⟩ := hO
    rw [Metric.eventually_nhds_iff] at hOev
    obtain ⟨δ, hδ0, hOδ⟩ := hOev
    have hsum_eq : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
        f q = q ^ j * (p.coeff j + q * ∑' k : ℕ, p.coeff (k + j + 1) * q ^ k) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0pos] with q hq
      have hqball : q ∈ Metric.eball (0 : ℂ) r := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hq).le) hr0lt
      have hhas := hball.hasSum (by simpa using hqball)
      rw [zero_add] at hhas
      have hhas' : HasSum (fun n : ℕ ↦ p.coeff n * q ^ n) (f q) := by
        refine hhas.congr_fun fun n => ?_
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
      rw [← hasSum_nat_add_iff' (j + 1)] at hhas'
      have hfin : ∑ i ∈ Finset.range (j + 1), p.coeff i * q ^ i = p.coeff j * q ^ j := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
          rw [hzero_lt i (Finset.mem_range.mp hi), zero_mul]), zero_add]
      rw [hfin] at hhas'
      have hts := hhas'.tsum_eq
      have hts2 : ∑' k : ℕ, p.coeff (k + (j + 1)) * q ^ (k + (j + 1)) =
          q ^ (j + 1) * ∑' k : ℕ, p.coeff (k + j + 1) * q ^ k := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [show k + (j + 1) = k + j + 1 by omega, pow_add]; ring
      rw [hts2] at hts
      linear_combination -hts
    have htend0 : Tendsto (fun q : ℂ ↦ f q / q ^ j) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min δ (min 1 (ε / (2 * C))), lt_min hδ0 (lt_min one_pos (by positivity)), fun q hq hq0 => ?_⟩
      have hqδ : dist q 0 < δ := lt_of_lt_of_le hq (min_le_left _ _)
      have hq1 : ‖q‖ < 1 := by
        rw [← dist_zero_right]; exact lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
      have hqε : ‖q‖ < ε / (2 * C) := by
        rw [← dist_zero_right]; exact lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
      have hbound := hOδ hqδ
      rw [dist_zero_right, norm_div, norm_pow]
      have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hpow_le : ‖q‖ ^ (m + 1) / ‖q‖ ^ j ≤ ‖q‖ := by
        have h1 : ‖q‖ ^ (m + 1) = ‖q‖ ^ j * ‖q‖ ^ (m + 1 - j) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero j hqn.ne')]
        exact pow_le_of_le_one (norm_nonneg _) hq1.le (by omega)
      calc ‖f q‖ / ‖q‖ ^ j
          ≤ C * ‖q‖ ^ (m + 1) / ‖q‖ ^ j := div_le_div_of_nonneg_right hbound (by positivity)
        _ = C * (‖q‖ ^ (m + 1) / ‖q‖ ^ j) := by ring
        _ ≤ C * ‖q‖ := mul_le_mul_of_nonneg_left hpow_le hCpos.le
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hqε hCpos
        _ = ε / 2 := by field_simp [hCpos.ne']
        _ < ε := half_lt_self hε
    have htendp : Tendsto (fun q : ℂ ↦ f q / q ^ j) (𝓝[≠] (0 : ℂ)) (𝓝 (p.coeff j)) := by
      have hr2pos : (0 : ℝ) < r0 / 2 := half_pos hr0pos
      have hsumm_all : Summable (fun n : ℕ ↦ ‖p.coeff n‖ * (r0 / 2) ^ n) := by
        let r3 : ℝ := 3 * r0 / 4
        have hr3pos : 0 < r3 := by dsimp [r3]; linarith
        have hr3lt : ENNReal.ofReal r3 < r :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by dsimp [r3]; linarith)) hr0lt
        have hyball : ((r3 : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) r := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg hr3pos.le]
          exact hr3lt
        have hs3 : Summable (fun n : ℕ ↦ p n (fun _ => ((r3 : ℝ) : ℂ))) :=
          (hball.hasSum (by simpa using hyball)).summable
        have ht0 := Metric.tendsto_atTop.mp hs3.tendsto_atTop_zero 1 one_pos
        obtain ⟨N, hN⟩ := ht0
        have hgeom : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ (k + N)) :=
          (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        have htail_s : Summable (fun k : ℕ ↦ ‖p.coeff (k + N)‖ * (r0 / 2) ^ (k + N)) :=
          hgeom.of_nonneg_of_le (fun _ => by positivity) (fun k => by
            have hk := hN (k + N) (Nat.le_add_left N k)
            rw [dist_zero_right, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
              norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3pos.le] at hk
            have hr_eq : r0 / 2 = r3 * (2 / 3) := by dsimp [r3]; ring
            rw [hr_eq, mul_pow]
            calc ‖p.coeff (k + N)‖ * (r3 ^ (k + N) * (2 / 3) ^ (k + N))
                = (r3 ^ (k + N) * ‖p.coeff (k + N)‖) * (2 / 3) ^ (k + N) := by ring
              _ ≤ 1 * (2 / 3) ^ (k + N) := mul_le_mul_of_nonneg_right hk.le (by positivity)
              _ = (2 / 3) ^ (k + N) := one_mul _)
        exact (summable_nat_add_iff N).mp htail_s
      have hsumm : Summable (fun k : ℕ ↦ ‖p.coeff (k + j + 1)‖ * (r0 / 2) ^ k) := by
        have hsh := (summable_nat_add_iff (j + 1)).mpr hsumm_all
        have hmul := hsh.mul_right ((r0 / 2) ^ (j + 1))⁻¹
        refine hmul.congr fun k => ?_
        rw [pow_add (r0 / 2) k (j + 1), mul_assoc, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hr2pos.ne'), mul_one,
          show k + (j + 1) = k + j + 1 by omega]
      let M := ∑' k : ℕ, ‖p.coeff (k + j + 1)‖ * (r0 / 2) ^ k
      have hM0 : 0 ≤ M := tsum_nonneg fun k => by positivity
      have htail : Tendsto (fun q : ℂ ↦ p.coeff j + q * ∑' k : ℕ, p.coeff (k + j + 1) * q ^ k)
          (𝓝[≠] (0 : ℂ)) (𝓝 (p.coeff j)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨min (r0 / 2) (ε / (M + 1)), lt_min hr2pos (by positivity), fun q hq _ => ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
        have hqr : ‖q‖ ≤ r0 / 2 := by
          rw [← dist_zero_right]; exact (lt_of_lt_of_le hq (min_le_left _ _)).le
        have hqε : ‖q‖ < ε / (M + 1) := by
          rw [← dist_zero_right]; exact lt_of_lt_of_le hq (min_le_right _ _)
        have hdom : Summable (fun k : ℕ ↦ ‖p.coeff (k + j + 1) * q ^ k‖) :=
          hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqr k) (norm_nonneg _))
        have hle : ‖∑' k : ℕ, p.coeff (k + j + 1) * q ^ k‖ ≤ M :=
          (norm_tsum_le_tsum_norm hdom).trans <| Summable.tsum_le_tsum (fun k => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqr k) (norm_nonneg _))
            hdom hsumm
        calc ‖q‖ * ‖∑' k : ℕ, p.coeff (k + j + 1) * q ^ k‖
            ≤ ‖q‖ * M := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          _ ≤ ‖q‖ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hqε (by linarith)
          _ = ε := by field_simp [(by linarith : M + 1 ≠ 0)]
      refine htail.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hsum_eq, self_mem_nhdsWithin] with q hq hq0
      rw [hq, mul_div_cancel_left₀ _ (pow_ne_zero j hq0)]
    exact tendsto_nhds_unique htendp htend0

/-- Helper: `‖u ^ k - 1‖ ≤ (1 + ‖u - 1‖) ^ k - 1`. -/
private lemma norm_pow_sub_one_le (u : ℂ) (k : ℕ) :
    ‖u ^ k - 1‖ ≤ (1 + ‖u - 1‖) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hsp : u ^ k * u - 1 = (u ^ k - 1) + (u ^ k - 1) * (u - 1) + (u - 1) := by ring
    rw [hsp]
    have htri : ‖(u ^ k - 1) + (u ^ k - 1) * (u - 1) + (u - 1)‖ ≤
        ‖u ^ k - 1‖ + ‖u ^ k - 1‖ * ‖u - 1‖ + ‖u - 1‖ := by
      calc ‖(u ^ k - 1) + (u ^ k - 1) * (u - 1) + (u - 1)‖
          ≤ ‖(u ^ k - 1) + (u ^ k - 1) * (u - 1)‖ + ‖u - 1‖ := norm_add_le _ _
        _ ≤ ‖u ^ k - 1‖ + ‖(u ^ k - 1) * (u - 1)‖ + ‖u - 1‖ := by gcongr; exact norm_add_le _ _
        _ = ‖u ^ k - 1‖ + ‖u ^ k - 1‖ * ‖u - 1‖ + ‖u - 1‖ := by rw [norm_mul]
    have hn := norm_nonneg (u - 1)
    nlinarith

/-- Infinite products $\prod_{n \ge 1} (1 - q^{dn})^k$ have integer Taylor coefficients at $0$. -/
private lemma tprod_one_sub_pow_taylor_int (d k : ℕ) (hd : 0 < d) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹ *
      iteratedDeriv m (fun q : ℂ ↦ ∏' n : ℕ, (1 - (q ^ d) ^ (n + 1)) ^ k) 0) =
      (((∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (d * (n + 1))) ^ k :
        Polynomial ℤ)).coeff m : ℂ) := by
  let g : ℂ → ℂ := fun q => ∏' n : ℕ, (1 - (q ^ d) ^ (n + 1)) ^ k
  let P : Polynomial ℤ := ∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (d * (n + 1))) ^ k
  let R : ℂ → ℂ := fun q => ∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2)) ^ k
  have hmul_split : ∀ q ∈ Metric.ball (0 : ℂ) 1,
      g q = (Polynomial.aeval q P) * R q := by
    intro q hq
    have hqn : ‖q ^ d‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega)
    have htail_mp1 : Multipliable fun n : ℕ ↦ 1 - (q ^ d) ^ ((n + (m + 1)) + 1) := by
      simp_rw [sub_eq_add_neg]
      apply multipliable_one_add_of_summable
      have hgeom := (summable_nat_add_iff (m + 2)).mpr
        (summable_geometric_of_lt_one (norm_nonneg (q ^ d)) hqn)
      exact hgeom.congr fun n => by
        rw [norm_neg, norm_pow (q ^ d), show n + (m + 2) = n + (m + 1) + 1 by omega]
    have htail_mp : Multipliable fun n : ℕ ↦ (1 - (q ^ d) ^ ((n + (m + 1)) + 1)) ^ k :=
      htail_mp1.pow k
    have hsplit : HasProd (fun n : ℕ ↦ (1 - (q ^ d) ^ (n + 1)) ^ k)
        ((∏ n ∈ Finset.range (m + 1), (1 - (q ^ d) ^ (n + 1)) ^ k) *
          ∏' n : ℕ, (1 - (q ^ d) ^ ((n + (m + 1)) + 1)) ^ k) :=
      HasProd.prod_range_mul (f := fun n : ℕ ↦ (1 - (q ^ d) ^ (n + 1)) ^ k) (k := m + 1)
        htail_mp.hasProd
    have ht := hsplit.tprod_eq
    dsimp [g, R]
    rw [ht]
    congr 1
    simp only [P, map_prod, map_pow, map_sub, map_one, Polynomial.aeval_X]
    apply Finset.prod_congr rfl
    intro n _
    rw [pow_mul]
  have hP_ne : ∀ q ∈ Metric.ball (0 : ℂ) (1 / 2), (Polynomial.aeval q P : ℂ) ≠ 0 := by
    intro q hq
    simp only [P, map_prod, map_pow, map_sub, map_one, Polynomial.aeval_X]
    rw [Finset.prod_ne_zero_iff]
    intro n _
    apply pow_ne_zero
    rw [sub_ne_zero]
    intro heq
    have h1 : ‖q ^ (d * (n + 1))‖ = 1 := by rw [← heq, norm_one]
    have h2 : ‖q ^ (d * (n + 1))‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (lt_trans (mem_ball_zero_iff.mp hq) (by norm_num))
        (Nat.mul_pos hd (Nat.succ_pos n)).ne'
    linarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    refine (ModularForm.differentiableOn_tprod_one_sub_pow_pow k).comp
      (differentiable_pow d).differentiableOn ?_
    intro q hq
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega)
  have hP_diff : DifferentiableOn ℂ (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) (Metric.ball 0 1) := by
    have : (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) = fun q => (P.map (Int.castRingHom ℂ)).eval q := by
      ext q; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [this]
    exact (P.map (Int.castRingHom ℂ)).differentiable.differentiableOn
  have hR_diff : DifferentiableOn ℂ R (Metric.ball 0 (1 / 2)) := by
    have hdiv : DifferentiableOn ℂ (fun q => g q / (Polynomial.aeval q P : ℂ)) (Metric.ball 0 (1 / 2)) :=
      (hg_diff.mono (Metric.ball_subset_ball (by norm_num))).div
        (hP_diff.mono (Metric.ball_subset_ball (by norm_num))) hP_ne
    refine hdiv.congr fun q hq => ?_
    have hq1 : q ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hq
    rw [hmul_split q hq1, mul_div_cancel_left₀ _ (hP_ne q hq)]
  have hR_ana : AnalyticAt ℂ R 0 :=
    hR_diff.analyticAt (Metric.ball_mem_nhds (0 : ℂ) (by norm_num))
  have hR_O : ∃ C > 0, ∀ᶠ q in 𝓝 (0 : ℂ), ‖R q - 1‖ ≤ C * ‖q‖ ^ (m + 1) := by
    let C : ℝ := (2 * (k : ℝ) + 1) * Real.exp (2 * (k : ℝ) + 1)
    refine ⟨C, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    have hq12 : ‖q‖ < 1 / 2 := mem_ball_zero_iff.mp hq
    have hwn : ‖q ^ d‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    have hwl1 : ‖q ^ d‖ < 1 / 2 := lt_of_le_of_lt hwn hq12
    have hmp1 : Multipliable fun n : ℕ ↦ 1 - (q ^ d) ^ (n + m + 2) := by
      simp_rw [sub_eq_add_neg]
      apply multipliable_one_add_of_summable
      have hgeom := (summable_nat_add_iff (m + 2)).mpr
        (summable_geometric_of_lt_one (norm_nonneg (q ^ d)) (lt_trans hwl1 (by norm_num)))
      exact hgeom.congr fun n => by
        rw [norm_neg, norm_pow (q ^ d), show n + (m + 2) = n + m + 2 by omega]
    have hR_pow : R q = (∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) ^ k :=
      hmp1.tprod_pow k
    let S0 : ℝ := ‖q ^ d‖ ^ (m + 2) / (1 - ‖q ^ d‖)
    have hS0_le : S0 ≤ 2 * ‖q‖ ^ (m + 1) := by
      have h1m : 1 / 2 ≤ 1 - ‖q ^ d‖ := by linarith
      have hpow : ‖q ^ d‖ ^ (m + 2) ≤ ‖q‖ ^ (m + 1) := calc
        ‖q ^ d‖ ^ (m + 2) ≤ ‖q‖ ^ (m + 2) := pow_le_pow_left₀ (norm_nonneg _) hwn _
        _ = ‖q‖ ^ (m + 1) * ‖q‖ := pow_succ _ _
        _ ≤ ‖q‖ ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ‖q‖ ^ (m + 1) := mul_one _
      calc S0 = ‖q ^ d‖ ^ (m + 2) / (1 - ‖q ^ d‖) := rfl
        _ ≤ ‖q ^ d‖ ^ (m + 2) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1m
        _ = 2 * ‖q ^ d‖ ^ (m + 2) := by ring
        _ ≤ 2 * ‖q‖ ^ (m + 1) := by linarith
    have hS0_nonneg : 0 ≤ S0 := div_nonneg (by positivity) (by linarith)
    have hprod_le : ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖ ≤ Real.exp S0 - 1 := by
      have htend : Tendsto (fun N : ℕ ↦ ‖(∏ n ∈ Finset.range N, (1 - (q ^ d) ^ (n + m + 2))) - 1‖)
          atTop (𝓝 ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖) :=
        ((hmp1.hasProd.tendsto_prod_nat).sub tendsto_const_nhds).norm
      refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
      have hb := norm_finset_prod_one_add_sub_one_le (Finset.range N) (fun n => -(q ^ d) ^ (n + m + 2))
      have heq : (∏ n ∈ Finset.range N, (1 + -(q ^ d) ^ (n + m + 2))) =
          ∏ n ∈ Finset.range N, (1 - (q ^ d) ^ (n + m + 2)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [heq] at hb
      refine hb.trans ?_
      have hsum_le : (∑ n ∈ Finset.range N, ‖-(q ^ d) ^ (n + m + 2)‖) ≤ S0 := by
        have hgs : Summable (fun n : ℕ ↦ ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n) :=
          (summable_geometric_of_lt_one (norm_nonneg _) (lt_trans hwl1 (by norm_num))).mul_left _
        have hts : ∑' n : ℕ, ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n = S0 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (lt_trans hwl1 (by norm_num))]
          ring
        rw [← hts]
        calc ∑ n ∈ Finset.range N, ‖-(q ^ d) ^ (n + m + 2)‖
            = ∑ n ∈ Finset.range N, ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n :=
              Finset.sum_congr rfl fun n _ => by
                rw [norm_neg, norm_pow, show n + m + 2 = (m + 2) + n by omega, pow_add]
          _ ≤ ∑' n : ℕ, ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n :=
              hgs.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
      exact sub_le_sub_right (Real.exp_le_exp.mpr hsum_le) 1
    have hpow_bound : ‖R q - 1‖ ≤ Real.exp ((k : ℝ) * S0) - 1 := by
      rw [hR_pow]
      have h1 := norm_pow_sub_one_le (∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) k
      have h2 : (1 + ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖) ^ k ≤ Real.exp ((k : ℝ) * S0) := by
        calc (1 + ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖) ^ k
            ≤ (Real.exp S0) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
          _ = Real.exp ((k : ℝ) * S0) := by rw [← Real.exp_nat_mul]
      linarith
    have hexp_le : ∀ x : ℝ, Real.exp x - 1 ≤ x * Real.exp x := fun x => by
      have h := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hkS0_le : (k : ℝ) * S0 ≤ 2 * (k : ℝ) + 1 := by
      have hqpow1 : ‖q‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      nlinarith
    calc ‖R q - 1‖
        ≤ Real.exp ((k : ℝ) * S0) - 1 := hpow_bound
      _ ≤ ((k : ℝ) * S0) * Real.exp ((k : ℝ) * S0) := hexp_le _
      _ ≤ ((k : ℝ) * (2 * ‖q‖ ^ (m + 1))) * Real.exp (2 * (k : ℝ) + 1) := by gcongr
      _ ≤ C * ‖q‖ ^ (m + 1) := by
          dsimp [C]
          have : 0 ≤ ‖q‖ ^ (m + 1) * Real.exp (2 * (k : ℝ) + 1) := by positivity
          nlinarith
  have hR_deriv_zero : ∀ j ≤ m, iteratedDeriv j (fun q => R q - 1) 0 = 0 :=
    iteratedDeriv_eq_zero_of_isBigO_pow (hR_ana.sub analyticAt_const) hR_O
  have hR0 : R 0 = 1 := by
    have h0 := hR_deriv_zero 0 (Nat.zero_le m)
    rw [iteratedDeriv_zero] at h0
    exact sub_eq_zero.mp h0
  have hRj : ∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j R 0 = 0 := by
    intro j hj1 hjm
    have h0 := hR_deriv_zero j hjm
    have hsub : iteratedDeriv j (fun q => R q - 1) 0 =
        iteratedDeriv j R 0 - iteratedDeriv j (fun _ : ℂ => (1 : ℂ)) 0 :=
      iteratedDeriv_sub (hR_ana.contDiffAt.of_le le_top) contDiffAt_const
    rw [hsub, iteratedDeriv_const, if_neg (by omega), sub_zero] at h0
    exact h0
  have hEq : g =ᶠ[𝓝 (0 : ℂ)] ((fun q => (Polynomial.aeval q P : ℂ)) * R) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    exact hmul_split q hq
  have hP_cd : ContDiffAt ℂ m (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) 0 :=
    (hP_diff.analyticAt (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).contDiffAt.of_le le_top
  have hR_cd : ContDiffAt ℂ m R 0 := hR_ana.contDiffAt.of_le le_top
  have hleib : iteratedDeriv m g 0 = iteratedDeriv m (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) 0 := by
    rw [hEq.iteratedDeriv_eq, iteratedDeriv_mul hP_cd hR_cd]
    rw [Finset.sum_eq_single m]
    · simp [hR0]
    · intro i hi hne
      have him : i < m := by have := Finset.mem_range.mp hi; omega
      rw [hRj (m - i) (by omega) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  change (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0 = (P.coeff m : ℂ)
  rw [hleib]
  have hpoly : ∀ Q : Polynomial ℤ, ∀ n : ℕ,
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ ↦ (Polynomial.aeval q Q : ℂ)) 0 = (Q.coeff n : ℂ) := by
    intro Q n
    have hmap : (fun q : ℂ ↦ (Polynomial.aeval q Q : ℂ)) = fun q => (Q.map (Int.castRingHom ℂ)).eval q := by
      ext q; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [hmap]
    have hiter : ∀ k : ℕ, ∀ R0 : Polynomial ℂ,
        iteratedDeriv k (fun q : ℂ ↦ R0.eval q) 0 = (Polynomial.derivative^[k] R0).eval 0 := by
      intro k
      induction k with
      | zero => intro R0; simp
      | succ k ih =>
        intro R0
        rw [iteratedDeriv_succ', Function.iterate_succ_apply]
        have hd : deriv (fun q : ℂ ↦ R0.eval q) = fun q => (Polynomial.derivative R0).eval q := by
          ext q; exact Polynomial.deriv R0
        rw [hd, ih]
    rw [hiter n (Q.map (Int.castRingHom ℂ)), ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      Polynomial.coeff_map, Int.coe_castRingHom, nsmul_eq_mul]
    field_simp [Nat.factorial_ne_zero]
  exact hpoly P m

private lemma qParam_one_eq_cexp (z : ℂ) : Periodic.qParam 1 z = cexp (2 * π * I * z) := by
  simp [Periodic.qParam]

private lemma qExpansion_coeff_unique_fun {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hfanalytic : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam 1 τ ^ m) (f τ)) (m : ℕ) :
    c m = (qExpansion 1 f).coeff m := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos hfanalytic hf).hasFPowerSeriesAt
  have h2 := hfanalytic.hasFPowerSeriesAt
  have := congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at this
  rw [this, qExpansion_coeff, div_eq_inv_mul]


private def e4Coeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else 240 * (σ 3 m : ℤ)

private lemma E4_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m = (e4Coeff m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m
  rw [show bernoulli 4 = -1 / 30 by decide +kernel] at h
  change (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m = _
  rw [h]
  unfold e4Coeff
  split_ifs <;> push_cast <;> ring

private lemma E4_hasSum_qExpansion (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (e4Coeff m : ℂ) • Periodic.qParam 1 τ ^ m) (E₄ τ) := by
  have h := ModularForm.hasSum_qExpansion (f := E₄) one_pos one_mem_strictPeriods_SL τ
  refine h.congr_fun fun m => ?_
  rw [E4_qExpansion_coeff m, smul_eq_mul]

private lemma isUnit_of_coeff_zero_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : f.coeff 0 = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, hf]
  exact isUnit_one


private lemma int_map_inj {f g : PowerSeries ℤ}
    (h : f.map (Int.castRingHom ℂ) = g.map (Int.castRingHom ℂ)) : f = g := by
  ext m
  apply Int.cast_injective (α := ℂ)
  have := congrArg (PowerSeries.coeff m) h
  simpa using this


/-- Functions on `ℍ` with a holomorphic `q`-expansion at `i∞` (period `1`). -/
structure NiceQ (f : ℍ → ℂ) : Prop where
  per : Periodic (f ∘ ofComplex) 1
  mdiff : MDiff f
  bdd : IsBoundedAtImInfty f

private lemma qParam_add_one (z : ℂ) : Periodic.qParam 1 (z + 1) = Periodic.qParam 1 z := by
  rw [qParam_one_eq_cexp, qParam_one_eq_cexp, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

namespace NiceQ

variable {f g : ℍ → ℂ}

private lemma analytic (hf : NiceQ f) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  analyticAt_cuspFunction_zero one_pos hf.per hf.mdiff hf.bdd

private lemma mul (hf : NiceQ f) (hg : NiceQ g) : NiceQ (f * g) :=
  ⟨fun z => by
    show (f ∘ ofComplex) (z + 1) * (g ∘ ofComplex) (z + 1) = (f ∘ ofComplex) z * (g ∘ ofComplex) z
    rw [hf.per z, hg.per z], hf.mdiff.mul hg.mdiff, hf.bdd.mul hg.bdd⟩

private lemma add (hf : NiceQ f) (hg : NiceQ g) : NiceQ (f + g) :=
  ⟨fun z => by
    show (f ∘ ofComplex) (z + 1) + (g ∘ ofComplex) (z + 1) = (f ∘ ofComplex) z + (g ∘ ofComplex) z
    rw [hf.per z, hg.per z], hf.mdiff.add hg.mdiff, hf.bdd.add hg.bdd⟩

private lemma const (c : ℂ) : NiceQ (fun _ => c) :=
  ⟨fun _ => rfl, mdifferentiable_const, Filter.const_boundedAtFilter _ c⟩

private lemma one : NiceQ (1 : ℍ → ℂ) := const 1

private lemma zero : NiceQ (0 : ℍ → ℂ) := const 0

private lemma smul (c : ℂ) (hf : NiceQ f) : NiceQ (c • f) := by
  have h : c • f = (fun _ => c) * f := by ext τ; simp
  rw [h]; exact (const c).mul hf

private lemma neg (hf : NiceQ f) : NiceQ (-f) := by
  have h : -f = (-1 : ℂ) • f := by ext τ; simp
  rw [h]; exact hf.smul _

private lemma sub (hf : NiceQ f) (hg : NiceQ g) : NiceQ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

private lemma pow (hf : NiceQ f) (n : ℕ) : NiceQ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, NiceQ (F i)) :
    NiceQ (∑ i ∈ s, F i) :=
  Finset.sum_induction _ NiceQ (fun _ _ h1 h2 => h1.add h2) zero hF

private lemma prod {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, NiceQ (F i)) :
    NiceQ (∏ i ∈ s, F i) :=
  Finset.prod_induction _ NiceQ (fun _ _ h1 h2 => h1.mul h2) one hF

private lemma qExp_mul (hf : NiceQ f) (hg : NiceQ g) :
    qExpansion 1 (f * g) = qExpansion 1 f * qExpansion 1 g :=
  qExpansion_mul hf.analytic hg.analytic

private lemma qExp_add (hf : NiceQ f) (hg : NiceQ g) :
    qExpansion 1 (f + g) = qExpansion 1 f + qExpansion 1 g :=
  qExpansion_add hf.analytic hg.analytic

private lemma qExp_sub (hf : NiceQ f) (hg : NiceQ g) :
    qExpansion 1 (f - g) = qExpansion 1 f - qExpansion 1 g :=
  qExpansion_sub hf.analytic hg.analytic

private lemma qExp_smul (c : ℂ) (hf : NiceQ f) :
    qExpansion 1 (c • f) = PowerSeries.C c * qExpansion 1 f := by
  rw [qExpansion_smul hf.analytic, PowerSeries.smul_eq_C_mul]

private lemma qExp_const (c : ℂ) : qExpansion 1 (fun _ : ℍ => c) = PowerSeries.C c := by
  have h : (fun _ : ℍ => c) = c • (1 : ℍ → ℂ) := by ext τ; simp
  rw [h, qExp_smul c one, qExpansion_one, mul_one]

private lemma qExp_pow (hf : NiceQ f) (n : ℕ) : qExpansion 1 (f ^ n) = qExpansion 1 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, qExpansion_one]
  | succ n ih => rw [pow_succ, pow_succ, qExp_mul (hf.pow n) hf, ih]

private lemma qExp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, NiceQ (F i)) :
    qExpansion 1 (∑ i ∈ s, F i) = ∑ i ∈ s, qExpansion 1 (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using qExpansion_zero 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      qExp_add (hF a (Finset.mem_insert_self a s))
        (sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma qExp_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, NiceQ (F i)) :
    qExpansion 1 (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion 1 (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using qExpansion_one 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      qExp_mul (hF a (Finset.mem_insert_self a s))
        (prod s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

end NiceQ

/-- A holomorphic function with an everywhere-convergent `q`-expansion is `NiceQ`, and its
`q`-expansion is the given one. -/
private lemma niceQ_of_hasSum {f : ℍ → ℂ} {c : ℕ → ℂ} (hf : MDiff f)
    (hs : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam 1 τ ^ m) (f τ)) :
    NiceQ f ∧ qExpansion 1 f = PowerSeries.mk c := by
  have hper : Periodic (f ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
      have e : Periodic.qParam 1 ((⟨z + 1, hz1⟩ : ℍ) : ℂ) =
          Periodic.qParam 1 ((⟨z, hz⟩ : ℍ) : ℂ) := by
        exact qParam_add_one z
      have h1 := hs ⟨z + 1, hz1⟩
      rw [e] at h1
      exact h1.unique (hs ⟨z, hz⟩)
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hN : NiceQ f := ⟨hper, hf, isBoundedAtImInfty_of_hasSum_qExpansion one_pos hs⟩
  refine ⟨hN, ?_⟩
  ext m
  rw [PowerSeries.coeff_mk]
  exact (qExpansion_coeff_unique_fun hN.analytic hs m).symm

/-- Composition of a function holomorphic on the unit disc with `q = e^{2πiτ}`. -/
private lemma niceQ_comp_qParam {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    NiceQ (fun τ : ℍ => F (Periodic.qParam 1 τ)) ∧
      ∀ m, (qExpansion 1 (fun τ : ℍ => F (Periodic.qParam 1 τ))).coeff m =
        (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 := by
  set f : ℍ → ℂ := fun τ => F (Periodic.qParam 1 τ) with hfdef
  have hper : Periodic (f ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [hfdef, Function.comp_apply, ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos hz1, UpperHalfPlane.coe_mk, qParam_add_one]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hmaps : Set.MapsTo (Periodic.qParam 1) upperHalfPlaneSet (Metric.ball 0 1) :=
    fun z hz => mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos hz)
  have hmd : MDiff f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (hF.comp (Periodic.differentiable_qParam.differentiableOn) hmaps).congr fun z hz => ?_
    simp [hfdef, Function.comp_apply, ofComplex_apply_of_im_pos hz]
  have hcont : ContinuousAt F 0 :=
    hF.continuousOn.continuousAt (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  have hbdd : IsBoundedAtImInfty f :=
    (hcont.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)).isBigO_one ℝ
  have hN : NiceQ f := ⟨hper, hmd, hbdd⟩
  refine ⟨hN, fun m => ?_⟩
  have hev : cuspFunction 1 f =ᶠ[𝓝 (0 : ℂ)] F := by
    refine (hN.analytic.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hq
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    simp only [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0, Function.comp_apply,
      ofComplex_apply_of_im_pos him, hfdef, UpperHalfPlane.coe_mk,
      Periodic.qParam_right_inv one_ne_zero hq0]
  rw [qExpansion_coeff, hev.iteratedDeriv_eq]

/-- Affine maps `τ ↦ a τ + b` of the upper half-plane (`a > 0`, `b` real). -/
private def affH (a : ℝ) (ha : 0 < a) (b : ℝ) (τ : ℍ) : ℍ :=
  ⟨(a : ℂ) * τ + b, by simpa using mul_pos ha τ.im_pos⟩

@[simp]
private lemma coe_affH (a : ℝ) (ha : 0 < a) (b : ℝ) (τ : ℍ) :
    (affH a ha b τ : ℂ) = (a : ℂ) * τ + b := rfl

private lemma mdiff_comp_affH {f : ℍ → ℂ} (hf : MDiff f) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    MDiff (fun τ : ℍ => f (affH a ha b τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have h2 : DifferentiableOn ℂ (fun z : ℂ => (a : ℂ) * z + b) upperHalfPlaneSet := by fun_prop
  have hmaps : Set.MapsTo (fun z : ℂ => (a : ℂ) * z + b) upperHalfPlaneSet upperHalfPlaneSet :=
    fun z hz => by
      change 0 < ((a : ℂ) * z + b).im
      have : 0 < z.im := hz
      simpa using mul_pos ha this
  refine (hf.comp h2 hmaps).congr fun z hz => ?_
  have hz2 : 0 < ((a : ℂ) * z + b).im := hmaps hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz2]
  rfl

/-- Scaling `τ ↦ n τ`. -/
private noncomputable def smulN (n : ℕ) [NeZero n] (τ : ℍ) : ℍ :=
  affH n (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) 0 τ

@[simp]
private lemma coe_smulN (n : ℕ) [NeZero n] (τ : ℍ) : (smulN n τ : ℂ) = (n : ℂ) * τ := by
  simp [smulN]

private lemma qParam_smulN (n : ℕ) [NeZero n] (τ : ℍ) :
    Periodic.qParam 1 (smulN n τ : ℂ) = Periodic.qParam 1 τ ^ n := by
  rw [coe_smulN, qParam_one_eq_cexp, qParam_one_eq_cexp, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma NiceQ.comp_smulN {f : ℍ → ℂ} (hf : NiceQ f) (n : ℕ) [NeZero n] :
    NiceQ (fun τ => f (smulN n τ)) ∧
      qExpansion 1 (fun τ => f (smulN n τ)) =
        PowerSeries.expand n (NeZero.ne n) (qExpansion 1 f) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmd : MDiff (fun τ => f (smulN n τ)) := mdiff_comp_affH hf.mdiff _ _ 0
  have hs : ∀ τ : ℍ, HasSum (fun m => ((PowerSeries.expand n (NeZero.ne n) (qExpansion 1 f)).coeff m) •
      Periodic.qParam 1 τ ^ m) (f (smulN n τ)) := by
    intro τ
    have h0 := hasSum_qExpansion one_pos hf.per hf.mdiff hf.bdd (smulN n τ)
    rw [qParam_smulN] at h0
    have hinj : Function.Injective (fun k : ℕ => n * k) := fun a b h => by
      simpa [hn.ne'] using h
    rw [← hasSum_extend_zero hinj] at h0
    convert h0 using 1
    ext m
    rw [PowerSeries.coeff_expand]
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      rw [hinj.extend_apply, Nat.mul_div_cancel_left _ hn, ← pow_mul]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; exact hdvd ⟨k, rfl⟩)]
      simp
  obtain ⟨hN, hq⟩ := niceQ_of_hasSum hmd hs
  refine ⟨hN, ?_⟩
  rw [hq]
  ext m; simp

/-- The shifts `τ ↦ (τ + j)/p`. -/
private noncomputable def shiftH (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) : ℍ :=
  affH (1 / p) (by
    have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    positivity) (j / p) τ

@[simp]
private lemma coe_shiftH (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) :
    (shiftH p j τ : ℂ) = ((τ : ℂ) + j) / p := by
  simp [shiftH]
  ring

private lemma smulN_shiftH (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) :
    (smulN p (shiftH p j τ) : ℂ) = (τ : ℂ) + j := by
  have : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [coe_smulN, coe_shiftH]; field_simp

/-- `∑_{j < p} F((τ + j)/p)`. -/
private noncomputable def shiftSum (p : ℕ) [NeZero p] (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∑ j ∈ Finset.range p, F (shiftH p j τ)

private lemma sum_qParam_shift_pow (p : ℕ) [NeZero p] (hp : p.Prime) (τ : ℍ) (n : ℕ) :
    ∑ j ∈ Finset.range p, Periodic.qParam 1 (shiftH p j τ : ℂ) ^ n =
      if p ∣ n then (p : ℂ) * Periodic.qParam 1 τ ^ (n / p) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * π * I / p) with hζ
  have hterm (j : ℕ) : Periodic.qParam 1 (shiftH p j τ : ℂ) ^ n =
      Complex.exp (2 * π * I * τ * n / p) * (ζ ^ n) ^ j := by
    rw [coe_shiftH, qParam_one_eq_cexp, ← Complex.exp_nat_mul, hζ, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; field_simp
  simp only [hterm, ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ζ ^ (p * k) = 1 := by rw [pow_mul, hprim.pow_eq_one, one_pow]
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.mul_div_cancel_left _ hp.pos, qParam_one_eq_cexp, ← Complex.exp_nat_mul, mul_comm]
    congr 2; push_cast; field_simp
  · have hcop : Nat.Coprime n p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd))
    have hprim' : IsPrimitiveRoot (ζ ^ n) p := hprim.pow_of_coprime n hcop
    rw [hprim'.geom_sum_eq_zero hp.one_lt, mul_zero]

private lemma NiceQ.shift_sum {F : ℍ → ℂ} (hF : NiceQ F) (p : ℕ) [NeZero p] (hp : p.Prime) :
    NiceQ (OMA.Q4.shiftSum p F) ∧
      qExpansion 1 (OMA.Q4.shiftSum p F) =
        PowerSeries.mk fun m => (p : ℂ) * (qExpansion 1 F).coeff (p * m) := by
  have hmd : MDiff (OMA.Q4.shiftSum p F) := by
    have : OMA.Q4.shiftSum p F = ∑ j ∈ Finset.range p, fun τ => F (shiftH p j τ) := by
      ext τ; simp [shiftSum, Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ (fun f : ℍ → ℂ => MDiff f) (fun f g hf hg => hf.add hg)
      mdifferentiable_const (fun j _ => mdiff_comp_affH hF.mdiff _ _ _)
  have hs : ∀ τ : ℍ, HasSum (fun m => ((p : ℂ) * (qExpansion 1 F).coeff (p * m)) •
      Periodic.qParam 1 τ ^ m) (OMA.Q4.shiftSum p F τ) := by
    intro τ
    have h0 : HasSum (fun n => ∑ j ∈ Finset.range p,
        (qExpansion 1 F).coeff n • Periodic.qParam 1 (shiftH p j τ : ℂ) ^ n) (OMA.Q4.shiftSum p F τ) :=
      hasSum_sum fun j _ => hasSum_qExpansion one_pos hF.per hF.mdiff hF.bdd (shiftH p j τ)
    simp only [smul_eq_mul, ← Finset.mul_sum, sum_qParam_shift_pow p hp τ] at h0
    have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
      simpa [hp.ne_zero] using h
    rw [← hasSum_extend_zero hinj]
    convert h0 using 1
    ext n
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      rw [hinj.extend_apply, Nat.mul_div_cancel_left _ hp.pos, smul_eq_mul]
      ring
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; exact hdvd ⟨k, rfl⟩)]
      simp
  exact niceQ_of_hasSum hmd hs

/-- The power `q^k` of the uniformizer. -/
private lemma niceQ_qParam_pow (k : ℕ) :
    NiceQ (fun τ : ℍ => Periodic.qParam 1 τ ^ k) ∧
      qExpansion 1 (fun τ : ℍ => Periodic.qParam 1 τ ^ k) = PowerSeries.X ^ k := by
  have hmd : MDiff (fun τ : ℍ => Periodic.qParam 1 τ ^ k) := by
    have h := (niceQ_comp_qParam (F := fun q : ℂ => q ^ k) (by fun_prop)).1.mdiff
    exact h
  have hs : ∀ τ : ℍ, HasSum (fun m => (if m = k then (1 : ℂ) else 0) • Periodic.qParam 1 τ ^ m)
      (Periodic.qParam 1 τ ^ k) := by
    intro τ
    convert hasSum_ite_eq k (Periodic.qParam 1 (τ : ℂ) ^ k) using 1
    ext m
    split_ifs with h <;> simp [h]
  obtain ⟨hN, hq⟩ := niceQ_of_hasSum hmd hs
  refine ⟨hN, ?_⟩
  rw [hq]
  ext m
  simp [PowerSeries.coeff_X_pow]

/-- Integral `q`-expansions. -/
private def HasIntQ (f : ℍ → ℂ) (F : PowerSeries ℤ) : Prop :=
  NiceQ f ∧ qExpansion 1 f = F.map (Int.castRingHom ℂ)

namespace HasIntQ

variable {f g : ℍ → ℂ} {F G : PowerSeries ℤ}

private lemma mul (hf : HasIntQ f F) (hg : HasIntQ g G) : HasIntQ (f * g) (F * G) :=
  ⟨hf.1.mul hg.1, by rw [hf.1.qExp_mul hg.1, hf.2, hg.2, map_mul]⟩

private lemma add (hf : HasIntQ f F) (hg : HasIntQ g G) : HasIntQ (f + g) (F + G) :=
  ⟨hf.1.add hg.1, by rw [hf.1.qExp_add hg.1, hf.2, hg.2, map_add]⟩

private lemma sub (hf : HasIntQ f F) (hg : HasIntQ g G) : HasIntQ (f - g) (F - G) :=
  ⟨hf.1.sub hg.1, by rw [hf.1.qExp_sub hg.1, hf.2, hg.2, map_sub]⟩

private lemma const (c : ℤ) : HasIntQ (fun _ => (c : ℂ)) (PowerSeries.C c) :=
  ⟨NiceQ.const _, by rw [NiceQ.qExp_const, PowerSeries.map_C]; rfl⟩

private lemma one : HasIntQ 1 1 := ⟨NiceQ.one, by rw [qExpansion_one, map_one]⟩

private lemma zsmul (c : ℤ) (hf : HasIntQ f F) : HasIntQ ((c : ℂ) • f) (PowerSeries.C c * F) :=
  ⟨hf.1.smul _, by rw [NiceQ.qExp_smul _ hf.1, hf.2, map_mul, PowerSeries.map_C]; rfl⟩

private lemma pow (hf : HasIntQ f F) (n : ℕ) : HasIntQ (f ^ n) (F ^ n) :=
  ⟨hf.1.pow n, by rw [hf.1.qExp_pow n, hf.2, map_pow]⟩

private lemma sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℍ → ℂ} {F : ι → PowerSeries ℤ}
    (hf : ∀ i ∈ s, HasIntQ (f i) (F i)) : HasIntQ (∑ i ∈ s, f i) (∑ i ∈ s, F i) :=
  ⟨NiceQ.sum s fun i hi => (hf i hi).1, by
    rw [NiceQ.qExp_sum s fun i hi => (hf i hi).1, map_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).2⟩

private lemma prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℍ → ℂ} {F : ι → PowerSeries ℤ}
    (hf : ∀ i ∈ s, HasIntQ (f i) (F i)) : HasIntQ (∏ i ∈ s, f i) (∏ i ∈ s, F i) :=
  ⟨NiceQ.prod s fun i hi => (hf i hi).1, by
    rw [NiceQ.qExp_prod s fun i hi => (hf i hi).1, map_prod]
    exact Finset.prod_congr rfl fun i hi => (hf i hi).2⟩

private lemma congr_fun (hf : HasIntQ f F) (h : f = g) : HasIntQ g F := h ▸ hf

private lemma comp_smulN (hf : HasIntQ f F) (n : ℕ) [NeZero n] :
    HasIntQ (fun τ => f (smulN n τ)) (PowerSeries.expand n (NeZero.ne n) F) := by
  obtain ⟨hN, hq⟩ := hf.1.comp_smulN n
  exact ⟨hN, by rw [hq, hf.2, PowerSeries.map_expand]⟩

private lemma shift_sum (hf : HasIntQ f F) (p : ℕ) [NeZero p] (hp : p.Prime) :
    HasIntQ (OMA.Q4.shiftSum p f) (PowerSeries.mk fun m => (p : ℤ) * F.coeff (p * m)) := by
  obtain ⟨hN, hq⟩ := hf.1.shift_sum p hp
  refine ⟨hN, ?_⟩
  rw [hq, hf.2]
  ext m
  simp

private lemma qParam_pow (k : ℕ) :
    HasIntQ (fun τ : ℍ => Periodic.qParam 1 τ ^ k) (PowerSeries.X ^ k) :=
  ⟨(niceQ_qParam_pow k).1, by rw [(niceQ_qParam_pow k).2, map_pow, PowerSeries.map_X]⟩

private lemma unique (hf : HasIntQ f F) (hg : HasIntQ f G) : F = G := by
  apply int_map_inj
  rw [← hf.2, ← hg.2]

end HasIntQ

private lemma IsBoundedAtImInfty.comp_affH {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (a : ℝ) (ha : 0 < a)
    (b : ℝ) : IsBoundedAtImInfty (fun τ => f (affH a ha b τ)) := by
  have ht : Tendsto (affH a ha b) atImInfty atImInfty := by
    refine tendsto_comap_iff.mpr ?_
    have h1 : Tendsto (fun τ : ℍ => a * τ.im) atImInfty atTop :=
      Tendsto.const_mul_atTop ha tendsto_comap
    refine h1.congr fun τ => ?_
    change a * τ.im = ((a : ℂ) * τ + b).im
    simp
  exact hf.comp_tendsto ht


end Infra

section HLaws
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm

private lemma csqrt_sq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  change (z ^ (2⁻¹ : ℂ)) ^ 2 = z
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  have : (2 : ℕ) * (Complex.log z * (2⁻¹ : ℂ)) = Complex.log z := by push_cast; ring
  rw [this, Complex.exp_log hz]


private lemma eta_add_one (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (π * Complex.I / 12) * ModularForm.eta z := by
  unfold ModularForm.eta
  have hq : Periodic.qParam 24 (z + 1) = cexp (π * Complex.I / 12) * Periodic.qParam 24 z := by
    simp only [Periodic.qParam, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hprod : ∀ n : ℕ, ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := fun n => by
    simp only [ModularForm.eta_q_eq_cexp]
    rw [mul_add, mul_one, Complex.exp_add]
    have hper : cexp (2 * π * Complex.I * ((n : ℂ) + 1)) = 1 := by
      have := Complex.exp_nat_mul_two_pi_mul_I (n + 1)
      push_cast at this
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    rw [hper, mul_one]
  simp_rw [hprod, hq, mul_assoc]

/-- The cubic character of `SL(2, ℤ)`, as an exponent in `ZMod 3`. -/
def chiE (a b c d : ZMod 3) : ZMod 3 := c * a + c * d + a * b - a * b * c ^ 2

lemma chiE_mul : ∀ a b c d a' b' c' d' : ZMod 3, a * d - b * c = 1 → a' * d' - b' * c' = 1 →
    chiE (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') =
      chiE a b c d + chiE a' b' c' d' := by
  decide +kernel


noncomputable def zeta3 : ℂ := cexp (2 * π * Complex.I / 3)

lemma zeta3_pow_three : zeta3 ^ 3 = 1 := by
  rw [zeta3, ← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (2 * π * Complex.I / 3) = 2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma zeta3_ne_zero : zeta3 ≠ 0 := Complex.exp_ne_zero _

lemma zeta3_pow_mod (n : ℕ) : zeta3 ^ n = zeta3 ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, zeta3_pow_three, one_pow, mul_one]

def chiZ (γ : SL(2, ℤ)) : ZMod 3 :=
  chiE ((γ 0 0 : ℤ) : ZMod 3) ((γ 0 1 : ℤ) : ZMod 3) ((γ 1 0 : ℤ) : ZMod 3) ((γ 1 1 : ℤ) : ZMod 3)

lemma chiZ_mul (γ δ : SL(2, ℤ)) : chiZ (γ * δ) = chiZ γ + chiZ δ := by
  have hg : ((γ 0 0 : ℤ) : ZMod 3) * ((γ 1 1 : ℤ) : ZMod 3) -
      ((γ 0 1 : ℤ) : ZMod 3) * ((γ 1 0 : ℤ) : ZMod 3) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod 3)) (Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ))
    simp only [Matrix.SpecialLinearGroup.det_coe, Int.cast_one, Int.cast_sub, Int.cast_mul] at this
    exact this.symm
  have hd : ((δ 0 0 : ℤ) : ZMod 3) * ((δ 1 1 : ℤ) : ZMod 3) -
      ((δ 0 1 : ℤ) : ZMod 3) * ((δ 1 0 : ℤ) : ZMod 3) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod 3)) (Matrix.det_fin_two (δ : Matrix (Fin 2) (Fin 2) ℤ))
    simp only [Matrix.SpecialLinearGroup.det_coe, Int.cast_one, Int.cast_sub, Int.cast_mul] at this
    exact this.symm
  have h := chiE_mul _ _ _ _ _ _ _ _ hg hd
  unfold chiZ
  rw [← h]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def omegaC (γ : SL(2, ℤ)) : ℂ := zeta3 ^ (2 * chiZ γ).val

lemma omegaC_mul (γ δ : SL(2, ℤ)) : omegaC (γ * δ) = omegaC γ * omegaC δ := by
  unfold omegaC
  rw [chiZ_mul, mul_add, ZMod.val_add, ← pow_add, zeta3_pow_mod ((2 * chiZ γ).val + _)]

lemma omegaC_one : omegaC 1 = 1 := by
  unfold omegaC chiZ chiE; simp

lemma omegaC_T : omegaC ModularGroup.T = zeta3 ^ 2 := by
  unfold omegaC chiZ chiE; simp [ModularGroup.T]; rfl

lemma omegaC_S : omegaC ModularGroup.S = 1 := by
  unfold omegaC chiZ chiE; simp [ModularGroup.S]

noncomputable def hH (z : ℍ) : ℂ := E₄ z / ModularForm.eta z ^ 8

lemma E4_smul (γ : SL(2, ℤ)) (z : ℍ) :
    E₄ (γ • z) = denom (mapGL ℝ γ) z ^ (4 : ℤ) * E₄ z := by
  have h := (ModularForm.SL_slash_apply (f := (E₄ : ℍ → ℂ)) (k := 4) γ z).symm.trans
    (congrFun (SlashInvariantFormClass.slash_action_eq E₄ (mapGL ℝ γ) ⟨γ, rfl⟩) z)
  have hd : denom (mapGL ℝ γ) z ^ (4 : ℤ) ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ z)
  rw [zpow_neg] at h
  field_simp at h
  exact h

private lemma mapGL_apply (A : SL(2, ℤ)) (i j : Fin 2) :
    ((mapGL ℝ A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (A i j : ℝ) := rfl

lemma denom_SL (A : SL(2, ℤ)) (z : ℍ) :
    denom (mapGL ℝ A) z = ((A 1 0 : ℤ) : ℂ) * z + ((A 1 1 : ℤ) : ℂ) := by
  rw [denom, mapGL_apply, mapGL_apply]; push_cast; rfl

lemma hH_T (z : ℍ) : hH (ModularGroup.T • z) = zeta3 ^ 2 * hH z := by
  have hE : E₄ (ModularGroup.T • z) = E₄ z := by
    rw [E4_smul]
    have : denom (mapGL ℝ ModularGroup.T) z = 1 := by
      rw [denom_SL]; simp [ModularGroup.T]
    rw [this, one_zpow, one_mul]
  have hc : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  have he : ModularForm.eta ((ModularGroup.T • z : ℍ) : ℂ) ^ 8 = zeta3 * ModularForm.eta z ^ 8 := by
    rw [hc, eta_add_one, mul_pow, zeta3, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hne : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero z.2
  unfold hH
  rw [hE, he]
  have h3 := zeta3_pow_three
  field_simp [zeta3_ne_zero, hne]
  linear_combination (-E₄ z) * h3

lemma hH_S (z : ℍ) : hH (ModularGroup.S • z) = hH z := by
  have hE : E₄ (ModularGroup.S • z) = (z : ℂ) ^ 4 * E₄ z := by
    rw [E4_smul]
    have : denom (mapGL ℝ ModularGroup.S) z = z := by
      rw [denom_SL]; simp [ModularGroup.S]
    rw [this]; norm_cast
  have hS1 : ModularForm.eta ((ModularGroup.S • z : ℍ) : ℂ) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) := by
    have h := ModularForm.eta_comp_eq_csqrt_I_inv z.2
    have harg : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]; ring
    rw [harg]
    simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using h
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hsqI : Complex.sqrt Complex.I ^ 8 = 1 := by
    calc Complex.sqrt Complex.I ^ 8 = (Complex.sqrt Complex.I ^ 2) ^ 4 := by ring
      _ = Complex.I ^ 4 := by rw [csqrt_sq Complex.I_ne_zero]
      _ = 1 := Complex.I_pow_four
  have hsq : Complex.sqrt (z : ℂ) ^ 8 = (z : ℂ) ^ 4 := by
    calc Complex.sqrt (z : ℂ) ^ 8 = (Complex.sqrt (z : ℂ) ^ 2) ^ 4 := by ring
      _ = (z : ℂ) ^ 4 := by rw [csqrt_sq hz]
  have hsqI_ne : Complex.sqrt Complex.I ≠ 0 := by
    intro h0; rw [h0] at hsqI; norm_num at hsqI
  have hne : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero z.2
  unfold hH
  rw [hE, hS1, mul_pow, mul_pow, inv_pow, hsq, hsqI]
  field_simp [hz, hne]

lemma hH_smul (γ : SL(2, ℤ)) (z : ℍ) : hH (γ • z) = omegaC γ * hH z := by
  have key : ∀ γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)),
      ∀ z : ℍ, hH (γ • z) = omegaC γ * hH z := by
    intro γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · intro z; rw [hH_S, omegaC_S, one_mul]
      · intro z; rw [hH_T, omegaC_T]
    | one => intro z; rw [one_smul, omegaC_one, one_mul]
    | mul x y _ _ hx hy => intro z; rw [mul_smul, hx, hy, omegaC_mul]; ring
    | inv x _ hx =>
      intro z
      have h1 := hx (x⁻¹ • z)
      rw [smul_inv_smul] at h1
      have h2 : omegaC x⁻¹ * omegaC x = 1 := by rw [← omegaC_mul, inv_mul_cancel, omegaC_one]
      rw [h1, ← mul_assoc, h2, one_mul]
  exact key γ (by rw [SpecialLinearGroup.SL2Z_generators]; trivial) z

private lemma sum_zmod_eq_sum_range (p : ℕ) [NeZero p] (F : ℕ → ℂ) :
    ∑ j : ZMod p, F j.val = ∑ j ∈ Finset.range p, F j := by
  refine Finset.sum_nbij (fun j => j.val) (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
    (fun a _ b _ h => ZMod.val_injective p h) ?_ (fun _ _ => rfl)
  intro k hk
  refine ⟨(k : ZMod p), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
  exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)

noncomputable def hc (w : ℂ) : ℂ := if hw : 0 < w.im then hH ⟨w, hw⟩ else 0

lemma hc_coe (z : ℍ) : hc (z : ℂ) = hH z := by
  unfold hc
  split_ifs with h
  · rfl
  · exact absurd z.im_pos h

def mkSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

lemma hc_mob (a b c d : ℤ) (h : a * d - b * c = 1) (w : ℂ) (hw : 0 < w.im) :
    hc ((a * w + b) / (c * w + d)) = omegaC (mkSL a b c d h) * hc w := by
  have h1 := hH_smul (mkSL a b c d h) ⟨w, hw⟩
  have hcoe := UpperHalfPlane.coe_specialLinearGroup_apply (mkSL a b c d h) ⟨w, hw⟩
  rw [← hc_coe, ← hc_coe, hcoe] at h1
  simpa [mkSL] using h1

lemma chiZ_mkSL (a b c d : ℤ) (h : a * d - b * c = 1) :
    chiZ (mkSL a b c d h) = chiE (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) (d : ZMod 3) := by
  simp [chiZ, mkSL]

/-- The Hecke image `h(ℓz) + Σ_{j<ℓ} h((z+3j)/ℓ)`. -/
noncomputable def gH (ℓ : ℕ) (z : ℂ) : ℂ :=
  hc (ℓ * z) + ∑ j ∈ Finset.range ℓ, hc ((z + 3 * j) / ℓ)

/-- The weight of the `T`-transformation of the Hecke image. -/
noncomputable def omegaL (ℓ : ℕ) : ℂ := zeta3 ^ (2 * (ℓ : ZMod 3)).val

lemma gH_T (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (z : ℂ) (hz : 0 < z.im) :
    gH ℓ (z + 1) = omegaL ℓ * gH ℓ z := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hℓ3 : ((ℓ : ℕ) : ZMod 3) ^ 2 = 1 := by
    have h3 : ¬ 3 ∣ ℓ := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hℓ).mp hd; omega
    have : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
    rcases this with h | h <;>
    · rw [← ZMod.natCast_mod, h]; decide
  -- the first term
  have h1 : hc ((ℓ : ℂ) * (z + 1)) = omegaL ℓ * hc (ℓ * z) := by
    have hw : 0 < ((ℓ : ℂ) * z).im := by
      simpa using mul_pos (by exact_mod_cast hℓ.pos : (0:ℝ) < ℓ) hz
    have := hc_mob 1 ℓ 0 1 (by ring) ((ℓ : ℂ) * z) hw
    rw [omegaC, chiZ_mkSL] at this
    simp only [Int.cast_one, Int.cast_zero, Int.cast_natCast, one_mul, zero_mul, zero_add,
      div_one] at this
    rw [show (ℓ : ℂ) * (z + 1) = ℓ * z + ℓ by ring, this, omegaL]
    congr 3
    simp [chiE]
  -- the sum: reindex by `x ↦ x + 3⁻¹`
  have h3inv : (3 : ZMod ℓ) * (3 : ZMod ℓ)⁻¹ = 1 := by
    apply mul_inv_cancel₀
    intro h0
    have : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp this; omega
  have hterm : ∀ x : ZMod ℓ, hc ((z + 1 + 3 * (x.val : ℂ)) / ℓ) =
      omegaL ℓ * hc ((z + 3 * ((x + (3 : ZMod ℓ)⁻¹).val : ℂ)) / ℓ) := by
    intro x
    set y := x + (3 : ZMod ℓ)⁻¹
    -- 1 + 3 x.val - 3 y.val is divisible by ℓ
    have hdiv : ((1 + 3 * (x.val : ℤ) - 3 * (y.val : ℤ) : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      rw [show y = x + (3 : ZMod ℓ)⁻¹ from rfl]
      linear_combination -h3inv
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hw : 0 < ((z + 3 * (y.val : ℂ)) / ℓ).im := by
      rw [Complex.div_natCast_im]
      have : (z + 3 * (y.val : ℂ)).im = z.im := by simp [-ZMod.natCast_val]
      rw [this]; exact div_pos hz (by exact_mod_cast hℓ.pos)
    have := hc_mob 1 k 0 1 (by ring) _ hw
    simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, div_one] at this
    have hpt : (z + 1 + 3 * (x.val : ℂ)) / ℓ = (z + 3 * (y.val : ℂ)) / ℓ + k := by
      have hk' : (1 + 3 * (x.val : ℂ) - 3 * (y.val : ℂ)) = ℓ * k := by exact_mod_cast hk
      field_simp
      linear_combination hk'
    rw [hpt, this, omegaC, chiZ_mkSL, omegaL]
    congr 3
    -- k ≡ ℓ mod 3
    have hk3 : ((ℓ : ℕ) : ZMod 3) * (k : ZMod 3) = 1 := by
      have := congrArg (fun t : ℤ => (t : ZMod 3)) hk
      push_cast at this
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3] at this
      linear_combination -this
    have hkl : (k : ZMod 3) = ((ℓ : ℕ) : ZMod 3) := by
      linear_combination ((ℓ : ℕ) : ZMod 3) * hk3 - (k : ZMod 3) * hℓ3
    simp only [chiE, Int.cast_one, Int.cast_zero, mul_zero, zero_add, mul_one, one_mul,
      zero_pow two_ne_zero, sub_zero, hkl]
  unfold gH
  rw [h1, ← sum_zmod_eq_sum_range ℓ (fun j => hc ((z + 1 + 3 * (j : ℂ)) / ℓ)),
    ← sum_zmod_eq_sum_range ℓ (fun j => hc ((z + 3 * (j : ℂ)) / ℓ))]
  simp only [hterm]
  rw [← Finset.mul_sum, mul_add]
  congr 2
  exact Equiv.sum_comp (Equiv.addRight (3 : ZMod ℓ)⁻¹) (fun y => hc ((z + 3 * (y.val : ℂ)) / ℓ))

lemma omegaC_eq_one_of_chi {a b c d : ℤ} (h : a * d - b * c = 1)
    (hc : chiE (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) (d : ZMod 3) = 0) :
    omegaC (mkSL a b c d h) = 1 := by
  rw [omegaC, chiZ_mkSL, hc, mul_zero, ZMod.val_zero, pow_zero]

lemma hc_S (w : ℂ) (hw : 0 < w.im) : hc (-1 / w) = hc w := by
  have := hc_mob 0 (-1) 1 0 (by ring) w hw
  rw [omegaC_eq_one_of_chi _ (by simp [chiE]), one_mul] at this
  simpa using this

lemma gH_S (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (z : ℂ) (hz : 0 < z.im) :
    gH ℓ (-1 / z) = gH ℓ z := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have him : ∀ m : ℕ, 0 < ((z + 3 * (m : ℂ)) / ℓ).im := by
    intro m
    rw [Complex.div_natCast_im]
    have : (z + 3 * (m : ℂ)).im = z.im := by simp
    rw [this]; exact div_pos hz hℓpos
  -- the first term
  have h1 : hc ((ℓ : ℂ) * (-1 / z)) = hc ((z + 3 * ((0 : ℕ) : ℂ)) / ℓ) := by
    have := hc_S ((z + 3 * ((0 : ℕ) : ℂ)) / ℓ) (him 0)
    rw [← this]; congr 1; simp only [Nat.cast_zero, mul_zero, add_zero]; field_simp
  -- the `j = 0` term
  have h0 : hc ((-1 / z + 3 * (((0 : ZMod ℓ).val : ℕ) : ℂ)) / ℓ) = hc ((ℓ : ℂ) * z) := by
    have hw : 0 < ((ℓ : ℂ) * z).im := by simpa using mul_pos hℓpos hz
    rw [← hc_S _ hw]; congr 1; simp; field_simp
  -- the other terms
  have h9 : ∀ x : ZMod ℓ, x ≠ 0 → (9 : ZMod ℓ) * x ≠ 0 := by
    intro x hx
    refine mul_ne_zero ?_ hx
    intro h0
    have : ((9 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have h3 : ℓ ∣ 3 * 3 := by simpa using this
    rcases (Nat.Prime.dvd_mul hℓ).mp h3 with h | h <;>
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp h; omega
  let σ : ZMod ℓ → ZMod ℓ := fun x => -((9 : ZMod ℓ) * x)⁻¹
  have hσσ : ∀ x, σ (σ x) = x := by
    intro x
    simp only [σ]
    by_cases hx : x = 0
    · simp [hx]
    · have h9x := h9 x hx
      have h90 : (9 : ZMod ℓ) ≠ 0 := by simpa using h9 1 one_ne_zero
      field_simp
  have hterm : ∀ x : ZMod ℓ, x ≠ 0 → hc ((-1 / z + 3 * ((x.val : ℕ) : ℂ)) / ℓ) =
      hc ((z + 3 * (((σ x).val : ℕ) : ℂ)) / ℓ) := by
    intro x hx
    set y := σ x
    have hdiv : ((-1 - 9 * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      simp only [y, σ]
      have e : (9 : ZMod ℓ) * x * ((9 : ZMod ℓ) * x)⁻¹ = 1 := mul_inv_cancel₀ (h9 x hx)
      linear_combination e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv
    obtain ⟨X, hX⟩ := hdiv
    have hdet : (3 * (x.val : ℤ)) * (-3 * (y.val : ℤ)) - X * (ℓ : ℤ) = 1 := by
      linear_combination hX
    have := hc_mob (3 * (x.val : ℤ)) X ℓ (-3 * (y.val : ℤ)) hdet _ (him y.val)
    rw [omegaC_eq_one_of_chi _ (by
      have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
      simp only [chiE, Int.cast_mul, Int.cast_neg, h3, zero_mul, neg_zero, mul_zero, zero_add,
        sub_zero, neg_mul]), one_mul] at this
    rw [← this]
    congr 1
    have hX' : (-1 - 9 * ((x.val : ℕ) : ℂ) * ((y.val : ℕ) : ℂ)) = (ℓ : ℂ) * X := by
      exact_mod_cast hX
    push_cast
    have hden : (ℓ : ℂ) * ((z + 3 * ((y.val : ℕ) : ℂ)) / ℓ) + -3 * ((y.val : ℕ) : ℂ) = z := by
      field_simp; ring
    rw [hden]
    field_simp
    linear_combination hX'
  unfold gH
  rw [h1, ← sum_zmod_eq_sum_range ℓ (fun j => hc ((-1 / z + 3 * (j : ℂ)) / ℓ)),
    ← sum_zmod_eq_sum_range ℓ (fun j => hc ((z + 3 * (j : ℂ)) / ℓ))]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ)), h0]
  have hsum : ∑ x ∈ Finset.univ.erase (0 : ZMod ℓ), hc ((-1 / z + 3 * ((x.val : ℕ) : ℂ)) / ℓ) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod ℓ), hc ((z + 3 * ((x.val : ℕ) : ℂ)) / ℓ) := by
    rw [Finset.sum_congr rfl (fun x hx => hterm x (Finset.ne_of_mem_erase hx))]
    refine Finset.sum_nbij' σ σ ?_ ?_ (fun x _ => hσσ x) (fun x _ => hσσ x) (fun _ _ => rfl)
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      simp only [σ, ne_eq, neg_eq_zero, inv_eq_zero]
      exact h9 x hx
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      simp only [σ, ne_eq, neg_eq_zero, inv_eq_zero]
      exact h9 x hx
  rw [hsum]
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
  ring

end HLaws

section TauLevel
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open scoped Real Topology Manifold MatrixGroups ModularForm

/-- `∏ (1 - x^{3(n+1)})^8`. -/
noncomputable def F3 (x : ℂ) : ℂ := ∏' n : ℕ, (1 - (x ^ 3) ^ (n + 1)) ^ 8

lemma F3_differentiableOn : DifferentiableOn ℂ F3 (Metric.ball 0 1) :=
  (ModularForm.differentiableOn_tprod_one_sub_pow_pow 8).comp
    (differentiable_pow 3).differentiableOn fun q hq => by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by norm_num)

lemma eta3_pow8 (τ : ℍ) :
    ModularForm.eta (smulN 3 τ : ℂ) ^ 8 = Periodic.qParam 1 τ * F3 (Periodic.qParam 1 τ) := by
  have hq1 : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq3 : ‖Periodic.qParam 1 (τ : ℂ) ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 (by norm_num)
  have mp := ModularForm.multipliable_one_sub_pow hq3
  have e : ∀ n, ModularForm.eta_q n (smulN 3 τ : ℂ) = (Periodic.qParam 1 (τ : ℂ) ^ 3) ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow, qParam_one_eq_cexp, coe_smulN, ← pow_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq : Periodic.qParam 24 (smulN 3 τ : ℂ) ^ 8 = Periodic.qParam 1 τ := by
    simp only [Periodic.qParam, coe_smulN, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [F3, mp.tprod_pow 8]
  simp only [ModularForm.eta, mul_pow, e, hq]

lemma F3_ne_zero {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) : F3 x ≠ 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp [F3]
  · have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hx) hx0
    let τ : ℍ := ⟨Periodic.invQParam 1 x, him⟩
    have hqτ : Periodic.qParam 1 (τ : ℂ) = x := Periodic.qParam_right_inv one_ne_zero hx0
    have h := pow_ne_zero 8 (ModularForm.eta_ne_zero (smulN 3 τ).im_pos)
    rw [eta3_pow8, hqτ] at h
    exact right_ne_zero_of_mul h

/-- Integer coefficients of `∏ (1 - X^{3(n+1)})^8`. -/
noncomputable def Vser : PowerSeries ℤ := PowerSeries.mk fun m =>
  ((∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (3 * (n + 1))) ^ 8 : Polynomial ℤ)).coeff m

lemma Vser_coeff_zero : Vser.coeff 0 = 1 := by
  simp [Vser, Polynomial.coeff_zero_eq_eval_zero]

noncomputable def Vfn (τ : ℍ) : ℂ := F3 (Periodic.qParam 1 τ)

lemma hasIntQ_Vfn : HasIntQ Vfn Vser := by
  obtain ⟨hN, hc⟩ := niceQ_comp_qParam F3_differentiableOn
  refine ⟨hN, ?_⟩
  ext m
  rw [PowerSeries.coeff_map, Int.coe_castRingHom]
  refine (hc m).trans ?_
  rw [Vser, PowerSeries.coeff_mk]
  exact tprod_one_sub_pow_taylor_int 3 8 (by norm_num) m

noncomputable def Vinv (τ : ℍ) : ℂ := (F3 (Periodic.qParam 1 τ))⁻¹

noncomputable def Vser_inv : PowerSeries ℤ :=
  ((isUnit_of_coeff_zero_one Vser_coeff_zero).unit⁻¹ : (PowerSeries ℤ)ˣ)

lemma Vser_mul_inv : Vser * Vser_inv = 1 :=
  (isUnit_of_coeff_zero_one Vser_coeff_zero).unit.mul_inv

lemma Vfn_ne_zero (τ : ℍ) : Vfn τ ≠ 0 :=
  F3_ne_zero (mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos τ.im_pos))

lemma hasIntQ_Vinv : HasIntQ Vinv Vser_inv := by
  have hd : DifferentiableOn ℂ (fun q => (F3 q)⁻¹) (Metric.ball 0 1) :=
    F3_differentiableOn.inv fun q hq => F3_ne_zero hq
  have hN : NiceQ Vinv := (niceQ_comp_qParam hd).1
  refine ⟨hN, ?_⟩
  have hmul : Vinv * Vfn = 1 := by
    ext τ
    simp only [Pi.mul_apply, Pi.one_apply, Vinv]
    exact inv_mul_cancel₀ (Vfn_ne_zero τ)
  have h1 : qExpansion 1 Vinv * qExpansion 1 Vfn = 1 := by
    rw [← hN.qExp_mul hasIntQ_Vfn.1, hmul, qExpansion_one]
  calc qExpansion 1 Vinv
      = qExpansion 1 Vinv * (Vser.map (Int.castRingHom ℂ) * Vser_inv.map (Int.castRingHom ℂ)) := by
        rw [← map_mul, Vser_mul_inv, map_one, mul_one]
    _ = Vser_inv.map (Int.castRingHom ℂ) := by
        rw [← mul_assoc, ← hasIntQ_Vfn.2, h1, one_mul]

lemma niceQ_E4 : NiceQ (E₄ : ℍ → ℂ) :=
  ⟨SlashInvariantFormClass.periodic_comp_ofComplex (f := E₄) one_mem_strictPeriods_SL,
    ModularFormClass.holo E₄, ModularFormClass.bdd_at_infty E₄⟩

noncomputable def E4ser : PowerSeries ℤ := PowerSeries.mk e4Coeff

lemma hasIntQ_E4 : HasIntQ (E₄ : ℍ → ℂ) E4ser := by
  refine ⟨niceQ_E4, ?_⟩
  ext m
  rw [E4_qExpansion_coeff, E4ser, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rfl

/-- `K(τ) = E₄(3τ) / ∏ (1 - q^{3n})^8 = q · h(3τ)`. -/
noncomputable def Kfn : ℍ → ℂ := (fun τ => E₄ (smulN 3 τ)) * Vinv

noncomputable def Kser : PowerSeries ℤ := PowerSeries.expand 3 (by norm_num) E4ser * Vser_inv

lemma hasIntQ_Kfn : HasIntQ Kfn Kser := (hasIntQ_E4.comp_smulN 3).mul hasIntQ_Vinv

lemma hc_three_mul (τ : ℍ) : Periodic.qParam 1 τ * hc (3 * (τ : ℂ)) = Kfn τ := by
  have h3 : (3 : ℂ) * (τ : ℂ) = (smulN 3 τ : ℂ) := by rw [coe_smulN]; norm_num
  rw [h3, hc_coe, hH, eta3_pow8, Kfn, Pi.mul_apply, Vinv]
  have hq : Periodic.qParam 1 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hF : F3 (Periodic.qParam 1 τ) ≠ 0 := Vfn_ne_zero τ
  field_simp

end TauLevel

section Faber
open PowerSeries

/-- Triangular solution of `∑_{j ≤ ℓ} a_j X^j K^{ℓ-j} ≡ 1 (mod X^{ℓ+1})`. -/
noncomputable def faberA (K : PowerSeries ℤ) (ℓ : ℕ) (i : ℕ) : ℤ :=
  (if i = 0 then 1 else 0) -
    ∑ j : Fin i, faberA K ℓ j * PowerSeries.coeff i (X ^ (j : ℕ) * K ^ (ℓ - (j : ℕ)))
termination_by i
decreasing_by exact j.isLt

noncomputable def faberSum (K : PowerSeries ℤ) (ℓ : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (ℓ + 1), C (faberA K ℓ j) * X ^ j * K ^ (ℓ - j)

lemma faberA_def (K : PowerSeries ℤ) (ℓ i : ℕ) : faberA K ℓ i = (if i = 0 then 1 else 0) -
    ∑ j ∈ Finset.range i, faberA K ℓ j * PowerSeries.coeff i (X ^ j * K ^ (ℓ - j)) := by
  rw [faberA, Fin.sum_univ_eq_sum_range (fun j => faberA K ℓ j * PowerSeries.coeff i (X ^ j * K ^ (ℓ - j))) i]

lemma faberSum_coeff (K : PowerSeries ℤ) (hK : K.coeff 0 = 1) (ℓ i : ℕ) (hi : i ≤ ℓ) :
    (faberSum K ℓ).coeff i = if i = 0 then 1 else 0 := by
  have hterm : ∀ j, PowerSeries.coeff i (C (faberA K ℓ j) * X ^ j * K ^ (ℓ - j)) =
      faberA K ℓ j * PowerSeries.coeff i (X ^ j * K ^ (ℓ - j)) := by
    intro j; rw [mul_assoc, coeff_C_mul]
  simp only [faberSum, map_sum, hterm]
  have hz : ∀ j ∈ Finset.range (ℓ + 1), j ∉ Finset.range (i + 1) →
      faberA K ℓ j * PowerSeries.coeff i (X ^ j * K ^ (ℓ - j)) = 0 := by
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) hz, Finset.sum_range_succ,
    coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow,
    ← coeff_zero_eq_constantCoeff, hK, one_pow, mul_one, faberA_def K ℓ i]
  ring

lemma faberA_graded (K0 : PowerSeries ℤ) (ℓ : ℕ) :
    ∀ i, ¬ 3 ∣ i → faberA (expand 3 (by norm_num) K0) ℓ i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [faberA_def, if_neg (by rintro rfl; exact hi (dvd_zero 3)), zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    by_cases h3 : 3 ∣ j
    · rw [coeff_X_pow_mul', if_pos hj'.le, ← map_pow, coeff_expand_of_not_dvd, mul_zero]
      intro hd; exact hi (by have := Nat.dvd_add hd h3; rwa [Nat.sub_add_cancel hj'.le] at this)
    · rw [ih j hj' h3, zero_mul]

end Faber

section KserGrading
open PowerSeries

/-- `Vser = expand 3 W`. -/
noncomputable def Wser : PowerSeries ℤ := PowerSeries.mk fun m => Vser.coeff (3 * m)

lemma Vser_eq_expand : Vser = expand 3 (by norm_num) Wser := by
  ext n
  rw [coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Wser, coeff_mk, Nat.mul_div_cancel_left _ (by norm_num)]
  · rw [Vser, coeff_mk]
    have hp : (∏ k ∈ Finset.range (n + 1), (1 - Polynomial.X ^ (3 * (k + 1))) ^ 8 : Polynomial ℤ) =
        Polynomial.expand ℤ 3 (∏ k ∈ Finset.range (n + 1), (1 - Polynomial.X ^ (k + 1)) ^ 8) := by
      simp [map_prod, pow_mul]
    rw [hp, Polynomial.coeff_expand (by norm_num), if_neg h]

lemma Wser_coeff_zero : Wser.coeff 0 = 1 := by
  rw [Wser, coeff_mk, mul_zero, Vser_coeff_zero]

noncomputable def Wser_inv : PowerSeries ℤ :=
  ((isUnit_of_coeff_zero_one Wser_coeff_zero).unit⁻¹ : (PowerSeries ℤ)ˣ)

lemma Wser_mul_inv : Wser * Wser_inv = 1 :=
  (isUnit_of_coeff_zero_one Wser_coeff_zero).unit.mul_inv

lemma Vser_inv_eq : Vser_inv = expand 3 (by norm_num) Wser_inv := by
  have h1 : Vser * expand 3 (by norm_num) Wser_inv = 1 := by
    rw [Vser_eq_expand, ← map_mul, Wser_mul_inv, map_one]
  calc Vser_inv = Vser_inv * (Vser * expand 3 (by norm_num) Wser_inv) := by rw [h1, mul_one]
    _ = expand 3 (by norm_num) Wser_inv := by rw [← mul_assoc, mul_comm Vser_inv, Vser_mul_inv, one_mul]

noncomputable def K0ser : PowerSeries ℤ := E4ser * Wser_inv

lemma Kser_eq_expand : Kser = expand 3 (by norm_num) K0ser := by
  rw [Kser, Vser_inv_eq, K0ser, map_mul]

lemma Kser_coeff_zero : Kser.coeff 0 = 1 := by
  have hW : Wser_inv.coeff 0 = 1 := by
    have h := congrArg constantCoeff Wser_mul_inv
    rw [map_mul, map_one, ← coeff_zero_eq_constantCoeff, Wser_coeff_zero, one_mul] at h
    exact h
  rw [Kser_eq_expand, coeff_expand, if_pos (dvd_zero 3), Nat.zero_div, K0ser,
    coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff]
  rw [hW, E4ser, coeff_mk]
  simp [e4Coeff]

lemma Kser_coeff_one : Kser.coeff 1 = 0 := by
  rw [Kser_eq_expand, coeff_expand_of_not_dvd]; norm_num

end KserGrading

section DSeries
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup
open PowerSeries
open scoped Real Topology Manifold MatrixGroups ModularForm

noncomputable def qpow (k : ℕ) (τ : ℍ) : ℂ := Periodic.qParam 1 τ ^ k

/-- `q^ℓ · D(3τ)` as a combination of functions with integral `q`-expansions. -/
noncomputable def Dq (ℓ : ℕ) [NeZero ℓ] : ℍ → ℂ :=
  (fun τ => Kfn (smulN ℓ τ)) + qpow (ℓ - 1) * shiftSum ℓ (qpow (ℓ - 1) * Kfn) -
    ∑ j ∈ Finset.range (ℓ + 1), ((faberA Kser ℓ j : ℤ) : ℂ) • (qpow j * Kfn ^ (ℓ - j))

noncomputable def Useries (ℓ : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (ℓ : ℤ) * (X ^ (ℓ - 1) * Kser).coeff (ℓ * m)

noncomputable def Dser (ℓ : ℕ) [NeZero ℓ] : PowerSeries ℤ :=
  expand ℓ (NeZero.ne ℓ) Kser + X ^ (ℓ - 1) * Useries ℓ - faberSum Kser ℓ

lemma hasIntQ_Dq (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) : HasIntQ (Dq ℓ) (Dser ℓ) := by
  have h1 : HasIntQ (fun τ => Kfn (smulN ℓ τ)) (expand ℓ (NeZero.ne ℓ) Kser) :=
    hasIntQ_Kfn.comp_smulN ℓ
  have h2 : HasIntQ (qpow (ℓ - 1) * shiftSum ℓ (qpow (ℓ - 1) * Kfn)) (X ^ (ℓ - 1) * Useries ℓ) :=
    (HasIntQ.qParam_pow (ℓ - 1)).mul (((HasIntQ.qParam_pow (ℓ - 1)).mul hasIntQ_Kfn).shift_sum ℓ hℓ)
  have h3 : HasIntQ (∑ j ∈ Finset.range (ℓ + 1), ((faberA Kser ℓ j : ℤ) : ℂ) • (qpow j * Kfn ^ (ℓ - j)))
      (faberSum Kser ℓ) := by
    have := HasIntQ.sum (Finset.range (ℓ + 1)) (f := fun j => ((faberA Kser ℓ j : ℤ) : ℂ) •
      (qpow j * Kfn ^ (ℓ - j))) (F := fun j => C (faberA Kser ℓ j) * (X ^ j * Kser ^ (ℓ - j)))
      (fun j _ => ((HasIntQ.qParam_pow j).mul (hasIntQ_Kfn.pow (ℓ - j))).zsmul _)
    rw [faberSum]
    simp only [mul_assoc] at this ⊢
    exact this
  exact (h1.add h2).sub h3

lemma qParam_add_nat (z : ℂ) (j : ℕ) : Periodic.qParam 1 (z + j) = Periodic.qParam 1 z := by
  rw [qParam_one_eq_cexp, qParam_one_eq_cexp, mul_add, Complex.exp_add,
    show 2 * π * Complex.I * (j : ℂ) = (j : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `D(z) = g(z) - P(h(z))`. -/
noncomputable def Dfun (ℓ : ℕ) (z : ℂ) : ℂ :=
  gH ℓ z - ∑ j ∈ Finset.range (ℓ + 1), ((faberA Kser ℓ j : ℤ) : ℂ) * hc z ^ (ℓ - j)

lemma Dq_eq (ℓ : ℕ) [NeZero ℓ] (τ : ℍ) :
    Dq ℓ τ = Periodic.qParam 1 τ ^ ℓ * Dfun ℓ (3 * τ) := by
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  set q := Periodic.qParam 1 (τ : ℂ) with hq
  -- the `V`-term
  have hV : Kfn (smulN ℓ τ) = q ^ ℓ * hc ((ℓ : ℂ) * (3 * τ)) := by
    rw [← hc_three_mul, qParam_smulN, coe_smulN]
    congr 2; ring
  -- the `U`-term
  have hU : shiftSum ℓ (qpow (ℓ - 1) * Kfn) τ =
      q * ∑ j ∈ Finset.range ℓ, hc ((3 * (τ : ℂ) + 3 * j) / ℓ) := by
    rw [shiftSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    set w := shiftH ℓ j τ
    have hw : Periodic.qParam 1 (w : ℂ) ^ ℓ = q := by
      rw [← qParam_smulN, smulN_shiftH, qParam_add_nat]
    have h3w : (3 : ℂ) * (w : ℂ) = (3 * (τ : ℂ) + 3 * j) / ℓ := by
      rw [coe_shiftH]; ring
    simp only [Pi.mul_apply, qpow]
    rw [← hc_three_mul w, h3w, ← hw]
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hℓ1]
  -- the polynomial term
  have hP : ∀ j ∈ Finset.range (ℓ + 1), (((faberA Kser ℓ j : ℤ) : ℂ) • (qpow j * Kfn ^ (ℓ - j))) τ =
      q ^ ℓ * (((faberA Kser ℓ j : ℤ) : ℂ) * hc (3 * τ) ^ (ℓ - j)) := by
    intro j hj
    have hjl : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, qpow, smul_eq_mul]
    rw [← hc_three_mul τ, mul_pow, ← hq,
      show q ^ ℓ = q ^ j * q ^ (ℓ - j) by rw [← pow_add, Nat.add_sub_cancel' hjl]]
    ring
  simp only [Dq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, hV, hU, qpow,
    Finset.sum_congr rfl hP, Dfun, gH]
  rw [← Finset.mul_sum, ← hq]
  have : q ^ ℓ = q ^ (ℓ - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hℓ1]
  rw [this]
  ring

lemma Dser_coeff_low (ℓ : ℕ) [NeZero ℓ] (h2 : 2 ≤ ℓ) (n : ℕ) (hn : n ≤ ℓ) :
    (Dser ℓ).coeff n = 0 := by
  have hU0 : (Useries ℓ).coeff 0 = 0 := by
    rw [Useries, coeff_mk, mul_zero, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  have hU1 : (Useries ℓ).coeff 1 = 0 := by
    rw [Useries, coeff_mk, mul_one, coeff_X_pow_mul', if_pos (by omega),
      show ℓ - (ℓ - 1) = 1 by omega, Kser_coeff_one, mul_zero]
  rw [Dser, map_sub, map_add, faberSum_coeff Kser Kser_coeff_zero ℓ n hn, coeff_expand,
    coeff_X_pow_mul']
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [Kser_coeff_zero, show ¬ (ℓ - 1 ≤ 0) by omega]
  · rcases Nat.lt_or_ge n ℓ with hlt | hge
    · have hnd : ¬ ℓ ∣ n := fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega)
      rw [if_neg hnd, if_neg (show n ≠ 0 by omega)]
      by_cases h : ℓ - 1 ≤ n
      · rw [if_pos h, show n - (ℓ - 1) = 0 by omega, hU0]; simp
      · rw [if_neg h]; simp
    · have hnl : n = ℓ := le_antisymm hn hge
      subst hnl
      rw [if_pos dvd_rfl, Nat.div_self (by omega), Kser_coeff_one, if_pos (by omega),
        show n - (n - 1) = 1 by omega, hU1, if_neg (by omega)]
      simp

end DSeries

section Modular
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open scoped Real Topology Manifold MatrixGroups ModularForm

lemma hH_mdiff : MDiff hH := by
  have hE : MDiff (E₄ : ℍ → ℂ) := ModularFormClass.holo E₄
  have hη : MDiff (fun z : ℍ => ModularForm.eta (z : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro w hw
    refine ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).differentiableWithinAt
      (s := upperHalfPlaneSet)).congr (fun x hx => ?_) ?_
    · simp [Function.comp_apply, ofComplex_apply_of_im_pos hx]
    · simp [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  exact hE.div (hη.pow 8) (fun z => pow_ne_zero 8 (ModularForm.eta_ne_zero z.2))

lemma hc_diffOn : DifferentiableOn ℂ hc upperHalfPlaneSet := by
  refine (UpperHalfPlane.mdifferentiable_iff.mp hH_mdiff).congr fun w hw => ?_
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  unfold hc; rw [dif_pos (show 0 < w.im from hw)]

lemma mapsTo_mul (ℓ : ℕ) (hℓ : 0 < ℓ) :
    Set.MapsTo (fun z : ℂ => (ℓ : ℂ) * z) upperHalfPlaneSet upperHalfPlaneSet := by
  intro z hz
  change 0 < ((ℓ : ℂ) * z).im
  have : 0 < z.im := hz
  simpa using mul_pos (by exact_mod_cast hℓ : (0 : ℝ) < ℓ) this

lemma mapsTo_shift (ℓ j : ℕ) (hℓ : 0 < ℓ) :
    Set.MapsTo (fun z : ℂ => (z + 3 * j) / ℓ) upperHalfPlaneSet upperHalfPlaneSet := by
  intro z hz
  change 0 < ((z + 3 * (j : ℂ)) / ℓ).im
  have : 0 < z.im := hz
  rw [Complex.div_natCast_im]
  have h2 : (z + 3 * (j : ℂ)).im = z.im := by simp
  rw [h2]; exact div_pos this (by exact_mod_cast hℓ)

lemma Dfun_diffOn (ℓ : ℕ) (hℓ : 0 < ℓ) : DifferentiableOn ℂ (Dfun ℓ) upperHalfPlaneSet := by
  have hg : DifferentiableOn ℂ (gH ℓ) upperHalfPlaneSet := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => hc ((ℓ : ℂ) * z)) upperHalfPlaneSet :=
      hc_diffOn.comp (by fun_prop) (mapsTo_mul ℓ hℓ)
    have h2 : DifferentiableOn ℂ (fun z : ℂ => ∑ j ∈ Finset.range ℓ, hc ((z + 3 * j) / ℓ))
        upperHalfPlaneSet :=
      DifferentiableOn.fun_sum fun j _ => hc_diffOn.comp (by fun_prop) (mapsTo_shift ℓ j hℓ)
    exact h1.add h2
  have hp : DifferentiableOn ℂ (fun z : ℂ => ∑ j ∈ Finset.range (ℓ + 1),
      ((faberA Kser ℓ j : ℤ) : ℂ) * hc z ^ (ℓ - j)) upperHalfPlaneSet :=
    DifferentiableOn.fun_sum fun j _ => (hc_diffOn.pow _).const_mul _
  exact hg.sub hp

lemma hc_add_one (w : ℂ) (hw : 0 < w.im) : hc (w + 1) = zeta3 ^ 2 * hc w := by
  have := hc_mob 1 1 0 1 (by ring) w hw
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, div_one] at this
  rw [this, omegaC, chiZ_mkSL]
  have h : (2 * chiE ((1 : ℤ) : ZMod 3) ((1 : ℤ) : ZMod 3) ((0 : ℤ) : ZMod 3)
    ((1 : ℤ) : ZMod 3)).val = 2 := by decide
  rw [h]

lemma Dfun_S (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (z : ℂ) (hz : 0 < z.im) :
    Dfun ℓ (-1 / z) = Dfun ℓ z := by
  unfold Dfun; rw [gH_S ℓ hℓ h5 z hz, hc_S z hz]

lemma Dfun_T (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (z : ℂ) (hz : 0 < z.im) :
    Dfun ℓ (z + 1) = omegaL ℓ * Dfun ℓ z := by
  unfold Dfun
  rw [gH_T ℓ hℓ h5 z hz, hc_add_one z hz, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases h3 : 3 ∣ j
  · have hw : (zeta3 ^ 2) ^ (ℓ - j) = omegaL ℓ := by
      rw [omegaL, ← pow_mul, zeta3_pow_mod, zeta3_pow_mod (2 * (ℓ : ZMod 3)).val]
      congr 1
      have hc : (2 * (ℓ : ZMod 3)) = ((2 * (ℓ - j) : ℕ) : ZMod 3) := by
        obtain ⟨t, rfl⟩ := h3
        push_cast [Nat.cast_sub hjl]
        have h30 : (3 : ZMod 3) = 0 := by decide
        rw [h30]; ring
      rw [hc, ZMod.val_natCast, Nat.mod_mod]
    rw [mul_pow, hw]; ring
  · rw [Kser_eq_expand, faberA_graded K0ser ℓ j h3]; simp

noncomputable def D3 (ℓ : ℕ) (z : ℍ) : ℂ := Dfun ℓ z ^ 3

lemma omegaL_cube (ℓ : ℕ) : omegaL ℓ ^ 3 = 1 := by
  rw [omegaL, ← pow_mul, mul_comm, pow_mul, zeta3_pow_three, one_pow]

lemma D3_slash (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (γ : SL(2, ℤ)) :
    D3 ℓ ∣[(0 : ℤ)] γ = D3 ℓ := by
  have hS : D3 ℓ ∣[(0 : ℤ)] ModularGroup.S = D3 ℓ := by
    ext z
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    have hc : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]; ring
    simp only [D3, hc, Dfun_S ℓ hℓ h5 z z.im_pos]
  have hT : D3 ℓ ∣[(0 : ℤ)] ModularGroup.T = D3 ℓ := by
    ext z
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    have hc : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
    simp only [D3, hc, Dfun_T ℓ hℓ h5 z z.im_pos, mul_pow, omegaL_cube, one_mul]
  exact SlashInvariantForm.slash_action_generators_SL2Z hS hT γ

lemma D3_mdiff (ℓ : ℕ) (hℓ : 0 < ℓ) : MDiff (D3 ℓ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine ((Dfun_diffOn ℓ hℓ).pow 3).congr fun w hw => ?_
  simp [D3, Function.comp_apply, ofComplex_apply_of_im_pos hw]

lemma affH_tendsto (a : ℝ) (ha : 0 < a) (b : ℝ) : Tendsto (affH a ha b) atImInfty atImInfty := by
  refine tendsto_comap_iff.mpr ?_
  have h1 : Tendsto (fun τ : ℍ => a * τ.im) atImInfty atTop :=
    Tendsto.const_mul_atTop ha tendsto_comap
  refine h1.congr fun τ => ?_
  change a * τ.im = ((a : ℂ) * τ + b).im
  simp

lemma hasSum_div_pow {c : ℕ → ℂ} {x s : ℂ} (hx : x ≠ 0) (N : ℕ) (hc : ∀ n < N, c n = 0)
    (h : HasSum (fun n => c n * x ^ n) s) : HasSum (fun n => c (n + N) * x ^ n) (s / x ^ N) := by
  have h1 := (hasSum_nat_add_iff' N).mpr h
  have hfin : ∑ i ∈ Finset.range N, c i * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hc i (Finset.mem_range.mp hi), zero_mul]
  rw [hfin, sub_zero] at h1
  have h2 := h1.div_const (x ^ N)
  have he : (fun n => c (n + N) * x ^ n) = fun i => c (i + N) * x ^ (i + N) / x ^ N := by
    funext n; rw [pow_add]; field_simp
  rw [he]; exact h2

lemma Dfun_factor (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    ∃ G : ℍ → ℂ, IsBoundedAtImInfty G ∧
      ∀ τ : ℍ, Dfun ℓ (3 * τ) = Periodic.qParam 1 τ * G τ := by
  obtain ⟨hN, hq⟩ := hasIntQ_Dq ℓ hℓ
  refine ⟨fun τ => Dq ℓ τ / Periodic.qParam 1 τ ^ (ℓ + 1), ?_, ?_⟩
  · apply isBoundedAtImInfty_of_hasSum_qExpansion (c := fun n => ((Dser ℓ).coeff (n + (ℓ + 1)) : ℂ))
      one_pos
    intro τ
    have h0 := hasSum_qExpansion one_pos hN.per hN.mdiff hN.bdd τ
    rw [hq] at h0
    have h1 := hasSum_div_pow (Periodic.qParam_ne_zero (τ : ℂ)) (ℓ + 1)
      (c := fun n => ((Dser ℓ).coeff n : ℂ)) (fun n hn => by
        rw [Dser_coeff_low ℓ (by omega) n (by omega)]; simp)
      (by simpa [smul_eq_mul] using h0)
    simpa [smul_eq_mul] using h1
  · intro τ
    have hq0 : Periodic.qParam 1 (τ : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
    show Dfun ℓ (3 * τ) = _ * (Dq ℓ τ / _)
    rw [Dq_eq, pow_succ]
    field_simp

lemma Dfun_eq_zero (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (z : ℍ) : Dfun ℓ z = 0 := by
  obtain ⟨G, hGb, hG⟩ := Dfun_factor ℓ hℓ h5
  have ha : (0 : ℝ) < 1 / 3 := by norm_num
  -- `Dfun` along `atImInfty` is a product of a function tending to `0` and a bounded one
  have hD : ∀ z : ℍ, Dfun ℓ z = Periodic.qParam 1 (affH (1 / 3) ha 0 z) * G (affH (1 / 3) ha 0 z) := by
    intro z
    rw [← hG]; congr 1; simp
  have hzero : IsZeroAtImInfty (fun z : ℍ => Dfun ℓ z) := by
    have h1 : IsZeroAtImInfty (fun z : ℍ => Periodic.qParam 1 (affH (1 / 3) ha 0 z)) :=
      (qParam_tendsto_atImInfty one_pos).comp (affH_tendsto _ ha 0)
    have h2 : IsBoundedAtImInfty (fun z : ℍ => G (affH (1 / 3) ha 0 z)) :=
      IsBoundedAtImInfty.comp_affH hGb _ ha 0
    have h3 := Filter.ZeroAtFilter.mul_boundedAtFilter h1 h2
    have he : (fun z : ℍ => Dfun ℓ z) = (fun z : ℍ => Periodic.qParam 1 (affH (1 / 3) ha 0 z)) *
        (fun z : ℍ => G (affH (1 / 3) ha 0 z)) := by
      ext z; rw [hD z]; rfl
    rw [he]; exact h3
  have hzero3 : IsZeroAtImInfty (D3 ℓ) := by
    have hb := hzero.boundedAtFilter
    have := Filter.ZeroAtFilter.mul_boundedAtFilter hzero (hb.mul hb)
    have he : D3 ℓ = (fun z : ℍ => Dfun ℓ z) * ((fun z : ℍ => Dfun ℓ z) * (fun z : ℍ => Dfun ℓ z)) := by
      ext z; simp [D3]; ring
    rw [he]; exact this
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun := D3 ℓ
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ D3_slash ℓ hℓ h5 γ
      holo' := D3_mdiff ℓ hℓ.pos
      bdd_at_cusps' := fun {c} hc => by
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [D3_slash ℓ hℓ h5 γ]
        exact hzero3.boundedAtFilter }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const F
  have hF : (F : ℍ → ℂ) = D3 ℓ := rfl
  rw [hF] at hc
  have hc0 : c = 0 := by
    have ht : Tendsto (D3 ℓ) atImInfty (𝓝 c) := by rw [hc]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hzero3
  have h3 : Dfun ℓ z ^ 3 = 0 := by
    have := congrFun hc z
    rw [hc0] at this
    exact this
  exact pow_eq_zero_iff (by norm_num) |>.mp h3

theorem Dser_eq_zero (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) : Dser ℓ = 0 := by
  have h0 : Dq ℓ = fun _ => ((0 : ℤ) : ℂ) := by
    ext τ
    rw [Dq_eq]
    have h3 : (3 : ℂ) * (τ : ℂ) = (smulN 3 τ : ℂ) := by rw [coe_smulN]; norm_num
    rw [h3, Dfun_eq_zero ℓ hℓ h5, mul_zero]; simp
  have h1 := hasIntQ_Dq ℓ hℓ
  rw [h0] at h1
  have h2 := HasIntQ.const 0
  rw [HasIntQ.unique h1 h2, map_zero]

end Modular

section F2
open PowerSeries

noncomputable abbrev red : PowerSeries ℤ →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

lemma expand_congr {R : Type*} [CommRing R] (f : PowerSeries R) {m m' : ℕ} (h : m ≠ 0)
    (h' : m' ≠ 0) (e : m = m') : expand m h f = expand m' h' f := by
  subst e; rfl

lemma frob2 (f : PowerSeries (ZMod 2)) : f ^ 2 = expand 2 (by norm_num) f := by
  ext n
  rw [pow_two, coeff_mul_eq_coeff_trunc_mul_trunc f f (Nat.lt_succ_self n), ← Polynomial.coe_mul,
    Polynomial.coeff_coe, ← pow_two, ← Polynomial.map_frobenius_expand 2, ZMod.frobenius_zmod,
    Polynomial.map_id, Polynomial.coeff_expand (by norm_num), coeff_expand]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl

lemma frob_pow (f : PowerSeries (ZMod 2)) (k : ℕ) :
    f ^ (2 ^ k) = expand (2 ^ k) (pow_ne_zero _ two_ne_zero) f := by
  induction k with
  | zero =>
    show f ^ 1 = expand 1 _ f
    rw [pow_one, expand_one_apply]
  | succ k ih =>
    rw [show f ^ (2 ^ (k + 1)) = (f ^ (2 ^ k)) ^ 2 by rw [← pow_mul, ← pow_succ], ih, frob2,
      ← expand_mul]
    exact expand_congr _ _ _ (by ring)

-- Euler product coefficients over `ZMod 2` (adapted from upstream
-- `reductions/CongruentNumber.Tunnell_even.R1.lean`, lemmas `coeff_union_range`, `euler_coeff`).
lemma coeff_union_range2 {m d : ℕ} (hmd : m ≤ d) (s : Finset ℕ) :
    (∏ k ∈ Finset.range d ∪ s, (1 - (Polynomial.X : Polynomial (ZMod 2)) ^ (k + 1))).coeff m =
      (∏ k ∈ Finset.range d, (1 - (Polynomial.X : Polynomial (ZMod 2)) ^ (k + 1))).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.union_insert]
    by_cases h : k ∈ Finset.range d ∪ s
    · simpa [Finset.insert_eq_of_mem h] using ih
    · have hkm : ¬ k + 1 ≤ m := by
        have hkd : k ∉ Finset.range d := fun h' => h (Finset.mem_union_left _ h')
        simp only [Finset.mem_range, not_lt] at hkd
        omega
      rw [Finset.prod_insert h, mul_comm, mul_sub, mul_one, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X_pow', if_neg hkm, sub_zero, ih]

lemma euler_coeff2 {m d : ℕ} (hmd : m ≤ d) :
    (∏ k ∈ Finset.range d, (1 - (Polynomial.X : Polynomial (ZMod 2)) ^ (k + 1))).coeff m =
      (pentagonalSeries (ZMod 2)).coeff m := by
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) m)
  specialize ht (Finset.range d ∪ t) (Finset.subset_union_right)
  rw [← coeff_union_range2 hmd t, ← Polynomial.coeff_coe]
  convert ht using 2
  change Polynomial.coeToPowerSeries.ringHom
    (∏ k ∈ Finset.range d ∪ t, (1 - (Polynomial.X : Polynomial (ZMod 2)) ^ (k + 1))) = _
  rw [map_prod]
  simp

noncomputable def cS : PowerSeries (ZMod 2) := expand 24 (by norm_num) (pentagonalSeries (ZMod 2))
noncomputable def rho : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)
noncomputable def kap : PowerSeries (ZMod 2) := red Kser

lemma red_Vser : red Vser = cS := by
  ext n
  have hP : (Polynomial.map (Int.castRingHom (ZMod 2))
      (∏ k ∈ Finset.range (n + 1), (1 - Polynomial.X ^ (3 * (k + 1))) ^ 8 : Polynomial ℤ)) =
      Polynomial.expand (ZMod 2) 24
        (∏ k ∈ Finset.range (n + 1), (1 - Polynomial.X ^ (k + 1))) := by
    rw [Polynomial.map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h8 : ((1 : Polynomial (ZMod 2)) - Polynomial.X ^ (3 * (k + 1))) ^ 8 =
        1 - Polynomial.X ^ (24 * (k + 1)) := by
      have := sub_pow_char_pow (p := 2) (n := 3) (1 : Polynomial (ZMod 2))
        (Polynomial.X ^ (3 * (k + 1)))
      rw [show (2 : ℕ) ^ 3 = 8 by norm_num, one_pow, ← pow_mul] at this
      rw [this]; ring_nf
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, h8,
      map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
  rw [coeff_map, Vser, coeff_mk, ← Polynomial.coeff_map, hP, Polynomial.coeff_expand (by norm_num),
    cS, coeff_expand]
  split_ifs with h
  · exact euler_coeff2 (by omega)
  · rfl

lemma red_E4 : red E4ser = 1 := by
  ext n
  rw [coeff_map, E4ser, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e4Coeff]
  · have h240 : (240 : ZMod 2) = 0 := by decide
    simp [e4Coeff, hn.ne', h240]

lemma kap_mul_cS : kap * cS = 1 := by
  have h1 : red Kser = red Vser_inv := by
    rw [Kser, map_mul, map_expand, red_E4, map_one, one_mul]
  rw [kap, h1, ← red_Vser, ← map_mul, mul_comm, Vser_mul_inv, map_one]

lemma kap_eq : kap = expand 24 (by norm_num) rho := by
  have h : expand 24 (by norm_num) rho * cS = 1 := by
    rw [cS, ← map_mul, rho, OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2.prod_eq_one,
      map_one]
  calc kap = kap * (cS * expand 24 (by norm_num) rho) := by rw [mul_comm cS, h, mul_one]
    _ = expand 24 (by norm_num) rho := by rw [← mul_assoc, kap_mul_cS, one_mul]

lemma rho_pow_zero (j : ℕ) (hj : 1 ≤ j) : coeff j (rho ^ (24 * j)) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have e8 : rho ^ 8 = expand 8 (by norm_num) rho := by
      calc rho ^ 8 = rho ^ (2 ^ 3) := by norm_num
        _ = _ := frob_pow rho 3
        _ = _ := expand_congr _ _ _ (by norm_num)
    have h8 : rho ^ (24 * j) = expand 8 (by norm_num) (rho ^ (3 * j)) := by
      rw [show 24 * j = 8 * (3 * j) by ring, pow_mul, e8, ← map_pow]
    rw [h8, coeff_expand]
    split_ifs with h
    · obtain ⟨i, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ (by norm_num), show 3 * (8 * i) = 24 * i by ring]
      exact ih i (by omega) (by omega)
    · rfl

lemma lemZ (k : ℕ) (hk : 1 ≤ k) : coeff k (kap ^ k) = 0 := by
  rw [kap_eq, ← map_pow, coeff_expand]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact rho_pow_zero j (by omega)
  · rfl

lemma constL (N i a b : ℕ) (h : i + a = N + b) :
    coeff N (X ^ i * kap ^ a * cS ^ b) = if a = b then 1 else 0 := by
  rcases le_or_gt b a with hab | hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have e : kap ^ (b + c) * cS ^ b = kap ^ c := by
      rw [pow_add, mul_comm (kap ^ b), mul_assoc, ← mul_pow, kap_mul_cS, one_pow, mul_one]
    rw [mul_assoc, e, coeff_X_pow_mul', if_pos (by omega), show N - i = c by omega]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · rw [if_neg (by omega), lemZ _ hc]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have e : kap ^ a * cS ^ (a + c + 1) = cS ^ (c + 1) := by
      rw [show a + c + 1 = a + (c + 1) by ring, pow_add, ← mul_assoc, ← mul_pow, kap_mul_cS,
        one_pow, one_mul]
    rw [mul_assoc, e, coeff_X_pow_mul', if_neg (by omega), if_neg (by omega)]

noncomputable def alpha (ℓ j : ℕ) : ZMod 2 := ((faberA Kser ℓ j : ℤ) : ZMod 2)
noncomputable def Phi (ℓ : ℕ) : PowerSeries (ZMod 2) := red (faberSum Kser ℓ)

lemma Phi_eq (ℓ : ℕ) :
    Phi ℓ = ∑ j ∈ Finset.range (ℓ + 1), C (alpha ℓ j) * X ^ j * kap ^ (ℓ - j) := by
  simp [Phi, faberSum, alpha, kap, map_sum]

lemma Phi_low (ℓ i : ℕ) (hi : i ≤ ℓ) : coeff i (Phi ℓ) = if i = 0 then 1 else 0 := by
  rw [Phi, coeff_map, faberSum_coeff Kser Kser_coeff_zero ℓ i hi]
  split_ifs <;> simp

lemma Phi_sub_one (ℓ : ℕ) : X ^ (ℓ + 1) ∣ Phi ℓ - 1 := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, Phi_low ℓ m (by omega), coeff_one]
  split_ifs <;> simp

noncomputable def Uk (ℓ : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => coeff (ℓ * m) (X ^ (ℓ - 1) * kap)

lemma Phi_hecke (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    Phi ℓ = expand ℓ hℓ.ne_zero kap + X ^ (ℓ - 1) * Uk ℓ := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have h := congrArg red (Dser_eq_zero ℓ hℓ h5)
  rw [Dser, map_sub, map_add, map_mul, map_pow, map_X, map_zero, map_expand, sub_eq_zero] at h
  have hodd : Int.castRingHom (ZMod 2) (ℓ : ℤ) = 1 := by
    obtain ⟨k, hk⟩ := hℓ.odd_of_ne_two (by omega)
    rw [hk, eq_intCast]; push_cast
    rw [show (2 : ZMod 2) = 0 by decide]; ring
  have hU : red (Useries ℓ) = Uk ℓ := by
    ext m
    have e : X ^ (ℓ - 1) * kap = red (X ^ (ℓ - 1) * Kser) := by
      rw [map_mul, map_pow, map_X]; rfl
    rw [coeff_map, Useries, coeff_mk, Uk, coeff_mk, e, coeff_map, map_mul, hodd, one_mul]
  rw [hU] at h
  exact h.symm

lemma faber (ℓ j : ℕ) (hj : j ≤ ℓ) : alpha ℓ j = coeff j (cS ^ (ℓ - j)) := by
  have h1 : coeff ℓ (Phi ℓ * (X ^ (ℓ - j) * cS ^ (ℓ - j))) = coeff j (cS ^ (ℓ - j)) := by
    obtain ⟨R, hR⟩ := Phi_sub_one ℓ
    have e : Phi ℓ = 1 + X ^ (ℓ + 1) * R := by rw [← hR]; ring
    rw [e, add_mul, one_mul, map_add, coeff_X_pow_mul', if_pos (by omega),
      show ℓ - (ℓ - j) = j by omega, mul_assoc, coeff_X_pow_mul', if_neg (by omega), add_zero]
  have h2 : coeff ℓ (Phi ℓ * (X ^ (ℓ - j) * cS ^ (ℓ - j))) = alpha ℓ j := by
    rw [Phi_eq, Finset.sum_mul, map_sum, Finset.sum_eq_single j]
    · rw [show C (alpha ℓ j) * X ^ j * kap ^ (ℓ - j) * (X ^ (ℓ - j) * cS ^ (ℓ - j)) =
          C (alpha ℓ j) * (X ^ (j + (ℓ - j)) * kap ^ (ℓ - j) * cS ^ (ℓ - j)) by ring,
        coeff_C_mul, constL ℓ _ _ _ (by omega), if_pos rfl, mul_one]
    · intro b hb hbj
      have hb' := Finset.mem_range.mp hb
      rw [show C (alpha ℓ b) * X ^ b * kap ^ (ℓ - b) * (X ^ (ℓ - j) * cS ^ (ℓ - j)) =
          C (alpha ℓ b) * (X ^ (b + (ℓ - j)) * kap ^ (ℓ - b) * cS ^ (ℓ - j)) by ring,
        coeff_C_mul, constL ℓ _ _ _ (by omega), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [← h2, h1]

lemma cS_pow_coeff_dvd (t j : ℕ) (h : coeff j (cS ^ t) ≠ 0) : 24 ∣ j := by
  by_contra hj
  apply h
  rw [cS, ← map_pow, coeff_expand_of_not_dvd 24 _ _ hj]

lemma T_eval (d s : ℕ) (hd5 : d % 24 = 5) (hs11 : s % 24 = 11) (hd : 5 ≤ d) (hs : 11 ≤ s) :
    coeff (d + s) (Phi s * Phi d * (X ^ 16 * cS ^ 16)) =
      coeff (s - 11) (cS ^ 11) * coeff (d - 5) (cS ^ 5) := by
  have hexp : Phi s * Phi d * (X ^ 16 * cS ^ 16) = ∑ j ∈ Finset.range (s + 1),
      ∑ j' ∈ Finset.range (d + 1),
        C (alpha s j * alpha d j') * (X ^ (j + j' + 16) * kap ^ ((s - j) + (d - j')) * cS ^ 16) := by
    rw [Phi_eq s, Phi_eq d, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [map_mul]; ring
  calc coeff (d + s) (Phi s * Phi d * (X ^ 16 * cS ^ 16))
      = ∑ j ∈ Finset.range (s + 1), ∑ j' ∈ Finset.range (d + 1),
          (if (s - j) + (d - j') = 16 then alpha s j * alpha d j' else 0) := by
        rw [hexp, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j' hj' => ?_
        have := Finset.mem_range.mp hj
        have := Finset.mem_range.mp hj'
        rw [coeff_C_mul, constL (d + s) _ _ 16 (by omega)]
        split_ifs <;> simp
    _ = alpha s (s - 11) * alpha d (d - 5) := by
        rw [Finset.sum_eq_single (s - 11)]
        · rw [Finset.sum_eq_single (d - 5)]
          · rw [if_pos (by omega)]
          · intro b hb hne
            have := Finset.mem_range.mp hb
            rw [if_neg (by omega)]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro j hj hne
          have hj' := Finset.mem_range.mp hj
          refine Finset.sum_eq_zero fun j' hj'' => ?_
          have hj''' := Finset.mem_range.mp hj''
          split_ifs with h16
          · by_contra hne0
            have ha := left_ne_zero_of_mul hne0
            have hb := right_ne_zero_of_mul hne0
            rw [faber s j (by omega)] at ha
            rw [faber d j' (by omega)] at hb
            have := cS_pow_coeff_dvd _ _ ha
            have := cS_pow_coeff_dvd _ _ hb
            omega
          · rfl
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    _ = _ := by
        rw [faber s (s - 11) (by omega), faber d (d - 5) (by omega),
          show s - (s - 11) = 11 by omega, show d - (d - 5) = 5 by omega]

lemma T_split (d s : ℕ) (W : PowerSeries (ZMod 2)) :
    coeff (d + s) (Phi s * Phi d * W) =
      coeff (d + s) (Phi s * W) + coeff (d + s) (Phi d * W) - coeff (d + s) W := by
  obtain ⟨Rs, hs⟩ := Phi_sub_one s
  obtain ⟨Rd, hd⟩ := Phi_sub_one d
  have e : Phi s * Phi d * W =
      Phi s * W + Phi d * W - W + X ^ (s + 1 + (d + 1)) * (Rs * Rd * W) := by
    have e1 : Phi s * Phi d = Phi s + Phi d - 1 + (Phi s - 1) * (Phi d - 1) := by ring
    rw [e1, hs, hd, pow_add]; ring
  rw [e, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero, map_sub, map_add]

lemma cS_coeff_sq (t : ℕ) (h : coeff t cS ≠ 0) : ∃ w : ℕ, 0 < w ∧ t + 1 = w ^ 2 := by
  rw [cS, coeff_expand] at h
  split_ifs at h with hd
  · obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by norm_num)] at h
    have hm : m ∈ Set.range pentagonal := by
      by_contra hc; exact h (coeff_pentagonalSeries_eq_zero (ZMod 2) hc)
    obtain ⟨k, rfl⟩ := hm
    refine ⟨(6 * k - 1).natAbs, Int.natAbs_pos.mpr (by omega), ?_⟩
    have h2 := two_mul_natCast_pentagonal k
    zify
    rw [sq_abs]
    linear_combination 12 * h2
  · exact absurd rfl h

lemma C_coeff_sq (t : ℕ) (h : coeff t (X * cS) ≠ 0) : ∃ w : ℕ, 0 < w ∧ t = w ^ 2 := by
  rcases t with _ | t
  · simp at h
  · rw [coeff_succ_X_mul] at h
    exact cS_coeff_sq t h

lemma C_coeff_one (w : ℕ) (hw : w % 6 = 1 ∨ w % 6 = 5) : coeff (w ^ 2) (X * cS) = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 24 * (pentagonal k : ℤ) + 1 = (w : ℤ) ^ 2 := by
    rcases hw with h | h
    · refine ⟨-((w / 6 : ℕ) : ℤ), ?_⟩
      have h2 := two_mul_natCast_pentagonal (-((w / 6 : ℕ) : ℤ))
      have hw' : (w : ℤ) = 6 * ((w / 6 : ℕ) : ℤ) + 1 := by omega
      rw [hw']; linear_combination 12 * h2
    · refine ⟨((w / 6 : ℕ) : ℤ) + 1, ?_⟩
      have h2 := two_mul_natCast_pentagonal (((w / 6 : ℕ) : ℤ) + 1)
      have hw' : (w : ℤ) = 6 * ((w / 6 : ℕ) : ℤ) + 5 := by omega
      rw [hw']; linear_combination 12 * h2
  have hk' : w ^ 2 = 24 * pentagonal k + 1 := by exact_mod_cast hk.symm
  rw [hk', coeff_succ_X_mul, cS, coeff_expand_mul, coeff_pentagonalSeries_pentagonal]
  exact OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2.neg_one_two k

lemma W_coeff_sq (k : ℕ) (h : coeff k (X ^ 16 * cS ^ 16) ≠ 0) : ∃ w : ℕ, k = 16 * w ^ 2 := by
  have h16 : cS ^ 16 = expand 16 (by norm_num) cS := by
    calc cS ^ 16 = cS ^ (2 ^ 4) := by norm_num
      _ = _ := frob_pow cS 4
      _ = _ := expand_congr _ _ _ (by norm_num)
  rw [h16, coeff_X_pow_mul'] at h
  split_ifs at h with hk
  · rw [coeff_expand] at h
    split_ifs at h with hd
    · obtain ⟨t, ht⟩ := hd
      rw [ht, Nat.mul_div_cancel_left _ (by norm_num)] at h
      obtain ⟨w, _, hw⟩ := cS_coeff_sq t h
      exact ⟨w, by omega⟩
    · exact absurd rfl h
  · exact absurd rfl h

lemma kap_coeff_part (m : ℕ) (h : coeff m kap ≠ 0) :
    24 ∣ m ∧ Odd (Nat.partitionNumber (m / 24)) := by
  rw [kap_eq, coeff_expand] at h
  split_ifs at h with hd
  · refine ⟨hd, ?_⟩
    by_contra ho
    rw [Nat.not_odd_iff_even] at ho
    obtain ⟨r, hr⟩ := ho
    apply h
    rw [rho, coeff_mk, hr]
    push_cast
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · exact absurd rfl h

lemma kap_coeff_dvd (m : ℕ) (h : coeff m kap ≠ 0) : 24 ∣ m := (kap_coeff_part m h).1

lemma side (ℓ ℓ' : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hle : ℓ' ≤ 2 * ℓ) (hodd : ℓ' % 2 = 1)
    (hγ : coeff (ℓ + ℓ') (X ^ 16 * cS ^ 16) = 0)
    (hne : coeff (ℓ + ℓ') (Phi ℓ * (X ^ 16 * cS ^ 16)) ≠ 0) :
    ∃ n u : ℕ, Odd (Nat.partitionNumber n) ∧ 16 * u ^ 2 < ℓ' ∧
      24 * n = ℓ * (ℓ' - 16 * u ^ 2) + 1 := by
  rw [Phi_hecke ℓ hℓ h5, add_mul, map_add] at hne
  have hV : coeff (ℓ + ℓ') (expand ℓ hℓ.ne_zero kap * (X ^ 16 * cS ^ 16)) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_expand]
    split_ifs with hdv
    · obtain ⟨m, hm⟩ := hdv
      rw [hm, Nat.mul_div_cancel_left _ hℓ.pos]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have : p.2 = ℓ + ℓ' := by simp at hm; omega
        rw [this, hγ, mul_zero]
      · by_cases hk : coeff m kap = 0
        · rw [hk, zero_mul]
        · exfalso
          have h24 := Nat.le_of_dvd hmpos (kap_coeff_dvd m hk)
          have : ℓ * 24 ≤ ℓ * m := Nat.mul_le_mul_left _ h24
          omega
    · exact zero_mul _
  rw [hV, zero_add, mul_assoc, coeff_X_pow_mul', if_pos (by omega),
    show ℓ + ℓ' - (ℓ - 1) = ℓ' + 1 by omega, coeff_mul] at hne
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hU := left_ne_zero_of_mul hpne
  have hW := right_ne_zero_of_mul hpne
  obtain ⟨w, hw⟩ := W_coeff_sq p.2 hW
  rw [Uk, coeff_mk, coeff_X_pow_mul'] at hU
  split_ifs at hU with hle1
  · obtain ⟨hdvd, hpn⟩ := kap_coeff_part _ hU
    have hp1 : 1 ≤ p.1 := by
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · rw [h0, mul_zero] at hle1; omega
      · exact h0
    refine ⟨(ℓ * p.1 - (ℓ - 1)) / 24, w, hpn, by omega, ?_⟩
    rw [Nat.mul_div_cancel' hdvd]
    have hp1e : p.1 = (ℓ' - 16 * w ^ 2) + 1 := by omega
    rw [hp1e, Nat.mul_succ]
    omega
  · exact absurd rfl hU

lemma two_sq_unique (d u v u' v' : ℕ) (hd : d.Prime) (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u')
    (hv' : 0 < v') (h1 : 4 * u ^ 2 + v ^ 2 = d) (h2 : 4 * u' ^ 2 + v' ^ 2 = d)
    (hodd : d % 2 = 1) : u = u' ∧ v = v' := by
  have hp : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd.pos
  have hodd' : (d : ℤ) % 2 = 1 := by exact_mod_cast hodd
  zify at h1 h2 hu hv hu' hv'
  set p : ℤ := (d : ℤ) with hpdef
  set a : ℤ := (u : ℤ)
  set b : ℤ := (v : ℤ)
  set a' : ℤ := (u' : ℤ)
  set b' : ℤ := (v' : ℤ)
  have hAB : (4 * a * a' + b * b') * (4 * a * a' - b * b') = p * (4 * a ^ 2 - b' ^ 2) := by
    linear_combination (4 * a ^ 2) * h2 - b' ^ 2 * h1
  have hsq1 : (4 * a * a' + b * b') ^ 2 + (2 * a * b' - 2 * a' * b) ^ 2 = p ^ 2 := by
    linear_combination (4 * a' ^ 2 + b' ^ 2) * h1 + p * h2
  have hsq2 : (4 * a * a' - b * b') ^ 2 + (2 * a * b' + 2 * a' * b) ^ 2 = p ^ 2 := by
    linear_combination (4 * a' ^ 2 + b' ^ 2) * h1 + p * h2
  rcases hp.dvd_or_dvd ⟨_, hAB⟩ with hA | hB
  · obtain ⟨k, hk⟩ := hA
    have hApos : 0 < 4 * a * a' + b * b' := by positivity
    have hkpos : 0 < k := by
      by_contra hk0; push_neg at hk0; nlinarith
    have hk1 : k = 1 := by
      by_contra hne
      have h2k : 2 ≤ k := by omega
      have hA2 : (p * k) ^ 2 ≤ p ^ 2 := by
        rw [← hk]; nlinarith [sq_nonneg (2 * a * b' - 2 * a' * b)]
      have h4 : p ^ 2 * 4 ≤ p ^ 2 * k ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg p)
      have e2 : (p * k) ^ 2 = p ^ 2 * k ^ 2 := by ring
      nlinarith [pow_pos hdpos 2]
    rw [hk1, mul_one] at hk
    have hz : 2 * a * b' - 2 * a' * b = 0 := by
      have : (2 * a * b' - 2 * a' * b) ^ 2 = 0 := by rw [hk] at hsq1; linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have e : a * b' = a' * b := by linarith
    have huu : a ^ 2 * p = a' ^ 2 * p := by
      linear_combination (-(a ^ 2)) * h2 + a' ^ 2 * h1 + (a * b' + a' * b) * e
    have huu' : a ^ 2 = a' ^ 2 := mul_right_cancel₀ hdpos.ne' huu
    have haa : a = a' := by
      rcases mul_eq_zero.mp (show (a - a') * (a + a') = 0 by linear_combination huu') with h | h
      · linarith
      · linarith
    have hbb : b = b' := by
      rw [haa] at e
      exact (mul_left_cancel₀ (by linarith : a' ≠ 0) e).symm
    exact ⟨Int.natCast_inj.mp haa, Int.natCast_inj.mp hbb⟩
  · obtain ⟨k, hk⟩ := hB
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [mul_zero] at hk
      have hpos : 0 < 2 * a * b' + 2 * a' * b := by positivity
      have hsq : (2 * a * b' + 2 * a' * b) ^ 2 = p ^ 2 := by rw [hk] at hsq2; linarith
      have heq : 2 * a * b' + 2 * a' * b = p := by
        rcases mul_eq_zero.mp (show (2 * a * b' + 2 * a' * b - p) *
            (2 * a * b' + 2 * a' * b + p) = 0 by linear_combination hsq) with h | h
        · linarith
        · linarith
      have h2d : (2 : ℤ) ∣ p := ⟨a * b' + a' * b, by linarith⟩
      omega
    · have hk2 : 1 ≤ k ^ 2 := by
        have := pow_pos (abs_pos.mpr hk0) 2
        rw [sq_abs] at this
        omega
      have hpos : 0 < 2 * a * b' + 2 * a' * b := by positivity
      rw [hk] at hsq2
      nlinarith [mul_le_mul_of_nonneg_left hk2 (sq_nonneg p)]

lemma c5_one (d : ℕ) (hd : d.Prime) (h24 : d % 24 = 5) : coeff (d - 5) (cS ^ 5) = 1 := by
  haveI := Fact.mk hd
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := d) (by omega)
  obtain ⟨u, v, huv⟩ : ∃ u v : ℕ, 4 * u ^ 2 + v ^ 2 = d := by
    rcases Nat.even_or_odd a with ⟨r, hr⟩ | ha
    · exact ⟨r, b, by rw [← hab, hr]; ring⟩
    · rcases Nat.even_or_odd b with ⟨r, hr⟩ | hb
      · exact ⟨r, a, by rw [← hab, hr]; ring⟩
      · exfalso
        have h2 : Even (a ^ 2 + b ^ 2) := (ha.pow).add_odd hb.pow
        rw [hab] at h2
        obtain ⟨r, hr⟩ := h2
        omega
  have key : ∀ x y : Fin 24, (4 * x.val ^ 2 + y.val ^ 2) % 24 = 5 →
      (x.val % 6 = 1 ∨ x.val % 6 = 5) ∧ (y.val % 6 = 1 ∨ y.val % 6 = 5) := by decide
  have hmod : (4 * (u % 24) ^ 2 + (v % 24) ^ 2) % 24 = 5 := by
    rw [← h24, ← huv]; simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  obtain ⟨hu6, hv6⟩ := key ⟨u % 24, Nat.mod_lt _ (by norm_num)⟩
    ⟨v % 24, Nat.mod_lt _ (by norm_num)⟩ hmod
  simp only at hu6 hv6
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 6 ∣ 24)] at hu6 hv6
  have hu0 : 0 < u := by rcases hu6 with h | h <;> omega
  have hv0 : 0 < v := by rcases hv6 with h | h <;> omega
  have hC4 : (X * cS) ^ 4 = expand 4 (by norm_num) (X * cS) := by
    calc (X * cS) ^ 4 = (X * cS) ^ (2 ^ 2) := by norm_num
      _ = _ := frob_pow _ 2
      _ = _ := expand_congr _ _ _ (by norm_num)
  have e : coeff (d - 5) (cS ^ 5) = coeff d (expand 4 (by norm_num) (X * cS) * (X * cS)) := by
    rw [← hC4, ← pow_succ, mul_pow, coeff_X_pow_mul', if_pos (by omega)]
  rw [e, coeff_mul, Finset.sum_eq_single (4 * u ^ 2, v ^ 2)]
  · rw [coeff_expand_mul, C_coeff_one u hu6, C_coeff_one v hv6, one_mul]
  · intro p hp hne
    by_contra hz
    have h1 := left_ne_zero_of_mul hz
    have h2 := right_ne_zero_of_mul hz
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_expand] at h1
    split_ifs at h1 with h4
    · obtain ⟨t, ht⟩ := h4
      rw [ht, Nat.mul_div_cancel_left _ (by norm_num)] at h1
      obtain ⟨u', hu'0, hu'⟩ := C_coeff_sq _ h1
      obtain ⟨v', hv'0, hv'⟩ := C_coeff_sq _ h2
      have h3 : 4 * u' ^ 2 + v' ^ 2 = d := by rw [← hu', ← hv', ← ht]; exact hp'
      obtain ⟨rfl, rfl⟩ := two_sq_unique d u v u' v' hd hu0 hv0 hu'0 hv'0 huv h3 (by omega)
      apply hne
      ext
      · simp only; rw [ht, hu']
      · simp only; rw [hv']
    · exact h1 rfl
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr huv) h

theorem main_H2 : ∀ Y d s : ℕ, 5 < Y → d.Prime → s.Prime →
    Y ≤ d → d ≤ 2*Y → Y ≤ s → s ≤ 2*Y → d%24=5 → s%24=11 →
    coeff ((s-11)/24) ((pentagonalSeries (ZMod 2))^11) ≠ 0 →
    (∀ u : ℕ, d+s ≠ 16*u^2) →
    ∃ n u : ℕ, Odd (Nat.partitionNumber n) ∧
      ((16*u^2 < s ∧ 24*n = d*(s-16*u^2)+1) ∨ (16*u^2 < d ∧ 24*n = s*(d-16*u^2)+1)) := by
  intro Y d s hY hd hs hYd hdY hYs hsY hd24 hs24 hcoef hsq
  have hγ : coeff (d + s) (X ^ 16 * cS ^ 16) = 0 := by
    by_contra h
    obtain ⟨w, hw⟩ := W_coeff_sq _ h
    exact hsq w hw
  have hT := T_eval d s hd24 hs24 (by omega) (by omega)
  have h11 : coeff (s - 11) (cS ^ 11) = 1 := by
    rw [cS, ← map_pow, coeff_expand, if_pos (by omega)]
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact key _ hcoef
  rw [h11, c5_one d hd hd24, one_mul, T_split, hγ, sub_zero] at hT
  by_cases hA : coeff (d + s) (Phi d * (X ^ 16 * cS ^ 16)) = 0
  · rw [hA, add_zero] at hT
    have hne : coeff (s + d) (Phi s * (X ^ 16 * cS ^ 16)) ≠ 0 := by
      rw [add_comm, hT]; exact one_ne_zero
    obtain ⟨n, u, hn, h1, h2⟩ := side s d hs (by omega) (by omega) (by omega)
      (by rw [add_comm]; exact hγ) hne
    exact ⟨n, u, hn, Or.inr ⟨h1, h2⟩⟩
  · obtain ⟨n, u, hn, h1, h2⟩ := side d s hd (by omega) (by omega) (by omega) hγ hA
    exact ⟨n, u, hn, Or.inl ⟨h1, h2⟩⟩

end F2


end OMA.Q4

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2.H2 :=
  OMA.Q4.main_H2
