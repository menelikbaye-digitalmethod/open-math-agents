import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1
import Mathlib

-- Reduction DensityHypothesis.guth_maynard_zero_density.R1.H1.R1 of step DensityHypothesis.guth_maynard_zero_density.R1.H1
-- Credit: @jarrettbranch

/-!
# Ingham's zero-density estimate via zero detection

Zeros in a dyadic band are grouped into unit boxes. A logarithmic local count controls multiplicity.
A mollified Dirichlet polynomial detects one zero per occupied box: either a long Dirichlet polynomial is large
at the zero (Type I), or ζ·M_X has a large L¹ mass nearby on the critical line (Type II).
Type I zeros are counted by a discrete mean value theorem after Abel summation.
Type II zeros are counted with the fourth moment and the mean square of the mollifier (AM–GM in place of Hölder).
Choosing Y = T^{3/(4-2σ)} balances the two counts and gives Ingham's exponent 3(1-σ)/(2-σ).

The section "Divisor bounds" is copied from `work/afe/C1.lean` (itself copied from the merged proof
`proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean`; credit to its author). The helpers
`count_split`, `power_two_bounds` and the dyadic induction are adapted from
`reductions/DensityHypothesis.guth_maynard_zero_density.R1.lean`.
-/

open Complex

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1

open DensityHypothesis

/-- Local zero count with multiplicity in unit boxes (Riemann–von Mangoldt local form). -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ)
      ≤ A * Real.log (k+3)

/-- Upper bound for the fourth moment of ζ on the critical line (Ingham 1926). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤ C * T * Real.log T ^ 4

/-- Zero detection with the mollifier `M_X(s) = ∑_{n ≤ X} μ(n) n^{-s}`: at a zero with real part at least
`1/2 + η`, either a Dirichlet polynomial supported on `(X, Y^{1+η}]` with divisor-bounded coefficients (independent
of the zero) is large, or `ζ M_X` has large L¹ mass on the critical line near the zero. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
      1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
        C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖

/-- Discrete mean value theorem for Dirichlet polynomials at 1-separated points
(Montgomery–Vaughan / Gallagher). -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2

/-! ### Zero counting bookkeeping -/

/- the box `bx`: `σ ≤ re ≤ 1`, `a < im ≤ b`. -/
lemma bx_bdd (σ a b : ℝ) : Bornology.IsBounded ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ a b) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|σ| + 1 + (|a| + |b|), fun z hz => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e := Complex.norm_le_abs_re_add_abs_im z
  have e1 : |z.re| ≤ |σ| + 1 := abs_le.2 ⟨by linarith [neg_abs_le σ, abs_nonneg σ], by
    linarith [abs_nonneg σ]⟩
  have e2 : |z.im| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by
    linarith [le_abs_self b, abs_nonneg a]⟩
  linarith

lemma fin_supp {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  hS.finite_riemannZeta_zeros.subset fun z hz => ⟨hz.1, by
    by_contra hn; exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)⟩

lemma zc_mono {S S' : Set ℂ} (h : S ⊆ S') (hS' : Bornology.IsBounded S') : (Complex.zeroCountOn riemannZeta) S ≤ (Complex.zeroCountOn riemannZeta) S' := by
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ (fin_supp (hS'.subset h)), finsum_mem_eq_sum _ (fin_supp hS')]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨h hz.1, hz.2⟩

lemma exists_zero {S : Set ℂ} (h : (Complex.zeroCountOn riemannZeta) S ≠ 0) : ∃ ρ ∈ S, riemannZeta ρ = 0 := by
  by_contra hne
  push Not at hne
  exact h (Complex.zeroCountOn_eq_zero_of_forall_ne_zero hne)

/-- union bound over unit boxes. -/
lemma zc_le_boxes {S : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hS : Bornology.IsBounded S)
    (hSab : ∀ z ∈ S, a < z.im ∧ z.im ≤ b) :
    (Complex.zeroCountOn riemannZeta) S ≤ ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (Complex.zeroCountOn riemannZeta) (S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) := by
  set B : ℕ → Set ℂ := fun k => S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1} with hB
  set sp := Function.support (analyticOrderNatAt riemannZeta)
  set B' : ℕ → Set ℂ := fun k => B k ∩ sp with hB'
  have hcov : S ∩ sp ⊆ ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k := by
    intro z hz
    obtain ⟨h1, h2⟩ := hSab z hz.1
    have him : 0 < z.im := lt_of_le_of_lt ha h1
    have hc1 : 1 ≤ ⌈z.im⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 him).ne'
    have hcast : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) = (⌈z.im⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hlt : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) < z.im := by
      rw [hcast]; linarith [Nat.ceil_lt_add_one him.le]
    have hle : z.im ≤ ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; linarith [Nat.le_ceil z.im]
    refine Set.mem_iUnion₂.2 ⟨⌈z.im⌉₊ - 1, ?_, ⟨hz.1, hlt, hle⟩, hz.2⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · have : (⌊a⌋₊ : ℝ) < ⌈z.im⌉₊ := by linarith [Nat.floor_le ha, Nat.le_ceil z.im]
      have : ⌊a⌋₊ < ⌈z.im⌉₊ := by exact_mod_cast this
      omega
    · exact Nat.le_floor (by linarith)
  have hU : ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k ⊆ S :=
    Set.iUnion₂_subset fun k _ => fun z hz => hz.1.1
  have hdisj : ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint B' := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun z hzi hzj => ?_
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hzi.1.2.2, hzj.1.2.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hzj.1.2.2, hzi.1.2.1]
  calc (Complex.zeroCountOn riemannZeta) S = (Complex.zeroCountOn riemannZeta) (S ∩ sp) := (finsum_mem_inter_support _ _).symm
    _ ≤ (Complex.zeroCountOn riemannZeta) (⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k) :=
        zc_mono hcov (hS.subset hU)
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (Complex.zeroCountOn riemannZeta) (B' k) := by
      unfold Complex.zeroCountOn
      rw [finsum_mem_biUnion hdisj (Finset.finite_toSet _)
        (fun k _ => (fin_supp hS).subset fun z hz => ⟨hz.1.1, hz.2⟩), finsum_mem_coe_finset]
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (Complex.zeroCountOn riemannZeta) (B k) :=
      Finset.sum_congr rfl fun k _ => finsum_mem_inter_support _ _

lemma count_split (σ T : ℝ) (hT : 0 ≤ T) :
    zetaZeroCount σ (2 * T) = zetaZeroCount σ T + (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) := by
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let B := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)
  let C := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T}
  have hC : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hzT : z.im ≤ T
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hzT⟩
      · exact Or.inr ⟨hz.1, hz.2.1, lt_of_not_ge hzT, hz.2.2.2⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩
      · exact ⟨hz.1, hz.2.1, hT.trans_lt hz.2.2.1, hz.2.2.2⟩
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z ha hb =>
    (not_lt_of_ge ha.2.2.2) hb.2.2.1
  change (Complex.zeroCountOn riemannZeta) C = (Complex.zeroCountOn riemannZeta) A + (Complex.zeroCountOn riemannZeta) B
  unfold Complex.zeroCountOn
  rw [hC, finsum_mem_union' hAB (fin_supp (bx_bdd σ 0 T)) (fin_supp (bx_bdd σ T (2 * T)))]

lemma count_mono {σ τ T U : ℝ} (hσ : σ ≤ τ) (hT : T ≤ U) :
    zetaZeroCount τ T ≤ zetaZeroCount σ U :=
  zc_mono (S' := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ 0 U) (fun _ hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hT⟩)
    (bx_bdd σ 0 U)

/-! ### Elementary inequalities -/

lemma amgm4 {m a b : ℝ} (hm : 0 < m) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a * b ≤ m * (a ^ 4 / 4 + b ^ 2 / 2) + 1 / (4 * m ^ 3) := by
  have key : 4 * m ^ 3 * (a * b) ≤ m ^ 4 * a ^ 4 + 2 * m ^ 4 * b ^ 2 + 1 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (m * b - a)), sq_nonneg (m ^ 2 * a ^ 2 - 1)]
  rw [show m * (a ^ 4 / 4 + b ^ 2 / 2) + 1 / (4 * m ^ 3) =
    (m ^ 4 * a ^ 4 + 2 * m ^ 4 * b ^ 2 + 1) / (4 * m ^ 3) by field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma rpow_step {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ x ^ (-a) - (x + 1) ^ (-a) ∧ x ^ (-a) - (x + 1) ^ (-a) ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  refine ⟨sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)), ?_⟩
  set p := x ^ a
  set q := (x + 1) ^ a
  have hp1 : 1 ≤ p := Real.one_le_rpow hx ha0
  have hpq : p ≤ q := Real.rpow_le_rpow hx0.le (by linarith) ha0
  have hq : q / (x + 1) ≤ p / x := by
    have h := Real.rpow_le_rpow_of_nonpos hx0 (by linarith : x ≤ x + 1) (by linarith : a - 1 ≤ 0)
    rwa [Real.rpow_sub_one (by linarith), Real.rpow_sub_one hx0.ne'] at h
  rw [div_le_div_iff₀ (by linarith) hx0] at hq
  rw [Real.rpow_neg hx0.le, Real.rpow_neg (by linarith)]
  change p⁻¹ - q⁻¹ ≤ 1 / x
  rw [inv_sub_inv (by linarith) (by linarith), div_le_div_iff₀ (by positivity) hx0]
  nlinarith

lemma cs_w {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = w i * x i := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 = w i * x i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at this

lemma cs_two {a x P W Q : ℝ} (ha : 0 ≤ a) (hW : 0 ≤ W) (hQ : 0 ≤ Q) (h : P ^ 2 ≤ W * Q) :
    (a * x + P) ^ 2 ≤ (a + W) * (a * x ^ 2 + Q) := by
  rcases hW.eq_or_lt with hW0 | hW0
  · subst hW0
    have : P = 0 := by nlinarith [sq_nonneg P]
    subst this
    nlinarith [mul_nonneg ha hQ]
  · have h1 : 0 ≤ W * (Q + W * x ^ 2 - 2 * x * P) := by nlinarith [sq_nonneg (W * x - P)]
    have hk : 0 ≤ Q + W * x ^ 2 - 2 * x * P := (mul_nonneg_iff_of_pos_left hW0).1 h1
    nlinarith [mul_nonneg ha hk]

/-! ### Abel summation -/

lemma abel_id (g : ℕ → ℂ) (f : ℕ → ℝ) (N M : ℕ) (h : N ≤ M) :
    ∑ n ∈ Finset.Ioc N M, g n * (f n : ℂ) =
      (∑ n ∈ Finset.Ioc N M, g n) * (f M : ℂ) +
      ∑ i ∈ Finset.Ico N M, (∑ n ∈ Finset.Ioc N i, g n) * ((f i - f (i + 1) : ℝ) : ℂ) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ico_succ_top hM, ih]
    push_cast; ring

lemma telesc (f : ℕ → ℝ) (N M : ℕ) (h : N ≤ M) :
    f M + ∑ i ∈ Finset.Ico N M, (f i - f (i + 1)) = f N := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [Finset.sum_Ico_succ_top hM]; linarith

lemma abel_sq (g : ℕ → ℂ) (f : ℕ → ℝ) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hf0 : ∀ i, 1 ≤ i → 0 ≤ f i) (hf1 : ∀ i, 1 ≤ i → f i ≤ 1)
    (hst : ∀ i, 1 ≤ i → 0 ≤ f i - f (i + 1) ∧ f i - f (i + 1) ≤ 1 / i) :
    ‖∑ n ∈ Finset.Ioc N M, g n * (f n : ℂ)‖ ^ 2 ≤
      ‖∑ n ∈ Finset.Ioc N M, g n‖ ^ 2 +
        ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖∑ n ∈ Finset.Ioc N i, g n‖ ^ 2 := by
  have hM1 : 1 ≤ M := le_trans hN hNM
  have hi1 : ∀ i ∈ Finset.Ico N M, 1 ≤ i := fun i hi => le_trans hN (Finset.mem_Ico.1 hi).1
  set G : ℕ → ℂ := fun i => ∑ n ∈ Finset.Ioc N i, g n
  set Δ : ℕ → ℝ := fun i => f i - f (i + 1)
  rw [abel_id g f N M hNM]
  have h1 : ‖G M * (f M : ℂ) + ∑ i ∈ Finset.Ico N M, G i * (Δ i : ℂ)‖ ≤
      f M * ‖G M‖ + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i hi => ?_)))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 M hM1), mul_comm]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hst i (hi1 i hi)).1, mul_comm]
  have h2 := cs_two (x := ‖G M‖) (hf0 M hM1)
    (Finset.sum_nonneg fun i hi => (hst i (hi1 i hi)).1)
    (Finset.sum_nonneg fun i hi => mul_nonneg (hst i (hi1 i hi)).1 (sq_nonneg ‖G i‖))
    (cs_w (Finset.Ico N M) Δ (fun i => ‖G i‖) fun i hi => (hst i (hi1 i hi)).1)
  have htel := telesc f N M hNM
  have h3 : f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2 ≤
      ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖G i‖ ^ 2 := by
    refine add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)
    · nlinarith [hf1 M hM1, sq_nonneg ‖G M‖]
    · exact mul_le_mul_of_nonneg_right (hst i (hi1 i hi)).2 (sq_nonneg _)
  have h4 : 0 ≤ f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2 :=
    add_nonneg (mul_nonneg (hf0 M hM1) (sq_nonneg _))
      (Finset.sum_nonneg fun i hi => mul_nonneg (hst i (hi1 i hi)).1 (sq_nonneg _))
  have hfN := hf1 N hN
  have h5 : 0 ≤ f M * ‖G M‖ + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ :=
    add_nonneg (mul_nonneg (hf0 M hM1) (norm_nonneg _))
      (Finset.sum_nonneg fun i hi => mul_nonneg (hst i (hi1 i hi)).1 (norm_nonneg _))
  calc ‖G M * (f M : ℂ) + ∑ i ∈ Finset.Ico N M, G i * (Δ i : ℂ)‖ ^ 2
      ≤ (f M * ‖G M‖ + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (f M + ∑ i ∈ Finset.Ico N M, Δ i) *
        (f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2) := h2
    _ ≤ 1 * (f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ h4
        have : f M + ∑ i ∈ Finset.Ico N M, Δ i = f N := htel
        linarith
    _ ≤ _ := by rw [one_mul]; exact h3

/-! ### Dyadic decomposition -/

lemma sum_Ioc_split (h : ℕ → ℂ) (N : ℕ → ℕ) (hN : Monotone N) (J : ℕ) :
    ∑ n ∈ Finset.Ioc (N 0) (N J), h n = ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive _ (hN (Nat.zero_le _)) (hN (Nat.le_succ _))]

lemma dyadic_split (h : ℕ → ℂ) {X Z : ℕ} (hX : 1 ≤ X) (hXZ : X ≤ Z) :
    ‖∑ n ∈ Finset.Ioc X Z, h n‖ ^ 2 ≤ ((Nat.log 2 Z + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (Nat.log 2 Z + 1),
        ‖∑ n ∈ Finset.Ioc (min (X * 2 ^ j) Z) (min (X * 2 ^ (j + 1)) Z), h n‖ ^ 2 := by
  set J := Nat.log 2 Z + 1
  set N : ℕ → ℕ := fun j => min (X * 2 ^ j) Z
  have hmono : Monotone N := fun i j hij =>
    min_le_min_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hij))
  have h0 : N 0 = X := by simp [N, hXZ]
  have hJ : N J = Z := by
    have h1 : Z < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) Z
    have h2 : 2 ^ J ≤ X * 2 ^ J := Nat.le_mul_of_pos_left _ hX
    simp only [N]; omega
  have hsplit := sum_Ioc_split h N hmono J
  rw [h0, hJ] at hsplit
  rw [hsplit]
  have hcard := sq_sum_le_card_mul_sum_sq (s := Finset.range J)
    (f := fun j => ‖∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n‖)
  rw [Finset.card_range] at hcard
  calc ‖∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n‖ ^ 2
      ≤ (∑ j ∈ Finset.range J, ‖∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := hcard


/-! ### Divisor bounds (copied from work/afe/C1.lean; see the module docstring for credit) -/


section Div
private abbrev divFn (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)

private lemma divFn_nonneg (n : ℕ) : 0 ≤ divFn n := Nat.cast_nonneg _

private lemma divFn_eq_card_divisors (n : ℕ) : divFn n = (n.divisors.card : ℝ) := by
  simp [divFn, ArithmeticFunction.sigma_apply]

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma sum_divFn_eq_double_sum {N : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, divFn n * f n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      divFn n * f n = ∑ a ∈ n.divisors, f n := by
    intro n _
    rw [divFn_eq_card_divisors, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨ha_dvd, hn0⟩⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ha_dvd) hnN
    have hb1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha1
    have hbN : n / a ≤ N / a := Nat.div_le_div_right hnN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨n₁, a₁⟩ hp₁ ⟨n₂, a₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨ha, hdiv⟩
    subst ha
    have hmul₁ : a₁ * (n₁ / a₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have hmul₂ : a₁ * (n₂ / a₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hmul₁, ← hmul₂, hdiv]
    subst hn
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hbN
        _ ≤ N := Nat.mul_div_le N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab1, habN⟩, ⟨dvd_mul_right a b, by omega⟩⟩
    · simp [Nat.mul_div_cancel_left b (by omega : 0 < a)]
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

private lemma sum_divFn_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n = ∑ n ∈ Finset.Icc 1 M, divFn n * 1 := by simp
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ _b ∈ Finset.Icc 1 (M / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum fun a _ => Nat.cast_div_le
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le M hM) (Nat.cast_nonneg M)

private lemma divFn_mul_le (m n : ℕ) : divFn (m * n) ≤ divFn m * divFn n := by
  rw [divFn_eq_card_divisors, divFn_eq_card_divisors, divFn_eq_card_divisors, Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

private lemma sum_divFn_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n / (n : ℝ) ≤ (Real.log M + 1) ^ 2 := by
  have hlogM : 0 ≤ Real.log (M : ℝ) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hM); linarith
  have h := sum_divFn_eq_double_sum (N := M) (fun n => 1 / (n : ℝ))
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, divFn n * (1 / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, h]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), 1 / ((a * b : ℕ) : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), 1 / (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        push_cast; rw [one_div_mul_one_div]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * (Real.log M + 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 := (Finset.mem_Icc.mp ha)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hMa : 1 ≤ M / a := (Nat.one_le_div_iff (by omega)).2 ha1.2
        refine (harmonic_Icc_le _ hMa).trans ?_
        have : Real.log ((M / a : ℕ) : ℝ) ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < M / a))
            (by exact_mod_cast Nat.div_le_self M a)
        linarith
    _ = (∑ a ∈ Finset.Icc 1 M, 1 / (a : ℝ)) * (Real.log M + 1) := by rw [Finset.sum_mul]
    _ ≤ (Real.log M + 1) * (Real.log M + 1) :=
        mul_le_mul_of_nonneg_right (harmonic_Icc_le M hM) hlogM
    _ = (Real.log M + 1) ^ 2 := by ring

/-- `Σ_{n ≤ M} d(n)² ≤ M (log M + 1)³`. -/
private lemma sum_divFn_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 ≤ (M : ℝ) * (Real.log M + 1) ^ 3 := by
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h := sum_divFn_eq_double_sum (N := M) (fun n => divFn n)
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 = ∑ n ∈ Finset.Icc 1 M, divFn n * divFn n := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, h]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), divFn (a * b)
      ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), divFn a * divFn b :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => divFn_mul_le a b
    _ = ∑ a ∈ Finset.Icc 1 M, divFn a * ∑ b ∈ Finset.Icc 1 (M / a), divFn b := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 M, divFn a * ((M : ℝ) / a * (Real.log M + 1)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 := Finset.mem_Icc.mp ha
        apply mul_le_mul_of_nonneg_left _ (divFn_nonneg a)
        have hMa : 1 ≤ M / a := (Nat.one_le_div_iff (by omega)).2 ha1.2
        refine (sum_divFn_le hMa).trans ?_
        have h1 : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / a := Nat.cast_div_le
        have h2 : Real.log ((M / a : ℕ) : ℝ) ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < M / a))
            (by exact_mod_cast Nat.div_le_self M a)
        have h3 : 0 ≤ Real.log ((M / a : ℕ) : ℝ) + 1 := by
          have := Real.log_nonneg (show (1:ℝ) ≤ ((M / a : ℕ):ℝ) by exact_mod_cast hMa); linarith
        calc ((M / a : ℕ) : ℝ) * (Real.log ((M / a : ℕ) : ℝ) + 1)
            ≤ (M : ℝ) / a * (Real.log ((M / a : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 h3
          _ ≤ (M : ℝ) / a * (Real.log M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (M : ℝ) * (Real.log M + 1) * ∑ a ∈ Finset.Icc 1 M, divFn a / a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log M + 1) * (Real.log M + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divFn_div_le hM) (by positivity)
    _ = (M : ℝ) * (Real.log M + 1) ^ 3 := by ring

/- ### Section 5: Mean value bound for Dirichlet polynomials with interval cut-offs -/
end Div

/-! ### Mean values -/

/- `MV`: the property in `H4` for a fixed constant. -/
lemma MV_fam {C : ℝ} (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C) (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (hT : 1 ≤ T) (S : Finset ℕ)
    (γ : ℕ → ℝ) (hγ : ∀ k ∈ S, T₀ ≤ γ k ∧ γ k ≤ T₀ + T)
    (hsep : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → 1 ≤ |γ k - γ k'|) :
    ∑ k ∈ S, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * γ k))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  classical
  have hinj : Set.InjOn γ S := fun k hk k' hk' he => by
    by_contra hne
    have := hsep k hk k' hk' hne
    rw [he, sub_self, abs_zero] at this
    linarith
  have h := hC N b T₀ T (S.image γ) hT (by
      intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx; exact hγ k hk) (by
      intro x hx y hy hxy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
      exact hsep k hk k' hk' (fun h => hxy (h ▸ rfl)))
  rwa [Finset.sum_image hinj] at h

lemma cpow_split (n : ℕ) (hn : 1 ≤ n) (ρ : ℂ) (σ : ℝ) :
    (n : ℂ) ^ (-ρ) = (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(Complex.I * ρ.im)) *
      (((n : ℝ) ^ (-(ρ.re - σ)) : ℝ) : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, ← cpow_add _ _ hn0,
    ← cpow_add _ _ hn0]
  congr 1
  conv_lhs => rw [← Complex.re_add_im ρ]
  push_cast; ring

lemma typeI_block {C : ℝ} (hC0 : 0 < C) (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C) (c : ℕ → ℂ) (σ : ℝ) (S : Finset ℕ)
    (ρ : ℕ → ℂ) (T₀ T : ℝ) (hT : 1 ≤ T) (hγ : ∀ k ∈ S, T₀ ≤ (ρ k).im ∧ (ρ k).im ≤ T₀ + T)
    (hsep : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → 1 ≤ |(ρ k).im - (ρ k').im|)
    (hβ : ∀ k ∈ S, σ ≤ (ρ k).re ∧ (ρ k).re ≤ σ + 1)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M ≤ 2 * N) :
    ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2 ≤
      2 * (C * (T + 2 * N) * Real.log (2 * N + 2) *
        ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) := by
  set Q := ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2
  set B := C * (T + 2 * N) * Real.log (2 * N + 2) * Q
  set g : ℕ → ℕ → ℂ := fun k n => c n * (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(Complex.I * (ρ k).im))
  set G : ℕ → ℕ → ℂ := fun k i => ∑ n ∈ Finset.Ioc N i, g k n
  have hab : ∀ k ∈ S, ‖∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2 ≤
      ‖G k M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖G k i‖ ^ 2 := by
    intro k hk
    obtain ⟨hb1, hb2⟩ := hβ k hk
    set f : ℕ → ℝ := fun n => (n : ℝ) ^ (-((ρ k).re - σ))
    have heq : ∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k) =
        ∑ n ∈ Finset.Ioc N M, g k n * (f n : ℂ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.1 hn).1; omega
      rw [cpow_split n hn1 (ρ k) σ]; simp only [g, f]; ring
    rw [heq]
    refine abel_sq (g k) f hN hNM (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun i hi => Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hi) (by linarith))
      (fun i hi => ?_)
    have := rpow_step (a := (ρ k).re - σ) (by linarith) (by linarith) (x := (i : ℝ))
      (by exact_mod_cast hi)
    simp only [f]; push_cast; exact this
  have hlogN : 0 ≤ Real.log (2 * (N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := by
    have : (0:ℝ) ≤ T + 2 * N := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0.le this) hlogN) hQ0
  have hmv : ∀ i, N ≤ i → i ≤ M → ∑ k ∈ S, ‖G k i‖ ^ 2 ≤ B := by
    intro i hNi hiM
    set b : ℕ → ℂ := fun n => if N < n then c n * (n : ℂ) ^ (-(σ : ℂ)) else 0
    have hG : ∀ k, G k i = ∑ n ∈ Finset.Icc 1 i, b n * (n : ℂ) ^ (-(Complex.I * (ρ k).im)) := by
      intro k
      have e1 : G k i = ∑ n ∈ Finset.Ioc N i, b n * (n : ℂ) ^ (-(Complex.I * (ρ k).im)) :=
        Finset.sum_congr rfl fun n hn => by simp only [b, g, if_pos (Finset.mem_Ioc.1 hn).1]
      rw [e1]
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
      · intro n hn hn'
        have : ¬ N < n := by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn hn'; omega
        simp only [b, if_neg this, zero_mul]
    have hmv0 := MV_fam hC i b T₀ T hT S (fun k => (ρ k).im) hγ hsep
    have hbsum : ∑ n ∈ Finset.Icc 1 i, ‖b n‖ ^ 2 ≤ Q := by
      calc ∑ n ∈ Finset.Icc 1 i, ‖b n‖ ^ 2 = ∑ n ∈ Finset.Ioc N i, ‖b n‖ ^ 2 := by
            symm; apply Finset.sum_subset
            · intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
            · intro n hn hn'
              have : ¬ N < n := by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn hn'; omega
              simp only [b, if_neg this, norm_zero]; norm_num
        _ = ∑ n ∈ Finset.Ioc N i, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 :=
            Finset.sum_congr rfl fun n hn => by simp only [b, if_pos (Finset.mem_Ioc.1 hn).1]
        _ ≤ Q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hiM)
            (fun _ _ _ => sq_nonneg _)
    have hi2 : (i : ℝ) ≤ 2 * N := by exact_mod_cast (le_trans hiM hM)
    have hlog : Real.log (i + 2) ≤ Real.log (2 * N + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log ((i : ℝ) + 2) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
    calc ∑ k ∈ S, ‖G k i‖ ^ 2 = ∑ k ∈ S,
          ‖∑ n ∈ Finset.Icc 1 i, b n * (n : ℂ) ^ (-(Complex.I * (ρ k).im))‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [hG k]
      _ ≤ C * (T + i) * Real.log (i + 2) * ∑ n ∈ Finset.Icc 1 i, ‖b n‖ ^ 2 := hmv0
      _ ≤ B := by
          have hT0 : (0:ℝ) ≤ T + i := by positivity
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0.le) hlog hlog0
            (by positivity)) hbsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (by positivity) hlogN)
  have hsumi : ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) ≤ 1 := by
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have h1 : ∀ i ∈ Finset.Ico N M, (1 / (i : ℝ)) ≤ 1 / N := fun i hi =>
      one_div_le_one_div_of_le hN0 (by exact_mod_cast (Finset.mem_Ico.1 hi).1)
    calc _ ≤ ∑ i ∈ Finset.Ico N M, (1 / (N : ℝ)) := Finset.sum_le_sum h1
      _ = ((M - N : ℕ) : ℝ) * (1 / (N : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / (N : ℝ)) := by
          gcongr; exact_mod_cast (by omega : M - N ≤ N)
      _ = 1 := by field_simp
  calc ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2
      ≤ ∑ k ∈ S, (‖G k M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖G k i‖ ^ 2) :=
        Finset.sum_le_sum hab
    _ = ∑ k ∈ S, ‖G k M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ∑ k ∈ S, ‖G k i‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ B + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * B :=
        add_le_add (hmv M hNM le_rfl) (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hmv i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2.le)
            (by positivity))
    _ = B + (∑ i ∈ Finset.Ico N M, (1 / (i : ℝ))) * B := by rw [Finset.sum_mul]
    _ ≤ B + 1 * B := by gcongr
    _ = 2 * B := by ring

lemma blockQ {C₃ σ : ℝ} (hσ : 0 ≤ σ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ C₃ * divFn n)
    {N M : ℕ} (hN : 1 ≤ N) (hM : M ≤ 2 * N) :
    ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 ≤
      C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 *
        (((2 * N : ℕ) : ℝ) * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ 3) := by
  have h2N : 1 ≤ 2 * N := by omega
  calc ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2
      ≤ ∑ n ∈ Finset.Ioc N M, C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 * divFn n ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : N < n := (Finset.mem_Ioc.1 hn).1
        have hnpos : 0 < n := by omega
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
        have e : (-(σ : ℂ)).re = -σ := by simp
        rw [e]
        have h1 : (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN) (by exact_mod_cast hn1.le)
            (by linarith)
        have h2 : ‖c n‖ ≤ C₃ * divFn n := hc n
        have h3 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        calc (‖c n‖ * (n : ℝ) ^ (-σ)) ^ 2 ≤ (C₃ * divFn n * (N : ℝ) ^ (-σ)) ^ 2 := by
              apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) h3)
              exact mul_le_mul h2 h1 h3 (le_trans (norm_nonneg _) h2)
          _ = _ := by ring
    _ = C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 * ∑ n ∈ Finset.Ioc N M, divFn n ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 * ∑ n ∈ Finset.Icc 1 (2 * N), divFn n ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => sq_nonneg _)
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (sum_divFn_sq_le h2N) (by positivity)

lemma sep_aux {γ : ℕ → ℝ} {k k' : ℕ} (hk : (k : ℝ) < γ k ∧ γ k ≤ k + 1)
    (hk' : (k' : ℝ) < γ k' ∧ γ k' ≤ k' + 1) (hne : k ≠ k') (hpar : k % 2 = k' % 2) :
    1 ≤ |γ k - γ k'| := by
  rcases (by omega : k + 2 ≤ k' ∨ k' + 2 ≤ k) with h | h
  · have : (k : ℝ) + 2 ≤ k' := by exact_mod_cast h
    rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
  · have : (k' : ℝ) + 2 ≤ k := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

lemma typeI_total {C₄ C₃ σ T : ℝ} (hC0 : 0 < C₄) (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C₄) (hC3 : 0 < C₃) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ C₃ * divFn n) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hT : 1 ≤ T) (S : Finset ℕ)
    (ρ : ℕ → ℂ)
    (hγ : ∀ k ∈ S, T ≤ (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧ (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1)
    (hβ : ∀ k ∈ S, σ ≤ (ρ k).re ∧ (ρ k).re ≤ σ + 1) {X Z : ℕ} (hX : 1 ≤ X) (hXZ : X ≤ Z) :
    ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc X Z, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2 ≤
      ((Nat.log 2 Z + 1 : ℕ) : ℝ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (Real.log (2 * Z + 2) + 1) ^ 4 *
        (2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ))) := by
  set J := Nat.log 2 Z + 1
  set L := Real.log (2 * Z + 2) + 1
  set R := 4 * C₄ * C₃ ^ 2 * L ^ 4 * (2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ))
  set F : ℕ → ℕ → ℂ := fun j k =>
    ∑ n ∈ Finset.Ioc (min (X * 2 ^ j) Z) (min (X * 2 ^ (j + 1)) Z), c n * (n : ℂ) ^ (-ρ k)
  have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast le_trans hX hXZ
  have hblock : ∀ j, ∑ k ∈ S, ‖F j k‖ ^ 2 ≤ R := by
    intro j
    set N := min (X * 2 ^ j) Z with hNdef
    set M := min (X * 2 ^ (j + 1)) Z with hMdef
    have hXN : X ≤ N := le_min (Nat.le_mul_of_pos_right _ (by positivity)) hXZ
    have hN1 : 1 ≤ N := le_trans hX hXN
    have hNZ : N ≤ Z := min_le_right _ _
    have hNM : N ≤ M := min_le_min_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
    have hM2 : M ≤ 2 * N := by
      have e : X * 2 ^ (j + 1) = 2 * (X * 2 ^ j) := by ring
      rw [hMdef, hNdef, e]; omega
    have hpart : ∀ (q : ℕ → Prop) [DecidablePred q], (∀ k k', q k → q k' → k % 2 = k' % 2) →
        ∑ k ∈ S.filter q, ‖F j k‖ ^ 2 ≤ 2 * (C₄ * (T + 2 * N) * Real.log (2 * N + 2) *
          ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) := by
      intro q _ hq
      refine typeI_block hC0 hC c σ (S.filter q) ρ T T hT (fun k hk => ?_)
        (fun k hk k' hk' hne => ?_) (fun k hk => hβ k (Finset.mem_filter.1 hk).1) hN1 hNM hM2
      · obtain ⟨h1, h2, -, -⟩ := hγ k (Finset.mem_filter.1 hk).1; constructor <;> linarith
      · rw [Finset.mem_filter] at hk hk'
        obtain ⟨-, -, a1, a2⟩ := hγ k hk.1
        obtain ⟨-, -, b1, b2⟩ := hγ k' hk'.1
        exact sep_aux (γ := fun k => (ρ k).im) ⟨a1, a2⟩ ⟨b1, b2⟩ hne (hq k k' hk.2 hk'.2)
    have h0 := hpart (fun k => k % 2 = 0) (fun k k' h h' => by omega)
    have h1 := hpart (fun k => ¬ k % 2 = 0) (fun k k' h h' => by omega)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k % 2 = 0)]
    have hQ := blockQ (σ := σ) (by linarith) c hc hN1 hM2
    set Q := ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2
    suffices hs : 2 * (C₄ * (T + 2 * N) * Real.log (2 * N + 2) * Q) ≤ R / 2 by linarith
    push_cast at hQ
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
    have hXN' : (X:ℝ) ≤ N := by exact_mod_cast hXN
    have hNZ' : (N:ℝ) ≤ Z := by exact_mod_cast hNZ
    have hX0 : (0:ℝ) < X := by exact_mod_cast hX
    set u := (N : ℝ) ^ (-σ)
    have e0 : u ^ 2 = (N : ℝ) ^ (-2 * σ) := by
      rw [show (-2 * σ) = (-σ) * 2 by ring, Real.rpow_mul hN0.le, Real.rpow_two]
    have e1 : u ^ 2 * N = (N : ℝ) ^ (1 - 2 * σ) := by
      rw [e0, ← Real.rpow_add_one hN0.ne']; congr 1; ring
    have e2 : (N : ℝ) ^ (1 - 2 * σ) * N = (N : ℝ) ^ (2 - 2 * σ) := by
      rw [← Real.rpow_add_one hN0.ne']; congr 1; ring
    have i1 : (N : ℝ) ^ (1 - 2 * σ) ≤ (X : ℝ) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos hX0 hXN' (by linarith)
    have i2 : (N : ℝ) ^ (2 - 2 * σ) ≤ (Z : ℝ) ^ (2 - 2 * σ) :=
      Real.rpow_le_rpow hN0.le hNZ' (by linarith)
    have hA : (T + 2 * N) * (u ^ 2 * (2 * N)) ≤
        2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ) := by
      calc (T + 2 * N) * (u ^ 2 * (2 * N)) = 2 * T * (u ^ 2 * N) + 4 * ((u ^ 2 * N) * N) := by
            ring
        _ = 2 * T * (N : ℝ) ^ (1 - 2 * σ) + 4 * (N : ℝ) ^ (2 - 2 * σ) := by rw [e1, e2]
        _ ≤ _ := by gcongr
    have hlog1 : Real.log (2 * N + 2) ≤ L := by
      have : Real.log (2 * (N:ℝ) + 2) ≤ Real.log (2 * Z + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      simp only [L]; linarith
    have hlog2 : Real.log (2 * N) + 1 ≤ L := by
      have : Real.log (2 * (N:ℝ)) ≤ Real.log (2 * Z + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      simp only [L]; linarith
    have hN1' : (1:ℝ) ≤ N := by exact_mod_cast hN1
    have hlog2' : 0 ≤ Real.log (2 * (N:ℝ)) + 1 := by
      have : 0 ≤ Real.log (2 * (N:ℝ)) := Real.log_nonneg (by linarith)
      linarith
    have hlog0 : 0 ≤ Real.log (2 * (N:ℝ) + 2) := Real.log_nonneg (by linarith)
    have hQ' : Q ≤ C₃ ^ 2 * u ^ 2 * ((2 * N) * L ^ 3) := by
      refine hQ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlog2' hlog2 3) (by positivity)) (by positivity))
    have hT2 : (0:ℝ) ≤ T + 2 * N := by positivity
    calc 2 * (C₄ * (T + 2 * N) * Real.log (2 * N + 2) * Q)
        ≤ 2 * (C₄ * (T + 2 * N) * L * (C₃ ^ 2 * u ^ 2 * ((2 * N) * L ^ 3))) := by
          have hL0 : 0 ≤ L := le_trans hlog0 hlog1
          have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hlog1 (mul_nonneg hC0.le hT2)) hQ' hQ0
            (mul_nonneg (mul_nonneg hC0.le hT2) hL0)) (by norm_num)
      _ = 2 * C₄ * C₃ ^ 2 * L ^ 4 * ((T + 2 * N) * (u ^ 2 * (2 * N))) := by ring
      _ ≤ 2 * C₄ * C₃ ^ 2 * L ^ 4 *
          (2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ)) := by
          gcongr
      _ = R / 2 := by simp only [R]; ring
  calc ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc X Z, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2
      ≤ ∑ k ∈ S, (J : ℝ) * ∑ j ∈ Finset.range J, ‖F j k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => dyadic_split (fun n => c n * (n : ℂ) ^ (-ρ k)) hX hXZ
    _ = (J : ℝ) * ∑ j ∈ Finset.range J, ∑ k ∈ S, ‖F j k‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (J : ℝ) * ∑ j ∈ Finset.range J, R := by
        gcongr with j; exact hblock j
    _ = (J : ℝ) ^ 2 * R := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma cont_dir (b : ℕ → ℂ) (N : ℕ) (s : ℝ → ℂ) (hs : Continuous s) :
    Continuous fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (s t) :=
  continuous_finsetSum _ fun n hn => continuous_const.mul (hs.const_cpow (Or.inl (by
    have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0))))

lemma nat_sep {m m' : ℕ} (h : m ≠ m') (u : ℝ) : 1 ≤ |(u + m) - (u + m')| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
    rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

lemma cont_mv {C : ℝ} (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C) (b : ℕ → ℂ) (N K : ℕ) (hK : 1 ≤ K) :
    ∫ t in (0 : ℝ)..K, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2 ≤
      C * (K + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  set h : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2
  have hc : Continuous h := ((cont_dir b N _ (by fun_prop)).norm).pow 2
  set Bd := C * (K + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2
  have h1 : ∫ t in (0 : ℝ)..K, h t = ∑ m ∈ Finset.range K, ∫ u in (0:ℝ)..1, h (u + m) := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m : ℝ)) (n := K)
      (f := h) (μ := MeasureTheory.volume) (fun k _ => hc.intervalIntegrable _ _)
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_comp_add_right h (m : ℝ), zero_add, add_comm (1:ℝ)]
  have hcm : ∀ m : ℕ, Continuous fun u : ℝ => h (u + m) := fun m =>
    hc.comp (continuous_id.add continuous_const)
  have h2 : ∑ m ∈ Finset.range K, ∫ u in (0:ℝ)..1, h (u + m) =
      ∫ u in (0:ℝ)..1, ∑ m ∈ Finset.range K, h (u + m) :=
    (intervalIntegral.integral_finsetSum fun m _ => (hcm m).intervalIntegrable _ _).symm
  rw [h1, h2]
  calc ∫ u in (0:ℝ)..1, ∑ m ∈ Finset.range K, h (u + m) ≤ ∫ u in (0:ℝ)..1, Bd := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
          fun u hu => ?_
        · exact (continuous_finsetSum _ fun m _ => hcm m).intervalIntegrable _ _
        · refine MV_fam hC N b 0 K (by exact_mod_cast hK) (Finset.range K) (fun m => u + m)
            (fun m hm => ?_) (fun m _ m' _ hne => nat_sep hne u)
          have : (m : ℝ) + 1 ≤ K := by exact_mod_cast (Finset.mem_range.1 hm)
          constructor <;> linarith [hu.1, hu.2, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    _ = Bd := by simp

lemma adj (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ t in c + k..c + k + 1, g t = ∫ t in c..c + n, g t := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => c + k) (n := n)
    (f := g) (μ := MeasureTheory.volume) (fun k _ => hg.intervalIntegrable _ _)
  simpa [add_assoc] using this

lemma window_cover {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (c : ℝ) (n m : ℕ) :
    ∑ i ∈ Finset.range n, ∫ t in c + i..c + i + m, g t ≤ m * ∫ t in c..c + m + n, g t := by
  have h1 : ∀ i : ℕ, ∫ t in c + i..c + i + m, g t =
      ∑ j ∈ Finset.range m, ∫ t in (c + j) + i..(c + j) + i + 1, g t := by
    intro i
    rw [← adj g hg (c + i) m]
    refine Finset.sum_congr rfl fun j _ => by ring_nf
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, ∫ t in c + j + i..c + j + i + 1, g t
      = ∑ j ∈ Finset.range m, ∫ t in c + j..c + j + n, g t :=
        Finset.sum_congr rfl fun j _ => adj g hg (c + j) n
    _ ≤ ∑ j ∈ Finset.range m, ∫ t in c..c + m + n, g t := by
        refine Finset.sum_le_sum fun j hj => ?_
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
        exact intervalIntegral.integral_mono_interval
          (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
          (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by linarith)
          (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    _ = m * ∫ t in c..c + m + n, g t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma typeII_count {C₃ W m : ℝ} (hC3 : 0 < C₃) (hW : 0 ≤ W) (hm : 0 < m) {g h : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hh : Continuous h)
    (hamgm : ∀ t, h t ≤ m * g t + 1 / (4 * m ^ 3))
    (S : Finset ℕ) (γ : ℕ → ℝ) (L₁ : ℝ) (L : ℕ) (hL : L₁ ≤ L) (hm3 : 2 * C₃ * W * L₁ ≤ m ^ 3)
    (K0 n : ℕ) (hS : ∀ k ∈ S, K0 ≤ k ∧ k < K0 + n)
    (hγ : ∀ k ∈ S, (k : ℝ) < γ k ∧ γ k ≤ k + 1 ∧ 0 ≤ Real.log (γ k) ∧ Real.log (γ k) ≤ L₁)
    (hdet : ∀ k ∈ S,
      1 / 2 ≤ C₃ * W * ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t) :
    (S.card : ℝ) ≤ 4 * C₃ * W * m * (((2 * L + 1 : ℕ) : ℝ) *
      ∫ t in ((K0 : ℝ) - L)..((K0 : ℝ) - L + ((2 * L + 1 : ℕ) : ℝ) + n), g t) := by
  set m' : ℕ := 2 * L + 1 with hm'
  have hm'c : (m' : ℝ) = 2 * L + 1 := by simp [m']
  set f : ℕ → ℝ := fun k => ∫ t in ((k : ℝ) - L)..((k : ℝ) - L + m'), g t
  have hf0 : ∀ k, 0 ≤ f k := fun k => intervalIntegral.integral_nonneg
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun t _ => hg0 t)
  have hCW : 0 ≤ C₃ * W := mul_nonneg hC3.le hW
  have hk : ∀ k ∈ S, 1 / 4 ≤ C₃ * W * m * f k := by
    intro k hkS
    obtain ⟨g1, g2, g3, g4⟩ := hγ k hkS
    have hwin_le : γ k - Real.log (γ k) ≤ γ k + Real.log (γ k) := by linarith
    have hwin : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t ≤ f k :=
      intervalIntegral.integral_mono_interval (by linarith) hwin_le (by rw [hm'c]; linarith)
        (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    have hI : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t ≤
        m * f k + 2 * L₁ * (1 / (4 * m ^ 3)) := by
      calc ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t
          ≤ ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), (m * g t + 1 / (4 * m ^ 3)) :=
            intervalIntegral.integral_mono_on hwin_le (hh.intervalIntegrable _ _)
              (((continuous_const.mul hg).add continuous_const).intervalIntegrable _ _)
              fun t _ => hamgm t
        _ = m * (∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t) +
              2 * Real.log (γ k) * (1 / (4 * m ^ 3)) := by
            rw [intervalIntegral.integral_add (f := fun t => m * g t) (g := fun _ => 1 / (4 * m ^ 3))
              ((continuous_const.mul hg).intervalIntegrable _ _)
              intervalIntegrable_const, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ m * f k + 2 * L₁ * (1 / (4 * m ^ 3)) :=
            add_le_add (mul_le_mul_of_nonneg_left hwin hm.le)
              (mul_le_mul_of_nonneg_right (show 2 * Real.log (γ k) ≤ 2 * L₁ by linarith)
                (by positivity))
    have hsmall : C₃ * W * (2 * L₁ * (1 / (4 * m ^ 3))) ≤ 1 / 4 := by
      rw [show C₃ * W * (2 * L₁ * (1 / (4 * m ^ 3))) = (2 * C₃ * W * L₁) / (4 * m ^ 3) by
        field_simp]
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left hI hCW
    have e : C₃ * W * (m * f k + 2 * L₁ * (1 / (4 * m ^ 3))) =
        C₃ * W * m * f k + C₃ * W * (2 * L₁ * (1 / (4 * m ^ 3))) := by ring
    linarith [hdet k hkS]
  have hsum : (S.card : ℝ) * (1 / 4) ≤ C₃ * W * m * ∑ k ∈ S, f k := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hkS => by simpa using hk k hkS
  have hsub : ∑ k ∈ S, f k ≤ ∑ i ∈ Finset.range n, f (K0 + i) := by
    calc ∑ k ∈ S, f k ≤ ∑ k ∈ Finset.Ico K0 (K0 + n), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_Ico.2 (hS k hk))
            (fun k _ _ => hf0 k)
      _ = _ := by rw [Finset.sum_Ico_eq_sum_range]; simp
  have hfi : ∀ i, f (K0 + i) = ∫ t in ((K0 : ℝ) - L) + i..((K0 : ℝ) - L) + i + m', g t := by
    intro i; simp only [f]; push_cast; ring_nf
  rw [Finset.sum_congr rfl (fun i _ => hfi i)] at hsub
  have hwc := window_cover hg hg0 ((K0 : ℝ) - L) n m'
  have hCWm : 0 ≤ C₃ * W * m := mul_nonneg hCW hm.le
  have := mul_le_mul_of_nonneg_left (hsub.trans hwc) hCWm
  linarith


/-! ### Real-variable estimates -/

lemma one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

lemma log_le_two_fifths {T : ℝ} (hT : 25 ≤ T) : Real.log T ≤ 2 * T / 5 := by
  have h1 := Real.log_le_rpow_div (x := T) (by linarith) (by norm_num : (0:ℝ) < 1 / 2)
  have hs : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hs5 : 5 ≤ T ^ (1 / 2 : ℝ) := by
    have : (25:ℝ) ^ (1 / 2 : ℝ) = 5 := by
      rw [show (25:ℝ) = 5 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]; exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h1' : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) := by
    linarith [h1, show T ^ (1 / 2 : ℝ) / (1 / 2) = 2 * T ^ (1 / 2 : ℝ) by ring]
  nlinarith

lemma log_pow_le {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (p : ℕ) (hp : 0 < p) :
    Real.log T ^ p ≤ (p / δ) ^ p * T ^ δ := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h := Real.log_le_rpow_div (x := T) (by linarith) (by positivity : 0 < δ / p)
  have h0 : 0 ≤ Real.log T := Real.log_nonneg hT
  calc Real.log T ^ p ≤ (T ^ (δ / p) / (δ / p)) ^ p := pow_le_pow_left₀ h0 h p
    _ = (p / δ) ^ p * T ^ δ := by
      rw [div_pow, ← Real.rpow_natCast (T ^ (δ / p)), ← Real.rpow_mul (by linarith)]
      have : δ / p * (p : ℝ) = δ := by field_simp
      rw [this, div_pow, div_pow]; field_simp

lemma natlog_le {Z : ℕ} (hZ : 1 ≤ Z) : ((Nat.log 2 Z : ℕ) : ℝ) ≤ 2 * Real.log Z := by
  have h1 : (2:ℝ) ^ (Nat.log 2 Z) ≤ Z := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h0 : (0:ℝ) ≤ Nat.log 2 Z := Nat.cast_nonneg _
  nlinarith

lemma cont_zeta_half : Continuous fun t : ℝ => riemannZeta (1 / 2 + Complex.I * t) := by
  rw [continuous_iff_continuousAt]; intro t
  have hne : (1 / 2 + Complex.I * t : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)) (x := t)
    (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop : Continuous fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)).continuousAt

lemma ingham_exp {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 7 / 10) :
    3 / (4 - 2 * σ) * (2 - 2 * σ) = 3 * (1 - σ) / (2 - σ) ∧
    3 / (4 - 2 * σ) * (4 * ((1 / 2 - σ) / 3)) + 1 = 3 * (1 - σ) / (2 - σ) ∧
    2 - 2 * σ ≤ 3 * (1 - σ) / (2 - σ) ∧ 3 * (1 - σ) / (2 - σ) ≤ 1 ∧ 0 ≤ 3 * (1 - σ) / (2 - σ) := by
  have h1 : (0:ℝ) < 4 - 2 * σ := by linarith
  have h2 : (0:ℝ) < 2 - σ := by linarith
  refine ⟨by field_simp; ring, by field_simp; ring, ?_, ?_, div_nonneg (by linarith) h2.le⟩
  · rw [le_div_iff₀ h2]; nlinarith
  · rw [div_le_iff₀ h2]; linarith

lemma typeI_final {C₄ C₃ σ T θ η : ℝ} (hC₄ : 0 < C₄) (hC₃ : 0 < C₃) (hσ : 1 / 2 ≤ σ)
    (hσ1 : σ ≤ 7 / 10) (hT : 25 ≤ T) (hθ : θ = 3 / (4 - 2 * σ)) (hη0 : 0 ≤ η)
    (hθ2 : θ * (1 + η) ≤ 2) {K0 Zn : ℕ} (hK0 : T - 1 < K0) (hK0Z : K0 ≤ Zn) (hK01 : 1 ≤ K0)
    (hZn : (Zn : ℝ) ≤ T ^ (θ * (1 + η))) :
    ((Nat.log 2 Zn + 1 : ℕ) : ℝ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (Real.log (2 * Zn + 2) + 1) ^ 4 *
        (2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ))) ≤
      2 ^ 18 * C₄ * C₃ ^ 2 * Real.log T ^ 6 * T ^ (3 * (1 - σ) / (2 - σ) + η) := by
  obtain ⟨e1, -, e3, e4, e5⟩ := ingham_exp hσ hσ1
  set a0 := 3 * (1 - σ) / (2 - σ)
  set ℓ := Real.log T
  have hT0 : 0 < T := by linarith
  have hℓ : 1 ≤ ℓ := one_le_log (by linarith)
  have hZ1 : 1 ≤ Zn := le_trans hK01 hK0Z
  have hZ1' : (1:ℝ) ≤ Zn := by exact_mod_cast hZ1
  have hZT : (Zn : ℝ) ≤ T ^ 2 := by
    refine hZn.trans ?_
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ2
  -- J ≤ 5ℓ
  have hJ : ((Nat.log 2 Zn + 1 : ℕ) : ℝ) ≤ 5 * ℓ := by
    have h1 := natlog_le hZ1
    have h2 : Real.log Zn ≤ 2 * ℓ := by
      have := Real.log_le_log (by positivity) hZT
      rwa [Real.log_pow] at this
    push_cast; linarith
  -- L ≤ 4ℓ
  have hL : Real.log (2 * Zn + 2) + 1 ≤ 4 * ℓ := by
    have h1 : 2 * (Zn:ℝ) + 2 ≤ T ^ 3 := by nlinarith
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hL0 : 0 ≤ Real.log (2 * Zn + 2) + 1 := by
    have : 0 ≤ Real.log (2 * (Zn:ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  -- the power part
  set E := T ^ (a0 + η)
  have hK0' : T / 2 ≤ K0 := by linarith
  have hP1 : 2 * T * (K0 : ℝ) ^ (1 - 2 * σ) ≤ 4 * E := by
    have i1 : (K0 : ℝ) ^ (1 - 2 * σ) ≤ (T / 2) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hK0' (by linarith)
    have i2 : (T / 2) ^ (1 - 2 * σ) ≤ 2 * T ^ (1 - 2 * σ) := by
      rw [Real.div_rpow hT0.le (by norm_num)]
      have h2 : (2:ℝ) ^ (-1:ℝ) ≤ 2 ^ (1 - 2 * σ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at h2
      have hpos : 0 < (2:ℝ) ^ (1 - 2 * σ) := by positivity
      rw [div_le_iff₀ hpos]
      have : 0 ≤ T ^ (1 - 2 * σ) := by positivity
      nlinarith
    have i3 : T * T ^ (1 - 2 * σ) = T ^ (2 - 2 * σ) := by
      rw [mul_comm, ← Real.rpow_add_one hT0.ne']; congr 1; ring
    have i4 : T ^ (2 - 2 * σ) ≤ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hK0pos : 0 ≤ (K0 : ℝ) ^ (1 - 2 * σ) := by positivity
    nlinarith
  have hP2 : (Zn : ℝ) ^ (2 - 2 * σ) ≤ E := by
    calc (Zn : ℝ) ^ (2 - 2 * σ) ≤ (T ^ (θ * (1 + η))) ^ (2 - 2 * σ) :=
          Real.rpow_le_rpow (by positivity) hZn (by linarith)
      _ = T ^ (a0 * (1 + η)) := by
          rw [← Real.rpow_mul hT0.le]; congr 1; rw [← e1, hθ]; ring
      _ ≤ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hE0 : 0 ≤ E := by positivity
  have hP : 2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ) ≤ 8 * E := by linarith
  have hP0 : 0 ≤ 2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ) := by positivity
  calc ((Nat.log 2 Zn + 1 : ℕ) : ℝ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (Real.log (2 * Zn + 2) + 1) ^ 4 *
        (2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ)))
      ≤ (5 * ℓ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (4 * ℓ) ^ 4 * (8 * E)) := by
        apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2) _ (by positivity)
          (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL 4) (by positivity))
          hP hP0 (by positivity)
    _ = 204800 * C₄ * C₃ ^ 2 * ℓ ^ 6 * E := by ring
    _ ≤ 2 ^ 18 * C₄ * C₃ ^ 2 * ℓ ^ 6 * E := by gcongr; norm_num

/-! ### The band estimate -/

/- `bxk`: zeros of the band `T < im ≤ 2T` in the unit box `k < im ≤ k + 1`. -/
lemma band_occ {A : ℝ}
    (hA1 : ∀ k : ℕ, ((Complex.zeroCountOn riemannZeta) {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ)
      ≤ A * Real.log (k+3)) (hA : 0 < A) {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) :
    ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ A * Real.log (2 * T + 3) *
      ((Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k => (Complex.zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0)).card := by
  have h1 := zc_le_boxes (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) (a := T) (b := 2 * T) (by linarith)
    (bx_bdd _ _ _) (fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩)
  change (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) ≤ ∑ k ∈ Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊, (Complex.zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) at h1
  rw [← Finset.sum_filter_ne_zero] at h1
  calc ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ)
      ≤ ∑ k ∈ (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k => (Complex.zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0),
          ((Complex.zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ k ∈ (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k => (Complex.zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0),
          A * Real.log (2 * T + 3) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkT : (k : ℝ) ≤ 2 * T := by
          have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
          exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
        have hsub : (fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k ⊆ (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1) := fun z hz =>
          ⟨le_trans hσ hz.1.1, hz.1.2.1, hz.2.1, hz.2.2⟩
        have hm : ((Complex.zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) : ℝ) ≤ (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1)) := by
          exact_mod_cast zc_mono hsub (bx_bdd _ _ _)
        refine hm.trans ((hA1 k).trans ?_)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring


lemma le_sq_of {T x : ℝ} (hT : 25 ≤ T) (hx : x ≤ 3 * T + 2) : x ≤ T ^ 2 := by nlinarith

set_option maxHeartbeats 1000000 in
lemma band_bound (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D T₁ : ℝ, 0 < D ∧ 25 ≤ T₁ ∧ ∀ σ T : ℝ, 1 / 2 + ε / 4 ≤ σ → σ ≤ 7 / 10 → T₁ ≤ T →
      ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ D * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  obtain ⟨A, hA, hA1⟩ := hH1
  obtain ⟨C₂, hC₂, hC2⟩ := hH2
  obtain ⟨C₃, T₀, hC₃, hC3⟩ := hH3 (ε / 4) (by positivity) (by linarith)
  obtain ⟨C₄, hC₄, hMV⟩ := hH4
  refine ⟨2 * A * (4 * (2 ^ 18 * C₄ * C₃ ^ 2) + 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄)) *
    (14 / ε) ^ 7, max T₀ 25, by positivity, le_max_right _ _, ?_⟩
  intro σ T hσ1 hσ2 hT
  have hT25 : 25 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hσh : 1 / 2 ≤ σ := by linarith
  obtain ⟨e1, e2, e3, e4, e5⟩ := ingham_exp hσh hσ2
  set ℓ := Real.log T with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log (by linarith)
  have hℓT : ℓ ≤ 2 * T / 5 := log_le_two_fifths hT25
  set η := ε / 4 with hη
  set θ := 3 / (4 - 2 * σ) with hθ
  set a0 := 3 * (1 - σ) / (2 - σ) with ha0
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ (by linarith)]; linarith
  have hθ2 : θ * (1 + η) ≤ 2 := by
    rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  set Y := T ^ θ with hY
  have hTY : T ≤ Y := by
    calc T = T ^ (1:ℝ) := (Real.rpow_one T).symm
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
  have hY1 : 1 ≤ Y := by linarith
  have hYT2 : Y ≤ T ^ 2 := by
    have : θ ≤ θ * (1 + η) := le_mul_of_one_le_right (by linarith) (by linarith)
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hYη : Y ^ (1 + η) = T ^ (θ * (1 + η)) := by rw [hY, ← Real.rpow_mul hT0.le]
  obtain ⟨c, hc, hdet⟩ := hC3 T Y hTT₀ hTY
  set K0 := ⌊T⌋₊ with hK0
  set K1 := ⌊2 * T⌋₊ with hK1
  set Zn := ⌊Y ^ (1 + η)⌋₊ with hZn
  have hK0T : (K0 : ℝ) ≤ T := Nat.floor_le hT0.le
  have hK0l : T - 1 < K0 := by have := Nat.lt_floor_add_one T; linarith
  have hK01 : 1 ≤ K0 := Nat.le_floor (by norm_num; linarith)
  have hK1T : (K1 : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  have hK01' : K0 ≤ K1 := Nat.floor_le_floor (by linarith)
  have hYYη : Y ≤ Y ^ (1 + η) := by
    calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hK0Z : K0 ≤ Zn := Nat.floor_le_floor (by linarith)
  have hZnT : (Zn : ℝ) ≤ T ^ (θ * (1 + η)) :=
    (Nat.floor_le (by linarith)).trans (le_of_eq hYη)
  set O := (Finset.Icc K0 K1).filter (fun k => (Complex.zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0) with hO
  have hocc : ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ A * Real.log (2 * T + 3) * O.card :=
    band_occ hA1 hA hσh (by linarith)
  have hex : ∀ k ∈ O, ∃ ρ ∈ (fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k, riemannZeta ρ = 0 := fun k hk =>
    exists_zero (Finset.mem_filter.1 hk).2
  choose! ρ hρB hρz using hex
  have hP : ∀ k ∈ O, σ ≤ (ρ k).re ∧ (ρ k).re ≤ 1 ∧ T < (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧
      (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1 := fun k hk => by
    obtain ⟨⟨a, b, c', d⟩, e, f⟩ := hρB k hk; exact ⟨a, b, c', d, e, f⟩
  have hOK : ∀ k ∈ O, K0 ≤ k ∧ k ≤ K1 := fun k hk =>
    Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
  set F : ℂ → ℂ := fun s => ∑ n ∈ Finset.Ioc K0 Zn, c n * (n : ℂ) ^ (-s) with hF
  set O₁ := O.filter (fun k => 1 / 2 ≤ ‖F (ρ k)‖) with hO₁
  set O₂ := O.filter (fun k => ¬ 1 / 2 ≤ ‖F (ρ k)‖) with hO₂
  have hcard : (O.card : ℝ) = O₁.card + O₂.card := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  -- Type I
  have hI1 : (O₁.card : ℝ) ≤ 4 * ∑ k ∈ O₁, ‖F (ρ k)‖ ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := (Finset.mem_filter.1 hk).2
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ ‖F (ρ k)‖ ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
    push_cast; linarith
  have hI2 := typeI_total (T := T) (σ := σ) hC₄ hMV hC₃ c hc hσh (by linarith) (by linarith) O₁ ρ
    (fun k hk => by
      obtain ⟨-, -, a, b, c', d⟩ := hP k (Finset.mem_filter.1 hk).1; exact ⟨a.le, b, c', d⟩)
    (fun k hk => by
      obtain ⟨a, b, -⟩ := hP k (Finset.mem_filter.1 hk).1; exact ⟨a, by linarith⟩) hK01 hK0Z
  have hI3 := typeI_final hC₄ hC₃ hσh hσ2 hT25 rfl (by linarith) hθ2 hK0l hK0Z hK01 hZnT
  have hI : (O₁.card : ℝ) ≤ 4 * (2 ^ 18 * C₄ * C₃ ^ 2 * ℓ ^ 6 * T ^ (a0 + η)) := by
    linarith
  -- Type II
  set M : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 K0,
    ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t)) with hM
  set Zt : ℝ → ℂ := fun t => riemannZeta (1 / 2 + Complex.I * t) with hZt
  have hZc : Continuous Zt := cont_zeta_half
  have hMc : Continuous M := cont_dir _ K0 _ (by fun_prop)
  set g : ℝ → ℝ := fun t => ‖Zt t‖ ^ 4 / 4 + ‖M t‖ ^ 2 / 2 with hg
  set h : ℝ → ℝ := fun t => ‖Zt t * M t‖ with hh
  have hgc : Continuous g := by
    simp only [g]; exact ((hZc.norm.pow 4).div_const 4).add ((hMc.norm.pow 2).div_const 2)
  have hg0 : ∀ t, 0 ≤ g t := fun t => by simp only [g]; positivity
  have hhc : Continuous h := (hZc.mul hMc).norm
  set W := Y ^ (1 / 2 - σ) with hW
  set w := Y ^ ((1 / 2 - σ) / 3) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by linarith) _
  have hWw : W = w ^ 3 := by
    have h := Real.rpow_mul (by linarith : (0:ℝ) ≤ Y) ((1 / 2 - σ) / 3) ((3:ℕ):ℝ)
    rw [Real.rpow_natCast, show (1 / 2 - σ) / 3 * ((3:ℕ):ℝ) = 1 / 2 - σ by push_cast; ring] at h
    exact h
  have hW0 : 0 ≤ W := by rw [hWw]; positivity
  set L₁ := 2 * ℓ with hL₁
  set m := (2 * C₃ + 1) * L₁ * w with hm
  have hm0 : 0 < m := mul_pos (mul_pos (by linarith) (by linarith)) hw0
  have hm3 : 2 * C₃ * W * L₁ ≤ m ^ 3 := by
    have h1 : 2 * C₃ + 1 ≤ (2 * C₃ + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : L₁ ≤ L₁ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : 2 * C₃ * L₁ ≤ (2 * C₃ + 1) ^ 3 * L₁ ^ 3 := by
      calc 2 * C₃ * L₁ ≤ (2 * C₃ + 1) * L₁ := by nlinarith
        _ ≤ (2 * C₃ + 1) ^ 3 * L₁ ^ 3 := mul_le_mul h1 h2 (by linarith) (by positivity)
    rw [hWw, hm, mul_pow, mul_pow]
    have : 0 ≤ w ^ 3 := by positivity
    calc 2 * C₃ * w ^ 3 * L₁ = (2 * C₃ * L₁) * w ^ 3 := by ring
      _ ≤ ((2 * C₃ + 1) ^ 3 * L₁ ^ 3) * w ^ 3 := mul_le_mul_of_nonneg_right h3 this
  have hamgm : ∀ t, h t ≤ m * g t + 1 / (4 * m ^ 3) := fun t => by
    simp only [h, g, norm_mul]; exact amgm4 hm0 (norm_nonneg _) (norm_nonneg _)
  have hII := typeII_count hC₃ hW0 hm0 hgc hg0 hhc hamgm O₂ (fun k => (ρ k).im) L₁ ⌈L₁⌉₊
    (Nat.le_ceil _) hm3 K0 (K1 + 1 - K0)
    (fun k hk => by have := hOK k (Finset.mem_filter.1 hk).1; omega)
    (fun k hk => by
      obtain ⟨-, -, a, b, c', d⟩ := hP k (Finset.mem_filter.1 hk).1
      refine ⟨c', d, Real.log_nonneg (by linarith), ?_⟩
      have h1 : (ρ k).im ≤ T ^ 2 := le_sq_of hT25 (by linarith)
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2)
    (fun k hk => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨a, b, c', d, -, -⟩ := hP k hk1
      have hd' : 1 ≤ ‖F (ρ k)‖ + C₃ * Y ^ (1 / 2 - (ρ k).re) *
          ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im), h t :=
        hdet (ρ k) (hρz k hk1) (by linarith) c'.le (hYT2.trans (pow_le_pow_left₀ hT0.le c'.le 2))
      have hI0 : 0 ≤ ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im), h t :=
        intervalIntegral.integral_nonneg (by
          have := Real.log_nonneg (show (1:ℝ) ≤ (ρ k).im by linarith); linarith)
          (fun t _ => norm_nonneg _)
      have hYW : Y ^ (1 / 2 - (ρ k).re) ≤ W := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYW hC₃.le) hI0
      push Not at hk2
      linarith)
  -- bounding the integral
  set L' := ⌈L₁⌉₊ with hL'
  have hL'1 : (L' : ℝ) < L₁ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hncast : ((K1 + 1 - K0 : ℕ) : ℝ) = K1 + 1 - K0 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm'cast : ((2 * L' + 1 : ℕ) : ℝ) = 2 * L' + 1 := by push_cast; ring
  rw [hncast, hm'cast] at hII
  have hint1 : ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
      ∫ t in (0:ℝ)..3 * T, g t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => hg0 t) (hgc.intervalIntegrable _ _)
  have hgint : ∫ t in (0:ℝ)..3 * T, g t = (∫ t in (0:ℝ)..3 * T, ‖Zt t‖ ^ 4) / 4 +
      (∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2) / 2 := by
    simp only [g]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_div, intervalIntegral.integral_div]
    · exact ((hZc.norm.pow 4).div_const 4).intervalIntegrable _ _
    · exact ((hMc.norm.pow 2).div_const 2).intervalIntegrable _ _
  have hz4 : ∫ t in (0:ℝ)..3 * T, ‖Zt t‖ ^ 4 ≤ C₂ * (3 * T) * Real.log (3 * T) ^ 4 :=
    hC2 (3 * T) (by linarith)
  have hlog3 : Real.log (3 * T) ≤ 2 * ℓ := by
    have h1 : 3 * T ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlog30 : 0 ≤ Real.log (3 * T) := Real.log_nonneg (by linarith)
  have hz4' : ∫ t in (0:ℝ)..3 * T, ‖Zt t‖ ^ 4 ≤ C₂ * (3 * T) * (2 * ℓ) ^ 4 :=
    hz4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog30 hlog3 4) (by positivity))
  set Kc := ⌈3 * T⌉₊ with hKc
  have hKc : 3 * T ≤ Kc := Nat.le_ceil _
  have hKc' : (Kc : ℝ) < 3 * T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKc1 : 1 ≤ Kc := by exact_mod_cast (show (1:ℝ) ≤ Kc by linarith)
  set b : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ))
    with hb
  have hMb : ∀ t : ℝ, M t = ∑ n ∈ Finset.Icc 1 K0, b n * (n : ℂ) ^ (-(Complex.I * t)) := fun t => by
    simp only [M, b]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0)
    rw [neg_add, cpow_add _ _ hn0]; ring
  have hm2 : ∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2 ≤
      C₄ * (Kc + K0) * Real.log (K0 + 2) * ∑ n ∈ Finset.Icc 1 K0, ‖b n‖ ^ 2 := by
    calc ∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2 ≤ ∫ t in (0:ℝ)..Kc, ‖M t‖ ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl (by linarith) hKc
            (Filter.Eventually.of_forall fun t => sq_nonneg ‖M t‖)
            ((hMc.norm.pow 2).intervalIntegrable _ _)
      _ = ∫ t in (0:ℝ)..Kc, ‖∑ n ∈ Finset.Icc 1 K0, b n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2 := by
          simp_rw [hMb]
      _ ≤ _ := cont_mv hMV b K0 Kc hKc1
  have hbsum : ∑ n ∈ Finset.Icc 1 K0, ‖b n‖ ^ 2 ≤ Real.log K0 + 1 := by
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) (harmonic_Icc_le K0 hK01)
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hnpos : 0 < n := by omega
    simp only [b]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos, Complex.norm_intCast]
    have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
    rw [hre]
    have hn' : (0:ℝ) < n := by exact_mod_cast hnpos
    have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    have h0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc (|((ArithmeticFunction.moebius n : ℤ) : ℝ)| * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2
        ≤ (1 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by gcongr
      _ = 1 / (n : ℝ) := by rw [one_mul, hsq]
  have hlogK : Real.log ((K0 : ℝ) + 2) ≤ 2 * ℓ := by
    have h1 : (K0 : ℝ) + 2 ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by positivity) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlogK0 : 0 ≤ Real.log ((K0 : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlogK1 : Real.log (K0 : ℝ) + 1 ≤ 2 * ℓ := by
    have := Real.log_le_log (by linarith) hK0T; linarith
  have hlogK10 : 0 ≤ Real.log (K0 : ℝ) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ K0 by linarith); linarith
  have hm2' : ∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2 ≤ C₄ * (5 * T) * (2 * ℓ) * (2 * ℓ) := by
    refine hm2.trans ?_
    have hbs0 : 0 ≤ ∑ n ∈ Finset.Icc 1 K0, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hKK : (Kc : ℝ) + K0 ≤ 5 * T := by linarith
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKK hC₄.le) hlogK hlogK0
      (by positivity)) (hbsum.trans hlogK1) hbs0 (by positivity)
  have hgI : ∫ t in (0:ℝ)..3 * T, g t ≤ (12 * C₂ + 10 * C₄) * T * ℓ ^ 4 := by
    rw [hgint]
    have hℓ4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hℓ4 (by positivity : 0 ≤ C₄ * T)
    linarith
  have hint0 : 0 ≤ ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 t)
  have hL'7 : 2 * (L' : ℝ) + 1 ≤ 7 * ℓ := by linarith
  have hw4 : w ^ 4 = T ^ (θ * (4 * ((1 / 2 - σ) / 3))) := by
    rw [hw, hY, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1; push_cast; ring
  have hTw : T * w ^ 4 = T ^ a0 := by
    rw [hw4, mul_comm, ← Real.rpow_add_one hT0.ne', e2]
  have hII' : (O₂.card : ℝ) ≤ 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) * ℓ ^ 6 * T ^ a0 := by
    refine hII.trans ?_
    rw [← hTw, hWw, hm]
    have hL0 : 0 ≤ 2 * (L' : ℝ) + 1 := by positivity
    have step : (2 * (L' : ℝ) + 1) *
        ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
        (7 * ℓ) * ((12 * C₂ + 10 * C₄) * T * ℓ ^ 4) :=
      mul_le_mul hL'7 (hint1.trans hgI) hint0 (by positivity)
    have hpos : 0 ≤ 4 * C₃ * w ^ 3 * ((2 * C₃ + 1) * L₁ * w) := by positivity
    calc 4 * C₃ * w ^ 3 * ((2 * C₃ + 1) * L₁ * w) * ((2 * (L' : ℝ) + 1) *
          ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t)
        ≤ 4 * C₃ * w ^ 3 * ((2 * C₃ + 1) * L₁ * w) * ((7 * ℓ) * ((12 * C₂ + 10 * C₄) * T * ℓ ^ 4)) :=
          mul_le_mul_of_nonneg_left step hpos
      _ = 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) * ℓ ^ 6 * (T * w ^ 4) := by
          rw [hL₁]; ring
  -- conclusion
  have hlog23 : Real.log (2 * T + 3) ≤ 2 * ℓ := by
    have h1 : 2 * T + 3 ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlog230 : 0 ≤ Real.log (2 * T + 3) := Real.log_nonneg (by linarith)
  have hE : T ^ a0 ≤ T ^ (a0 + η) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set E := T ^ (a0 + η) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hK2 : 0 ≤ 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) * ℓ ^ 6 := by positivity
  have hII'' := hII'.trans (mul_le_mul_of_nonneg_left hE hK2)
  have hcount : (O.card : ℝ) ≤ (4 * (2 ^ 18 * C₄ * C₃ ^ 2) +
      56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄)) * ℓ ^ 6 * E := by
    rw [hcard]; linarith
  have hℓ7 := log_pow_le (T := T) (δ := ε / 2) (by linarith) (by positivity) 7 (by norm_num)
  rw [← hℓ, show ((7:ℕ) : ℝ) / (ε / 2) = 14 / ε by field_simp; norm_num] at hℓ7
  set K := 4 * (2 ^ 18 * C₄ * C₃ ^ 2) + 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) with hK
  have hK0' : 0 < K := by positivity
  have hexp : T ^ (ε / 2) * E ≤ T ^ (a0 + ε) := by
    rw [hEdef, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ A * Real.log (2 * T + 3) * O.card := hocc
    _ ≤ A * (2 * ℓ) * (K * ℓ ^ 6 * E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog23 hA.le) hcount (Nat.cast_nonneg _)
          (by positivity)
    _ = 2 * A * K * E * ℓ ^ 7 := by ring
    _ ≤ 2 * A * K * E * ((14 / ε) ^ 7 * T ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hℓ7 (by positivity)
    _ = 2 * A * K * (14 / ε) ^ 7 * (T ^ (ε / 2) * E) := by ring
    _ ≤ 2 * A * K * (14 / ε) ^ 7 * T ^ (a0 + ε) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

lemma band_all (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ T : ℝ, 1 / 2 + ε / 4 ≤ σ → σ ≤ 7 / 10 → 2 ≤ T →
      ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ D * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  obtain ⟨D, T₁, hD, hT₁, hB⟩ := band_bound hH1 hH2 hH3 hH4 hε hε1
  refine ⟨D + (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)), by positivity, fun σ T hσ1 hσ2 hT => ?_⟩
  obtain ⟨-, -, -, -, e5⟩ := ingham_exp (by linarith : 1 / 2 ≤ σ) hσ2
  have hT1 : 1 ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hN0 : (0:ℝ) ≤ (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)) := Nat.cast_nonneg _
  by_cases h : T₁ ≤ T
  · calc _ ≤ D * T ^ (3 * (1 - σ) / (2 - σ) + ε) := hB σ T hσ1 hσ2 h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hle : ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)) := by
      exact_mod_cast zc_mono (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) (S' := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁))
        (fun z hz => ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2.1],
        by linarith [hz.2.2.2]⟩) (bx_bdd _ _ _)
    calc _ ≤ ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)) : ℝ) := hle
      _ ≤ (D + (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁))) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hT1 (by positivity)

/-! ### Dyadic summation (adapted from the parent reduction) -/

lemma power_two_bounds {T : ℝ} (hT : 2 ≤ T) :
    ∃ k : ℕ, 2 ≤ (2 : ℝ) ^ (k + 1) ∧ T ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * T := by
  let P (k : ℕ) := T ≤ (2 : ℝ) ^ (k + 1)
  have hP : ∃ k, P k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  refine ⟨k, ?_, hk, ?_⟩
  · simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ k + 1 by omega))
  · by_cases hk0 : k = 0
    · rw [hk0]
      norm_num
      linarith
    · have hSmall := Nat.find_min hP
        (show k - 1 < Nat.find hP from Nat.sub_lt (Nat.pos_of_ne_zero hk0) (by decide))
      change ¬T ≤ (2 : ℝ) ^ ((k - 1) + 1) at hSmall
      rw [show k - 1 + 1 = k by omega] at hSmall
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge hSmall).le (by norm_num)

lemma dyadic {ε C amax : ℝ} (hε : 0 < ε) (hC : 0 < C) (P : ℝ → Prop) (a : ℝ → ℝ)
    (ha : ∀ σ, P σ → ε ≤ a σ ∧ a σ ≤ amax ∧ 1 / 2 ≤ σ)
    (hBand : ∀ σ T, P σ → 2 ≤ T → ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ C * T ^ a σ) :
    ∃ D, 0 < D ∧ ∀ σ T, P σ → 2 ≤ T → (zetaZeroCount σ T : ℝ) ≤ D * T ^ a σ := by
  let base := (zetaZeroCount (1 / 2) 2 : ℝ)
  let K := base + C / ((2 : ℝ) ^ ε - 1)
  have hε2 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hε2' : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr hε2
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos hC hε2')
  refine ⟨K * (2 : ℝ) ^ amax, by positivity, ?_⟩
  intro σ T hσ hT
  obtain ⟨hεa, hUp, hσh⟩ := ha σ hσ
  have ha0 : 0 < a σ := hε.trans_le hεa
  have hGa : (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ a σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hεa
  have hRec : K + C ≤ K * (2 : ℝ) ^ a σ := by
    have hbase : 0 ≤ base := by positivity
    have hQuot : C / ((2 : ℝ) ^ ε - 1) ≤ K := le_add_of_nonneg_left hbase
    have hQ := (div_le_iff₀ hε2').mp hQuot
    have hdiff := mul_le_mul_of_nonneg_left hGa hK.le
    linarith
  have hDyadic (k : ℕ) :
      (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a σ := by
    induction k with
    | zero =>
      norm_num only [zero_add, pow_one]
      have hb : (zetaZeroCount σ 2 : ℝ) ≤ base := by
        change (zetaZeroCount σ 2 : ℝ) ≤ (zetaZeroCount (1 / 2) 2 : ℝ)
        exact_mod_cast count_mono (σ := 1 / 2) (τ := σ) hσh (le_refl (2 : ℝ))
      have hbaseK : base ≤ K := le_add_of_nonneg_right (div_pos hC hε2').le
      exact hb.trans (hbaseK.trans
        (le_mul_of_one_le_right hK.le (Real.one_le_rpow (by norm_num) ha0.le)))
    | succ k ih =>
      let s := (2 : ℝ) ^ (k + 1)
      have hs : 2 ≤ s := by
        change 2 ≤ (2 : ℝ) ^ (k + 1)
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
      have he : (2 : ℝ) ^ (k.succ + 1) = 2 * s := by
        change (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1)
        rw [pow_succ, mul_comm]
      rw [he, count_split σ s (by linarith), Nat.cast_add]
      calc
        _ ≤ K * s ^ a σ + C * s ^ a σ := add_le_add ih (hBand σ s hσ hs)
        _ = (K + C) * s ^ a σ := (add_mul _ _ _).symm
        _ ≤ (K * (2 : ℝ) ^ a σ) * s ^ a σ := mul_le_mul_of_nonneg_right hRec (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  obtain ⟨k, _, hk, hk'⟩ := power_two_bounds hT
  have hTP : 0 ≤ T := by linarith
  have hcount : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) :=
    by exact_mod_cast count_mono (le_refl σ) hk
  calc
    _ ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a σ := hcount.trans (hDyadic k)
    _ ≤ K * (2 * T) ^ a σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' ha0.le) hK.le
    _ = K * (2 : ℝ) ^ a σ * T ^ a σ := by rw [Real.mul_rpow (by norm_num) hTP, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hUp) hK.le)
      (by positivity)

/-! ### Near the critical line -/

lemma near_half (hH1 : H1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 / 2 + ε / 4 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  obtain ⟨A, hA, hA1⟩ := hH1
  refine ⟨12 * A / ε, by positivity, fun σ T hσ1 hσ2 hT => ?_⟩
  have hT0 : 0 < T := by linarith
  set ℓ := Real.log T with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  -- count up to height T
  have h1 := zc_le_boxes (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T) (a := 0) (b := T) le_rfl (bx_bdd _ _ _)
    (fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩)
  rw [Nat.floor_zero] at h1
  have hbox : ∀ k ∈ Finset.Icc 0 ⌊T⌋₊,
      ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤
        A * Real.log (T + 3) := by
    intro k hk
    have hkT : (k : ℝ) ≤ T :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2).trans (Nat.floor_le hT0.le)
    have hm : ((Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤
        (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1)) := by
      exact_mod_cast zc_mono (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1})
        (S' := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1)) (fun z hz => ⟨hz.1.1, hz.1.2.1, hz.2.1, hz.2.2⟩) (bx_bdd _ _ _)
    exact hm.trans ((hA1 k).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA.le))
  have hN : (zetaZeroCount σ T : ℝ) ≤ (T + 1) * (A * Real.log (T + 3)) := by
    have hmono : (zetaZeroCount σ T : ℝ) ≤ (Complex.zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T) := by
      exact_mod_cast count_mono (σ := 1 / 2) (τ := σ) hσ1 (le_refl T)
    refine hmono.trans ((Nat.cast_le.2 h1).trans ?_)
    push_cast
    refine (Finset.sum_le_sum hbox).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((⌊T⌋₊ + 1 - 0 : ℕ) : ℝ) ≤ T + 1 := by
      push_cast; linarith [Nat.floor_le hT0.le]
    have hl : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hlog3 : Real.log (T + 3) ≤ 3 * ℓ := by
    have h1 : T + 3 ≤ T ^ 3 := by
      have h4 : 4 ≤ T * T := by nlinarith
      have h5 : 4 * T ≤ T * T * T := by nlinarith
      nlinarith
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hℓ1 := log_pow_le (T := T) (δ := ε / 2) (by linarith) (by positivity) 1 (by norm_num)
  rw [pow_one, pow_one, ← hℓ, show ((1:ℕ) : ℝ) / (ε / 2) = 2 / ε by field_simp; norm_num] at hℓ1
  have hexp : 1 + ε / 2 ≤ 3 * (1 - σ) / (2 - σ) + ε := by
    have h2 : (0:ℝ) < 2 - σ := by linarith
    have : 1 - ε / 2 ≤ 3 * (1 - σ) / (2 - σ) := by
      rw [le_div_iff₀ h2]; nlinarith
    linarith
  have hTp : T ^ (1 + ε / 2) ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hTe : T * T ^ (ε / 2) = T ^ (1 + ε / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hT0.ne']; congr 1; ring
  calc (zetaZeroCount σ T : ℝ) ≤ (T + 1) * (A * Real.log (T + 3)) := hN
    _ ≤ (2 * T) * (A * (3 * ((2 / ε) * T ^ (ε / 2)))) := by
        have hl : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hlog3.trans (by linarith)) hA.le
    _ = 12 * A / ε * (T * T ^ (ε / 2)) := by field_simp; ring
    _ ≤ 12 * A / ε * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
        rw [hTe]; exact mul_le_mul_of_nonneg_left hTp (by positivity)

/-! ### Main theorem -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1.H1 := by
  intro hH1 hH2 hH3 hH4 ε hε
  set ε' := min ε 1 with hε'def
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'e : ε' ≤ ε := min_le_left _ _
  obtain ⟨C₀, hC₀, hnear⟩ := near_half hH1 hε' hε'1
  obtain ⟨Cb, hCb, hband⟩ := band_all hH1 hH2 hH3 hH4 hε' hε'1
  obtain ⟨D, hD, hdy⟩ := dyadic (ε := ε') (amax := 1 + ε') hε' hCb
    (fun σ => 1 / 2 + ε' / 4 ≤ σ ∧ σ ≤ 7 / 10) (fun σ => 3 * (1 - σ) / (2 - σ) + ε')
    (fun σ hσ => by
      obtain ⟨-, -, -, e4, e5⟩ := ingham_exp (by linarith [hσ.1] : 1 / 2 ≤ σ) hσ.2
      exact ⟨by linarith, by linarith, by linarith [hσ.1]⟩)
    (fun σ T hσ hT => hband σ T hσ.1 hσ.2 hT)
  refine ⟨C₀ + D, by positivity, fun σ T hσ1 hσ2 hT => ?_⟩
  have hTe : T ^ (3 * (1 - σ) / (2 - σ) + ε') ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpos : 0 ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε') := by positivity
  by_cases h : σ ≤ 1 / 2 + ε' / 4
  · exact (hnear σ T hσ1 h hT).trans
      (mul_le_mul (by linarith) hTe hpos (by positivity))
  · exact (hdy σ T ⟨by linarith, hσ2⟩ hT).trans
      (mul_le_mul (by linarith) hTe hpos (by positivity))

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1
