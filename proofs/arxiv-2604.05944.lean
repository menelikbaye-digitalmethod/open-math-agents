import OMAStatements.S_arxiv_2604_05944

/-!
# Proof for arxiv-2604.05944 (k = 2 case of the Goreinov-Tyrtyshnikov-Zamarashkin hypothesis)

Write the rows of U as r_i = (x_i, y_i), so that the sums of x_i^2, x_i y_i, y_i^2 are 1, 0, 1.
We prove the affine-invariant form: if the rows of an index set S of size m have second moment
matrix A (positive definite), then two distinct rows r_i, r_j satisfy
r_i r_i^T + r_j r_j^T >= A / m in the quadratic-form order.

* If some row satisfies m r r^T <= A, remove it and apply induction to A - r r^T, following
  Case A of the paper.
* Otherwise every row is large. After an explicit linear normalization A = I (Cholesky), the
  paper's Case B shows a pair with (a_i - 1/n)(a_j - 1/n) >= b_ij^2. Here
  a_i = |r_i|^2 and b_ij = r_i . r_j. In place of Perron-Frobenius we use the matrix
  N_ij = b_ij^2 - (a_i - 1/n)(a_j - 1/n). Its row sums are 1/n, so
  sum_ij N_ij (v_i - v_j)^2 = 2|v|^2/n - 2 v^T N v. The test vector v lies in the span of
  (x_i^2 - y_i^2) and (2 x_i y_i), and is chosen by a Gram determinant argument so that
  v^T N v >= |v|^2/n.
-/

namespace OMA.P_arxiv_2604_05944

open Finset

lemma psd2 (m11 m12 m22 u1 u2 : ℝ) (h1 : 0 ≤ m11) (h2 : 0 ≤ m22) (hd : m12 ^ 2 ≤ m11 * m22) :
    0 ≤ m11 * u1 ^ 2 + 2 * m12 * u1 * u2 + m22 * u2 ^ 2 := by
  rcases h1.lt_or_eq with h | h
  · have : 0 ≤ m11 * (m11 * u1 ^ 2 + 2 * m12 * u1 * u2 + m22 * u2 ^ 2) := by
      nlinarith [sq_nonneg (m11 * u1 + m12 * u2), mul_nonneg (sub_nonneg.2 hd) (sq_nonneg u2)]
    by_contra hc; push Not at hc; nlinarith
  · subst h
    have : m12 = 0 := by nlinarith [sq_nonneg m12]
    subst this; nlinarith [sq_nonneg u2]

lemma pd2 (S11 S12 S22 μ ν : ℝ) (hS11 : 0 < S11) (hD : 0 < S11 * S22 - S12 ^ 2)
    (h : μ ≠ 0 ∨ ν ≠ 0) : 0 < μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22 := by
  have key : S11 * (μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22) =
      (S11 * μ + S12 * ν) ^ 2 + (S11 * S22 - S12 ^ 2) * ν ^ 2 := by ring
  have : 0 < S11 * (μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22) := by
    rw [key]
    rcases eq_or_ne ν 0 with hν | hν
    · have hμ : μ ≠ 0 := by tauto
      subst hν
      have : 0 < (S11 * μ) ^ 2 := by positivity
      nlinarith
    · have : 0 < ν ^ 2 := by positivity
      nlinarith [sq_nonneg (S11 * μ + S12 * ν)]
  exact pos_of_mul_pos_right this hS11.le

lemma nd_case (T11 T12 T22 S11 S12 S22 : ℝ) (hS11 : 0 < S11) (h22 : 0 ≤ S22)
    (hD : 0 < S11 * S22 - S12 ^ 2) (hK : 0 ≤ S22 * T11 - 2 * S12 * T12 + S11 * T22) :
    ∃ μ ν : ℝ, 0 < μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22 ∧
      0 ≤ T11 * μ ^ 2 + 2 * T12 * μ * ν + T22 * ν ^ 2 := by
  by_cases hT : 0 ≤ T11
  · exact ⟨1, 0, pd2 _ _ _ _ _ hS11 hD (Or.inl one_ne_zero), by nlinarith⟩
  · push Not at hT
    by_cases hT2 : T11 * T22 ≤ T12 ^ 2
    · refine ⟨-T12, T11, pd2 _ _ _ _ _ hS11 hD (Or.inr hT.ne), ?_⟩
      have : T11 * (-T12) ^ 2 + 2 * T12 * (-T12) * T11 + T22 * T11 ^ 2 =
        T11 * (T11 * T22 - T12 ^ 2) := by ring
      rw [this]; exact mul_nonneg_of_nonpos_of_nonpos hT.le (by linarith)
    · exfalso
      push Not at hT2
      have hf := psd2 S22 S12 S11 (-T11) T12 h22 hS11.le (by nlinarith)
      have e : -T11 * (S22 * (-T11) + S11 * (-T22) + 2 * S12 * T12) =
          (S22 * (-T11) ^ 2 + 2 * S12 * (-T11) * T12 + S11 * T12 ^ 2) +
            S11 * (T11 * T22 - T12 ^ 2) := by ring
      have h1 : 0 < -T11 * (S22 * (-T11) + S11 * (-T22) + 2 * S12 * T12) := by
        rw [e]; have := mul_pos hS11 (sub_pos.2 hT2); linarith
      have : 0 < S22 * (-T11) + S11 * (-T22) + 2 * S12 * T12 :=
        pos_of_mul_pos_right h1 (by linarith)
      linarith

lemma alg (S11 S12 S22 q1 q2 Z n : ℝ) (hn : 0 < n) (h11 : 0 ≤ S11) (h22 : 0 ≤ S22)
    (hd : S12 ^ 2 ≤ S11 * S22) (hZ : Z = S11 + S22 - 4 / n) (hZ0 : 0 ≤ Z)
    (hCS : ∀ μ ν : ℝ, (μ * q1 + ν * q2) ^ 2 ≤ (μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22) * Z) :
    ∃ μ ν : ℝ, 0 < μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22 ∧
      0 ≤ (μ * S11 + ν * S12) ^ 2 + (μ * S12 + ν * S22) ^ 2 - (μ * q1 + ν * q2) ^ 2
        - 2 / n * (μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22) := by
  have hτ : 4 / n ≤ S11 + S22 := by linarith
  have h4n : 0 < 4 / n := by positivity
  have h2n : 0 < 2 / n := by positivity
  have h42 : 4 / n = 2 * (2 / n) := by ring
  rcases (sub_nonneg.2 hd).lt_or_eq with hDp | hD0
  · -- nondegenerate
    have hS11 : 0 < S11 := by
      rcases h11.lt_or_eq with h | h
      · exact h
      · rw [← h] at hDp; nlinarith [sq_nonneg S12]
    obtain ⟨Qa, hQa⟩ : ∃ Q : ℝ, Q = S22 * q1 ^ 2 - 2 * S12 * q1 * q2 + S11 * q2 ^ 2 := ⟨_, rfl⟩
    have hQa0 : 0 ≤ Qa := by
      have := psd2 S22 (-S12) S11 q1 q2 h22 h11 (by nlinarith)
      rw [hQa]; linarith
    have hG : Qa ≤ (S11 * S22 - S12 ^ 2) * Z := by
      have h := hCS (S22 * q1 - S12 * q2) (S11 * q2 - S12 * q1)
      have e1 : ((S22 * q1 - S12 * q2) * q1 + (S11 * q2 - S12 * q1) * q2) = Qa := by
        rw [hQa]; ring
      have e2 : ((S22 * q1 - S12 * q2) ^ 2 * S11 + 2 * (S22 * q1 - S12 * q2) *
          (S11 * q2 - S12 * q1) * S12 + (S11 * q2 - S12 * q1) ^ 2 * S22) =
          (S11 * S22 - S12 ^ 2) * Qa := by
        rw [hQa]; ring
      rw [e1, e2] at h
      rcases hQa0.lt_or_eq with hq | hq
      · nlinarith
      · rw [← hq]; exact mul_nonneg hDp.le hZ0
    obtain ⟨μ, ν, h1, h2⟩ := nd_case (S11 ^ 2 + S12 ^ 2 - q1 ^ 2 - 2 / n * S11)
      (S11 * S12 + S12 * S22 - q1 * q2 - 2 / n * S12)
      (S12 ^ 2 + S22 ^ 2 - q2 ^ 2 - 2 / n * S22) S11 S12 S22 hS11 h22 hDp (by
        have : S22 * (S11 ^ 2 + S12 ^ 2 - q1 ^ 2 - 2 / n * S11) -
            2 * S12 * (S11 * S12 + S12 * S22 - q1 * q2 - 2 / n * S12) +
            S11 * (S12 ^ 2 + S22 ^ 2 - q2 ^ 2 - 2 / n * S22) =
            (S11 * S22 - S12 ^ 2) * Z - Qa := by
          rw [hQa, hZ, h42]; ring
        rw [this]; linarith)
    refine ⟨μ, ν, h1, ?_⟩
    have : (μ * S11 + ν * S12) ^ 2 + (μ * S12 + ν * S22) ^ 2 - (μ * q1 + ν * q2) ^ 2
        - 2 / n * (μ ^ 2 * S11 + 2 * μ * ν * S12 + ν ^ 2 * S22) =
        (S11 ^ 2 + S12 ^ 2 - q1 ^ 2 - 2 / n * S11) * μ ^ 2 +
        2 * (S11 * S12 + S12 * S22 - q1 * q2 - 2 / n * S12) * μ * ν +
        (S12 ^ 2 + S22 ^ 2 - q2 ^ 2 - 2 / n * S22) * ν ^ 2 := by ring
    rw [this]; exact h2
  · -- degenerate: S12 ^ 2 = S11 * S22
    have hD0' : S12 ^ 2 = S11 * S22 := by linarith
    rcases h11.lt_or_eq with hS11 | hS11
    · have hτp : 0 < S11 + S22 := by linarith
      have e1 : S11 ^ 2 * S11 + 2 * S11 * S12 * S12 + S12 ^ 2 * S22 = S11 * (S11 + S22) ^ 2 := by
        linear_combination (2 * S11 + S22) * hD0'
      refine ⟨S11, S12, ?_, ?_⟩
      · rw [e1]; positivity
      · have hc := hCS S11 S12
        have e2 : (S11 * S11 + S12 * S12) ^ 2 + (S11 * S12 + S12 * S22) ^ 2 =
            (S11 + S22) ^ 3 * S11 := by
          linear_combination (2 * S11 ^ 2 + S12 ^ 2 + S11 * S22 + (S11 + S22) ^ 2) * hD0'
        rw [e1] at hc ⊢; rw [e2, hZ] at *
        have : 0 ≤ 2 / n * (S11 * (S11 + S22) ^ 2) := by positivity
        nlinarith
    · have h12 : S12 = 0 := by rw [← hS11] at hD0'; nlinarith [sq_nonneg S12]
      subst h12; rw [← hS11] at hτ hZ hCS ⊢
      refine ⟨0, 1, by nlinarith, ?_⟩
      have hc := hCS 0 1
      rw [hZ] at hc
      have : 0 ≤ 2 / n * S22 := by positivity
      nlinarith

variable {ι : Type*} [DecidableEq ι]

lemma sum_comb (S : Finset ι) (f g h : ι → ℝ) (a b c : ℝ) :
    ∑ i ∈ S, (a * f i + b * g i + c * h i) = a * ∑ i ∈ S, f i + b * ∑ i ∈ S, g i + c * ∑ i ∈ S, h i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- the averaging contradiction -/
lemma no_pos (S : Finset ι) (N : ι → ι → ℝ) (v : ι → ℝ) (n : ℝ)
    (hsym : ∀ i j, N i j = N j i) (hrow : ∀ i ∈ S, ∑ j ∈ S, N i j = 1 / n)
    (hposN : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < N i j)
    (hq : (∑ i ∈ S, v i ^ 2) / n ≤ ∑ i ∈ S, ∑ j ∈ S, N i j * v i * v j)
    (i0 j0 : ι) (hi0 : i0 ∈ S) (hj0 : j0 ∈ S) (hne : v i0 ≠ v j0) : False := by
  have hE1 : ∑ i ∈ S, ∑ j ∈ S, N i j * (v i - v j) ^ 2 =
      2 * ((∑ i ∈ S, v i ^ 2) / n) - 2 * ∑ i ∈ S, ∑ j ∈ S, N i j * v i * v j := by
    have e : ∀ i j, N i j * (v i - v j) ^ 2 = v i ^ 2 * N i j + v j ^ 2 * N j i
        + (-2) * (N i j * v i * v j) := by
      intro i j; rw [hsym j i]; ring
    simp_rw [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => v j ^ 2 * N j i)]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hrow i hi])]
    rw [← Finset.sum_mul]
    ring
  have hE2 : 0 < ∑ i ∈ S, ∑ j ∈ S, N i j * (v i - v j) ^ 2 := by
    have hterm : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ N i j * (v i - v j) ^ 2 := by
      intro i hi j hj
      rcases eq_or_ne i j with h | h
      · subst h; simp
      · exact mul_nonneg (hposN i hi j hj h).le (sq_nonneg _)
    have hij : i0 ≠ j0 := fun h => hne (h ▸ rfl)
    have h1 : 0 < N i0 j0 * (v i0 - v j0) ^ 2 :=
      mul_pos (hposN i0 hi0 j0 hj0 hij) (by
        have : v i0 - v j0 ≠ 0 := sub_ne_zero.2 hne
        positivity)
    calc (0 : ℝ) < N i0 j0 * (v i0 - v j0) ^ 2 := h1
      _ ≤ ∑ j ∈ S, N i0 j * (v i0 - v j) ^ 2 :=
          Finset.single_le_sum (f := fun j => N i0 j * (v i0 - v j) ^ 2)
            (fun j hj => hterm i0 hi0 j hj) hj0
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, N i j * (v i - v j) ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ j ∈ S, N i j * (v i - v j) ^ 2)
            (fun i hi => Finset.sum_nonneg (fun j hj => hterm i hi j hj)) hi0
  linarith

lemma coreB (x y : ι → ℝ) (S : Finset ι) (n : ℝ) (hn : (S.card : ℝ) = n)
    (hx : ∑ i ∈ S, x i ^ 2 = 1) (hy : ∑ i ∈ S, y i ^ 2 = 1) (hxy : ∑ i ∈ S, x i * y i = 0)
    (hbig : ∀ i ∈ S, 1 < n * (x i ^ 2 + y i ^ 2)) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ u1 u2 : ℝ,
      (u1 ^ 2 + u2 ^ 2) / n ≤ (x i * u1 + y i * u2) ^ 2 + (x j * u1 + y j * u2) ^ 2 := by
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h] at hx; simp at hx
    · exact h
  have hnpos : 0 < n := by rw [← hn]; exact_mod_cast hSne.card_pos
  have hsumc : ∀ c : ℝ, ∑ i ∈ S, c = n * c := by
    intro c; rw [Finset.sum_const, nsmul_eq_mul, hn]
  have ha : ∑ i ∈ S, (x i ^ 2 + y i ^ 2) = 2 := by
    rw [Finset.sum_add_distrib, hx, hy]; norm_num
  -- pair criterion
  suffices hpair : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (x i * x j + y i * y j) ^ 2 ≤
      (x i ^ 2 + y i ^ 2 - 1 / n) * (x j ^ 2 + y j ^ 2 - 1 / n) by
    obtain ⟨i, hi, j, hj, hij, h⟩ := hpair
    refine ⟨i, hi, j, hj, hij, fun u1 u2 => ?_⟩
    have hbi := hbig i hi
    have hbj := hbig j hj
    have hsi : 0 < x i ^ 2 + y i ^ 2 - 1 / n := by
      rw [sub_pos, div_lt_iff₀ hnpos]; linarith
    have hsj : 0 < x j ^ 2 + y j ^ 2 - 1 / n := by
      rw [sub_pos, div_lt_iff₀ hnpos]; linarith
    have hdet : (x i * y i + x j * y j) ^ 2 ≤
        (x i ^ 2 + x j ^ 2 - 1 / n) * (y i ^ 2 + y j ^ 2 - 1 / n) := by
      nlinarith
    have h11 : 0 ≤ x i ^ 2 + x j ^ 2 - 1 / n := by
      by_contra hc; push Not at hc
      have : y i ^ 2 + y j ^ 2 - 1 / n ≤ 0 := by nlinarith [sq_nonneg (x i * y i + x j * y j)]
      linarith
    have h22 : 0 ≤ y i ^ 2 + y j ^ 2 - 1 / n := by
      by_contra hc; push Not at hc
      have : x i ^ 2 + x j ^ 2 - 1 / n ≤ 0 := by nlinarith [sq_nonneg (x i * y i + x j * y j)]
      linarith
    have := psd2 _ _ _ u1 u2 h11 h22 hdet
    have e : (x i * u1 + y i * u2) ^ 2 + (x j * u1 + y j * u2) ^ 2 - (u1 ^ 2 + u2 ^ 2) / n =
      (x i ^ 2 + x j ^ 2 - 1 / n) * u1 ^ 2 + 2 * (x i * y i + x j * y j) * u1 * u2 +
        (y i ^ 2 + y j ^ 2 - 1 / n) * u2 ^ 2 := by field_simp; ring
    linarith
  by_contra hcon
  push Not at hcon
  -- the test vector
  set c1 : ι → ℝ := fun i => x i ^ 2 - y i ^ 2 with hc1
  set c2 : ι → ℝ := fun i => 2 * x i * y i with hc2
  set z : ι → ℝ := fun i => x i ^ 2 + y i ^ 2 - 2 / n with hz
  have hc1s : ∑ i ∈ S, c1 i = 0 := by
    simp only [hc1]; rw [Finset.sum_sub_distrib, hx, hy]; ring
  have hc2s : ∑ i ∈ S, c2 i = 0 := by
    simp only [hc2]
    rw [show (∑ i ∈ S, 2 * x i * y i) = 2 * ∑ i ∈ S, x i * y i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), hxy]; ring
  have hZ : ∑ i ∈ S, z i ^ 2 = ∑ i ∈ S, c1 i ^ 2 + ∑ i ∈ S, c2 i ^ 2 - 4 / n := by
    have e : ∀ i, z i ^ 2 = c1 i ^ 2 + c2 i ^ 2 + (-(4 / n)) * (x i ^ 2 + y i ^ 2)
        + 4 / n ^ 2 := by intro i; simp only [hz, hc1, hc2]; ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hsumc]
    field_simp; ring
  obtain ⟨μ, ν, hpos, hF⟩ := alg (∑ i ∈ S, c1 i ^ 2) (∑ i ∈ S, c1 i * c2 i) (∑ i ∈ S, c2 i ^ 2)
    (∑ i ∈ S, c1 i * z i) (∑ i ∈ S, c2 i * z i) (∑ i ∈ S, z i ^ 2) n hnpos
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    (Finset.sum_mul_sq_le_sq_mul_sq S c1 c2) hZ (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    (by
      intro μ ν
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => μ * c1 i + ν * c2 i) z
      have e1 : ∑ i ∈ S, (μ * c1 i + ν * c2 i) * z i = μ * ∑ i ∈ S, c1 i * z i + ν * ∑ i ∈ S, c2 i * z i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have e2 : ∑ i ∈ S, (μ * c1 i + ν * c2 i) ^ 2 = μ ^ 2 * ∑ i ∈ S, c1 i ^ 2 +
          2 * μ * ν * ∑ i ∈ S, c1 i * c2 i + ν ^ 2 * ∑ i ∈ S, c2 i ^ 2 := by
        rw [← sum_comb]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [e1, e2] at h; exact h)
  set v : ι → ℝ := fun i => μ * c1 i + ν * c2 i with hv
  have hvs : ∑ i ∈ S, v i = 0 := by
    simp only [hv]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1s, hc2s]
    ring
  have hv2 : ∑ i ∈ S, v i ^ 2 = μ ^ 2 * ∑ i ∈ S, c1 i ^ 2 +
      2 * μ * ν * ∑ i ∈ S, c1 i * c2 i + ν ^ 2 * ∑ i ∈ S, c2 i ^ 2 := by
    rw [← sum_comb]; exact Finset.sum_congr rfl (fun i _ => by simp only [hv]; ring)
  have hvc1 : ∑ i ∈ S, v i * c1 i = μ * ∑ i ∈ S, c1 i ^ 2 + ν * ∑ i ∈ S, c1 i * c2 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hv]; ring)
  have hvc2 : ∑ i ∈ S, v i * c2 i = μ * ∑ i ∈ S, c1 i * c2 i + ν * ∑ i ∈ S, c2 i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hv]; ring)
  have hvz : ∑ i ∈ S, v i * z i = μ * ∑ i ∈ S, c1 i * z i + ν * ∑ i ∈ S, c2 i * z i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hv]; ring)
  -- P, R, T
  set P := ∑ i ∈ S, v i * x i ^ 2 with hP
  set R := ∑ i ∈ S, v i * (x i * y i) with hR
  set T := ∑ i ∈ S, v i * y i ^ 2 with hT
  have hPT1 : P - T = ∑ i ∈ S, v i * c1 i := by
    rw [hP, hT, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hc1]; ring)
  have hPT2 : 2 * R = ∑ i ∈ S, v i * c2 i := by
    rw [hR, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hc2]; ring)
  have hPT3 : P + T = ∑ i ∈ S, v i * z i := by
    have : ∑ i ∈ S, v i * z i = P + T + (-(2 / n)) * ∑ i ∈ S, v i := by
      rw [hP, hT, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by simp only [hz]; ring)
    rw [this, hvs]; ring
  -- the quadratic form
  set N : ι → ι → ℝ := fun i j => (x i * x j + y i * y j) ^ 2 -
      (x i ^ 2 + y i ^ 2 - 1 / n) * (x j ^ 2 + y j ^ 2 - 1 / n) with hN
  have hq : ∑ i ∈ S, ∑ j ∈ S, N i j * v i * v j = P * P + 2 * (R * R) + T * T - (P + T) ^ 2 := by
    have hs : ∑ i ∈ S, v i * (x i ^ 2 + y i ^ 2 - 1 / n) = P + T := by
      have : ∑ i ∈ S, v i * (x i ^ 2 + y i ^ 2 - 1 / n) = P + T + (-(1 / n)) * ∑ i ∈ S, v i := by
        rw [hP, hT, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hvs]; ring
    have e : ∀ i j, N i j * v i * v j = (v i * x i ^ 2) * (v j * x j ^ 2) +
        2 * ((v i * (x i * y i)) * (v j * (x j * y j))) + (v i * y i ^ 2) * (v j * y j ^ 2) -
        (v i * (x i ^ 2 + y i ^ 2 - 1 / n)) * (v j * (x j ^ 2 + y j ^ 2 - 1 / n)) := by
      intro i j; simp only [hN]; ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hs, ← hP, ← hR, ← hT]; ring
  have hrow : ∀ i ∈ S, ∑ j ∈ S, N i j = 1 / n := by
    intro i _
    have e : ∀ j, N i j = x i ^ 2 * x j ^ 2 + (2 * x i * y i) * (x j * y j) + y i ^ 2 * y j ^ 2
        - (x i ^ 2 + y i ^ 2 - 1 / n) * (x j ^ 2 + y j ^ 2) + (x i ^ 2 + y i ^ 2 - 1 / n) * (1 / n) := by
      intro j; simp only [hN]; ring
    rw [Finset.sum_congr rfl (fun j _ => e j)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy, hxy, ha,
      hsumc]
    field_simp; ring
  -- find two coordinates of v that differ
  have hvpos : 0 < ∑ i ∈ S, v i ^ 2 := by rw [hv2]; exact hpos
  obtain ⟨i0, hi0, hvi0⟩ : ∃ i ∈ S, v i ≠ 0 := by
    by_contra h; push Not at h
    have : ∑ i ∈ S, v i ^ 2 = 0 := Finset.sum_eq_zero (fun i hi => by rw [h i hi]; ring)
    linarith
  obtain ⟨j0, hj0, hne⟩ : ∃ j ∈ S, v i0 ≠ v j := by
    by_contra h; push Not at h
    have : ∑ i ∈ S, v i = n * v i0 := by
      rw [← hsumc]; exact Finset.sum_congr rfl (fun j hj => (h j hj).symm)
    rw [hvs] at this
    have : v i0 = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith
      · exact h
    exact hvi0 this
  refine no_pos S N v n (fun i j => by simp only [hN]; ring) hrow
    (fun i hi j hj hij => by simp only [hN]; linarith [hcon i hi j hj hij]) ?_ i0 j0 hi0 hj0 hne
  rw [hq]
  have := hF
  rw [← hvc1, ← hvc2, ← hvz, ← hv2, ← hPT1, ← hPT2, ← hPT3] at this
  have e : P * P + 2 * (R * R) + T * T - (P + T) ^ 2 =
      ((P - T) ^ 2 + (2 * R) ^ 2 - (P + T) ^ 2) / 2 := by ring
  rw [e]
  have : 0 ≤ 2 / n * ∑ i ∈ S, v i ^ 2 := by positivity
  have e2 : 2 / n * ∑ i ∈ S, v i ^ 2 = 2 * ((∑ i ∈ S, v i ^ 2) / n) := by ring
  linarith

lemma qpos (α β γ u1 u2 : ℝ) (hα : 0 < α) (hd : β ^ 2 < α * γ) (hu : u2 ≠ 0) :
    0 < α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2 := by
  have e : α * (α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2) =
      (α * u1 + β * u2) ^ 2 + (α * γ - β ^ 2) * u2 ^ 2 := by ring
  have : 0 < u2 ^ 2 := by positivity
  have : 0 < α * (α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2) := by
    rw [e]; nlinarith [sq_nonneg (α * u1 + β * u2), mul_pos (sub_pos.2 hd) this]
  exact pos_of_mul_pos_right this hα.le

lemma caseB (x y : ι → ℝ) (S : Finset ι) (m : ℕ) (hS : S.card = m + 2) (α β γ : ℝ)
    (hx : ∑ i ∈ S, x i ^ 2 = α) (hxy : ∑ i ∈ S, x i * y i = β) (hy : ∑ i ∈ S, y i ^ 2 = γ)
    (hα : 0 < α) (hd : β ^ 2 < α * γ)
    (hB : ∀ i ∈ S, ∃ u1 u2 : ℝ, α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2 <
      ((m : ℝ) + 2) * (x i * u1 + y i * u2) ^ 2) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ u1 u2 : ℝ, (α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2) / ((m : ℝ) + 2)
      ≤ (x i * u1 + y i * u2) ^ 2 + (x j * u1 + y j * u2) ^ 2 := by
  have hγ : 0 < γ := by
    by_contra h; push Not at h; nlinarith [sq_nonneg β]
  have hD : 0 < α * γ - β ^ 2 := by linarith
  set g := Real.sqrt γ with hg
  set e := Real.sqrt (γ * (α * γ - β ^ 2)) with he
  have hg0 : 0 < g := Real.sqrt_pos.2 hγ
  have he0 : 0 < e := Real.sqrt_pos.2 (mul_pos hγ hD)
  have hg2 : g ^ 2 = γ := Real.sq_sqrt hγ.le
  have he2 : e ^ 2 = γ * (α * γ - β ^ 2) := Real.sq_sqrt (mul_pos hγ hD).le
  set x' : ι → ℝ := fun i => (γ * x i - β * y i) / e with hx'
  set y' : ι → ℝ := fun i => y i / g with hy'
  have key : ∀ i u1 u2, x i * u1 + y i * u2 =
      x' i * (e * u1 / γ) + y' i * (g * (β * u1 / γ + u2)) := by
    intro i u1 u2; simp only [hx', hy']; field_simp; ring
  have keyQ : ∀ u1 u2 : ℝ, α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2 =
      (e * u1 / γ) ^ 2 + (g * (β * u1 / γ + u2)) ^ 2 := by
    intro u1 u2
    rw [div_pow, mul_pow, mul_pow, he2, hg2]; field_simp; ring
  have hx1 : ∑ i ∈ S, x' i ^ 2 = 1 := by
    have : ∑ i ∈ S, x' i ^ 2 = (γ ^ 2 * ∑ i ∈ S, x i ^ 2 + (-2 * γ * β) * ∑ i ∈ S, x i * y i
        + β ^ 2 * ∑ i ∈ S, y i ^ 2) / e ^ 2 := by
      rw [← sum_comb, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by simp only [hx']; field_simp; ring)
    rw [this, hx, hxy, hy, he2, div_eq_one_iff_eq (by positivity)]; ring
  have hy1 : ∑ i ∈ S, y' i ^ 2 = 1 := by
    have : ∑ i ∈ S, y' i ^ 2 = (∑ i ∈ S, y i ^ 2) / g ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by simp only [hy']; field_simp)
    rw [this, hy, hg2, div_self hγ.ne']
  have hxy1 : ∑ i ∈ S, x' i * y' i = 0 := by
    have : ∑ i ∈ S, x' i * y' i = (γ * ∑ i ∈ S, x i * y i + (-β) * ∑ i ∈ S, y i ^ 2
        + 0 * ∑ i ∈ S, x i) / (e * g) := by
      rw [← sum_comb, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by simp only [hx', hy']; field_simp; ring)
    rw [this, hxy, hy]; ring
  obtain ⟨i, hi, j, hj, hij, h⟩ := coreB x' y' S ((m : ℝ) + 2) (by rw [hS]; push_cast; ring)
    hx1 hy1 hxy1 (by
      intro i hi
      obtain ⟨u1, u2, hu⟩ := hB i hi
      rw [keyQ, key] at hu
      set a := e * u1 / γ
      set b := g * (β * u1 / γ + u2)
      have hcs : (x' i * a + y' i * b) ^ 2 ≤ (x' i ^ 2 + y' i ^ 2) * (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (x' i * b - y' i * a)]
      have hm : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
      have := mul_le_mul_of_nonneg_left hcs hm
      by_contra hc; push Not at hc
      have : ((m : ℝ) + 2) * (x' i ^ 2 + y' i ^ 2) * (a ^ 2 + b ^ 2) ≤ a ^ 2 + b ^ 2 := by
        have : 0 ≤ a ^ 2 + b ^ 2 := by positivity
        nlinarith
      nlinarith)
  refine ⟨i, hi, j, hj, hij, fun u1 u2 => ?_⟩
  rw [keyQ, key i, key j]
  exact h _ _

lemma claim (x y : ι → ℝ) : ∀ (m : ℕ) (S : Finset ι), S.card = m + 1 → ∀ α β γ : ℝ,
    ∑ i ∈ S, x i ^ 2 = α → ∑ i ∈ S, x i * y i = β → ∑ i ∈ S, y i ^ 2 = γ →
    0 < α → β ^ 2 < α * γ →
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ u1 u2 : ℝ, (α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2) / ((m : ℝ) + 1)
      ≤ (x i * u1 + y i * u2) ^ 2 + (x j * u1 + y j * u2) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro S hS α β γ hx hxy hy hα hd
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hS
    simp only [Finset.sum_singleton] at hx hxy hy
    exfalso; rw [← hx, ← hxy, ← hy] at hd; nlinarith
  | succ m ih =>
    intro S hS α β γ hx hxy hy hα hd
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    by_cases hA : ∃ i ∈ S, ∀ u1 u2 : ℝ, ((m : ℝ) + 2) * (x i * u1 + y i * u2) ^ 2 ≤
        α * u1 ^ 2 + 2 * β * u1 * u2 + γ * u2 ^ 2
    · obtain ⟨k, hk, hkA⟩ := hA
      have hcard : (S.erase k).card = m + 1 := by rw [Finset.card_erase_of_mem hk, hS]; rfl
      have hx' := Finset.sum_erase_eq_sub (f := fun i => x i ^ 2) hk
      have hxy' := Finset.sum_erase_eq_sub (f := fun i => x i * y i) hk
      have hy' := Finset.sum_erase_eq_sub (f := fun i => y i ^ 2) hk
      rw [hx] at hx'; rw [hxy] at hxy'; rw [hy] at hy'
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hα' : 0 < α - x k ^ 2 := by
        have := hkA 1 0
        simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at this
        nlinarith
      have hd' : (β - x k * y k) ^ 2 < (α - x k ^ 2) * (γ - y k ^ 2) := by
        have h1 := hkA (β - x k * y k) (-(α - x k ^ 2))
        have h2 := qpos α β γ (β - x k * y k) (-(α - x k ^ 2)) hα hd (by linarith)
        have e : (α - x k ^ 2) * (β - x k * y k) ^ 2 + 2 * (β - x k * y k) * (β - x k * y k) *
            (-(α - x k ^ 2)) + (γ - y k ^ 2) * (-(α - x k ^ 2)) ^ 2 =
            (α - x k ^ 2) * ((α - x k ^ 2) * (γ - y k ^ 2) - (β - x k * y k) ^ 2) := by ring
        have h3 : 0 < (α - x k ^ 2) * ((α - x k ^ 2) * (γ - y k ^ 2) - (β - x k * y k) ^ 2) := by
          rw [← e]; nlinarith
        have := pos_of_mul_pos_right h3 hα'.le
        linarith
      obtain ⟨i, hi, j, hj, hij, h⟩ := ih (S.erase k) hcard _ _ _ hx' hxy' hy' hα' hd'
      refine ⟨i, Finset.mem_of_mem_erase hi, j, Finset.mem_of_mem_erase hj, hij, fun u1 u2 => ?_⟩
      refine le_trans ?_ (h u1 u2)
      have hku := hkA u1 u2
      rw [div_le_div_iff₀ (by positivity) hm]
      nlinarith
    · push Not at hA
      exact caseB x y S m (by rw [hS]) α β γ hx hxy hy hα hd hA

open Matrix in
theorem mainthm : ∀ (n : ℕ) (U : Matrix (Fin n) (Fin 2) ℝ), 2 < n → Uᵀ * U = 1 →
    ∃ i j : Fin n, i ≠ j ∧ ∀ v : Fin 2 → ℝ,
      (v ⬝ᵥ v) / n ≤ (U.submatrix ![i, j] id *ᵥ v) ⬝ᵥ (U.submatrix ![i, j] id *ᵥ v) := by
  intro n U hn hU
  have h00 := congrFun (congrFun hU 0) 0
  have h01 := congrFun (congrFun hU 0) 1
  have h11 := congrFun (congrFun hU 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h00 h01 h11
  simp at h00 h01 h11
  obtain ⟨i, -, j, -, hij, h⟩ := claim (fun i => U i 0) (fun i => U i 1) (n - 1) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; omega) 1 0 1
    (by simpa [sq] using h00) (by simpa using h01) (by simpa [sq] using h11) one_pos (by norm_num)
  refine ⟨i, j, hij, fun v => ?_⟩
  have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have := h (v 0) (v 1)
  rw [hc] at this
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply, id,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  convert this using 2 <;> ring

private lemma main_proof : type_of% @OMA.S_arxiv_2604_05944.main := mainthm

end OMA.P_arxiv_2604_05944

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_05944.main :=
  OMA.P_arxiv_2604_05944.main_proof
