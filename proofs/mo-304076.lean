import OMAStatements.S_mo_304076
import Mathlib

/-!
Proof of `OMA.S_mo_304076.main`:

For any vectors `a, b, c : Fin n → ℝ` and `p ≥ 1`, let `M j k := det2 b c j k` (which is
antisymmetric) and `T A M i j k := A i * M j k - A j * M i k + A k * M i j`. We establish the
three endpoint bounds for the bilinear operator `T` over `ℂ`:
- `p = 1`: `‖T A M‖₁ ≤ ‖A‖₁ ‖M‖₁` (by the triangle inequality and disjointness of index regions).
- `p = 2`: `‖T A M‖₂² = ‖A‖₂² ‖M‖₂² - ∑_k ‖∑_i A_i conj(M_{ki})‖² ≤ ‖A‖₂² ‖M‖₂²`.
- `p = ∞`: `‖T A M‖_∞ ≤ 3 ‖A‖_∞ ‖M‖_∞`.

We then interpolate between `p = 1` and `p = 2` (giving constant `1`) and between `p = 2` and
`p = ∞` (giving constant `3^{1 - 2/p}`) using Hadamard's three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`).
-/

namespace OMA.P_mo_304076

open Complex Finset

/-! ### Part 1: Bilinear operator `T` and the three endpoint bounds (`p = 1, 2, ∞`) -/

private def T {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ) (i j k : Fin n) : ℂ :=
  A i * M j k - A j * M i k + A k * M i j

private def IsAntisym {n : ℕ} (M : Fin n → Fin n → ℂ) : Prop :=
  (∀ i j, M j i = -M i j) ∧ (∀ i, M i i = 0)

private lemma T_norm_le {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ) (i j k : Fin n) :
    ‖T A M i j k‖ ≤ ‖A i‖ * ‖M j k‖ + ‖A j‖ * ‖M i k‖ + ‖A k‖ * ‖M i j‖ := by
  unfold T
  calc
    ‖A i * M j k - A j * M i k + A k * M i j‖
      ≤ ‖A i * M j k - A j * M i k‖ + ‖A k * M i j‖ := norm_add_le _ _
    _ ≤ (‖A i * M j k‖ + ‖A j * M i k‖) + ‖A k * M i j‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = ‖A i‖ * ‖M j k‖ + ‖A j‖ * ‖M i k‖ + ‖A k‖ * ‖M i j‖ := by
        simp only [norm_mul]

/-- `L¹` endpoint bound: `‖T A M‖₁ ≤ ‖A‖₁ ‖M‖₁`. -/
private lemma bound_p1 {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then ‖T A M i j k‖ else 0) ≤
      (∑ i : Fin n, ‖A i‖) * (∑ j : Fin n, ∑ k : Fin n, if j < k then ‖M j k‖ else 0) := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then ‖T A M i j k‖ else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖A i‖ * ‖M j k‖ else 0) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖A j‖ * ‖M i k‖ else 0) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖A k‖ * ‖M i j‖ else 0) := by
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    split_ifs
    · exact T_norm_le A M i j k
    · norm_num
  have hs1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖A i‖ * ‖M j k‖ else 0) =
      ∑ t : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        if t < r ∧ r < s then ‖A t‖ * ‖M r s‖ else 0 := rfl
  have hs2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖A j‖ * ‖M i k‖ else 0) =
      ∑ t : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        if r < t ∧ t < s then ‖A t‖ * ‖M r s‖ else 0 := by
    rw [Finset.sum_comm]
  have hs3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖A k‖ * ‖M i j‖ else 0) =
      ∑ t : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        if r < s ∧ s < t then ‖A t‖ * ‖M r s‖ else 0 := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (if i < j ∧ j < k then ‖A k‖ * ‖M i j‖ else 0)
        = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (if i < j ∧ j < k then ‖A k‖ * ‖M i j‖ else 0) :=
            sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (if i < j ∧ j < k then ‖A k‖ * ‖M i j‖ else 0) := Finset.sum_comm
  have hrhs : (∑ i : Fin n, ‖A i‖) * (∑ j : Fin n, ∑ k : Fin n, if j < k then ‖M j k‖ else 0) =
      ∑ t : Fin n, ∑ r : Fin n, ∑ s : Fin n, if r < s then ‖A t‖ * ‖M r s‖ else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [hrhs]
  refine h1.trans ?_
  rw [hs1, hs2, hs3]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun t _ => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
  have hnn : 0 ≤ ‖A t‖ * ‖M r s‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases hrs : r < s
  · by_cases htr : t < r
    · have hrt : ¬ r < t := lt_asymm htr
      have hst : ¬ s < t := lt_asymm (lt_trans htr hrs)
      simp [hrs, htr, hrt, hst]
    · by_cases hts : t < s
      · have hst : ¬ s < t := lt_asymm hts
        by_cases hrt : r < t
        · simp [hrs, htr, hrt, hts, hst]
        · simp [hrs, htr, hrt, hst, hnn]
      · have h1' : ¬ (r < t ∧ t < s) := fun h => hts h.2
        by_cases hst : s < t
        · simp [hrs, htr, h1', hst]
        · simp [hrs, htr, h1', hst, hnn]
  · have h1' : ¬ (t < r ∧ r < s) := fun h => hrs h.2
    have h2' : ¬ (r < t ∧ t < s) := fun h => hrs (lt_trans h.1 h.2)
    simp [hrs, h1', h2']

private lemma T_eq_cyclic {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ)
    (hM : IsAntisym M) (i j k : Fin n) :
    T A M i j k = A i * M j k + A j * M k i + A k * M i j := by
  unfold T
  rw [hM.1 i k]
  ring

private lemma T_swap12 {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ)
    (hM : IsAntisym M) (i j k : Fin n) :
    T A M j i k = -T A M i j k := by
  rw [T_eq_cyclic A M hM, T_eq_cyclic A M hM, hM.1 i j, hM.1 i k, hM.1 k j]
  ring

private lemma T_swap23 {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ)
    (hM : IsAntisym M) (i j k : Fin n) :
    T A M i k j = -T A M i j k := by
  rw [T_eq_cyclic A M hM, T_eq_cyclic A M hM, hM.1 j k, hM.1 j i, hM.1 i k]
  ring

private lemma T_diag12 {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ)
    (hM : IsAntisym M) (i k : Fin n) : T A M i i k = 0 := by
  rw [T_eq_cyclic A M hM, hM.2 i, hM.1 i k]
  ring

private lemma T_diag23 {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ)
    (hM : IsAntisym M) (i j : Fin n) : T A M i j j = 0 := by
  rw [T_eq_cyclic A M hM, hM.2 j, hM.1 i j]
  ring

private lemma T_diag13 {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ)
    (hM : IsAntisym M) (i j : Fin n) : T A M i j i = 0 := by
  rw [T_eq_cyclic A M hM, hM.2 i, hM.1 i j]
  ring

/-- `L²` endpoint bound: `‖T A M‖₂² ≤ ‖A‖₂² ‖M‖₂²`. -/
private lemma bound_p2 {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ) (hM : IsAntisym M) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then ‖T A M i j k‖ ^ 2 else 0) ≤
      (∑ i : Fin n, ‖A i‖ ^ 2) *
        (∑ j : Fin n, ∑ k : Fin n, if j < k then ‖M j k‖ ^ 2 else 0) := by
  -- Step 1: 6 * ∑_{i<j<k} ‖T i j k‖^2 = ∑_{i,j,k} ‖T i j k‖^2
  let g : Fin n → Fin n → Fin n → ℝ := fun i j k => ‖T A M i j k‖ ^ 2
  have hg12 : ∀ i j k, g j i k = g i j k := fun i j k => by
    show ‖T A M j i k‖ ^ 2 = ‖T A M i j k‖ ^ 2
    rw [T_swap12 A M hM, norm_neg]
  have hg23 : ∀ i j k, g i k j = g i j k := fun i j k => by
    show ‖T A M i k j‖ ^ 2 = ‖T A M i j k‖ ^ 2
    rw [T_swap23 A M hM, norm_neg]
  have hg_sym : ∀ i j k,
      g i j k =
        (if i < j ∧ j < k then g i j k else 0) +
        (if i < k ∧ k < j then g i j k else 0) +
        (if j < i ∧ i < k then g i j k else 0) +
        (if j < k ∧ k < i then g i j k else 0) +
        (if k < i ∧ i < j then g i j k else 0) +
        (if k < j ∧ j < i then g i j k else 0) := by
    intro i j k
    by_cases hij : i = j
    · subst hij; simp [g, T_diag12 A M hM]
    by_cases hjk : j = k
    · subst hjk; simp [g, T_diag23 A M hM]
    by_cases hik : i = k
    · subst hik; simp [g, T_diag13 A M hM]
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
    simp only [Fin.lt_def]
    split_ifs <;> first | (ring; done) | (exfalso; omega)
  have h6 : 6 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then g i j k else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k := by
    have hS : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k =
        (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0) +
        (∑ i, ∑ j, ∑ k, if i < k ∧ k < j then g i j k else 0) +
        (∑ i, ∑ j, ∑ k, if j < i ∧ i < k then g i j k else 0) +
        (∑ i, ∑ j, ∑ k, if j < k ∧ k < i then g i j k else 0) +
        (∑ i, ∑ j, ∑ k, if k < i ∧ i < j then g i j k else 0) +
        (∑ i, ∑ j, ∑ k, if k < j ∧ j < i then g i j k else 0) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => hg_sym i j k
    have e2 : (∑ i, ∑ j, ∑ k, if i < k ∧ k < j then g i j k else 0) =
        ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hg23]
    have e3 : (∑ i, ∑ j, ∑ k, if j < i ∧ i < k then g i j k else 0) =
        ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hg12]
    have e4 : (∑ i, ∑ j, ∑ k, if j < k ∧ k < i then g i j k else 0) =
        ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0 := by
      calc
        ∑ i, ∑ j, ∑ k, (if j < k ∧ k < i then g i j k else 0)
          = ∑ j, ∑ i, ∑ k, (if j < k ∧ k < i then g i j k else 0) := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, (if j < k ∧ k < i then g i j k else 0) :=
            sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, (if i < j ∧ j < k then g i j k else 0) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
              rw [hg12, hg23]
    have e5 : (∑ i, ∑ j, ∑ k, if k < i ∧ i < j then g i j k else 0) =
        ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0 := by
      calc
        ∑ i, ∑ j, ∑ k, (if k < i ∧ i < j then g i j k else 0)
          = ∑ i, ∑ k, ∑ j, (if k < i ∧ i < j then g i j k else 0) :=
            sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (if k < i ∧ i < j then g i j k else 0) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, (if i < j ∧ j < k then g i j k else 0) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
              rw [hg23, hg12]
    have e6 : (∑ i, ∑ j, ∑ k, if k < j ∧ j < i then g i j k else 0) =
        ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0 := by
      calc
        ∑ i, ∑ j, ∑ k, (if k < j ∧ j < i then g i j k else 0)
          = ∑ i, ∑ k, ∑ j, (if k < j ∧ j < i then g i j k else 0) :=
            sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (if k < j ∧ j < i then g i j k else 0) := Finset.sum_comm
        _ = ∑ k, ∑ j, ∑ i, (if k < j ∧ j < i then g i j k else 0) :=
            sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, (if i < j ∧ j < k then g i j k else 0) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
              rw [hg12, hg23, hg12]
    rw [hS, e2, e3, e4, e5, e6]
    ring
  -- Step 2: 2 * ∑_{j<k} ‖M j k‖^2 = ∑_{j,k} ‖M j k‖^2
  have h2M : 2 * (∑ j : Fin n, ∑ k : Fin n, if j < k then ‖M j k‖ ^ 2 else 0) =
      ∑ j : Fin n, ∑ k : Fin n, ‖M j k‖ ^ 2 := by
    have hsplit : ∀ j k : Fin n,
        ‖M j k‖ ^ 2 = (if j < k then ‖M j k‖ ^ 2 else 0) + (if k < j then ‖M j k‖ ^ 2 else 0) := by
      intro j k
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · simp [hjk, not_lt.mpr hjk.le]
      · simp [hM.2 j]
      · simp [hkj, not_lt.mpr hkj.le]
    have hS : ∑ j : Fin n, ∑ k : Fin n, ‖M j k‖ ^ 2 =
        (∑ j, ∑ k, if j < k then ‖M j k‖ ^ 2 else 0) +
        (∑ j, ∑ k, if k < j then ‖M j k‖ ^ 2 else 0) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => hsplit j k
    have hswap : (∑ j : Fin n, ∑ k : Fin n, if k < j then ‖M j k‖ ^ 2 else 0) =
        ∑ j : Fin n, ∑ k : Fin n, if j < k then ‖M j k‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
        rw [hM.1 j k, norm_neg]
    rw [hS, hswap]
    ring
  -- Step 3: Expand ∑_{i,j,k} ‖A_i M_{jk} + A_j M_{ki} + A_k M_{ij}‖^2
  have hexpand : ∀ u v w : ℂ,
      ‖u + v + w‖ ^ 2 =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 +
          2 * (u * star v).re + 2 * (v * star w).re + 2 * (w * star u).re := by
    intro u v w
    have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hn (u + v + w), hn u, hn v, hn w]
    have hre : ∀ x y : ℂ, (y * star x).re = (x * star y).re := fun x y => by
      have : y * star x = star (x * star y) := by simp [mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    have halg : (u + v + w) * star (u + v + w) =
        u * star u + v * star v + w * star w +
          (u * star v + v * star u) + (v * star w + w * star v) + (w * star u + u * star w) := by
      simp only [star_add]
      ring
    rw [halg]
    simp only [Complex.add_re]
    rw [hre u v, hre v w, hre w u]
    ring
  have hcross : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      ((A i * M j k) * star (A j * M k i)).re ≤ 0 := by
    have hre_sum : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ((A i * M j k) * star (A j * M k i)).re =
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (A i * M j k) * star (A j * M k i)).re := by
      simp only [Complex.re_sum]
      calc
        ∑ i, ∑ j, ∑ k, ((A i * M j k) * star (A j * M k i)).re
          = ∑ i, ∑ k, ∑ j, ((A i * M j k) * star (A j * M k i)).re :=
              sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ((A i * M j k) * star (A j * M k i)).re := Finset.sum_comm
    rw [hre_sum, Complex.re_sum]
    refine sum_nonpos fun k _ => ?_
    let S : ℂ := ∑ i : Fin n, A i * star (M k i)
    have hfac : ∑ i : Fin n, ∑ j : Fin n, (A i * M j k) * star (A j * M k i) = -(S * star S) := by
      have hterm : ∀ i j : Fin n,
          (A i * M j k) * star (A j * M k i) = -((A i * star (M k i)) * star (A j * star (M k j))) := by
        intro i j
        simp only [star_mul, star_star]
        rw [hM.1 k j]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [S, star_sum]
    rw [hfac, Complex.neg_re, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    linarith [sq_nonneg ‖S‖]
  have hmain : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k ≤
      3 * ((∑ i : Fin n, ‖A i‖ ^ 2) * (∑ j : Fin n, ∑ k : Fin n, ‖M j k‖ ^ 2)) := by
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k =
        (∑ i, ∑ j, ∑ k, ‖A i * M j k‖ ^ 2) +
        (∑ i, ∑ j, ∑ k, ‖A j * M k i‖ ^ 2) +
        (∑ i, ∑ j, ∑ k, ‖A k * M i j‖ ^ 2) +
        2 * (∑ i, ∑ j, ∑ k, ((A i * M j k) * star (A j * M k i)).re) +
        2 * (∑ i, ∑ j, ∑ k, ((A j * M k i) * star (A k * M i j)).re) +
        2 * (∑ i, ∑ j, ∑ k, ((A k * M i j) * star (A i * M j k)).re) := by
      simp only [Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [g, T_eq_cyclic A M hM, hexpand]
    have hd1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖A i * M j k‖ ^ 2) =
        (∑ i : Fin n, ‖A i‖ ^ 2) * (∑ j : Fin n, ∑ k : Fin n, ‖M j k‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [norm_mul, mul_pow]
    have hd2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖A j * M k i‖ ^ 2) =
        (∑ i : Fin n, ‖A i‖ ^ 2) * (∑ j : Fin n, ∑ k : Fin n, ‖M j k‖ ^ 2) := by
      calc
        ∑ i, ∑ j, ∑ k, ‖A j * M k i‖ ^ 2
          = ∑ j, ∑ i, ∑ k, ‖A j * M k i‖ ^ 2 := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ‖A j * M k i‖ ^ 2 := sum_congr rfl fun _ _ => Finset.sum_comm
        _ = (∑ i, ‖A i‖ ^ 2) * (∑ j, ∑ k, ‖M j k‖ ^ 2) := hd1
    have hd3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖A k * M i j‖ ^ 2) =
        (∑ i : Fin n, ‖A i‖ ^ 2) * (∑ j : Fin n, ∑ k : Fin n, ‖M j k‖ ^ 2) := by
      calc
        ∑ i, ∑ j, ∑ k, ‖A k * M i j‖ ^ 2
          = ∑ i, ∑ k, ∑ j, ‖A k * M i j‖ ^ 2 := sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ‖A k * M i j‖ ^ 2 := Finset.sum_comm
        _ = (∑ i, ‖A i‖ ^ 2) * (∑ j, ∑ k, ‖M j k‖ ^ 2) := hd1
    have hc2 : (∑ i, ∑ j, ∑ k, ((A j * M k i) * star (A k * M i j)).re) =
        ∑ i, ∑ j, ∑ k, ((A i * M j k) * star (A j * M k i)).re := by
      calc
        ∑ i, ∑ j, ∑ k, ((A j * M k i) * star (A k * M i j)).re
          = ∑ j, ∑ i, ∑ k, ((A j * M k i) * star (A k * M i j)).re := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ((A j * M k i) * star (A k * M i j)).re :=
            sum_congr rfl fun _ _ => Finset.sum_comm
    have hc3 : (∑ i, ∑ j, ∑ k, ((A k * M i j) * star (A i * M j k)).re) =
        ∑ i, ∑ j, ∑ k, ((A i * M j k) * star (A j * M k i)).re := by
      calc
        ∑ i, ∑ j, ∑ k, ((A k * M i j) * star (A i * M j k)).re
          = ∑ i, ∑ k, ∑ j, ((A k * M i j) * star (A i * M j k)).re :=
            sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ((A k * M i j) * star (A i * M j k)).re := Finset.sum_comm
    rw [hsum_eq, hd1, hd2, hd3, hc2, hc3]
    linarith
  rw [← h2M] at hmain
  change ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if i < j ∧ j < k then g i j k else 0) ≤ _
  linarith [h6, hmain]

/-- `L^∞` endpoint bound: if `‖A i‖ ≤ 1` and `‖M j k‖ ≤ 1`, then `‖T A M i j k‖ ≤ 3`. -/
private lemma bound_pinf {n : ℕ} (A : Fin n → ℂ) (M : Fin n → Fin n → ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hM : ∀ j k, ‖M j k‖ ≤ 1) (i j k : Fin n) :
    ‖T A M i j k‖ ≤ 3 := by
  calc
    ‖T A M i j k‖ ≤ ‖A i‖ * ‖M j k‖ + ‖A j‖ * ‖M i k‖ + ‖A k‖ * ‖M i j‖ := T_norm_le A M i j k
    _ ≤ 1 * 1 + 1 * 1 + 1 * 1 := by
        gcongr <;> [exact hA _; exact hM _ _; exact hA _; exact hM _ _; exact hA _; exact hM _ _]
    _ = 3 := by norm_num

/-! ### Part 2: Analytic family helper and Hadamard three-lines interpolation -/

private noncomputable def signedPow (x : ℝ) (w : ℂ) : ℂ :=
  if x = 0 then 0 else ((Real.sign x : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ w

private lemma signedPow_neg (x : ℝ) (w : ℂ) : signedPow (-x) w = -signedPow x w := by
  unfold signedPow
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [hx, hnx, ↓reduceIte, abs_neg, Real.sign_neg, ofReal_neg, neg_mul]

private lemma signedPow_zero (w : ℂ) : signedPow 0 w = 0 := by simp [signedPow]

private lemma signedPow_one (x : ℝ) : signedPow x 1 = (x : ℂ) := by
  unfold signedPow
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, cpow_one]
    rw [← ofReal_mul]
    congr 1
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private lemma norm_signedPow (x : ℝ) (w : ℂ) (hw : 0 < w.re) :
    ‖signedPow x w‖ = |x| ^ w.re := by
  unfold signedPow
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hw.ne']
  · simp only [hx, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsign : |Real.sign x| = 1 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    rw [hsign, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hx)]

private lemma norm_signedPow_le_one (x : ℝ) (w : ℂ) (hw : w.re = 0) :
    ‖signedPow x w‖ ≤ 1 := by
  unfold signedPow
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsign : |Real.sign x| = 1 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    rw [hsign, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hx), hw, Real.rpow_zero]

private lemma differentiable_signedPow_comp (x : ℝ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun z => signedPow x (g z)) := by
  unfold signedPow
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte]
    exact differentiable_const 0
  · simp only [hx, ↓reduceIte]
    refine Differentiable.const_mul ?_ _
    refine Differentiable.const_cpow hg ?_
    left
    exact ofReal_ne_zero.mpr (abs_pos.mpr hx).ne'

private lemma norm_signedPow_le_on_strip (x : ℝ) (α β : ℝ) {z : ℂ}
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖signedPow x (α + β * z)‖ ≤ max 1 (max (|x| ^ α) (|x| ^ (α + β))) := by
  unfold signedPow
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · simp only [hx, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsign : |Real.sign x| = 1 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    rw [hsign, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hx)]
    have hre : (α + β * z).re = α + β * z.re := by simp
    rw [hre]
    have h0 : 0 ≤ z.re := hz.1
    have h1 : z.re ≤ 1 := hz.2
    have hbound : |x| ^ (α + β * z.re) ≤ max (|x| ^ α) (|x| ^ (α + β)) := by
      by_cases hx1 : 1 ≤ |x|
      · by_cases hβ : 0 ≤ β
        · refine le_trans ?_ (le_max_right _ _)
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
        · refine le_trans ?_ (le_max_left _ _)
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
      · push Not at hx1
        by_cases hβ : 0 ≤ β
        · refine le_trans ?_ (le_max_left _ _)
          exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hx) hx1.le (by nlinarith)
        · refine le_trans ?_ (le_max_right _ _)
          exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hx) hx1.le (by nlinarith)
    exact le_trans hbound (le_max_right _ _)

private lemma normalized_bound_lt2 {n : ℕ} (a : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (hM_anti : ∀ i j, M j i = -M i j) (hM_diag : ∀ i, M i i = 0)
    (p q SD : ℝ) (hp_gt1 : 1 < p) (hp_lt2 : p < 2) (hq_pos : 0 < q) (hSD_pos : 0 < SD)
    (hpq_def : q = p / (p - 1))
    (ha_norm : ∑ i : Fin n, |a i| ^ p = 1)
    (hM_norm : ∑ j : Fin n, ∑ k : Fin n, (if j < k then |M j k| ^ p else 0) = 1)
    (w : Fin n → Fin n → Fin n → ℝ)
    (hw_nonneg : ∀ i j k, 0 ≤ w i j k)
    (hw_norm : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if i < j ∧ j < k then w i j k ^ q else 0) = 1)
    (hdual_val : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (if i < j ∧ j < k then |a i * M j k - a j * M i k + a k * M i j| * w i j k else 0) = SD ^ (1 / p)) :
    SD ^ (1 / p) ≤ 1 := by
  have hp_pos : 0 < p := by linarith
  let D : Fin n → Fin n → Fin n → ℝ := fun i j k => a i * M j k - a j * M i k + a k * M i j
  let θ : ℝ := 2 - 2 / p
  have hθ0 : 0 ≤ θ := by
    simp only [θ]
    have : 2 / p ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
    linarith
  have hθ1 : θ ≤ 1 := by
    simp only [θ]
    have : 1 ≤ 2 / p := by rw [le_div_iff₀ hp_pos]; linarith
    linarith
  let Az : ℂ → Fin n → ℂ := fun z i => signedPow (a i) ((p : ℂ) - ((p / 2 : ℝ) : ℂ) * z)
  let Mz : ℂ → Fin n → Fin n → ℂ := fun z j k => signedPow (M j k) ((p : ℂ) - ((p / 2 : ℝ) : ℂ) * z)
  let Wz : ℂ → Fin n → Fin n → Fin n → ℂ := fun z i j k =>
    ((Real.sign (D i j k) : ℝ) : ℂ) * signedPow (w i j k) (((q / 2 : ℝ) : ℂ) * z)
  let F : ℂ → ℂ := fun z =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then T (Az z) (Mz z) i j k * Wz z i j k else 0
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
      Differentiable.fun_sum fun k _ => ?_
    by_cases h : i < j ∧ j < k
    · simp only [h, ↓reduceIte]
      have hA_d : ∀ t, Differentiable ℂ (fun z => Az z t) := fun t =>
        differentiable_signedPow_comp (a t) ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id))
      have hM_d : ∀ r s, Differentiable ℂ (fun z => Mz z r s) := fun r s =>
        differentiable_signedPow_comp (M r s) ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id))
      have hT_d : Differentiable ℂ (fun z => T (Az z) (Mz z) i j k) := by
        unfold T
        exact (((hA_d i).mul (hM_d j k)).sub ((hA_d j).mul (hM_d i k))).add ((hA_d k).mul (hM_d i j))
      have hW_d : Differentiable ℂ (fun z => Wz z i j k) :=
        Differentiable.const_mul (differentiable_signedPow_comp (w i j k)
          ((differentiable_const _).mul differentiable_id)) _
      exact hT_d.mul hW_d
    · simp only [h, ↓reduceIte]
      exact differentiable_const 0
  have hF_bdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let BA : Fin n → ℝ := fun i => max 1 (max (|a i| ^ p) (|a i| ^ (p + (-p / 2))))
    let BM : Fin n → Fin n → ℝ := fun j k => max 1 (max (|M j k| ^ p) (|M j k| ^ (p + (-p / 2))))
    let BW : Fin n → Fin n → Fin n → ℝ := fun i j k => max 1 (max (|w i j k| ^ (0 : ℝ)) (|w i j k| ^ (0 + q / 2)))
    refine ⟨∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (BA i * BM j k + BA j * BM i k + BA k * BM i j) * BW i j k, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, F]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => le_trans (norm_sum_le _ _)
      (sum_le_sum fun j _ => le_trans (norm_sum_le _ _) (sum_le_sum fun k _ => ?_)))
    have hBA : ∀ t, ‖Az z t‖ ≤ BA t := fun t => by
      have heq : (p : ℂ) - ((p / 2 : ℝ) : ℂ) * z = (p : ℂ) + ((-p / 2 : ℝ) : ℂ) * z := by
        push_cast; ring
      simpa only [Az, BA, heq] using norm_signedPow_le_on_strip (a t) p (-p / 2) hz
    have hBM : ∀ r s, ‖Mz z r s‖ ≤ BM r s := fun r s => by
      have heq : (p : ℂ) - ((p / 2 : ℝ) : ℂ) * z = (p : ℂ) + ((-p / 2 : ℝ) : ℂ) * z := by
        push_cast; ring
      simpa only [Mz, BM, heq] using norm_signedPow_le_on_strip (M r s) p (-p / 2) hz
    have hBW : ‖Wz z i j k‖ ≤ BW i j k := by
      simp only [Wz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs1 : |Real.sign (D i j k)| ≤ 1 := by
        rcases lt_trichotomy (D i j k) 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg hlt]; norm_num
        · rw [heq, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos hgt]; norm_num
      have heq : ((q / 2 : ℝ) : ℂ) * z = ((0 : ℝ) : ℂ) + ((q / 2 : ℝ) : ℂ) * z := by simp
      have h2 := norm_signedPow_le_on_strip (w i j k) 0 (q / 2) hz
      rw [← heq] at h2
      calc
        |Real.sign (D i j k)| * ‖signedPow (w i j k) (((q / 2 : ℝ) : ℂ) * z)‖
          ≤ 1 * BW i j k := mul_le_mul hs1 h2 (norm_nonneg _) zero_le_one
        _ = BW i j k := one_mul _
    have hBA_nn : ∀ t, 0 ≤ BA t := fun t => le_trans zero_le_one (le_max_left _ _)
    have hBM_nn : ∀ r s, 0 ≤ BM r s := fun r s => le_trans zero_le_one (le_max_left _ _)
    have hBW_nn : 0 ≤ BW i j k := le_trans zero_le_one (le_max_left _ _)
    split_ifs
    · rw [norm_mul]
      refine mul_le_mul ?_ hBW (norm_nonneg _) (by positivity)
      refine (T_norm_le _ _ _ _ _).trans ?_
      gcongr <;> [exact hBA _; exact hBM _ _; exact hBA _; exact hBM _ _; exact hBA _; exact hBM _ _]
    · simp only [norm_zero]
      positivity
  have hF_left : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ 1 := by
    intro z hz
    have hzre : z.re = 0 := hz
    have hA_re : ((p : ℂ) - ((p / 2 : ℝ) : ℂ) * z).re = p := by simp [hzre]
    have hW_re : (((q / 2 : ℝ) : ℂ) * z).re = 0 := by simp [hzre]
    have hW1 : ∀ i j k, ‖Wz z i j k‖ ≤ 1 := fun i j k => by
      simp only [Wz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs1 : |Real.sign (D i j k)| ≤ 1 := by
        rcases lt_trichotomy (D i j k) 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg hlt]; norm_num
        · rw [heq, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos hgt]; norm_num
      calc
        |Real.sign (D i j k)| * ‖signedPow (w i j k) (((q / 2 : ℝ) : ℂ) * z)‖
          ≤ 1 * 1 := mul_le_mul hs1 (norm_signedPow_le_one _ _ hW_re) (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    calc
      ‖F z‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ else 0) := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => le_trans (norm_sum_le _ _)
          (sum_le_sum fun j _ => le_trans (norm_sum_le _ _) (sum_le_sum fun k _ => ?_)))
        split_ifs
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hW1 i j k)
        · simp
      _ ≤ (∑ i : Fin n, ‖Az z i‖) *
            (∑ j : Fin n, ∑ k : Fin n, if j < k then ‖Mz z j k‖ else 0) := bound_p1 _ _
      _ = (∑ i : Fin n, |a i| ^ p) *
            (∑ j : Fin n, ∑ k : Fin n, if j < k then |M j k| ^ p else 0) := by
          congr 1
          · exact sum_congr rfl fun i _ => by
              rw [norm_signedPow (a i) _ (by linarith), hA_re]
          · exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
              split_ifs
              · rw [norm_signedPow (M j k) _ (by linarith), hA_re]
              · rfl
      _ = 1 := by rw [ha_norm, hM_norm, mul_one]
  have hF_right : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖F z‖ ≤ 1 := by
    intro z hz
    have hzre : z.re = 1 := hz
    have hA_re : ((p : ℂ) - ((p / 2 : ℝ) : ℂ) * z).re = p / 2 := by
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hzre, mul_one]
      ring
    have hW_re : (((q / 2 : ℝ) : ℂ) * z).re = q / 2 := by simp [hzre]
    have hMz_anti : IsAntisym (Mz z) :=
      ⟨fun i j => by simp only [Mz, hM_anti i j, signedPow_neg],
       fun i => by simp only [Mz, hM_diag i, signedPow_zero]⟩
    have hA2 : ∑ i : Fin n, ‖Az z i‖ ^ 2 = 1 := by
      have : ∀ i, ‖Az z i‖ ^ 2 = |a i| ^ p := fun i => by
        rw [norm_signedPow (a i) _ (by linarith), hA_re, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      simp_rw [this]
      exact ha_norm
    have hM2 : ∑ j : Fin n, ∑ k : Fin n, (if j < k then ‖Mz z j k‖ ^ 2 else 0) = 1 := by
      have : ∀ j k, ‖Mz z j k‖ ^ 2 = |M j k| ^ p := fun j k => by
        rw [norm_signedPow (M j k) _ (by linarith), hA_re, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      simp_rw [this]
      exact hM_norm
    have hW2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0) ≤ 1 := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0)
          ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if i < j ∧ j < k then w i j k ^ q else 0) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
            split_ifs
            · simp only [Wz, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
              have hs1 : |Real.sign (D i j k)| ^ 2 ≤ 1 := by
                rcases lt_trichotomy (D i j k) 0 with hlt | heq | hgt
                · rw [Real.sign_of_neg hlt]; norm_num
                · rw [heq, Real.sign_zero]; norm_num
                · rw [Real.sign_of_pos hgt]; norm_num
              have hpow : (w i j k ^ (q / 2)) ^ 2 = w i j k ^ q := by
                rw [← Real.rpow_natCast (w i j k ^ (q / 2)) 2,
                  ← Real.rpow_mul (hw_nonneg i j k)]
                norm_num
              rw [norm_signedPow (w i j k) _ (by linarith), hW_re, abs_of_nonneg (hw_nonneg i j k),
                hpow]
              exact mul_le_of_le_one_left (Real.rpow_nonneg (hw_nonneg i j k) q) hs1
            · exact le_refl 0
        _ = 1 := hw_norm
    have hT2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ ^ 2 else 0) ≤ 1 := by
      have hb := bound_p2 (Az z) (Mz z) hMz_anti
      rw [hA2, hM2, mul_one] at hb
      exact hb
    have h2 : 2 * ‖F z‖ ≤
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0) := by
      have htri : ‖F z‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ * ‖Wz z i j k‖ else 0 := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => le_trans (norm_sum_le _ _)
          (sum_le_sum fun j _ => le_trans (norm_sum_le _ _) (sum_le_sum fun k _ => ?_)))
        split_ifs
        · rw [norm_mul]
        · simp
      calc
        2 * ‖F z‖ ≤ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ * ‖Wz z i j k‖ else 0) := by linarith
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if i < j ∧ j < k then 2 * (‖T (Az z) (Mz z) i j k‖ * ‖Wz z i j k‖) else 0) := by
            simp only [Finset.mul_sum, mul_ite, mul_zero]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            ((if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ ^ 2 else 0) +
             (if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0)) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
            split_ifs
            · nlinarith [sq_nonneg (‖T (Az z) (Mz z) i j k‖ - ‖Wz z i j k‖)]
            · norm_num
        _ = _ := by simp only [sum_add_distrib]
    linarith
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := F) (z := (θ : ℂ)) (a := 1) (b := 1) (l := 0) (u := 1)
    zero_lt_one ⟨by simp [hθ0], by simp [hθ1]⟩ hF_diff.diffContOnCl hF_bdd hF_left hF_right
  have hFθ : F (θ : ℂ) = ((SD ^ (1 / p) : ℝ) : ℂ) := by
    have hpθ : (p : ℂ) - ((p / 2 : ℝ) : ℂ) * (θ : ℂ) = 1 := by
      have : p - (p / 2) * θ = 1 := by
        simp only [θ]; field_simp [hp_pos.ne']; ring
      exact_mod_cast this
    have hqθ : ((q / 2 : ℝ) : ℂ) * (θ : ℂ) = 1 := by
      have : (q / 2) * θ = 1 := by
        rw [hpq_def]; simp only [θ]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt1).ne']
      exact_mod_cast this
    have hAz : Az (θ : ℂ) = fun i => (a i : ℂ) := by
      ext i; simp only [Az, hpθ, signedPow_one]
    have hMz : Mz (θ : ℂ) = fun j k => (M j k : ℂ) := by
      ext j k; simp only [Mz, hpθ, signedPow_one]
    simp only [F, hAz, hMz, Wz, hqθ, signedPow_one]
    rw [← hdual_val, ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · simp only [T, D, ← ofReal_mul, ← ofReal_sub, ← ofReal_add]
      congr 1
      set d := a i * M j k - a j * M i k + a k * M i j
      have hsd : d * Real.sign d = |d| := by
        rcases lt_trichotomy d 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
        · rw [heq, Real.sign_zero, abs_zero]; ring
        · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
      calc
        d * (Real.sign d * w i j k) = (d * Real.sign d) * w i j k := by ring
        _ = |d| * w i j k := by rw [hsd]
    · simp
  rw [hFθ, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hhad
  simp only [Real.one_rpow, mul_one] at hhad
  exact hhad

private lemma normalized_bound_gt2 {n : ℕ} (a : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (hM_anti : ∀ i j, M j i = -M i j) (hM_diag : ∀ i, M i i = 0)
    (p q SD : ℝ) (hp_gt2 : 2 < p) (hq_pos : 0 < q) (hSD_pos : 0 < SD)
    (hpq_def : q = p / (p - 1))
    (ha_norm : ∑ i : Fin n, |a i| ^ p = 1)
    (hM_norm : ∑ j : Fin n, ∑ k : Fin n, (if j < k then |M j k| ^ p else 0) = 1)
    (w : Fin n → Fin n → Fin n → ℝ)
    (hw_nonneg : ∀ i j k, 0 ≤ w i j k)
    (hw_norm : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if i < j ∧ j < k then w i j k ^ q else 0) = 1)
    (hdual_val : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (if i < j ∧ j < k then |a i * M j k - a j * M i k + a k * M i j| * w i j k else 0) = SD ^ (1 / p)) :
    SD ^ (1 / p) ≤ (3 : ℝ) ^ (1 - 2 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp_gt1 : 1 < p := by linarith
  let D : Fin n → Fin n → Fin n → ℝ := fun i j k => a i * M j k - a j * M i k + a k * M i j
  let θ : ℝ := 1 - 2 / p
  have hθ0 : 0 ≤ θ := by
    simp only [θ]
    have : 2 / p ≤ 1 := by rw [div_le_iff₀ hp_pos]; linarith
    linarith
  have hθ1 : θ ≤ 1 := by
    simp only [θ]
    have : 0 ≤ 2 / p := by positivity
    linarith
  let Az : ℂ → Fin n → ℂ := fun z i => signedPow (a i) (((p / 2 : ℝ) : ℂ) + ((-(p / 2) : ℝ) : ℂ) * z)
  let Mz : ℂ → Fin n → Fin n → ℂ := fun z j k => signedPow (M j k) (((p / 2 : ℝ) : ℂ) + ((-(p / 2) : ℝ) : ℂ) * z)
  let Wz : ℂ → Fin n → Fin n → Fin n → ℂ := fun z i j k =>
    ((Real.sign (D i j k) : ℝ) : ℂ) * signedPow (w i j k) (((q / 2 : ℝ) : ℂ) + ((q / 2 : ℝ) : ℂ) * z)
  let F : ℂ → ℂ := fun z =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then T (Az z) (Mz z) i j k * Wz z i j k else 0
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
      Differentiable.fun_sum fun k _ => ?_
    by_cases h : i < j ∧ j < k
    · simp only [h, ↓reduceIte]
      have hA_d : ∀ t, Differentiable ℂ (fun z => Az z t) := fun t =>
        differentiable_signedPow_comp (a t) ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))
      have hM_d : ∀ r s, Differentiable ℂ (fun z => Mz z r s) := fun r s =>
        differentiable_signedPow_comp (M r s) ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))
      have hT_d : Differentiable ℂ (fun z => T (Az z) (Mz z) i j k) := by
        unfold T
        exact (((hA_d i).mul (hM_d j k)).sub ((hA_d j).mul (hM_d i k))).add ((hA_d k).mul (hM_d i j))
      have hW_d : Differentiable ℂ (fun z => Wz z i j k) :=
        Differentiable.const_mul (differentiable_signedPow_comp (w i j k)
          ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))) _
      exact hT_d.mul hW_d
    · simp only [h, ↓reduceIte]
      exact differentiable_const 0
  have hF_bdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let BA : Fin n → ℝ := fun i => max 1 (max (|a i| ^ (p / 2)) (|a i| ^ (p / 2 + -(p / 2))))
    let BM : Fin n → Fin n → ℝ := fun j k => max 1 (max (|M j k| ^ (p / 2)) (|M j k| ^ (p / 2 + -(p / 2))))
    let BW : Fin n → Fin n → Fin n → ℝ := fun i j k => max 1 (max (|w i j k| ^ (q / 2)) (|w i j k| ^ (q / 2 + q / 2)))
    refine ⟨∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (BA i * BM j k + BA j * BM i k + BA k * BM i j) * BW i j k, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, F]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => le_trans (norm_sum_le _ _)
      (sum_le_sum fun j _ => le_trans (norm_sum_le _ _) (sum_le_sum fun k _ => ?_)))
    have hBA : ∀ t, ‖Az z t‖ ≤ BA t := fun t => norm_signedPow_le_on_strip (a t) (p / 2) (-(p / 2)) hz
    have hBM : ∀ r s, ‖Mz z r s‖ ≤ BM r s := fun r s => norm_signedPow_le_on_strip (M r s) (p / 2) (-(p / 2)) hz
    have hBW : ‖Wz z i j k‖ ≤ BW i j k := by
      simp only [Wz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs1 : |Real.sign (D i j k)| ≤ 1 := by
        rcases lt_trichotomy (D i j k) 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg hlt]; norm_num
        · rw [heq, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos hgt]; norm_num
      have h2 := norm_signedPow_le_on_strip (w i j k) (q / 2) (q / 2) hz
      calc
        |Real.sign (D i j k)| * ‖signedPow (w i j k) _‖
          ≤ 1 * BW i j k := mul_le_mul hs1 h2 (norm_nonneg _) zero_le_one
        _ = BW i j k := one_mul _
    have hBA_nn : ∀ t, 0 ≤ BA t := fun t => le_trans zero_le_one (le_max_left _ _)
    have hBM_nn : ∀ r s, 0 ≤ BM r s := fun r s => le_trans zero_le_one (le_max_left _ _)
    have hBW_nn : 0 ≤ BW i j k := le_trans zero_le_one (le_max_left _ _)
    split_ifs
    · rw [norm_mul]
      refine mul_le_mul ?_ hBW (norm_nonneg _) (by positivity)
      refine (T_norm_le _ _ _ _ _).trans ?_
      gcongr <;> [exact hBA _; exact hBM _ _; exact hBA _; exact hBM _ _; exact hBA _; exact hBM _ _]
    · simp only [norm_zero]
      positivity
  have hF_left : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ 1 := by
    intro z hz
    have hzre : z.re = 0 := hz
    have hA_re : (((p / 2 : ℝ) : ℂ) + ((-(p / 2) : ℝ) : ℂ) * z).re = p / 2 := by simp [hzre]
    have hW_re : (((q / 2 : ℝ) : ℂ) + ((q / 2 : ℝ) : ℂ) * z).re = q / 2 := by simp [hzre]
    have hMz_anti : IsAntisym (Mz z) :=
      ⟨fun i j => by simp only [Mz, hM_anti i j, signedPow_neg],
       fun i => by simp only [Mz, hM_diag i, signedPow_zero]⟩
    have hA2 : ∑ i : Fin n, ‖Az z i‖ ^ 2 = 1 := by
      have : ∀ i, ‖Az z i‖ ^ 2 = |a i| ^ p := fun i => by
        rw [norm_signedPow (a i) _ (by linarith), hA_re, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      simp_rw [this]
      exact ha_norm
    have hM2 : ∑ j : Fin n, ∑ k : Fin n, (if j < k then ‖Mz z j k‖ ^ 2 else 0) = 1 := by
      have : ∀ j k, ‖Mz z j k‖ ^ 2 = |M j k| ^ p := fun j k => by
        rw [norm_signedPow (M j k) _ (by linarith), hA_re, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      simp_rw [this]
      exact hM_norm
    have hW2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0) ≤ 1 := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0)
          ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if i < j ∧ j < k then w i j k ^ q else 0) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
            split_ifs
            · simp only [Wz, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
              have hs1 : |Real.sign (D i j k)| ^ 2 ≤ 1 := by
                rcases lt_trichotomy (D i j k) 0 with hlt | heq | hgt
                · rw [Real.sign_of_neg hlt]; norm_num
                · rw [heq, Real.sign_zero]; norm_num
                · rw [Real.sign_of_pos hgt]; norm_num
              have hpow : (w i j k ^ (q / 2)) ^ 2 = w i j k ^ q := by
                rw [← Real.rpow_natCast (w i j k ^ (q / 2)) 2,
                  ← Real.rpow_mul (hw_nonneg i j k)]
                norm_num
              rw [norm_signedPow (w i j k) _ (by linarith), hW_re, abs_of_nonneg (hw_nonneg i j k),
                hpow]
              exact mul_le_of_le_one_left (Real.rpow_nonneg (hw_nonneg i j k) q) hs1
            · exact le_refl 0
        _ = 1 := hw_norm
    have hT2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ ^ 2 else 0) ≤ 1 := by
      have hb := bound_p2 (Az z) (Mz z) hMz_anti
      rw [hA2, hM2, mul_one] at hb
      exact hb
    have h2 : 2 * ‖F z‖ ≤
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0) := by
      have htri : ‖F z‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ * ‖Wz z i j k‖ else 0 := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => le_trans (norm_sum_le _ _)
          (sum_le_sum fun j _ => le_trans (norm_sum_le _ _) (sum_le_sum fun k _ => ?_)))
        split_ifs
        · rw [norm_mul]
        · simp
      calc
        2 * ‖F z‖ ≤ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ * ‖Wz z i j k‖ else 0) := by linarith
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if i < j ∧ j < k then 2 * (‖T (Az z) (Mz z) i j k‖ * ‖Wz z i j k‖) else 0) := by
            simp only [Finset.mul_sum, mul_ite, mul_zero]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            ((if i < j ∧ j < k then ‖T (Az z) (Mz z) i j k‖ ^ 2 else 0) +
             (if i < j ∧ j < k then ‖Wz z i j k‖ ^ 2 else 0)) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
            split_ifs
            · nlinarith [sq_nonneg (‖T (Az z) (Mz z) i j k‖ - ‖Wz z i j k‖)]
            · norm_num
        _ = _ := by simp only [sum_add_distrib]
    linarith
  have hF_right : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖F z‖ ≤ 3 := by
    intro z hz
    have hzre : z.re = 1 := hz
    have hA_re : (((p / 2 : ℝ) : ℂ) + ((-(p / 2) : ℝ) : ℂ) * z).re = 0 := by simp [hzre]
    have hW_re : (((q / 2 : ℝ) : ℂ) + ((q / 2 : ℝ) : ℂ) * z).re = q := by
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hzre, mul_one]
      ring
    have hA1 : ∀ i, ‖Az z i‖ ≤ 1 := fun i => norm_signedPow_le_one (a i) _ hA_re
    have hM1 : ∀ j k, ‖Mz z j k‖ ≤ 1 := fun j k => norm_signedPow_le_one (M j k) _ hA_re
    calc
      ‖F z‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then 3 * (w i j k ^ q) else 0 := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => le_trans (norm_sum_le _ _)
          (sum_le_sum fun j _ => le_trans (norm_sum_le _ _) (sum_le_sum fun k _ => ?_)))
        split_ifs
        · rw [norm_mul]
          have hT3 : ‖T (Az z) (Mz z) i j k‖ ≤ 3 := bound_pinf _ _ hA1 hM1 i j k
          have hW_le : ‖Wz z i j k‖ ≤ w i j k ^ q := by
            simp only [Wz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hs1 : |Real.sign (D i j k)| ≤ 1 := by
              rcases lt_trichotomy (D i j k) 0 with hlt | heq | hgt
              · rw [Real.sign_of_neg hlt]; norm_num
              · rw [heq, Real.sign_zero]; norm_num
              · rw [Real.sign_of_pos hgt]; norm_num
            rw [norm_signedPow (w i j k) _ (by linarith), hW_re, abs_of_nonneg (hw_nonneg i j k)]
            exact mul_le_of_le_one_left (Real.rpow_nonneg (hw_nonneg i j k) q) hs1
          exact mul_le_mul hT3 hW_le (norm_nonneg _) (by norm_num)
        · simp
      _ = 3 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (if i < j ∧ j < k then w i j k ^ q else 0) := by
        simp only [Finset.mul_sum, mul_ite, mul_zero]
      _ = 3 := by rw [hw_norm, mul_one]
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := F) (z := (θ : ℂ)) (a := 1) (b := 3) (l := 0) (u := 1)
    zero_lt_one ⟨by simp [hθ0], by simp [hθ1]⟩ hF_diff.diffContOnCl hF_bdd hF_left hF_right
  have hFθ : F (θ : ℂ) = ((SD ^ (1 / p) : ℝ) : ℂ) := by
    have hpθ : ((p / 2 : ℝ) : ℂ) + ((-(p / 2) : ℝ) : ℂ) * (θ : ℂ) = 1 := by
      have : p / 2 + -(p / 2) * θ = 1 := by
        simp only [θ]; field_simp [hp_pos.ne']; ring
      exact_mod_cast this
    have hqθ : ((q / 2 : ℝ) : ℂ) + ((q / 2 : ℝ) : ℂ) * (θ : ℂ) = 1 := by
      have : q / 2 + (q / 2) * θ = 1 := by
        rw [hpq_def]; simp only [θ]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt1).ne']; ring
      exact_mod_cast this
    have hAz : Az (θ : ℂ) = fun i => (a i : ℂ) := by
      ext i; simp only [Az, hpθ, signedPow_one]
    have hMz : Mz (θ : ℂ) = fun j k => (M j k : ℂ) := by
      ext j k; simp only [Mz, hpθ, signedPow_one]
    simp only [F, hAz, hMz, Wz, hqθ, signedPow_one]
    rw [← hdual_val, ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · simp only [T, D, ← ofReal_mul, ← ofReal_sub, ← ofReal_add]
      congr 1
      set d := a i * M j k - a j * M i k + a k * M i j
      have hsd : d * Real.sign d = |d| := by
        rcases lt_trichotomy d 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
        · rw [heq, Real.sign_zero, abs_zero]; ring
        · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
      calc
        d * (Real.sign d * w i j k) = (d * Real.sign d) * w i j k := by ring
        _ = |d| * w i j k := by rw [hsd]
    · simp
  rw [hFθ, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hhad
  simp only [Real.one_rpow, one_mul, ofReal_re, sub_zero, div_one] at hhad
  exact hhad

private lemma normalized_bound {n : ℕ} (a : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (hM_anti : ∀ i j, M j i = -M i j) (hM_diag : ∀ i, M i i = 0)
    (p : ℝ) (hp : 1 ≤ p)
    (ha_norm : ∑ i : Fin n, |a i| ^ p = 1)
    (hM_norm : ∑ j : Fin n, ∑ k : Fin n, (if j < k then |M j k| ^ p else 0) = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then |a i * M j k - a j * M i k + a k * M i j| ^ p else 0) ^ (1 / p) ≤
      max 1 ((3 : ℝ) ^ (1 - 2 / p)) := by
  let D : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    a i * M j k - a j * M i k + a k * M i j
  let SD : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k then |D i j k| ^ p else 0
  have hSD_nonneg : 0 ≤ SD :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split_ifs
      · positivity
      · exact le_refl 0
  have hp_pos : 0 < p := by linarith
  by_cases hSD0 : SD = 0
  · change SD ^ (1 / p) ≤ max 1 ((3 : ℝ) ^ (1 - 2 / p))
    rw [hSD0, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    exact le_trans zero_le_one (le_max_left _ _)
  have hSD_pos : 0 < SD := lt_of_le_of_ne hSD_nonneg (Ne.symm hSD0)
  by_cases hp1 : p = 1
  · subst hp1
    have hA1 : ∑ i : Fin n, ‖(a i : ℂ)‖ = 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using ha_norm
    have hM1 : ∑ j : Fin n, ∑ k : Fin n, (if j < k then ‖(M j k : ℂ)‖ else 0) = 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hM_norm
    have hb := bound_p1 (fun i => (a i : ℂ)) (fun j k => (M j k : ℂ))
    rw [hA1, hM1, mul_one] at hb
    have hSD_eq : SD = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖T (fun i => (a i : ℂ)) (fun j k => (M j k : ℂ)) i j k‖ else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      split_ifs
      · simp only [T, D, Real.rpow_one, ← ofReal_mul, ← ofReal_sub, ← ofReal_add,
          Complex.norm_real, Real.norm_eq_abs]
      · rfl
    change SD ^ (1 / (1 : ℝ)) ≤ max 1 ((3 : ℝ) ^ (1 - 2 / 1))
    rw [div_one, Real.rpow_one, hSD_eq]
    exact le_trans hb (le_max_left _ _)
  by_cases hp2 : p = 2
  · subst hp2
    have hM_c : IsAntisym (fun j k => (M j k : ℂ)) :=
      ⟨fun i j => by dsimp only; rw [hM_anti i j, ofReal_neg],
       fun i => by dsimp only; rw [hM_diag i, ofReal_zero]⟩
    have hA2 : ∑ i : Fin n, ‖(a i : ℂ)‖ ^ 2 = 1 := by
      have : ∀ i : Fin n, ‖(a i : ℂ)‖ ^ 2 = |a i| ^ (2 : ℝ) := fun i => by
        simp [Complex.norm_real, Real.norm_eq_abs]
      simp_rw [this]
      exact ha_norm
    have hM2 : ∑ j : Fin n, ∑ k : Fin n, (if j < k then ‖(M j k : ℂ)‖ ^ 2 else 0) = 1 := by
      have : ∀ j k : Fin n, ‖(M j k : ℂ)‖ ^ 2 = |M j k| ^ (2 : ℝ) := fun j k => by
        simp [Complex.norm_real, Real.norm_eq_abs]
      simp_rw [this]
      exact hM_norm
    have hb := bound_p2 (fun i => (a i : ℂ)) (fun j k => (M j k : ℂ)) hM_c
    rw [hA2, hM2, mul_one] at hb
    have hSD_eq : SD = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then ‖T (fun i => (a i : ℂ)) (fun j k => (M j k : ℂ)) i j k‖ ^ 2 else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      split_ifs
      · simp only [T, D, ← ofReal_mul, ← ofReal_sub, ← ofReal_add,
          Complex.norm_real, Real.norm_eq_abs]
        norm_cast
      · rfl
    change SD ^ (1 / (2 : ℝ)) ≤ max 1 ((3 : ℝ) ^ (1 - 2 / 2))
    have hle1 : SD ^ (1 / (2 : ℝ)) ≤ 1 := by
      rw [hSD_eq]
      exact Real.rpow_le_one (by rw [← hSD_eq]; exact hSD_nonneg) hb (by positivity)
    exact le_trans hle1 (le_max_left _ _)
  have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp_gt1)
  have hpq_conj : 1 / p + 1 / q = 1 := by
    simp only [q]
    field_simp [hp_pos.ne', (sub_pos.mpr hp_gt1).ne']
    ring
  have hpq_mul : (p - 1) * q = p := by
    simp only [q]
    field_simp [(sub_pos.mpr hp_gt1).ne']
  let w : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    if i < j ∧ j < k then |D i j k| ^ (p - 1) / SD ^ (1 / q) else 0
  have hw_nonneg : ∀ i j k, 0 ≤ w i j k := fun i j k => by
    simp only [w]
    split_ifs
    · positivity
    · exact le_refl 0
  have hw_norm : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (if i < j ∧ j < k then w i j k ^ q else 0) = 1 := by
    have hterm : ∀ i j k : Fin n,
        (if i < j ∧ j < k then w i j k ^ q else 0) =
          (if i < j ∧ j < k then |D i j k| ^ p else 0) / SD := by
      intro i j k
      split_ifs with h
      · simp only [w, h, and_self, ↓reduceIte]
        rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (abs_nonneg _), hpq_mul,
          ← Real.rpow_mul hSD_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      · simp
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hSD_pos.ne'
  have hdual_val : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (if i < j ∧ j < k then |D i j k| * w i j k else 0) = SD ^ (1 / p) := by
    have hterm : ∀ i j k : Fin n,
        (if i < j ∧ j < k then |D i j k| * w i j k else 0) =
          (if i < j ∧ j < k then |D i j k| ^ p else 0) / SD ^ (1 / q) := by
      intro i j k
      split_ifs with h
      · simp only [w, h, and_self, ↓reduceIte]
        rw [mul_div_assoc']
        congr 1
        by_cases hD0 : D i j k = 0
        · simp [hD0, Real.zero_rpow hp_pos.ne']
        · calc
            |D i j k| * |D i j k| ^ (p - 1)
              = |D i j k| ^ (1 : ℝ) * |D i j k| ^ (p - 1) := by rw [Real.rpow_one]
            _ = |D i j k| ^ (1 + (p - 1)) := (Real.rpow_add (abs_pos.mpr hD0) 1 (p - 1)).symm
            _ = |D i j k| ^ p := by ring_nf
      · simp
    simp_rw [hterm, ← Finset.sum_div]
    calc
      SD / SD ^ (1 / q)
        = SD ^ (1 : ℝ) / SD ^ (1 / q) := by rw [Real.rpow_one]
      _ = SD ^ (1 - 1 / q) := (Real.rpow_sub hSD_pos 1 (1 / q)).symm
      _ = SD ^ (1 / p) := by congr 1; linarith
  rcases lt_or_gt_of_ne hp2 with hp_lt2 | hp_gt2
  · exact le_trans (normalized_bound_lt2 a M hM_anti hM_diag p q SD hp_gt1 hp_lt2 hq_pos hSD_pos
      rfl ha_norm hM_norm w hw_nonneg hw_norm hdual_val) (le_max_left _ _)
  · exact le_trans (normalized_bound_gt2 a M hM_anti hM_diag p q SD hp_gt2 hq_pos hSD_pos
      rfl ha_norm hM_norm w hw_nonneg hw_norm hdual_val) (le_max_right _ _)

private lemma proof_main :
    ∀ (n : ℕ) (a b c : Fin n → ℝ) (p : ℝ), 1 ≤ p →
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then |OMA.S_mo_304076.det3 a b c i j k| ^ p else 0) ^ (1 / p) ≤
        max 1 ((3 : ℝ) ^ (1 - 2 / p)) * (∑ i : Fin n, |a i| ^ p) ^ (1 / p) *
          (∑ j : Fin n, ∑ k : Fin n, if j < k then |OMA.S_mo_304076.det2 b c j k| ^ p else 0) ^ (1 / p) := by
  intro n a b c p hp
  have hp_pos : 0 < p := by linarith
  let M : Fin n → Fin n → ℝ := OMA.S_mo_304076.det2 b c
  have hM_anti : ∀ i j, M j i = -M i j := fun i j => by
    simp only [M, OMA.S_mo_304076.det2]; ring
  have hM_diag : ∀ i, M i i = 0 := fun i => by
    simp only [M, OMA.S_mo_304076.det2]; ring
  let SA : ℝ := ∑ i : Fin n, |a i| ^ p
  let SM : ℝ := ∑ j : Fin n, ∑ k : Fin n, if j < k then |M j k| ^ p else 0
  have hSA_nn : 0 ≤ SA := sum_nonneg fun _ _ => by positivity
  have hSM_nn : 0 ≤ SM := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  by_cases hSA0 : SA = 0
  · have ha0 : ∀ i, a i = 0 := fun i => by
      have hi : |a i| ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by positivity).mp hSA0 i (mem_univ i)
      by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' hi
    have hD0 : ∀ i j k, OMA.S_mo_304076.det3 a b c i j k = 0 := fun i j k => by
      simp [OMA.S_mo_304076.det3, ha0]
    simp only [hD0, abs_zero, Real.zero_rpow hp_pos.ne', ite_self, sum_const_zero,
      Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    positivity
  by_cases hSM0 : SM = 0
  · have hM0 : ∀ j k, M j k = 0 := fun j k => by
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · have h1 : (∑ k' : Fin n, if j < k' then |M j k'| ^ p else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sum_nonneg fun s _ => by
            split_ifs <;> positivity).mp hSM0 j (mem_univ j)
        have h2 : (if j < k then |M j k| ^ p else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by
            split_ifs <;> positivity).mp h1 k (mem_univ k)
        simp only [hjk, ↓reduceIte] at h2
        by_contra hne
        exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' h2
      · exact hM_diag j
      · rw [hM_anti k j]
        have h1 : (∑ k' : Fin n, if k < k' then |M k k'| ^ p else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sum_nonneg fun s _ => by
            split_ifs <;> positivity).mp hSM0 k (mem_univ k)
        have h2 : (if k < j then |M k j| ^ p else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by
            split_ifs <;> positivity).mp h1 j (mem_univ j)
        simp only [hkj, ↓reduceIte] at h2
        have hkj0 : M k j = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' h2
        simp [hkj0]
    have hD0 : ∀ i j k, OMA.S_mo_304076.det3 a b c i j k = 0 := fun i j k => by
      change a i * M j k - a j * M i k + a k * M i j = 0
      simp [hM0]
    simp only [hD0, abs_zero, Real.zero_rpow hp_pos.ne', ite_self, sum_const_zero,
      Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    positivity
  have hSA_pos : 0 < SA := lt_of_le_of_ne hSA_nn (Ne.symm hSA0)
  have hSM_pos : 0 < SM := lt_of_le_of_ne hSM_nn (Ne.symm hSM0)
  let α : ℝ := SA ^ (1 / p)
  let β : ℝ := SM ^ (1 / p)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hSA_pos _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hSM_pos _
  have hαp : α ^ p = SA := by
    simp only [α, ← Real.rpow_mul hSA_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hβp : β ^ p = SM := by
    simp only [β, ← Real.rpow_mul hSM_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  let a' : Fin n → ℝ := fun i => a i / α
  let M' : Fin n → Fin n → ℝ := fun j k => M j k / β
  have ha'_norm : ∑ i : Fin n, |a' i| ^ p = 1 := by
    have : ∀ i, |a' i| ^ p = |a i| ^ p / SA := fun i => by
      simp only [a', abs_div, abs_of_pos hα_pos, Real.div_rpow (abs_nonneg _) hα_pos.le, hαp]
    simp_rw [this, ← Finset.sum_div]
    exact div_self hSA_pos.ne'
  have hM'_norm : ∑ j : Fin n, ∑ k : Fin n, (if j < k then |M' j k| ^ p else 0) = 1 := by
    have : ∀ j k, (if j < k then |M' j k| ^ p else 0) = (if j < k then |M j k| ^ p else 0) / SM := fun j k => by
      split_ifs
      · simp only [M', abs_div, abs_of_pos hβ_pos, Real.div_rpow (abs_nonneg _) hβ_pos.le, hβp]
      · simp
    simp_rw [this, ← Finset.sum_div]
    exact div_self hSM_pos.ne'
  have hM'_anti : ∀ i j, M' j i = -M' i j := fun i j => by
    simp only [M', hM_anti i j, neg_div]
  have hM'_diag : ∀ i, M' i i = 0 := fun i => by
    simp only [M', hM_diag i, zero_div]
  have hnb := normalized_bound a' M' hM'_anti hM'_diag p hp ha'_norm hM'_norm
  have hscale : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (if i < j ∧ j < k then |OMA.S_mo_304076.det3 a b c i j k| ^ p else 0) =
      (α * β) ^ p * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i < j ∧ j < k then |a' i * M' j k - a' j * M' i k + a' k * M' i j| ^ p else 0) := by
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [← Real.mul_rpow (by positivity) (abs_nonneg _), ← abs_of_pos (mul_pos hα_pos hβ_pos),
        ← abs_mul]
      congr 2
      simp only [OMA.S_mo_304076.det3, M, a', M']
      field_simp [hα_pos.ne', hβ_pos.ne']
    · rfl
  rw [hscale, Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split_ifs <;> positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  change (α * β) * _ ≤ max 1 ((3 : ℝ) ^ (1 - 2 / p)) * α * β
  calc
    (α * β) * _ ≤ (α * β) * max 1 ((3 : ℝ) ^ (1 - 2 / p)) :=
      mul_le_mul_of_nonneg_left hnb (by positivity)
    _ = max 1 ((3 : ℝ) ^ (1 - 2 / p)) * α * β := by ring

end OMA.P_mo_304076

theorem OMA.solution : type_of% @OMA.S_mo_304076.main :=
  OMA.P_mo_304076.proof_main
