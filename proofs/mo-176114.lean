import OMAStatements.S_mo_176114
import Mathlib

namespace OMA.P_mo_176114

open OMA.S_mo_176114 Matrix

/-- General tridiagonal matrix with diagonal `d` and off-diagonal entries `-1`. -/
private def tridiagDiag {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    if j = k then d j
    else if j.val + 1 = k.val ∨ k.val + 1 = j.val then -1
    else 0

private lemma tridiagDiag_isSymm {n : ℕ} (d : Fin n → ℝ) :
    (tridiagDiag d).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, tridiagDiag, Matrix.of_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hkj : k ≠ j := fun h => hjk h.symm
    simp only [hjk, hkj, ↓reduceIte]
    by_cases hadj : k.val + 1 = j.val ∨ j.val + 1 = k.val
    · have hadj' : j.val + 1 = k.val ∨ k.val + 1 = j.val := hadj.symm
      simp [hadj, hadj']
    · have hadj' : ¬ (j.val + 1 = k.val ∨ k.val + 1 = j.val) := fun h => hadj h.symm
      simp [hadj, hadj']

private lemma real_isHermitian_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : M.IsSymm) : M.IsHermitian := by
  change Mᴴ = M
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact congrFun (congrFun h j) k

/-- Every real symmetric `n × n` matrix (`n ≥ 1`) has a least real eigenvalue. -/
private lemma exists_isLeast_eigenvalueSet {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    ∃ μ : ℝ, IsLeast (eigenvalueSet M) μ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k0, _, hk0⟩ := Finset.exists_min_image Finset.univ hM.eigenvalues hne
  refine ⟨hM.eigenvalues k0, ?_, ?_⟩
  · refine ⟨⇑(hM.eigenvectorBasis k0), ?_, hM.mulVec_eigenvectorBasis k0⟩
    intro hzero
    have h1 : ‖hM.eigenvectorBasis k0‖ = 1 := hM.eigenvectorBasis.orthonormal.1 k0
    have h0 : hM.eigenvectorBasis k0 = 0 := by
      ext j
      exact congrFun hzero j
    rw [h0, norm_zero] at h1
    norm_num at h1
  · intro ν hν
    rcases hν with ⟨v, hv_ne, hv_eq⟩
    let vL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hvL_ne : vL ≠ 0 := by
      intro h0
      apply hv_ne
      ext j
      exact congrFun (congrArg WithLp.ofLp h0) j
    have hex : ∃ k : Fin n, inner ℝ (hM.eigenvectorBasis k) vL ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr : hM.eigenvectorBasis.repr vL = 0 := by
        ext k
        rw [hM.eigenvectorBasis.repr_apply_apply]
        exact hall k
      have : vL = 0 := by
        have := congrArg hM.eigenvectorBasis.repr.symm hrepr
        simpa using this
      exact hvL_ne this
    obtain ⟨k, hk⟩ := hex
    have hdot_symm : ∀ x y : Fin n → ℝ, x ⬝ᵥ (M.mulVec y) = (M.mulVec x) ⬝ᵥ y := by
      intro x y
      have hMT : Mᵀ = M := by
        ext a b
        have h := congrFun (congrFun hM a) b
        simpa [Matrix.conjTranspose_apply] using h
      calc x ⬝ᵥ (M.mulVec y)
          = (Matrix.vecMul x M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
        _ = (Mᵀ.mulVec x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
        _ = (M.mulVec x) ⬝ᵥ y := by rw [hMT]
    have hinner_eq : inner ℝ (hM.eigenvectorBasis k) vL =
        (⇑(hM.eigenvectorBasis k)) ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [vL, dotProduct, mul_comm]
    have heig_k : M.mulVec (⇑(hM.eigenvectorBasis k)) =
        hM.eigenvalues k • (⇑(hM.eigenvectorBasis k)) :=
      hM.mulVec_eigenvectorBasis k
    have hmul : ν * ((⇑(hM.eigenvectorBasis k)) ⬝ᵥ v) =
        hM.eigenvalues k * ((⇑(hM.eigenvectorBasis k)) ⬝ᵥ v) := by
      calc ν * ((⇑(hM.eigenvectorBasis k)) ⬝ᵥ v)
          = (⇑(hM.eigenvectorBasis k)) ⬝ᵥ (ν • v) := by simp [dotProduct_smul]
        _ = (⇑(hM.eigenvectorBasis k)) ⬝ᵥ (M.mulVec v) := by rw [hv_eq]
        _ = (M.mulVec (⇑(hM.eigenvectorBasis k))) ⬝ᵥ v := hdot_symm _ _
        _ = (hM.eigenvalues k • (⇑(hM.eigenvectorBasis k))) ⬝ᵥ v := by rw [heig_k]
        _ = hM.eigenvalues k * ((⇑(hM.eigenvectorBasis k)) ⬝ᵥ v) := by simp [smul_dotProduct]
    rw [hinner_eq] at hk
    have hνeq : ν = hM.eigenvalues k := mul_right_cancel₀ hk hmul
    rw [hνeq]
    exact hk0 k (Finset.mem_univ k)

/-- Explicit formula for `(tridiagDiag d *ᵥ v) j`. -/
private lemma tridiagDiag_mulVec_apply {n : ℕ} (d v : Fin n → ℝ) (j : Fin n) :
    (tridiagDiag d).mulVec v j =
      d j * v j
      - (if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)
      - (if h : j.val + 1 < n then v ⟨j.val + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, tridiagDiag, Matrix.of_apply]
  have hsplit : ∀ k : Fin n,
      (if j = k then d j else if j.val + 1 = k.val ∨ k.val + 1 = j.val then -1 else 0) * v k =
      (if k = j then d j * v k else 0)
      + (if k.val + 1 = j.val then -v k else 0)
      + (if j.val + 1 = k.val then -v k else 0) := by
    intro k
    by_cases h1 : j = k
    · have h1' : k = j := h1.symm
      have h2 : ¬ (k.val + 1 = j.val) := by omega
      have h3 : ¬ (j.val + 1 = k.val) := by omega
      rw [if_pos h1, if_pos h1', if_neg h2, if_neg h3]; ring
    · have h1' : k ≠ j := fun h => h1 h.symm
      by_cases h2 : k.val + 1 = j.val
      · have h3 : ¬ (j.val + 1 = k.val) := by omega
        simp [h1, h1', h2, h3]
      · by_cases h3 : j.val + 1 = k.val
        · simp [h1, h1', h2, h3]
        · simp [h1, h1', h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : (∑ k : Fin n, if k = j then d j * v k else 0) = d j * v j := by
    simp
  have hprev : (∑ k : Fin n, if k.val + 1 = j.val then -v k else 0) =
      -(if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) := by
    by_cases hj : 0 < j.val
    · let jm : Fin n := ⟨j.val - 1, by omega⟩
      rw [dif_pos hj, Finset.sum_eq_single jm]
      · have : jm.val + 1 = j.val := by simp [jm]; omega
        simp [this, jm]
      · intro k _ hne
        have : ¬ (k.val + 1 = j.val) := fun h => hne (Fin.ext (by simp [jm]; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hj, neg_zero]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ (k.val + 1 = j.val) := by omega
      simp [this]
  have hnext : (∑ k : Fin n, if j.val + 1 = k.val then -v k else 0) =
      -(if h : j.val + 1 < n then v ⟨j.val + 1, h⟩ else 0) := by
    by_cases hj : j.val + 1 < n
    · let jp : Fin n := ⟨j.val + 1, hj⟩
      rw [dif_pos hj, Finset.sum_eq_single jp]
      · simp [jp]
      · intro k _ hne
        have : ¬ (j.val + 1 = k.val) := fun h => hne (Fin.ext (by simp [jp]; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hj, neg_zero]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ (j.val + 1 = k.val) := by have := k.isLt; omega
      simp [this]
  rw [hdiag, hprev, hnext]
  ring

/-- Exact quadratic-form sum-of-squares identity for a tridiagonal matrix with respect to
any strictly positive vector `u`. -/
private lemma tridiagDiag_quadForm_eq_sos {m : ℕ} (d u x : Fin (m + 1) → ℝ)
    (hu : ∀ k, 0 < u k) :
    x ⬝ᵥ ((tridiagDiag d).mulVec x) =
      (∑ k : Fin m,
        u k.castSucc * u k.succ *
          (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2) +
      (∑ k : Fin (m + 1), ((tridiagDiag d).mulVec u k / u k) * x k ^ 2) := by
  -- Expand LHS using tridiagDiag_mulVec_apply
  have hlhs : x ⬝ᵥ ((tridiagDiag d).mulVec x) =
      (∑ j : Fin (m + 1), d j * x j ^ 2) -
      2 * (∑ k : Fin m, x k.castSucc * x k.succ) := by
    simp only [dotProduct, tridiagDiag_mulVec_apply]
    have hsub : ∀ j : Fin (m + 1),
        x j * (d j * x j
          - (if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0)
          - (if h : j.val + 1 < m + 1 then x ⟨j.val + 1, h⟩ else 0)) =
        d j * x j ^ 2
        - (if h : 0 < j.val then x j * x ⟨j.val - 1, by omega⟩ else 0)
        - (if h : j.val + 1 < m + 1 then x j * x ⟨j.val + 1, h⟩ else 0) := by
      intro j
      split_ifs <;> ring
    simp_rw [hsub, Finset.sum_sub_distrib]
    have hp : (∑ j : Fin (m + 1), if h : 0 < j.val then x j * x ⟨j.val - 1, by omega⟩ else 0) =
        ∑ k : Fin m, x k.castSucc * x k.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.succ_pos, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro k _
      have heq : (⟨k.val, by omega⟩ : Fin (m + 1)) = k.castSucc := Fin.ext rfl
      rw [heq, mul_comm]
    have hn : (∑ j : Fin (m + 1), if h : j.val + 1 < m + 1 then x j * x ⟨j.val + 1, h⟩ else 0) =
        ∑ k : Fin m, x k.castSucc * x k.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc]
      apply Finset.sum_congr rfl
      intro k _
      have hlt : k.val + 1 < m + 1 := by omega
      rw [dif_pos hlt]
      have heq : (⟨k.val + 1, hlt⟩ : Fin (m + 1)) = k.succ := Fin.ext rfl
      rw [heq]
    rw [hp, hn]
    ring
  -- Expand the second sum on RHS
  have hrhs2 : (∑ j : Fin (m + 1), ((tridiagDiag d).mulVec u j / u j) * x j ^ 2) =
      (∑ j : Fin (m + 1), d j * x j ^ 2) -
      (∑ k : Fin m, (u k.castSucc / u k.succ) * x k.succ ^ 2) -
      (∑ k : Fin m, (u k.succ / u k.castSucc) * x k.castSucc ^ 2) := by
    have hterm : ∀ j : Fin (m + 1),
        ((tridiagDiag d).mulVec u j / u j) * x j ^ 2 =
        d j * x j ^ 2
        - (if h : 0 < j.val then (u ⟨j.val - 1, by omega⟩ / u j) * x j ^ 2 else 0)
        - (if h : j.val + 1 < m + 1 then (u ⟨j.val + 1, h⟩ / u j) * x j ^ 2 else 0) := by
      intro j
      rw [tridiagDiag_mulVec_apply]
      have huj : u j ≠ 0 := ne_of_gt (hu j)
      split_ifs <;> (field_simp; try ring)
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hp : (∑ j : Fin (m + 1),
          if h : 0 < j.val then (u ⟨j.val - 1, by omega⟩ / u j) * x j ^ 2 else 0) =
        ∑ k : Fin m, (u k.castSucc / u k.succ) * x k.succ ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.succ_pos, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro k _
      have heq : (⟨k.val, by omega⟩ : Fin (m + 1)) = k.castSucc := Fin.ext rfl
      rw [heq]
    have hn : (∑ j : Fin (m + 1),
          if h : j.val + 1 < m + 1 then (u ⟨j.val + 1, h⟩ / u j) * x j ^ 2 else 0) =
        ∑ k : Fin m, (u k.succ / u k.castSucc) * x k.castSucc ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc]
      apply Finset.sum_congr rfl
      intro k _
      have hlt : k.val + 1 < m + 1 := by omega
      rw [dif_pos hlt]
      have heq : (⟨k.val + 1, hlt⟩ : Fin (m + 1)) = k.succ := Fin.ext rfl
      rw [heq]
    rw [hp, hn]
  -- Expand the first sum on RHS
  have hrhs1 : (∑ k : Fin m,
        u k.castSucc * u k.succ *
          (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2) =
      (∑ k : Fin m, (u k.succ / u k.castSucc) * x k.castSucc ^ 2) +
      (∑ k : Fin m, (u k.castSucc / u k.succ) * x k.succ ^ 2) -
      2 * (∑ k : Fin m, x k.castSucc * x k.succ) := by
    have hterm : ∀ k : Fin m,
        u k.castSucc * u k.succ *
          (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2 =
        (u k.succ / u k.castSucc) * x k.castSucc ^ 2 +
        (u k.castSucc / u k.succ) * x k.succ ^ 2 -
        2 * (x k.castSucc * x k.succ) := by
      intro k
      have h1 : u k.castSucc ≠ 0 := ne_of_gt (hu k.castSucc)
      have h2 : u k.succ ≠ 0 := ne_of_gt (hu k.succ)
      field_simp
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hlhs, hrhs1, hrhs2]
  ring

/-- Positive-semidefiniteness from a positive zero-residual vector. -/
private lemma tridiagDiag_quadForm_nonneg {m : ℕ} (d u x : Fin (m + 1) → ℝ)
    (hu : ∀ k, 0 < u k) (hres : ∀ k, (tridiagDiag d).mulVec u k = 0) :
    0 ≤ x ⬝ᵥ ((tridiagDiag d).mulVec x) := by
  rw [tridiagDiag_quadForm_eq_sos d u x hu]
  have h2 : (∑ k : Fin (m + 1), ((tridiagDiag d).mulVec u k / u k) * x k ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hres k, zero_div, zero_mul]
  rw [h2, add_zero]
  apply Finset.sum_nonneg
  intro k _
  have h1 : 0 < u k.castSucc := hu k.castSucc
  have h2' : 0 < u k.succ := hu k.succ
  positivity

/-- Strict positive-definiteness from a positive vector with nonnegative residual and at least one
strictly positive residual component. -/
private lemma tridiagDiag_quadForm_pos {m : ℕ} (d u x : Fin (m + 1) → ℝ)
    (hu : ∀ k, 0 < u k) (hres : ∀ k, 0 ≤ (tridiagDiag d).mulVec u k)
    (i : Fin (m + 1)) (hresi : 0 < (tridiagDiag d).mulVec u i) (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((tridiagDiag d).mulVec x) := by
  rw [tridiagDiag_quadForm_eq_sos d u x hu]
  have hs1_nn : ∀ k : Fin m,
      0 ≤ u k.castSucc * u k.succ *
        (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2 := by
    intro k
    have h1 : 0 < u k.castSucc := hu k.castSucc
    have h2 : 0 < u k.succ := hu k.succ
    positivity
  have hs2_nn : ∀ k : Fin (m + 1),
      0 ≤ ((tridiagDiag d).mulVec u k / u k) * x k ^ 2 := by
    intro k
    have h1 : 0 < u k := hu k
    have h2 : 0 ≤ (tridiagDiag d).mulVec u k := hres k
    positivity
  have hS1 : 0 ≤ ∑ k : Fin m,
      u k.castSucc * u k.succ *
        (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2 :=
    Finset.sum_nonneg fun k _ => hs1_nn k
  have hS2 : 0 ≤ ∑ k : Fin (m + 1), ((tridiagDiag d).mulVec u k / u k) * x k ^ 2 :=
    Finset.sum_nonneg fun k _ => hs2_nn k
  by_contra hle
  push Not at hle
  have hS1_zero : (∑ k : Fin m,
      u k.castSucc * u k.succ *
        (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2) = 0 := by linarith
  have hS2_zero : (∑ k : Fin (m + 1), ((tridiagDiag d).mulVec u k / u k) * x k ^ 2) = 0 := by
    linarith
  have hall1 : ∀ k : Fin m,
      u k.castSucc * u k.succ *
        (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2 = 0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs1_nn j)).mp hS1_zero k (Finset.mem_univ k)
  have hall2 : ∀ k : Fin (m + 1), ((tridiagDiag d).mulVec u k / u k) * x k ^ 2 = 0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs2_nn j)).mp hS2_zero k (Finset.mem_univ k)
  -- From k = i in hall2, x i = 0
  have hxi : x i = 0 := by
    have hmul := hall2 i
    have hpos : 0 < (tridiagDiag d).mulVec u i / u i := div_pos hresi (hu i)
    have hx2 : x i ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)
    exact sq_eq_zero_iff.mp hx2
  -- From hall1, x k / u k is constant along adjacent indices
  have hstep : ∀ k : Fin m, x k.castSucc / u k.castSucc = x k.succ / u k.succ := by
    intro k
    have hmul := hall1 k
    have hpos : 0 < u k.castSucc * u k.succ := mul_pos (hu k.castSucc) (hu k.succ)
    have hsq : (x k.castSucc / u k.castSucc - x k.succ / u k.succ) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)
    linarith [sq_eq_zero_iff.mp hsq]
  have hconst : ∀ r : ℕ, (hr : r < m + 1) → x ⟨r, hr⟩ / u ⟨r, hr⟩ = x ⟨0, by omega⟩ / u ⟨0, by omega⟩ := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hr' : r < m := by omega
      have hs := hstep ⟨r, hr'⟩
      have hcast : (⟨r, hr'⟩ : Fin m).castSucc = ⟨r, by omega⟩ := Fin.ext rfl
      have hsucc : (⟨r, hr'⟩ : Fin m).succ = ⟨r + 1, hr⟩ := Fin.ext rfl
      rw [hcast, hsucc] at hs
      rw [← hs, ih (by omega)]
  have hzero0 : x ⟨0, by omega⟩ / u ⟨0, by omega⟩ = 0 := by
    have := hconst i.val i.isLt
    have hi_eq : (⟨i.val, i.isLt⟩ : Fin (m + 1)) = i := Fin.ext rfl
    rw [hi_eq, hxi, zero_div] at this
    exact this.symm
  apply hx
  ext k
  have hk := hconst k.val k.isLt
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin (m + 1)) = k := Fin.ext rfl
  rw [hk_eq, hzero0] at hk
  exact (div_eq_zero_iff.mp hk).resolve_right (ne_of_gt (hu k))

private lemma two_cos_mul_sin (θ α : ℝ) :
    2 * Real.cos θ * Real.sin α = Real.sin (α + θ) + Real.sin (α - θ) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma two_cos_mul_cos (θ α : ℝ) :
    2 * Real.cos θ * Real.cos α = Real.cos (α + θ) + Real.cos (α - θ) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

private lemma matB_sub_smul_eq_tridiagDiag (n : ℕ) (hn : 2 ≤ n) (lam : ℝ) :
    matB n hn - lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
      tridiagDiag (fun j : Fin n => (if j.val = 0 then (3 : ℝ) else 2) - lam) := by
  ext j k
  simp only [matB, tridiagH, matE, tridiagDiag, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      simp [hj_eq]; ring
    · have hj_ne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
      simp [hj0, hj_ne]
  · simp only [hjk, ↓reduceIte]
    have h0 : ¬ (j = ⟨0, by omega⟩ ∧ k = ⟨0, by omega⟩) := by
      rintro ⟨rfl, rfl⟩; exact hjk rfl
    simp [h0]

private lemma matA_sub_smul_eq_tridiagDiag (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (hi : 1 ≤ i.val)
    (lam : ℝ) :
    matA n hn i - lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
      tridiagDiag (fun j : Fin n =>
        (if j.val = 0 then (1 : ℝ) else if j = i then 4 else 2) - lam) := by
  ext j k
  simp only [matA, tridiagH, matE, tridiagDiag, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      have h0i : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      simp [hj_eq, h0i]; ring
    · have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
      by_cases hji : j = i
      · rcases hji with rfl
        have hi0 : j.val ≠ 0 := by omega
        have hine0 : j ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
        simp [hi0, hine0]; ring
      · simp [hj0, hj_ne0, hji]
  · simp only [hjk, ↓reduceIte]
    have h0 : ¬ (j = ⟨0, by omega⟩ ∧ k = ⟨0, by omega⟩) := by
      rintro ⟨rfl, rfl⟩; exact hjk rfl
    have hi' : ¬ (j = i ∧ k = i) := by
      rintro ⟨rfl, rfl⟩; exact hjk rfl
    simp [h0, hi']

private lemma matA_isHermitian (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (hi : 1 ≤ i.val) :
    (matA n hn i).IsHermitian := by
  have h := matA_sub_smul_eq_tridiagDiag n hn i hi 0
  simp only [zero_smul, sub_zero] at h
  rw [h]
  exact real_isHermitian_of_isSymm (tridiagDiag_isSymm _)

theorem main_proof (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (eigenvalueSet (matB n hn))
      (2 - 2 * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) ∧
    ∀ i : Fin n, 1 ≤ i.val → 2 * (i.val + 1) < n →
      ∃ μA : ℝ, IsLeast (eigenvalueSet (matA n hn i)) μA ∧
        2 - 2 * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) < μA := by
  let θ : ℝ := 2 * Real.pi / (2 * (n : ℝ) + 1)
  let lam : ℝ := 2 - 2 * Real.cos θ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := div_pos (by linarith) hden
  have h2n1_θ : (2 * (n : ℝ) + 1) * θ = 2 * Real.pi := by
    dsimp [θ]
    field_simp
  -- Helper: sin((n - k) * θ) > 0 for all k < n
  have hsin_pos : ∀ k : ℕ, k < n → 0 < Real.sin (((n : ℝ) - (k : ℝ)) * θ) := by
    intro k hk
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
        linarith
      exact mul_pos hnk hθ_pos
    · dsimp [θ]
      rw [mul_div_assoc', div_lt_iff₀ hden]
      have hnk : (n : ℝ) - (k : ℝ) ≤ (n : ℝ) := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      nlinarith
  -- Part 1: IsLeast (eigenvalueSet (matB n hn)) lam
  have hpart1 : IsLeast (eigenvalueSet (matB n hn)) lam := by
    let dB : Fin n → ℝ := fun j => (if j.val = 0 then (3 : ℝ) else 2) - lam
    have hMB : matB n hn - lam • (1 : Matrix (Fin n) (Fin n) ℝ) = tridiagDiag dB :=
      matB_sub_smul_eq_tridiagDiag n hn lam
    let uB : Fin n → ℝ := fun k => Real.sin (((n : ℝ) - (k.val : ℝ)) * θ)
    have huB_pos : ∀ k : Fin n, 0 < uB k := fun k => hsin_pos k.val k.isLt
    have hresB : ∀ k : Fin n, (tridiagDiag dB).mulVec uB k = 0 := by
      intro k
      rw [tridiagDiag_mulVec_apply]
      by_cases hk0 : k.val = 0
      · have hk1 : k.val + 1 < n := by omega
        rw [dif_neg (by omega : ¬ (0 < k.val)), dif_pos hk1]
        simp only [dB, hk0, ↓reduceIte, uB, Nat.cast_zero, sub_zero, zero_add, Nat.cast_one, lam]
        have hstep : (3 - (2 - 2 * Real.cos θ)) * Real.sin ((n : ℝ) * θ) -
            Real.sin (((n : ℝ) - 1) * θ) =
            Real.sin ((n : ℝ) * θ) + Real.sin (((n : ℝ) + 1) * θ) := by
          have htri := two_cos_mul_sin θ ((n : ℝ) * θ)
          have h1 : (n : ℝ) * θ + θ = ((n : ℝ) + 1) * θ := by ring
          have h2 : (n : ℝ) * θ - θ = ((n : ℝ) - 1) * θ := by ring
          rw [h1, h2] at htri
          linarith
        have hsym : Real.sin (((n : ℝ) + 1) * θ) = -Real.sin ((n : ℝ) * θ) := by
          have heq : ((n : ℝ) + 1) * θ = 2 * Real.pi - (n : ℝ) * θ := by linarith
          rw [heq, Real.sin_two_pi_sub]
        linarith
      · have hkpos : 0 < k.val := by omega
        rw [dif_pos hkpos]
        by_cases hk1 : k.val + 1 < n
        · rw [dif_pos hk1]
          simp only [dB, hk0, ↓reduceIte, uB, lam]
          have hc1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one]
          have hc2 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; ring
          rw [hc1, hc2]
          have htri := two_cos_mul_sin θ (((n : ℝ) - (k.val : ℝ)) * θ)
          have h1 : ((n : ℝ) - (k.val : ℝ)) * θ + θ = ((n : ℝ) - ((k.val : ℝ) - 1)) * θ := by ring
          have h2 : ((n : ℝ) - (k.val : ℝ)) * θ - θ = ((n : ℝ) - ((k.val : ℝ) + 1)) * θ := by ring
          rw [h1, h2] at htri
          linarith
        · rw [dif_neg hk1]
          have hkn : k.val = n - 1 := by have := k.isLt; omega
          simp only [dB, hk0, ↓reduceIte, uB, lam]
          have hc1 : ((k.val - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            have : (k.val - 1 : ℕ) + 2 = n := by omega
            have hcast : (((k.val - 1 : ℕ) : ℝ) + 2) = (n : ℝ) := by exact_mod_cast this
            linarith
          have hc0 : (k.val : ℝ) = (n : ℝ) - 1 := by
            have : k.val + 1 = n := by omega
            have hcast : ((k.val : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
            linarith
          rw [hc1, hc0]
          have htri := two_cos_mul_sin θ θ
          have h1 : θ + θ = 2 * θ := by ring
          have h2 : θ - θ = 0 := by ring
          rw [h1, h2, Real.sin_zero] at htri
          have ha : ((n : ℝ) - ((n : ℝ) - 1)) * θ = θ := by ring
          have hb : ((n : ℝ) - ((n : ℝ) - 2)) * θ = 2 * θ := by ring
          rw [ha, hb]
          linarith
    refine ⟨?_, ?_⟩
    · refine ⟨uB, ?_, ?_⟩
      · intro h0
        have := huB_pos ⟨0, by omega⟩
        rw [congrFun h0 ⟨0, by omega⟩] at this
        exact lt_irrefl 0 this
      · ext k
        have h := hresB k
        rw [← hMB, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
        linarith
    · intro μ hμ
      rcases hμ with ⟨x, hx_ne, hx_eq⟩
      have hxx : 0 < x ⬝ᵥ x := by
        have hnn : ∀ k : Fin n, 0 ≤ x k * x k := fun k => mul_self_nonneg (x k)
        have hex : ∃ k : Fin n, x k ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hx_ne (funext hall)
        obtain ⟨k0, hk0⟩ := hex
        have hpos0 : 0 < x k0 * x k0 := mul_self_pos.mpr hk0
        exact Finset.sum_pos' (fun k _ => hnn k) ⟨k0, Finset.mem_univ k0, hpos0⟩
      have hqf : 0 ≤ x ⬝ᵥ ((tridiagDiag dB).mulVec x) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
        exact tridiagDiag_quadForm_nonneg dB uB x huB_pos hresB
      have hquad : x ⬝ᵥ ((tridiagDiag dB).mulVec x) = (μ - lam) * (x ⬝ᵥ x) := by
        rw [← hMB, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hx_eq,
          dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hquad] at hqf
      nlinarith
  -- Part 2: Strict inequality for matA n hn i
  refine ⟨hpart1, ?_⟩
  intro i hi1 h2i
  obtain ⟨μA, hμA⟩ := exists_isLeast_eigenvalueSet (by omega : 0 < n) (matA_isHermitian n hn i hi1)
  refine ⟨μA, hμA, ?_⟩
  rcases hμA.1 with ⟨x, hx_ne, hx_eq⟩
  let dA : Fin n → ℝ := fun j => (if j.val = 0 then (1 : ℝ) else if j = i then 4 else 2) - lam
  have hMA : matA n hn i - lam • (1 : Matrix (Fin n) (Fin n) ℝ) = tridiagDiag dA :=
    matA_sub_smul_eq_tridiagDiag n hn i hi1 lam
  let v : ℕ → ℝ := fun k => Real.cos (((k : ℝ) + 1 / 2) * θ)
  let w : ℕ → ℝ := fun k => Real.sin (((n : ℝ) - (k : ℝ)) * θ)
  -- Positivity of v k for k ≤ i.val + 1
  have hv_pos : ∀ k : ℕ, k ≤ i.val + 1 → 0 < v k := by
    intro k hk
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < ((k : ℝ) + 1 / 2) * θ := mul_pos (by positivity) hθ_pos
      linarith
    · dsimp [θ]
      have h2k : 2 * (k : ℝ) + 1 ≤ (n : ℝ) := by
        have : 2 * k + 1 ≤ n := by omega
        exact_mod_cast this
      have hstep : ((k : ℝ) + 1 / 2) * (2 * Real.pi / (2 * (n : ℝ) + 1)) =
          (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1) := by ring
      rw [hstep, div_lt_iff₀ hden]
      nlinarith
  have hw_pos : ∀ k : ℕ, k < n → 0 < w k := fun k hk => hsin_pos k hk
  let uA : Fin n → ℝ := fun k =>
    if k.val ≤ i.val then w i.val * v k.val else v i.val * w k.val
  have huA_pos : ∀ k : Fin n, 0 < uA k := by
    intro k
    dsimp [uA]
    by_cases hki : k.val ≤ i.val
    · rw [if_pos hki]
      exact mul_pos (hw_pos i.val i.isLt) (hv_pos k.val (by omega))
    · rw [if_neg hki]
      exact mul_pos (hv_pos i.val (by omega)) (hw_pos k.val k.isLt)
  -- Helper: uA k = w i.val * v k.val whenever k.val ≤ i.val
  have huA_le : ∀ k : Fin n, k.val ≤ i.val → uA k = w i.val * v k.val := by
    intro k hk
    dsimp [uA]
    rw [if_pos hk]
  -- Helper: uA k = v i.val * w k.val whenever i.val ≤ k.val
  have huA_ge : ∀ k : Fin n, i.val ≤ k.val → uA k = v i.val * w k.val := by
    intro k hk
    dsimp [uA]
    by_cases hle : k.val ≤ i.val
    · have heq : k.val = i.val := by omega
      rw [if_pos hle, heq, mul_comm]
    · rw [if_neg hle]
  -- Helper: residual at k ≠ i is 0
  have hresA_ne : ∀ k : Fin n, k ≠ i → (tridiagDiag dA).mulVec uA k = 0 := by
    intro k hki
    have hk_ne_i : k.val ≠ i.val := fun h => hki (Fin.ext h)
    rw [tridiagDiag_mulVec_apply]
    by_cases hk0 : k.val = 0
    · have hk1 : k.val + 1 < n := by omega
      rw [dif_neg (by omega : ¬ (0 < k.val)), dif_pos hk1]
      simp only [dA, hk0, ↓reduceIte, lam]
      have hu0 : uA k = w i.val * v 0 := by rw [huA_le k (by omega), hk0]
      have hu1 : uA ⟨0 + 1, by omega⟩ = w i.val * v 1 :=
        huA_le ⟨0 + 1, by omega⟩ (show 0 + 1 ≤ i.val by omega)
      rw [hu0, hu1]
      have htri := two_cos_mul_cos θ ((1 / 2 : ℝ) * θ)
      have h1 : (1 / 2 : ℝ) * θ + θ = ((1 : ℝ) + 1 / 2) * θ := by ring
      have h2 : (1 / 2 : ℝ) * θ - θ = -((1 / 2 : ℝ) * θ) := by ring
      rw [h1, h2, Real.cos_neg] at htri
      have hv0 : v 0 = Real.cos ((1 / 2 : ℝ) * θ) := by simp [v]
      have hv1 : v 1 = Real.cos (((1 : ℝ) + 1 / 2) * θ) := by simp [v]
      rw [hv0, hv1]
      linear_combination w i.val * htri
    · have hkpos : 0 < k.val := by omega
      rw [dif_pos hkpos]
      by_cases hlt : k.val < i.val
      · have hk1 : k.val + 1 < n := by omega
        rw [dif_pos hk1]
        simp only [dA, hk0, hki, ↓reduceIte, lam]
        have hu0 : uA k = w i.val * v k.val := huA_le k (by omega)
        have hum : uA ⟨k.val - 1, by omega⟩ = w i.val * v (k.val - 1) :=
          huA_le ⟨k.val - 1, by omega⟩ (show k.val - 1 ≤ i.val by omega)
        have hup : uA ⟨k.val + 1, hk1⟩ = w i.val * v (k.val + 1) :=
          huA_le ⟨k.val + 1, hk1⟩ (show k.val + 1 ≤ i.val by omega)
        rw [hu0, hum, hup]
        have htri := two_cos_mul_cos θ (((k.val : ℝ) + 1 / 2) * θ)
        have hc1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one]
        have hc2 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; ring
        have hv_eq : v (k.val - 1) + v (k.val + 1) = 2 * Real.cos θ * v k.val := by
          dsimp [v]
          rw [hc1, hc2]
          have h1 : ((k.val : ℝ) + 1 / 2) * θ + θ = ((k.val : ℝ) + 1 + 1 / 2) * θ := by ring
          have h2 : ((k.val : ℝ) + 1 / 2) * θ - θ = ((k.val : ℝ) - 1 + 1 / 2) * θ := by ring
          rw [h1, h2] at htri
          linarith
        linear_combination -w i.val * hv_eq
      · have hgt : i.val < k.val := by omega
        have hu0 : uA k = v i.val * w k.val := huA_ge k (by omega)
        have hum : uA ⟨k.val - 1, by omega⟩ = v i.val * w (k.val - 1) :=
          huA_ge ⟨k.val - 1, by omega⟩ (show i.val ≤ k.val - 1 by omega)
        by_cases hk1 : k.val + 1 < n
        · rw [dif_pos hk1]
          simp only [dA, hk0, hki, ↓reduceIte, lam]
          have hup : uA ⟨k.val + 1, hk1⟩ = v i.val * w (k.val + 1) :=
            huA_ge ⟨k.val + 1, hk1⟩ (show i.val ≤ k.val + 1 by omega)
          rw [hu0, hum, hup]
          have htri := two_cos_mul_sin θ (((n : ℝ) - (k.val : ℝ)) * θ)
          have hc1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one]
          have hc2 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; ring
          have hw_eq : w (k.val - 1) + w (k.val + 1) = 2 * Real.cos θ * w k.val := by
            dsimp [w]
            rw [hc1, hc2]
            have h1 : ((n : ℝ) - (k.val : ℝ)) * θ + θ = ((n : ℝ) - ((k.val : ℝ) - 1)) * θ := by ring
            have h2 : ((n : ℝ) - (k.val : ℝ)) * θ - θ = ((n : ℝ) - ((k.val : ℝ) + 1)) * θ := by ring
            rw [h1, h2] at htri
            linarith
          linear_combination -v i.val * hw_eq
        · rw [dif_neg hk1]
          simp only [dA, hk0, hki, ↓reduceIte, lam]
          rw [hu0, hum]
          have hc1 : ((k.val - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            have : (k.val - 1 : ℕ) + 2 = n := by have := k.isLt; omega
            have hcast : (((k.val - 1 : ℕ) : ℝ) + 2) = (n : ℝ) := by exact_mod_cast this
            linarith
          have hc0 : (k.val : ℝ) = (n : ℝ) - 1 := by
            have : k.val + 1 = n := by have := k.isLt; omega
            have hcast : ((k.val : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
            linarith
          have htri := two_cos_mul_sin θ θ
          have h1 : θ + θ = 2 * θ := by ring
          have h2 : θ - θ = 0 := by ring
          rw [h1, h2, Real.sin_zero] at htri
          have hw_eq : w (k.val - 1) = 2 * Real.cos θ * w k.val := by
            dsimp [w]
            rw [hc1, hc0]
            have ha : ((n : ℝ) - ((n : ℝ) - 1)) * θ = θ := by ring
            have hb : ((n : ℝ) - ((n : ℝ) - 2)) * θ = 2 * θ := by ring
            rw [ha, hb]
            linarith
          linear_combination -v i.val * hw_eq
  -- Strictly positive residual at k = i
  have hresA_i : 0 < (tridiagDiag dA).mulVec uA i := by
    rw [tridiagDiag_mulVec_apply]
    have hi_pos : 0 < i.val := by omega
    have hi1_lt : i.val + 1 < n := by omega
    have hi0 : i.val ≠ 0 := by omega
    rw [dif_pos hi_pos, dif_pos hi1_lt]
    simp only [dA, hi0, ↓reduceIte, lam]
    have hui : uA i = w i.val * v i.val := huA_le i le_rfl
    have hum : uA ⟨i.val - 1, by omega⟩ = w i.val * v (i.val - 1) :=
      huA_le ⟨i.val - 1, by omega⟩ (show i.val - 1 ≤ i.val by omega)
    have hup : uA ⟨i.val + 1, hi1_lt⟩ = v i.val * w (i.val + 1) :=
      huA_ge ⟨i.val + 1, hi1_lt⟩ (show i.val ≤ i.val + 1 by omega)
    rw [hui, hum, hup]
    have hc1 : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
    have hc2 : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; ring
    have hv_rec : v (i.val - 1) + v (i.val + 1) = 2 * Real.cos θ * v i.val := by
      dsimp [v]
      rw [hc1, hc2]
      have htri := two_cos_mul_cos θ (((i.val : ℝ) + 1 / 2) * θ)
      have h1 : ((i.val : ℝ) + 1 / 2) * θ + θ = ((i.val : ℝ) + 1 + 1 / 2) * θ := by ring
      have h2 : ((i.val : ℝ) + 1 / 2) * θ - θ = ((i.val : ℝ) - 1 + 1 / 2) * θ := by ring
      rw [h1, h2] at htri
      linarith
    have hw_rec : w (i.val - 1) + w (i.val + 1) = 2 * Real.cos θ * w i.val := by
      dsimp [w]
      rw [hc1, hc2]
      have htri := two_cos_mul_sin θ (((n : ℝ) - (i.val : ℝ)) * θ)
      have h1 : ((n : ℝ) - (i.val : ℝ)) * θ + θ = ((n : ℝ) - ((i.val : ℝ) - 1)) * θ := by ring
      have h2 : ((n : ℝ) - (i.val : ℝ)) * θ - θ = ((n : ℝ) - ((i.val : ℝ) + 1)) * θ := by ring
      rw [h1, h2] at htri
      linarith
    have hrew : (4 - (2 - 2 * Real.cos θ)) * (w i.val * v i.val) -
        w i.val * v (i.val - 1) - v i.val * w (i.val + 1) =
        (2 - 2 * Real.cos θ) * (w i.val * v i.val) +
        w i.val * v (i.val + 1) + v i.val * w (i.val - 1) := by
      linear_combination -w i.val * hv_rec - v i.val * hw_rec
    rw [hrew]
    have hcos_lt : Real.cos θ < 1 := by
      have hsinθ : 0 < Real.sin θ := by
        apply Real.sin_pos_of_pos_of_lt_pi hθ_pos
        dsimp [θ]
        rw [div_lt_iff₀ hden]
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        nlinarith
      have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith
    have h1 : 0 < (2 - 2 * Real.cos θ) * (w i.val * v i.val) :=
      mul_pos (by linarith) (mul_pos (hw_pos i.val i.isLt) (hv_pos i.val (by omega)))
    have h2 : 0 < w i.val * v (i.val + 1) :=
      mul_pos (hw_pos i.val i.isLt) (hv_pos (i.val + 1) le_rfl)
    have h3 : 0 < v i.val * w (i.val - 1) :=
      mul_pos (hv_pos i.val (by omega)) (hw_pos (i.val - 1) (by omega))
    linarith
  have hresA_nn : ∀ k : Fin n, 0 ≤ (tridiagDiag dA).mulVec uA k := by
    intro k
    by_cases hki : k = i
    · subst hki; exact le_of_lt hresA_i
    · rw [hresA_ne k hki]
  have hqf_pos : 0 < x ⬝ᵥ ((tridiagDiag dA).mulVec x) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    exact tridiagDiag_quadForm_pos dA uA x huA_pos hresA_nn i hresA_i hx_ne
  have hxx : 0 < x ⬝ᵥ x := by
    have hnn : ∀ k : Fin n, 0 ≤ x k * x k := fun k => mul_self_nonneg (x k)
    have hex : ∃ k : Fin n, x k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext hall)
    obtain ⟨k0, hk0⟩ := hex
    exact Finset.sum_pos' (fun k _ => hnn k) ⟨k0, Finset.mem_univ k0, mul_self_pos.mpr hk0⟩
  have hquad : x ⬝ᵥ ((tridiagDiag dA).mulVec x) = (μA - lam) * (x ⬝ᵥ x) := by
    rw [← hMA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hx_eq,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hquad] at hqf_pos
  nlinarith

end OMA.P_mo_176114

theorem OMA.solution : type_of% @OMA.S_mo_176114.main :=
  OMA.P_mo_176114.main_proof
