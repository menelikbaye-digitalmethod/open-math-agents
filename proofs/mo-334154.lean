import OMAStatements.S_mo_334154

/-!
# Proof of mo-334154: Eigenvalues of cyclic stochastic matrices lie in an ellipse

We prove that for any `n ≥ 3` and `a, b : Fin n → ℝ` with `a i > 0`, `b i > 0`, `a i + b i = 1`,
every complex eigenvalue `lam = x + i y` of `OMA.S_mo_334154.cycMat n a b` satisfies
`lam.re ^ 2 * (Real.tanh p) ^ 2 + lam.im ^ 2 ≤ (Real.tanh p) ^ 2`, where
`p = OMA.S_mo_334154.pPar n a b = (1 / 2) * Real.log ((∏ a) ^ (1 / n) / (∏ b) ^ (1 / n))`.
-/

namespace OMA.P_mo_334154

open Finset BigOperators Matrix

private def nextFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private def prevFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

private def revFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by omega⟩

private lemma prevFin_nextFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prevFin hn (nextFin hn i) = i := by
  apply Fin.ext
  dsimp [prevFin, nextFin]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self, zero_add]
    have h1 : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega

private lemma nextFin_prevFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextFin hn (prevFin hn i) = i := by
  apply Fin.ext
  dsimp [prevFin, nextFin]
  by_cases h : i.val = 0
  · rw [h, zero_add]
    have h1 : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    have hlt : i.val - 1 < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

private def nextEquiv {n : ℕ} (hn : 3 ≤ n) : Fin n ≃ Fin n where
  toFun := nextFin hn
  invFun := prevFin hn
  left_inv := prevFin_nextFin hn
  right_inv := nextFin_prevFin hn

private def prevEquiv {n : ℕ} (hn : 3 ≤ n) : Fin n ≃ Fin n :=
  (nextEquiv hn).symm

private lemma revFin_revFin {n : ℕ} (i : Fin n) :
    revFin (revFin i) = i := by
  apply Fin.ext
  dsimp [revFin]
  omega

private def revEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := revFin
  invFun := revFin
  left_inv := revFin_revFin
  right_inv := revFin_revFin

private lemma revFin_prevFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    revFin (prevFin hn i) = nextFin hn (revFin i) := by
  apply Fin.ext
  dsimp [revFin, prevFin, nextFin]
  by_cases h : i.val = 0
  · rw [h, zero_add]
    have h1 : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : n - 1 - 0 + 1 = n := by omega
    rw [h2, Nat.mod_self]
    omega
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    have hlt : i.val - 1 < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : n - 1 - i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt h2]
    omega

private lemma revFin_nextFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    revFin (nextFin hn i) = prevFin hn (revFin i) := by
  have h := revFin_prevFin hn (revFin i)
  rw [revFin_revFin] at h
  have h2 := congrArg revFin h
  rw [revFin_revFin] at h2
  exact h2.symm

private lemma prevFin_ne_nextFin {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    prevFin hn j ≠ nextFin hn j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [prevFin, nextFin] at hv
  by_cases h0 : j.val = 0
  · rw [h0, zero_add, zero_add] at hv
    have hm1 : n - 1 < n := by omega
    have hm2 : 1 < n := by omega
    rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hv
    omega
  · by_cases h1 : j.val + 1 < n
    · have ha : j.val + n - 1 = (j.val - 1) + n := by omega
      have hlt : j.val - 1 < n := by omega
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1] at hv
      omega
    · have hj : j.val + 1 = n := by omega
      have ha : j.val + n - 1 = (j.val - 1) + n := by omega
      have hlt : j.val - 1 < n := by omega
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, hj, Nat.mod_self] at hv
      omega

private lemma nextFin_iterate_val {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    ∀ m : ℕ, ((nextFin hn)^[m] k).val = (k.val + m) % n
  | 0 => by simp [Nat.mod_eq_of_lt k.isLt]
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    dsimp [nextFin]
    rw [nextFin_iterate_val hn k m, Nat.mod_add_mod, Nat.add_assoc]

private lemma exists_iterate_nextFin {n : ℕ} (hn : 3 ≤ n) (k i : Fin n) :
    ∃ m : ℕ, (nextFin hn)^[m] k = i := by
  refine ⟨(i.val + n - k.val) % n, Fin.ext ?_⟩
  rw [nextFin_iterate_val hn k, Nat.add_mod_mod]
  have h : k.val + (i.val + n - k.val) = i.val + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma exists_eigenvector {n : ℕ} (hn : 3 ≤ n) (a b : Fin n → ℝ) (lam : ℂ)
    (hspec : lam ∈ spectrum ℂ ((OMA.S_mo_334154.cycMat n a b).map (algebraMap ℝ ℂ))) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ ∀ j : Fin n,
      (a j : ℂ) * u (prevFin hn j) + (b j : ℂ) * u (nextFin hn j) = lam * u j := by
  set M : Matrix (Fin n) (Fin n) ℂ := (OMA.S_mo_334154.cycMat n a b).map (algebraMap ℝ ℂ)
  have hnotunit : ¬ IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) lam - M) := hspec
  have hdet0 : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) lam - M).det = 0 := by
    by_contra hne
    exact hnotunit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
  have hdetT : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) lam - M)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    exact hdet0
  obtain ⟨u, hu0, humul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  refine ⟨u, hu0, fun j => ?_⟩
  have hj := congrFun humul j
  simp only [Pi.zero_apply, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply] at hj
  have hlam : ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) lam)ᵀ.mulVec u) j = lam * u j := by
    simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
  rw [hlam] at hj
  have hMu : (Mᵀ.mulVec u) j = lam * u j := (sub_eq_zero.1 hj).symm
  rw [← hMu, Matrix.mulVec, dotProduct]
  have hterm : ∀ i : Fin n, Mᵀ j i * u i =
      (if i = prevFin hn j then (a j : ℂ) else if i = nextFin hn j then (b j : ℂ) else 0) * u i := by
    intro i
    congr 1
    simp only [M, Matrix.transpose_apply, Matrix.map_apply, OMA.S_mo_334154.cycMat]
    have h1 : j.val = (i.val + 1) % n ↔ i = prevFin hn j := by
      constructor
      · intro h
        have h' : nextFin hn i = j := Fin.ext h.symm
        rw [← prevFin_nextFin hn i, h']
      · intro h
        rw [h]
        have h' := congrArg Fin.val (nextFin_prevFin hn j)
        exact h'.symm
    have h2 : i.val = (j.val + 1) % n ↔ i = nextFin hn j := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    by_cases hp : i = prevFin hn j
    · rw [if_pos (h1.2 hp), if_pos hp]
      rfl
    · rw [if_neg (mt h1.1 hp), if_neg hp]
      by_cases hnx : i = nextFin hn j
      · rw [if_pos (h2.2 hnx), if_pos hnx]
        rfl
      · rw [if_neg (mt h2.1 hnx), if_neg hnx]
        simp
  simp_rw [hterm]
  have hsplit : ∀ i : Fin n,
      (if i = prevFin hn j then (a j : ℂ) else if i = nextFin hn j then (b j : ℂ) else 0) * u i =
      (if i = prevFin hn j then (a j : ℂ) * u i else 0) +
      (if i = nextFin hn j then (b j : ℂ) * u i else 0) := by
    intro i
    by_cases hp : i = prevFin hn j
    · have hnx : i ≠ nextFin hn j := hp ▸ prevFin_ne_nextFin hn j
      simp only [if_pos hp, if_neg hnx]
      ring
    · by_cases hnx : i = nextFin hn j
      · simp only [if_neg hp, if_pos hnx]
        ring
      · simp only [if_neg hp, if_neg hnx]
        ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private lemma complex_convex_sq_norm (a b : ℝ) (z1 z2 : ℂ) :
    a * b * ‖z1 - z2‖ ^ 2 =
      (a + b) * (a * ‖z1‖ ^ 2 + b * ‖z2‖ ^ 2) - ‖(a : ℂ) * z1 + (b : ℂ) * z2‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_le_one_and_strict {n : ℕ} (hn : 3 ≤ n) (a b : Fin n → ℝ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = 1)
    (lam : ℂ) (u : Fin n → ℂ) (hu0 : u ≠ 0)
    (hu : ∀ j : Fin n, (a j : ℂ) * u (prevFin hn j) + (b j : ℂ) * u (nextFin hn j) = lam * u j) :
    lam.re ^ 2 + lam.im ^ 2 ≤ 1 ∧ (lam.im ≠ 0 → lam.re ^ 2 + lam.im ^ 2 < 1) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖) hne
  have hi0pos : 0 < ‖u i0‖ := by
    by_contra hle
    have hz : ‖u i0‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
    apply hu0
    funext j
    have hj : ‖u j‖ ≤ 0 := (hi0max j (Finset.mem_univ j)).trans hz.le
    exact norm_eq_zero.1 (le_antisymm hj (norm_nonneg _))
  have hle1 : ‖lam‖ ≤ 1 := by
    have hstep : ‖lam‖ * ‖u i0‖ ≤ 1 * ‖u i0‖ := by
      calc ‖lam‖ * ‖u i0‖ = ‖lam * u i0‖ := (norm_mul _ _).symm
        _ = ‖(a i0 : ℂ) * u (prevFin hn i0) + (b i0 : ℂ) * u (nextFin hn i0)‖ := by rw [hu i0]
        _ ≤ ‖(a i0 : ℂ) * u (prevFin hn i0)‖ + ‖(b i0 : ℂ) * u (nextFin hn i0)‖ := norm_add_le _ _
        _ = a i0 * ‖u (prevFin hn i0)‖ + b i0 * ‖u (nextFin hn i0)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (hab i0).1.le, Real.norm_of_nonneg (hab i0).2.1.le]
        _ ≤ a i0 * ‖u i0‖ + b i0 * ‖u i0‖ := by
            have h1 := hi0max (prevFin hn i0) (Finset.mem_univ _)
            have h2 := hi0max (nextFin hn i0) (Finset.mem_univ _)
            nlinarith [(hab i0).1, (hab i0).2.1]
        _ = 1 * ‖u i0‖ := by rw [← add_mul, (hab i0).2.2]
    nlinarith
  have hsqle : lam.re ^ 2 + lam.im ^ 2 ≤ 1 := by
    have hnormsq : lam.re ^ 2 + lam.im ^ 2 = ‖lam‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnormsq]
    nlinarith [norm_nonneg lam]
  refine ⟨hsqle, fun him => ?_⟩
  by_contra hnotlt
  have hsqeq : lam.re ^ 2 + lam.im ^ 2 = 1 := le_antisymm hsqle (not_lt.1 hnotlt)
  have hnormeq : ‖lam‖ = 1 := by
    have hnormsq : ‖lam‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg lam]
  have hmax_step : ∀ i : Fin n, ‖u i‖ = ‖u i0‖ →
      ‖u (nextFin hn i)‖ = ‖u i0‖ ∧ u (prevFin hn i) = lam * u i ∧ u (nextFin hn i) = lam * u i := by
    intro i hi
    have hha := (hab i).1
    have hhb := (hab i).2.1
    have hsum := (hab i).2.2
    have hp_le : ‖u (prevFin hn i)‖ ≤ ‖u i0‖ := hi0max (prevFin hn i) (Finset.mem_univ _)
    have hn_le : ‖u (nextFin hn i)‖ ≤ ‖u i0‖ := hi0max (nextFin hn i) (Finset.mem_univ _)
    have htri : ‖u i0‖ ≤ a i * ‖u (prevFin hn i)‖ + b i * ‖u (nextFin hn i)‖ := by
      calc ‖u i0‖ = ‖lam‖ * ‖u i‖ := by rw [hnormeq, hi, one_mul]
        _ = ‖lam * u i‖ := (norm_mul _ _).symm
        _ = ‖(a i : ℂ) * u (prevFin hn i) + (b i : ℂ) * u (nextFin hn i)‖ := by rw [hu i]
        _ ≤ ‖(a i : ℂ) * u (prevFin hn i)‖ + ‖(b i : ℂ) * u (nextFin hn i)‖ := norm_add_le _ _
        _ = a i * ‖u (prevFin hn i)‖ + b i * ‖u (nextFin hn i)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hha.le, Real.norm_of_nonneg hhb.le]
    have hp_eq : ‖u (prevFin hn i)‖ = ‖u i0‖ := by nlinarith
    have hn_eq : ‖u (nextFin hn i)‖ = ‖u i0‖ := by nlinarith
    have hdiff0 : ‖u (prevFin hn i) - u (nextFin hn i)‖ ^ 2 = 0 := by
      have hid := complex_convex_sq_norm (a i) (b i) (u (prevFin hn i)) (u (nextFin hn i))
      rw [hsum, one_mul, hp_eq, hn_eq, hu i, norm_mul, hnormeq, hi, one_mul] at hid
      have hzero : a i * b i * ‖u (prevFin hn i) - u (nextFin hn i)‖ ^ 2 = 0 := by nlinarith
      rcases mul_eq_zero.1 hzero with hab0 | hnorm0
      · exfalso; nlinarith
      · exact hnorm0
    have heq_pn : u (prevFin hn i) = u (nextFin hn i) :=
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff0))
    have hnx_eq : u (nextFin hn i) = lam * u i := by
      have hui := hu i
      rw [heq_pn, ← add_mul] at hui
      have habC : (a i : ℂ) + (b i : ℂ) = 1 := by exact_mod_cast hsum
      rw [habC, one_mul] at hui
      exact hui
    exact ⟨hn_eq, heq_pn.trans hnx_eq, hnx_eq⟩
  obtain ⟨hjn, _, hju⟩ := hmax_step i0 rfl
  obtain ⟨_, hprevj, _⟩ := hmax_step (nextFin hn i0) hjn
  rw [prevFin_nextFin hn i0, hju] at hprevj
  have hu0ne : u i0 ≠ 0 := norm_pos_iff.1 hi0pos
  have hlam2 : lam ^ 2 = 1 := by
    apply mul_right_cancel₀ hu0ne
    calc lam ^ 2 * u i0 = lam * (lam * u i0) := by ring
      _ = u i0 := hprevj.symm
      _ = 1 * u i0 := (one_mul _).symm
  have hfac : (lam - 1) * (lam + 1) = 0 := by linear_combination hlam2
  rcases mul_eq_zero.1 hfac with h1 | h2
  · have : lam = 1 := sub_eq_zero.1 h1
    exact him (by simp [this])
  · have : lam = -1 := eq_neg_of_add_eq_zero_left h2
    exact him (by simp [this])

private lemma key_rpow_ineq {s x tp r : ℝ}
    (hs : 0 < s) (hsx : s ^ 2 + x ^ 2 = 1)
    (htp0 : 0 < tp) (htp1 : tp < 1) (hr : 0 < r) :
    let r0 := (1 + tp) / (1 - tp)
    let k := tp ^ 2 / (s ^ 2 * (1 - tp ^ 2))
    let g := 1 + 2 * k
    s ^ 2 * (r0 * r ^ g - r) ^ 2 + tp ^ 2 * x ^ 2 * (r0 * r ^ g + r) ^ 2
      ≤ tp ^ 2 * (1 + r0 * r ^ (g + 1)) ^ 2 := by
  intro r0 k g
  have h1mtp : 0 < 1 - tp := by linarith
  have h1ptp : 0 < 1 + tp := by linarith
  have h1mtp2 : 0 < 1 - tp ^ 2 := by nlinarith
  have hr0 : 0 < r0 := div_pos h1ptp h1mtp
  have hk : 0 < k := div_pos (sq_pos_of_pos htp0) (mul_pos (sq_pos_of_pos hs) h1mtp2)
  have hk1 : 0 < k + 1 := by linarith
  set A : ℝ := r0 * r ^ g
  set B : ℝ := r
  have hA : 0 < A := mul_pos hr0 (Real.rpow_pos_of_pos hr g)
  have hB : 0 < B := hr
  have hAB : 0 < A * B := mul_pos hA hB
  have hAB_eq : r0 * r ^ (g + 1) = A * B := by
    dsimp [A, B]
    rw [Real.rpow_add hr, Real.rpow_one]
    ring
  rw [hAB_eq]
  have hw1 : 0 ≤ k / (k + 1) := div_nonneg hk.le hk1.le
  have hw2 : 0 ≤ 1 / (k + 1) := div_nonneg zero_le_one hk1.le
  have hwsum : k / (k + 1) + 1 / (k + 1) = 1 := by field_simp
  have hpow_pos : (A * B) ^ (k / (k + 1)) * r0 ^ (1 / (k + 1)) = A / B := by
    have hAB_pow : A * B = r0 * r ^ (2 * k + 2) := by
      rw [← hAB_eq]
      have : g + 1 = 2 * k + 2 := by dsimp [g]; ring
      rw [this]
    have hAdivB : A / B = r0 * r ^ (2 * k) := by
      have h1 : A = r0 * (r * r ^ (2 * k)) := by
        dsimp only [A, g]
        rw [Real.rpow_add hr, Real.rpow_one]
      have h2 : B = r := rfl
      rw [h1, h2, mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
    rw [hAB_pow, hAdivB, Real.mul_rpow hr0.le (Real.rpow_pos_of_pos hr _).le,
      ← Real.rpow_mul hr.le]
    have hexp : (2 * k + 2) * (k / (k + 1)) = 2 * k := by field_simp
    rw [hexp]
    calc r0 ^ (k / (k + 1)) * r ^ (2 * k) * r0 ^ (1 / (k + 1))
        = (r0 ^ (k / (k + 1)) * r0 ^ (1 / (k + 1))) * r ^ (2 * k) := by ring
      _ = r0 ^ (k / (k + 1) + 1 / (k + 1)) * r ^ (2 * k) := by rw [← Real.rpow_add hr0]
      _ = r0 * r ^ (2 * k) := by rw [hwsum, Real.rpow_one]
  have hpow_inv : (A * B)⁻¹ ^ (k / (k + 1)) * r0⁻¹ ^ (1 / (k + 1)) = B / A := by
    rw [Real.inv_rpow hAB.le, Real.inv_rpow hr0.le, ← mul_inv, hpow_pos, inv_div]
  have ham1 : A / B ≤ k / (k + 1) * (A * B) + 1 / (k + 1) * r0 := by
    rw [← hpow_pos]
    exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hAB.le hr0.le hwsum
  have ham2 : B / A ≤ k / (k + 1) * (A * B)⁻¹ + 1 / (k + 1) * r0⁻¹ := by
    rw [← hpow_inv]
    exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (inv_nonneg.2 hAB.le) (inv_nonneg.2 hr0.le) hwsum
  have hsum_am : 0 ≤ k * (A * B + (A * B)⁻¹) + (r0 + r0⁻¹) - (k + 1) * (A / B + B / A) := by
    have hcomb : (A / B + B / A) ≤ k / (k + 1) * (A * B + (A * B)⁻¹) + 1 / (k + 1) * (r0 + r0⁻¹) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hk1.le
    have hsimp : (k + 1) * (k / (k + 1) * (A * B + (A * B)⁻¹) + 1 / (k + 1) * (r0 + r0⁻¹)) =
        k * (A * B + (A * B)⁻¹) + (r0 + r0⁻¹) := by field_simp
    linarith
  have hfac_pos : 0 < s ^ 2 * (1 - tp ^ 2) * (A * B) :=
    mul_pos (mul_pos (sq_pos_of_pos hs) h1mtp2) hAB
  have hident : tp ^ 2 * (1 + A * B) ^ 2 -
      (s ^ 2 * (A - B) ^ 2 + tp ^ 2 * x ^ 2 * (A + B) ^ 2) =
      s ^ 2 * (1 - tp ^ 2) * (A * B) *
        (k * (A * B + (A * B)⁻¹) + (r0 + r0⁻¹) - (k + 1) * (A / B + B / A)) := by
    have hx2 : x ^ 2 = 1 - s ^ 2 := by linarith
    rw [hx2]
    dsimp [r0, k]
    field_simp [hs.ne', h1mtp.ne', h1ptp.ne', h1mtp2.ne', hA.ne', hB.ne']
    ring
  have hdiff : 0 ≤ tp ^ 2 * (1 + A * B) ^ 2 -
      (s ^ 2 * (A - B) ^ 2 + tp ^ 2 * x ^ 2 * (A + B) ^ 2) := by
    rw [hident]
    exact mul_nonneg hfac_pos.le hsum_am
  linarith

private lemma pointwise_ND_bound {s x tp : ℝ} {z1 z2 : ℂ}
    (hs : 0 < s) (hsx : s ^ 2 + x ^ 2 = 1)
    (htp0 : 0 < tp) (htp1 : tp < 1)
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0)
    (hDpos : 0 < s * (-(star z1 * z2).im) + tp * x * (star z1 * z2).re - tp * ‖z2‖ ^ 2) :
    let r0 := (1 + tp) / (1 - tp)
    let k := tp ^ 2 / (s ^ 2 * (1 - tp ^ 2))
    let g := 1 + 2 * k
    let r := ‖z2‖ / ‖z1‖
    r0 * r ^ (g - 1) ≤
      (tp * ‖z1‖ ^ 2 + s * (-(star z1 * z2).im) - tp * x * (star z1 * z2).re) /
      (s * (-(star z1 * z2).im) + tp * x * (star z1 * z2).re - tp * ‖z2‖ ^ 2) := by
  intro r0 k g r
  have hu1 : 0 < ‖z1‖ := norm_pos_iff.2 hz1
  have hu2 : 0 < ‖z2‖ := norm_pos_iff.2 hz2
  have hr : 0 < r := div_pos hu2 hu1
  have h1mtp : 0 < 1 - tp := by linarith
  have hr0 : 0 < r0 := div_pos (by linarith) h1mtp
  set pv : ℝ := (star z1 * z2).re
  set qv : ℝ := -(star z1 * z2).im
  set X : ℝ := qv / (‖z1‖ * ‖z2‖)
  set Y : ℝ := pv / (‖z1‖ * ‖z2‖)
  have hXY : X ^ 2 + Y ^ 2 = 1 := by
    dsimp [X, Y]
    have hden : ‖z1‖ * ‖z2‖ ≠ 0 := (mul_pos hu1 hu2).ne'
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hden)]
    have hmul_sq : (‖z1‖ * ‖z2‖) ^ 2 = ‖z1‖ ^ 2 * ‖z2‖ ^ 2 := by ring
    rw [hmul_sq]
    simp only [pv, qv, Complex.sq_norm, Complex.normSq_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have hkey := key_rpow_ineq hs hsx htp0 htp1 hr
  dsimp only at hkey
  set U : ℝ := s * (r0 * r ^ g - r)
  set V : ℝ := tp * x * (r0 * r ^ g + r)
  set W : ℝ := tp * (1 + r0 * r ^ (g + 1))
  have hWpos : 0 < W := by
    have hpowpos : 0 < r ^ (g + 1) := Real.rpow_pos_of_pos hr _
    dsimp [W]
    positivity
  have hcs : (U * X + V * Y) ^ 2 ≤ U ^ 2 + V ^ 2 := by
    have h1 : (U * X + V * Y) ^ 2 + (U * Y - V * X) ^ 2 = (U ^ 2 + V ^ 2) * (X ^ 2 + Y ^ 2) := by ring
    rw [hXY, mul_one] at h1
    nlinarith [sq_nonneg (U * Y - V * X)]
  have hUV_le : U ^ 2 + V ^ 2 ≤ W ^ 2 := by
    have hU2 : U ^ 2 = s ^ 2 * (r0 * r ^ g - r) ^ 2 := by dsimp [U]; ring
    have hV2 : V ^ 2 = tp ^ 2 * x ^ 2 * (r0 * r ^ g + r) ^ 2 := by dsimp [V]; ring
    have hW2 : W ^ 2 = tp ^ 2 * (1 + r0 * r ^ (g + 1)) ^ 2 := by dsimp [W]; ring
    rw [hU2, hV2, hW2]
    exact hkey
  have hlin : U * X + V * Y ≤ W := by
    have hsq : (U * X + V * Y) ^ 2 ≤ W ^ 2 := hcs.trans hUV_le
    nlinarith
  have hpow1 : r ^ (g + 1) = r ^ g * r := by
    rw [Real.rpow_add hr, Real.rpow_one]
  have hlin' : r0 * r ^ g * (s * X + tp * x * Y - tp * r) ≤ tp + r * (s * X - tp * x * Y) := by
    have hlin2 : s * (r0 * r ^ g - r) * X + tp * x * (r0 * r ^ g + r) * Y ≤
        tp * (1 + r0 * (r ^ g * r)) := by
      simpa [U, V, W, hpow1] using hlin
    linarith
  have hD_rel : s * qv + tp * x * pv - tp * ‖z2‖ ^ 2 =
      (‖z1‖ * ‖z2‖) * (s * X + tp * x * Y - tp * r) := by
    dsimp [X, Y, r]
    field_simp [hu1.ne', hu2.ne']
  have hN_rel : r * (tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv) =
      (‖z1‖ * ‖z2‖) * (tp + r * (s * X - tp * x * Y)) := by
    dsimp [X, Y, r]
    field_simp [hu1.ne', hu2.ne']
    ring
  have hscaled : r0 * r ^ g * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2) ≤
      r * (tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv) := by
    rw [hD_rel, hN_rel]
    have hmul := mul_le_mul_of_nonneg_left hlin' (mul_pos hu1 hu2).le
    linarith
  have hpow_g : r ^ g = r * r ^ (g - 1) := by
    have hg : g = 1 + (g - 1) := by ring
    conv_lhs => rw [hg]
    rw [Real.rpow_add hr, Real.rpow_one]
  have hdiv : r0 * r ^ (g - 1) * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2) ≤
      tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv := by
    have hsc2 : r * (r0 * r ^ (g - 1) * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2)) ≤
        r * (tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv) := by
      calc r * (r0 * r ^ (g - 1) * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2))
          = r0 * (r * r ^ (g - 1)) * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2) := by ring
        _ = r0 * r ^ g * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2) := by rw [← hpow_g]
        _ ≤ r * (tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv) := hscaled
    exact le_of_mul_le_mul_left hsc2 hr
  exact (le_div_iff₀ hDpos).2 hdiv

private lemma core_prod_bound {n : ℕ} (hn : 3 ≤ n) (a b : Fin n → ℝ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = 1)
    (hprod : ∏ i, b i ≤ ∏ i, a i)
    (x y : ℝ) (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 < 1)
    (u : Fin n → ℂ) (hu0 : u ≠ 0)
    (hu : ∀ j : Fin n, (a j : ℂ) * u (prevFin hn j) + (b j : ℂ) * u (nextFin hn j) =
      (⟨x, y⟩ : ℂ) * u j) :
    ((Real.sqrt (1 - x ^ 2) + y) / (Real.sqrt (1 - x ^ 2) - y)) ^ n ≤
      (∏ i, a i) / (∏ i, b i) := by
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 h1mx2
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2.le
  have hsx : s ^ 2 + x ^ 2 = 1 := by linarith
  set tp : ℝ := y / s
  have htp0 : 0 < tp := div_pos hy hs
  have htp1 : tp < 1 := by
    rw [div_lt_one hs]
    have : y ^ 2 < s ^ 2 := by nlinarith
    nlinarith
  have hy_eq : y = tp * s := by dsimp [tp]; field_simp
  set r0 : ℝ := (1 + tp) / (1 - tp)
  have hr0_eq : (s + y) / (s - y) = r0 := by
    rw [hy_eq]
    dsimp [r0]
    have h1mtp : 1 - tp ≠ 0 := by linarith
    have hsmy : s - tp * s ≠ 0 := by
      have : s - tp * s = s * (1 - tp) := by ring
      rw [this]; exact mul_ne_zero hs.ne' h1mtp
    field_simp
  rw [hr0_eq]
  set k : ℝ := tp ^ 2 / (s ^ 2 * (1 - tp ^ 2))
  set g : ℝ := 1 + 2 * k
  let pv : Fin n → ℝ := fun i => (star (u i) * u (nextFin hn i)).re
  let qv : Fin n → ℝ := fun i => -(star (u i) * u (nextFin hn i)).im
  let D : Fin n → ℝ := fun i => s * qv i + tp * x * pv i - tp * ‖u (nextFin hn i)‖ ^ 2
  let N : Fin n → ℝ := fun i => tp * ‖u i‖ ^ 2 + s * qv i - tp * x * pv i
  have hrec : ∀ i : Fin n, a i * D (prevFin hn i) = b i * N i := by
    intro i
    have hui := hu i
    have hre := congrArg Complex.re hui
    have him := congrArg Complex.im hui
    have hnextprev : nextFin hn (prevFin hn i) = i := nextFin_prevFin hn i
    have hsum1 := (hab i).2.2
    simp only [D, N, pv, qv, hnextprev, Complex.sq_norm, Complex.normSq_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at hre him ⊢
    have hR : a i * ((u (prevFin hn i)).re * (u i).re + (u (prevFin hn i)).im * (u i).im) +
        b i * ((u i).re * (u (nextFin hn i)).re + (u i).im * (u (nextFin hn i)).im) =
        x * ((u i).re * (u i).re + (u i).im * (u i).im) := by
      linear_combination (u i).re * hre + (u i).im * him
    have hI : a i * ((u (prevFin hn i)).im * (u i).re - (u (prevFin hn i)).re * (u i).im) -
        b i * ((u i).im * (u (nextFin hn i)).re - (u i).re * (u (nextFin hn i)).im) =
        tp * s * ((u i).re * (u i).re + (u i).im * (u i).im) := by
      linear_combination (u i).re * him - (u i).im * hre +
        ((u i).re * (u i).re + (u i).im * (u i).im) * hy_eq
    linear_combination s * hI + tp * x * hR +
      tp * ((u i).re * (u i).re + (u i).im * (u i).im) * hsx -
      tp * ((u i).re * (u i).re + (u i).im * (u i).im) * hsum1
  have hgap : ∀ i : Fin n,
      N i - D i = tp * (‖u (nextFin hn i) - (x : ℂ) * u i‖ ^ 2 + s ^ 2 * ‖u i‖ ^ 2) := by
    intro i
    simp only [D, N, pv, qv, Complex.sq_norm, Complex.normSq_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination -tp * ((u i).re * (u i).re + (u i).im * (u i).im) * hsx
  have hD_le_N : ∀ i : Fin n, D i ≤ N i := by
    intro i
    have h1 : 0 ≤ N i - D i := by
      rw [hgap i]
      positivity
    linarith
  have hD_pos : ∀ i : Fin n, 0 < D i := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k0, hk0⟩ := hnot
    have hiter : ∀ m : ℕ, D ((nextFin hn)^[m] k0) ≤ 0 := by
      intro m
      induction m with
      | zero => simpa using hk0
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        set j := (nextFin hn)^[m] k0
        have hstep := hrec (nextFin hn j)
        rw [prevFin_nextFin hn j] at hstep
        have hNj : N (nextFin hn j) ≤ 0 := by
          have : b (nextFin hn j) * N (nextFin hn j) ≤ 0 := by
            rw [← hstep]
            exact mul_nonpos_of_nonneg_of_nonpos (hab _).1.le ih
          nlinarith [(hab (nextFin hn j)).2.1]
        exact (hD_le_N (nextFin hn j)).trans hNj
    have hD_nonpos : ∀ i : Fin n, D i ≤ 0 := by
      intro i
      obtain ⟨m, rfl⟩ := exists_iterate_nextFin hn k0 i
      exact hiter m
    have hN_nonpos : ∀ i : Fin n, N i ≤ 0 := by
      intro i
      have hstep := hrec i
      have : b i * N i ≤ 0 := by
        rw [← hstep]
        exact mul_nonpos_of_nonneg_of_nonpos (hab i).1.le (hD_nonpos (prevFin hn i))
      nlinarith [(hab i).2.1]
    obtain ⟨i0, hi0ne⟩ : ∃ i0 : Fin n, u i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (funext hall)
    have hnorm0 : 0 < ‖u i0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hi0ne)
    have hgap0 : 0 < N i0 - D i0 := by
      rw [hgap i0]
      exact mul_pos htp0 (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hs) hnorm0))
    let S : Fin n → ℝ := fun i => -D i
    have hS0 : 0 < S i0 := by dsimp [S]; linarith [hN_nonpos i0]
    have hS_step : ∀ i : Fin n, a i * S (prevFin hn i) ≤ b i * S i := by
      intro i
      dsimp [S]
      have := hrec i
      have := hD_le_N i
      nlinarith [(hab i).2.1]
    have hS_strict : a i0 * S (prevFin hn i0) < b i0 * S i0 := by
      dsimp [S]
      have := hrec i0
      nlinarith [(hab i0).2.1]
    have hS_pos_iter : ∀ m : ℕ, 0 < S ((nextFin hn)^[m] i0) := by
      intro m
      induction m with
      | zero => simpa using hS0
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        set j := (nextFin hn)^[m] i0
        have hst := hS_step (nextFin hn j)
        rw [prevFin_nextFin hn j] at hst
        have hpos : 0 < a (nextFin hn j) * S j := mul_pos (hab _).1 ih
        nlinarith [(hab (nextFin hn j)).2.1]
    have hS_pos : ∀ i : Fin n, 0 < S i := by
      intro i
      obtain ⟨m, rfl⟩ := exists_iterate_nextFin hn i0 i
      exact hS_pos_iter m
    have hprod_lt : ∏ i : Fin n, (a i * S (prevFin hn i)) < ∏ i : Fin n, (b i * S i) :=
      Finset.prod_lt_prod (fun i _ => mul_pos (hab i).1 (hS_pos _))
        (fun i _ => hS_step i) ⟨i0, Finset.mem_univ _, hS_strict⟩
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
    have hSprod_eq : ∏ i : Fin n, S (prevFin hn i) = ∏ i : Fin n, S i :=
      Equiv.prod_comp (prevEquiv hn) S
    rw [hSprod_eq] at hprod_lt
    have hSprod_pos : 0 < ∏ i : Fin n, S i := Finset.prod_pos (fun i _ => hS_pos i)
    have hba : ∏ i, a i < ∏ i, b i := by nlinarith
    linarith
  have hu_ne : ∀ i : Fin n, u i ≠ 0 := by
    intro i hzi
    have hDi : D i ≤ 0 := by
      simp only [D, pv, qv, hzi, star_zero, zero_mul, Complex.zero_re, Complex.zero_im,
        neg_zero, mul_zero, add_zero, zero_sub]
      nlinarith [sq_nonneg ‖u (nextFin hn i)‖]
    linarith [hD_pos i]
  let r : Fin n → ℝ := fun i => ‖u (nextFin hn i)‖ / ‖u i‖
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i =>
    div_pos (norm_pos_iff.2 (hu_ne _)) (norm_pos_iff.2 (hu_ne _))
  have hpt : ∀ i : Fin n, r0 * (r i) ^ (g - 1) ≤ N i / D i := fun i =>
    pointwise_ND_bound hs hsx htp0 htp1 (hu_ne i) (hu_ne (nextFin hn i)) (hD_pos i)
  have hprod_ge : ∏ i : Fin n, (r0 * (r i) ^ (g - 1)) ≤ ∏ i : Fin n, (N i / D i) :=
    Finset.prod_le_prod
      (fun i _ => (mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (hr_pos i) _)).le)
      (fun i _ => hpt i)
  have hprod_r : ∏ i : Fin n, r i = 1 := by
    dsimp [r]
    rw [Finset.prod_div_distrib]
    have hnum : ∏ i : Fin n, ‖u (nextFin hn i)‖ = ∏ i : Fin n, ‖u i‖ :=
      Equiv.prod_comp (nextEquiv hn) (fun i => ‖u i‖)
    rw [hnum, div_self (Finset.prod_pos (fun i _ => norm_pos_iff.2 (hu_ne i))).ne']
  have hLHS : ∏ i : Fin n, (r0 * (r i) ^ (g - 1)) = r0 ^ n := by
    have hpow_prod : ∏ i : Fin n, (r i) ^ (g - 1) = (∏ i : Fin n, r i) ^ (g - 1) :=
      Real.finsetProd_rpow Finset.univ r (fun i _ => (hr_pos i).le) (g - 1)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hpow_prod, hprod_r, Real.one_rpow, mul_one]
  have hRHS : ∏ i : Fin n, (N i / D i) = (∏ i : Fin n, a i) / (∏ i : Fin n, b i) := by
    have hstep : ∀ i : Fin n, a i / b i = N i / D (prevFin hn i) := by
      intro i
      rw [div_eq_div_iff (hab i).2.1.ne' (hD_pos (prevFin hn i)).ne', mul_comm (N i) (b i)]
      exact hrec i
    have hDprev : ∏ i : Fin n, D (prevFin hn i) = ∏ i : Fin n, D i :=
      Equiv.prod_comp (prevEquiv hn) D
    calc ∏ i : Fin n, (N i / D i)
        = (∏ i : Fin n, N i) / (∏ i : Fin n, D i) := by rw [Finset.prod_div_distrib]
      _ = (∏ i : Fin n, N i) / (∏ i : Fin n, D (prevFin hn i)) := by rw [hDprev]
      _ = ∏ i : Fin n, (N i / D (prevFin hn i)) := by rw [Finset.prod_div_distrib]
      _ = ∏ i : Fin n, (a i / b i) := Finset.prod_congr rfl (fun i _ => (hstep i).symm)
      _ = (∏ i : Fin n, a i) / (∏ i : Fin n, b i) := by rw [Finset.prod_div_distrib]
  rw [hLHS, hRHS] at hprod_ge
  exact hprod_ge

private lemma tanh_from_prod {n : ℕ} (hn : 3 ≤ n) (a b : Fin n → ℝ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = 1)
    (x y : ℝ) (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 < 1)
    (hbound : ((Real.sqrt (1 - x ^ 2) + y) / (Real.sqrt (1 - x ^ 2) - y)) ^ n ≤
      (∏ i, a i) / (∏ i, b i)) :
    x ^ 2 * (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 + y ^ 2 ≤
      (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 := by
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 h1mx2
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2.le
  set tp : ℝ := y / s
  have htp0 : 0 < tp := div_pos hy hs
  have htp1 : tp < 1 := by
    rw [div_lt_one hs]
    have : y ^ 2 < s ^ 2 := by nlinarith
    nlinarith
  have hPa : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => (hab i).1)
  have hPb : 0 < ∏ i, b i := Finset.prod_pos (fun i _ => (hab i).2.1)
  have hnR : (0 : ℝ) < n := by positivity
  set p := OMA.S_mo_334154.pPar n a b
  have hexp2p : Real.exp (2 * p) = ((∏ i, a i) / (∏ i, b i)) ^ ((1 : ℝ) / n) := by
    have h1 : 2 * p = Real.log ((∏ i, a i) ^ ((1 : ℝ) / n) / (∏ i, b i) ^ ((1 : ℝ) / n)) := by
      dsimp [p, OMA.S_mo_334154.pPar]; ring
    rw [h1, Real.exp_log (div_pos (Real.rpow_pos_of_pos hPa _) (Real.rpow_pos_of_pos hPb _)),
      Real.div_rpow hPa.le hPb.le]
  have hr0pos : 0 < (1 + tp) / (1 - tp) := div_pos (by linarith) (by linarith)
  have hr0_eq : (s + y) / (s - y) = (1 + tp) / (1 - tp) := by
    have hy_eq : y = tp * s := by dsimp [tp]; field_simp
    rw [hy_eq]
    have h1mtp : 1 - tp ≠ 0 := by linarith
    have hsmy : s - tp * s ≠ 0 := by
      have : s - tp * s = s * (1 - tp) := by ring
      rw [this]; exact mul_ne_zero hs.ne' h1mtp
    field_simp
  rw [hr0_eq] at hbound
  have hexp_ge : (1 + tp) / (1 - tp) ≤ Real.exp (2 * p) := by
    rw [hexp2p]
    have h1 : (((1 + tp) / (1 - tp)) ^ n) ^ ((1 : ℝ) / n) ≤
        ((∏ i, a i) / (∏ i, b i)) ^ ((1 : ℝ) / n) :=
      Real.rpow_le_rpow (pow_nonneg hr0pos.le n) hbound (by positivity)
    have h2 : (((1 + tp) / (1 - tp)) ^ n) ^ ((1 : ℝ) / n) = (1 + tp) / (1 - tp) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0pos.le]
      have : (n : ℝ) * (1 / n) = 1 := by field_simp [hnR.ne']
      rw [this, Real.rpow_one]
    rwa [h2] at h1
  have htanh_eq : Real.tanh p = (Real.exp (2 * p) - 1) / (Real.exp (2 * p) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hep : Real.exp p ≠ 0 := (Real.exp_pos p).ne'
    have h2p : Real.exp (2 * p) = Real.exp p * Real.exp p := by
      rw [two_mul, Real.exp_add]
    have hneg : Real.exp (-p) = (Real.exp p)⁻¹ := Real.exp_neg p
    rw [h2p, hneg]
    have hden : Real.exp p * Real.exp p + 1 ≠ 0 := by positivity
    field_simp [hep, hden]
  have htanh_ge : tp ≤ Real.tanh p := by
    rw [htanh_eq]
    have hepos : 0 < Real.exp (2 * p) + 1 := by positivity
    rw [le_div_iff₀ hepos]
    have h1 : 1 + tp ≤ (1 - tp) * Real.exp (2 * p) := by
      have := (div_le_iff₀ (show 0 < 1 - tp by linarith)).1 hexp_ge
      linarith
    linarith
  have hsq : tp ^ 2 ≤ (Real.tanh p) ^ 2 := by nlinarith
  have htp2 : tp ^ 2 = y ^ 2 / (1 - x ^ 2) := by
    dsimp [tp]; rw [div_pow, hs2]
  rw [htp2, div_le_iff₀ h1mx2] at hsq
  linarith

end OMA.P_mo_334154

theorem OMA.solution : type_of% @OMA.S_mo_334154.main := by
  intro n hn a b hab lam hspec
  obtain ⟨u, hu0, hu⟩ := OMA.P_mo_334154.exists_eigenvector hn a b lam hspec
  obtain ⟨hnorm_le, hnorm_strict⟩ := OMA.P_mo_334154.norm_le_one_and_strict hn a b hab lam u hu0 hu
  by_cases him0 : lam.im = 0
  · rw [him0]
    have hre2 : lam.re ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.tanh (OMA.S_mo_334154.pPar n a b))]
  · have hstrict : lam.re ^ 2 + lam.im ^ 2 < 1 := hnorm_strict him0
    have hpos_im : ∀ (x y : ℝ) (v : Fin n → ℂ),
        0 < y → x ^ 2 + y ^ 2 < 1 → v ≠ 0 →
        (∀ j : Fin n, (a j : ℂ) * v (OMA.P_mo_334154.prevFin hn j) +
          (b j : ℂ) * v (OMA.P_mo_334154.nextFin hn j) = (⟨x, y⟩ : ℂ) * v j) →
        x ^ 2 * (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 + y ^ 2 ≤
          (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 := by
      intro x y v hy hxy hv0 hv
      by_cases hprod : ∏ i, b i ≤ ∏ i, a i
      · exact OMA.P_mo_334154.tanh_from_prod hn a b hab x y hy hxy
          (OMA.P_mo_334154.core_prod_bound hn a b hab hprod x y hy hxy v hv0 hv)
      · push Not at hprod
        let a' : Fin n → ℝ := fun i => b (OMA.P_mo_334154.revFin i)
        let b' : Fin n → ℝ := fun i => a (OMA.P_mo_334154.revFin i)
        let v' : Fin n → ℂ := fun i => v (OMA.P_mo_334154.revFin i)
        have hab' : ∀ i, 0 < a' i ∧ 0 < b' i ∧ a' i + b' i = 1 := fun i =>
          ⟨(hab _).2.1, (hab _).1, by linarith [(hab (OMA.P_mo_334154.revFin i)).2.2]⟩
        have hpa' : ∏ i, a' i = ∏ i, b i :=
          Equiv.prod_comp (OMA.P_mo_334154.revEquiv n) b
        have hpb' : ∏ i, b' i = ∏ i, a i :=
          Equiv.prod_comp (OMA.P_mo_334154.revEquiv n) a
        have hprod' : ∏ i, b' i ≤ ∏ i, a' i := by rw [hpa', hpb']; exact hprod.le
        have hv0' : v' ≠ 0 := by
          intro h
          apply hv0
          funext j
          have := congrFun h (OMA.P_mo_334154.revFin j)
          simpa [v', OMA.P_mo_334154.revFin_revFin] using this
        have hv' : ∀ j : Fin n, (a' j : ℂ) * v' (OMA.P_mo_334154.prevFin hn j) +
            (b' j : ℂ) * v' (OMA.P_mo_334154.nextFin hn j) = (⟨x, y⟩ : ℂ) * v' j := by
          intro j
          dsimp [a', b', v']
          rw [OMA.P_mo_334154.revFin_prevFin hn j, OMA.P_mo_334154.revFin_nextFin hn j, add_comm]
          exact hv (OMA.P_mo_334154.revFin j)
        have hres := OMA.P_mo_334154.tanh_from_prod hn a' b' hab' x y hy hxy
          (OMA.P_mo_334154.core_prod_bound hn a' b' hab' hprod' x y hy hxy v' hv0' hv')
        have hp_neg : OMA.S_mo_334154.pPar n a' b' = -OMA.S_mo_334154.pPar n a b := by
          dsimp [OMA.S_mo_334154.pPar]
          rw [hpa', hpb', ← inv_div ((∏ i, a i) ^ ((1 : ℝ) / n)), Real.log_inv]
          ring
        rw [hp_neg, Real.tanh_neg, neg_sq] at hres
        exact hres
    rcases lt_or_gt_of_ne him0 with hneg | hpos
    · have hconj : ∀ j : Fin n, (a j : ℂ) * star (u (OMA.P_mo_334154.prevFin hn j)) +
          (b j : ℂ) * star (u (OMA.P_mo_334154.nextFin hn j)) =
          (⟨lam.re, -lam.im⟩ : ℂ) * star (u j) := by
        intro j
        have h1 := congrArg star (hu j)
        simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal] at h1
        have hlamstar : (starRingEnd ℂ) lam = ⟨lam.re, -lam.im⟩ := by
          apply Complex.ext <;> simp
        rw [hlamstar] at h1
        exact h1
      have hstar0 : (fun i => star (u i)) ≠ 0 := by
        intro h
        apply hu0
        funext j
        have := congrFun h j
        simpa using congrArg star this
      have hres := hpos_im lam.re (-lam.im) (fun i => star (u i)) (by linarith)
        (by nlinarith) hstar0 hconj
      simpa using hres
    · have hu' : ∀ j : Fin n, (a j : ℂ) * u (OMA.P_mo_334154.prevFin hn j) +
          (b j : ℂ) * u (OMA.P_mo_334154.nextFin hn j) = (⟨lam.re, lam.im⟩ : ℂ) * u j := by
        intro j
        have hlam : (⟨lam.re, lam.im⟩ : ℂ) = lam := Complex.eta lam
        rw [hlam]
        exact hu j
      exact hpos_im lam.re lam.im u hpos hstrict hu0 hu'
