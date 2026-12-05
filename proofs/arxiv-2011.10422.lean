import OMAStatements.S_arxiv_2011_10422
import Mathlib

theorem OMA.core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : E →L[ℂ] E) (C F : ℕ → (E →L[ℂ] E)) (M : ℝ)
    (hC : ∀ k (v : E), (2:ℂ) • C k v = (S ^ k) v + (ContinuousLinearMap.adjoint (F k)) v)
    (hcomm : ∀ k (v : E), F k (S v) = S (F k v))
    (hF : ∀ k, ‖F k‖ ≤ M) (hS : ∀ k, ‖S ^ k‖ ≤ M)
    (hpos : ∀ k, 1 ≤ k → ∀ (x y z : E) (c : ℝ),
       0 ≤ ‖z‖^2 + ‖y‖^2 + c^2 * ‖x‖^2 - 2 * c * (inner ℂ x (C 1 y)).re
           - 2 * (inner ℂ z (C (k+1) y)).re + 2 * c * (inner ℂ z (C k x)).re)
    (x : E) (hx : ‖x‖ = 1) (hmax : ‖ContinuousLinearMap.adjoint S x‖ = ‖S‖) : ‖S‖ ≤ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ‖S‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : E, y = ContinuousLinearMap.adjoint S x := ⟨_, rfl⟩
  rw [← hκ] at hcon
  have hyn : ‖y‖ = κ := by rw [hy, hκ]; exact hmax
  have hyw : ∀ w : E, inner ℂ y w = inner ℂ x (S w) := by
    intro w; rw [hy]; exact ContinuousLinearMap.adjoint_inner_left S w x
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hF 0)
  have hxSy : inner ℂ x (S y) = ((κ^2 : ℝ) : ℂ) := by
    rw [← hyw y, inner_self_eq_norm_sq_to_K, hyn]; norm_cast
  have hSy : S y = ((κ^2 : ℝ) : ℂ) • x := by
    have hle : ‖S y‖ ≤ κ * κ := by
      calc ‖S y‖ ≤ ‖S‖ * ‖y‖ := S.le_opNorm y
        _ = κ * κ := by rw [hyn, hκ]
    have hre : (inner ℂ (S y) (((κ^2 : ℝ) : ℂ) • x)).re = κ^2 * κ^2 := by
      rw [inner_smul_right, ← inner_conj_symm, hxSy, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have h0 : ‖S y - ((κ^2 : ℝ) : ℂ) • x‖^2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ),
        show RCLike.re (inner ℂ (S y) (((κ^2 : ℝ) : ℂ) • x)) = κ^2 * κ^2 from hre, norm_smul, hx]
      have h2 : ‖S y‖^2 ≤ (κ*κ)^2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have h3 : ‖((κ^2 : ℝ) : ℂ)‖ = κ^2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg κ)]
      rw [h3]
      nlinarith
    have h1 : ‖S y - ((κ^2 : ℝ) : ℂ) • x‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1))
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ k, m k = (inner ℂ x (F k ((S ^ k) x))).re := ⟨_, fun _ => rfl⟩
  have hmlow : ∀ k, -(M * M) ≤ m k := by
    intro k
    rw [hm]
    have h1 : ‖inner ℂ x (F k ((S ^ k) x))‖ ≤ ‖x‖ * ‖F k ((S ^ k) x)‖ := norm_inner_le_norm _ _
    have h2 : ‖F k ((S ^ k) x)‖ ≤ M * M := by
      calc ‖F k ((S ^ k) x)‖ ≤ ‖F k‖ * ‖(S ^ k) x‖ := (F k).le_opNorm _
        _ ≤ M * (‖S ^ k‖ * ‖x‖) :=
            mul_le_mul (hF k) ((S ^ k).le_opNorm x) (norm_nonneg _) hM0
        _ ≤ M * M := by
            rw [hx, mul_one]; exact mul_le_mul_of_nonneg_left (hS k) hM0
    have h3 := Complex.abs_re_le_norm (inner ℂ x (F k ((S ^ k) x)))
    rw [hx, one_mul] at h1
    linarith [(abs_le.mp (h3.trans (h1.trans h2))).1]
  have f1 : ∀ k, 2 * (inner ℂ ((S ^ k) x) (C k x)).re = m k + ‖(S ^ k) x‖^2 := by
    intro k
    have h := congrArg (fun v => (inner ℂ ((S ^ k) x) v).re) (hC k x)
    have e3 : (inner ℂ ((S ^ k) x) ((S ^ k) x)) = ((‖(S ^ k) x‖^2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [inner_smul_right, inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right, e3,
      Complex.ofReal_re] at h
    have h5 : (inner ℂ ((F k) ((S ^ k) x)) x).re = (inner ℂ x ((F k) ((S ^ k) x))).re :=
      inner_re_symm (𝕜 := ℂ) ((F k) ((S ^ k) x)) x
    have h6 : ((2:ℂ) * inner ℂ ((S ^ k) x) ((C k) x)).re
        = 2 * (inner ℂ ((S ^ k) x) ((C k) x)).re := by simp
    rw [h6, h5] at h
    rw [hm]
    linarith
  have f2 : ∀ k, 2 * (inner ℂ ((S ^ k) x) (C (k+1) y)).re = m (k+1) + κ^2 * ‖(S ^ k) x‖^2 := by
    intro k
    have h := congrArg (fun v => (inner ℂ ((S ^ k) x) v).re) (hC (k+1) y)
    have e1 : (S ^ (k+1)) y = ((κ^2 : ℝ) : ℂ) • (S ^ k) x := by
      rw [pow_succ]; change (S ^ k) (S y) = _; rw [hSy, map_smul]
    have e2 : (S ^ (k+1)) x = S ((S ^ k) x) := by
      rw [pow_succ']; rfl
    have e3 : (inner ℂ ((S ^ k) x) ((S ^ k) x)) = ((‖(S ^ k) x‖^2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [inner_smul_right, inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right, e1, e3] at h
    have h5 : (inner ℂ ((F (k+1)) ((S ^ k) x)) y).re = (inner ℂ y ((F (k+1)) ((S ^ k) x))).re :=
      inner_re_symm (𝕜 := ℂ) ((F (k+1)) ((S ^ k) x)) y
    have h6 : ((2:ℂ) * inner ℂ ((S ^ k) x) ((C (k+1)) y)).re
        = 2 * (inner ℂ ((S ^ k) x) ((C (k+1)) y)).re := by simp
    have h7 : (((κ ^ 2 : ℝ) : ℂ) * ((‖(S ^ k) x‖ ^ 2 : ℝ) : ℂ)).re = κ^2 * ‖(S ^ k) x‖ ^ 2 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h6, h7, h5] at h
    rw [hm (k+1), e2, hcomm, ← hyw]
    linarith
  have hm1 : 2 * (inner ℂ x (C 1 y)).re = m 1 + κ^2 := by
    have := f2 0
    simpa [hx] using this
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2*κ^2 - κ^3 - κ * m 1 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    have := hpos 1 le_rfl x y 0 κ
    simp only [norm_zero, inner_zero_left, Complex.zero_re] at this
    rw [hyn, hx] at this
    nlinarith
  have hstep : ∀ k, 1 ≤ k → κ * (κ - 1) * (m (k+1) - κ * m k) ≤ D := by
    intro k hk
    have := hpos k hk x y ((((κ * (κ-1) : ℝ)) : ℂ) • (S ^ k) x) κ
    rw [norm_smul, inner_smul_left, inner_smul_left, hyn, hx] at this
    simp only [Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at this
    have h1 := f1 k
    have h2 := f2 k
    have habs : |κ * (κ - 1)| = κ * (κ-1) := abs_of_nonneg (by nlinarith)
    rw [habs] at this
    have ha : (inner ℂ x (C 1 y)).re = (m 1 + κ^2)/2 := by linarith
    have hb : (inner ℂ ((S ^ k) x) (C (k+1) y)).re = (m (k+1) + κ^2 * ‖(S ^ k) x‖^2)/2 := by linarith
    have hc : (inner ℂ ((S ^ k) x) (C k x)).re = (m k + ‖(S ^ k) x‖^2)/2 := by linarith
    rw [ha, hb, hc] at this
    have e : (κ * (κ - 1) * ‖(S ^ k) x‖) ^ 2 + κ ^ 2 + κ ^ 2 * 1 ^ 2 - 2 * κ * ((m 1 + κ ^ 2) / 2) -
        2 * (κ * (κ - 1) * ((m (k + 1) + κ ^ 2 * ‖(S ^ k) x‖ ^ 2) / 2)) +
        2 * κ * (κ * (κ - 1) * ((m k + ‖(S ^ k) x‖ ^ 2) / 2))
        = D - κ * (κ - 1) * (m (k+1) - κ * m k) := by rw [hD]; ring
    linarith
  have hκ1 : 0 < κ - 1 := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ k, g k = κ * (κ-1)^2 * m k + D := ⟨_, fun _ => rfl⟩
  have hgstep : ∀ k, 1 ≤ k → g (k+1) ≤ κ * g k := by
    intro k hk
    have := mul_le_mul_of_nonneg_left (hstep k hk) hκ1.le
    rw [hg, hg]
    nlinarith
  have hg1 : 0 ≤ g 1 := by
    by_contra hneg
    rw [not_le] at hneg
    have hpow : ∀ j : ℕ, g (j+1) ≤ κ^j * g 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        calc g (j+1+1) ≤ κ * g (j+1) := hgstep (j+1) (by omega)
          _ ≤ κ * (κ^j * g 1) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = κ^(j+1) * g 1 := by ring
    have hlow : ∀ j : ℕ, -(κ * (κ-1)^2 * (M*M)) ≤ g (j+1) := by
      intro j
      rw [hg]
      have hc : 0 ≤ κ * (κ-1)^2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hmlow (j+1)) hc]
    have hbern : ∀ j : ℕ, (j : ℝ) ≤ κ^j := by
      intro j
      have := one_add_mul_le_pow (show (-2:ℝ) ≤ κ - 1 by linarith) j
      have e : (1 + (κ - 1)) = κ := by ring
      rw [e] at this
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hneg' : 0 < -(g 1) := by linarith
    obtain ⟨j, hj⟩ := exists_nat_gt (κ * (κ-1)^2 * (M*M) / (-(g 1)))
    have h1 := hpow j
    have h2 := hlow j
    have h3 := hbern j
    have h4 : κ * (κ-1)^2 * (M*M) < j * (-(g 1)) := by
      rwa [div_lt_iff₀ hneg'] at hj
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) hneg'.le]
  rw [hg] at hg1
  have hk2 : 0 < κ - 2 := by linarith
  have hκ0 : 0 < κ := by linarith
  have e1 : κ * (κ - 1) ^ 2 * m 1 = (κ-1)^2 * (2*κ^2 - κ^3 - D) := by rw [hD]; ring
  have p1 : 0 < (κ-1)^2 * κ^2 * (κ - 2) := by positivity
  have p2 : 0 ≤ D * ((κ-1)^2 - 1) := mul_nonneg hD0 (by nlinarith)
  nlinarith

theorem OMA.rootsum (M : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω M) (hn : (starRingEnd ℂ) ω * ω = 1)
    (hM : 0 < M) (a b : ℕ) (ha : a < M) (hb : b < M) :
    ∑ j ∈ Finset.range M, (starRingEnd ℂ) ((ω ^ j) ^ a) * (ω ^ j) ^ b
      = if a = b then (M : ℂ) else 0 := by
  have hz : ∀ j c : ℕ, (starRingEnd ℂ) ((ω ^ j) ^ c) * (ω ^ j) ^ c = 1 := by
    intro j c; rw [map_pow, map_pow, ← mul_pow, ← mul_pow, hn, one_pow, one_pow]
  have geo : ∀ d : ℕ, 0 < d → d < M → ∑ j ∈ Finset.range M, (ω ^ d) ^ j = 0 := by
    intro d hd hdM
    have h1 : ω ^ d ≠ 1 := hω.pow_ne_one_of_pos_of_lt hd.ne' hdM
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_div]
  rcases lt_trichotomy a b with h | h | h
  · rw [if_neg h.ne]
    have : ∀ j ∈ Finset.range M,
        (starRingEnd ℂ) ((ω ^ j) ^ a) * (ω ^ j) ^ b = (ω ^ (b - a)) ^ j := by
      intro j _
      have e : (ω ^ j) ^ b = (ω ^ j) ^ a * (ω ^ j) ^ (b - a) := by
        rw [← pow_add]; congr 1; omega
      rw [e, ← mul_assoc, hz j a, one_mul, ← pow_mul, ← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl this]
    exact geo (b - a) (by omega) (by omega)
  · subst h
    rw [if_pos rfl, Finset.sum_congr rfl (fun j _ => hz j a)]; simp
  · rw [if_neg h.ne']
    have : ∀ j ∈ Finset.range M,
        (starRingEnd ℂ) ((ω ^ j) ^ a) * (ω ^ j) ^ b = (starRingEnd ℂ) ((ω ^ (a - b)) ^ j) := by
      intro j _
      have e : (ω ^ j) ^ a = (ω ^ j) ^ (a - b) * (ω ^ j) ^ b := by
        rw [← pow_add]; congr 1; omega
      rw [e, map_mul, mul_assoc, hz j b, mul_one, ← pow_mul, ← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl this, ← map_sum, geo (a - b) (by omega) (by omega), map_zero]

theorem OMA.monoavg (M : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω M) (hn : (starRingEnd ℂ) ω * ω = 1)
    (N L : ℕ) (hNL : L ≤ N) (hM : M = N + L + 1) (a b : ℕ) (ha : a ≤ L) (hb : b ≤ L)
    (w : ℕ → ℂ) (v : ℂ) :
    ∑ j ∈ Finset.range M, (starRingEnd ℂ) ((ω ^ j) ^ a) *
        ((ω ^ j) ^ b * (∑ k ∈ Finset.range (N+1), ((2:ℂ) * (ω ^ j) ^ k) * w k - v))
      = (if b ≤ a then 2 * (M:ℂ) * w (a - b) else 0) - (if a = b then (M:ℂ) * v else 0) := by
  have hMpos : 0 < M := by omega
  have key : ∀ j ∈ Finset.range M, (starRingEnd ℂ) ((ω ^ j) ^ a) *
        ((ω ^ j) ^ b * (∑ k ∈ Finset.range (N+1), ((2:ℂ) * (ω ^ j) ^ k) * w k - v))
      = ∑ k ∈ Finset.range (N+1),
          2 * w k * ((starRingEnd ℂ) ((ω ^ j) ^ a) * (ω ^ j) ^ (b + k))
        - v * ((starRingEnd ℂ) ((ω ^ j) ^ a) * (ω ^ j) ^ b) := by
    intro j _
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]; ring
    · ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum,
    OMA.rootsum M ω hω hn hMpos a b (by omega) (by omega)]
  have key2 : ∀ k ∈ Finset.range (N+1), ∑ j ∈ Finset.range M,
        2 * w k * ((starRingEnd ℂ) ((ω ^ j) ^ a) * (ω ^ j) ^ (b + k))
      = if a = b + k then 2 * (M:ℂ) * w k else 0 := by
    intro k hk
    have hk' : k < N + 1 := Finset.mem_range.mp hk
    rw [← Finset.mul_sum, OMA.rootsum M ω hω hn hMpos a (b+k) (by omega) (by omega)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl key2]
  congr 1
  · by_cases hba : b ≤ a
    · rw [if_pos hba, Finset.sum_eq_single (a - b)]
      · rw [if_pos (by omega)]
      · intro k _ hk; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hba]
      apply Finset.sum_eq_zero
      intro k _; rw [if_neg (by omega)]
  · split_ifs <;> ring

theorem OMA.toeplitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : ℕ → (E →L[ℂ] E)) (hC0 : C 0 = 1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (H : ∀ (N : ℕ) (ζ : ℂ), ‖ζ‖ = 1 → ∀ q : E,
        -(2 * r^(N+1) / (1 - r)) * ‖q‖^2 ≤
          (inner ℂ q ((∑ k ∈ Finset.range (N+1), ((2:ℂ) * ζ^k) • C k - 1) q)).re)
    (n : ℕ) (hn : 1 ≤ n) (u0 u1 u2 : E) :
    0 ≤ ‖u0‖^2 + ‖u1‖^2 + ‖u2‖^2 + 2 * ((inner ℂ u0 (C n u1)).re
          + (inner ℂ u0 (C (n+1) u2)).re + (inner ℂ u1 (C 1 u2)).re) := by
  obtain ⟨Qc, hQc⟩ : ∃ Qc : ℂ, Qc = inner ℂ u0 u0 + inner ℂ u1 u1 + inner ℂ u2 u2
      + 2 * (inner ℂ u0 (C n u1) + inner ℂ u0 (C (n+1) u2) + inner ℂ u1 (C 1 u2)) := ⟨_, rfl⟩
  have hQre : Qc.re = ‖u0‖^2 + ‖u1‖^2 + ‖u2‖^2 + 2 * ((inner ℂ u0 (C n u1)).re
          + (inner ℂ u0 (C (n+1) u2)).re + (inner ℂ u1 (C 1 u2)).re) := by
    rw [hQc]
    have e : ∀ u : E, (inner ℂ u u).re = ‖u‖^2 := fun u => inner_self_eq_norm_sq (𝕜 := ℂ) u
    simp only [Complex.add_re, Complex.mul_re, e]
    simp
  rw [← hQre]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖u0‖ + ‖u1‖ + ‖u2‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hden : 0 < 1 - r := by linarith
  have main : ∀ N : ℕ, n + 1 ≤ N → -(2 * r^(N+1)) * B^2 ≤ Qc.re * (1 - r) := by
    intro N hN
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = N + (n+1) + 1 := ⟨_, rfl⟩
    have hMpos : 0 < M := by omega
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / M) := ⟨_, rfl⟩
    have hprim : IsPrimitiveRoot ω M := by
      rw [hω]; exact Complex.isPrimitiveRoot_exp M hMpos.ne'
    have hnorm : ‖ω‖ = 1 := by
      rw [hω]
      have : (2 * Real.pi * Complex.I / M : ℂ) = ((2 * Real.pi / M : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hconj : (starRingEnd ℂ) ω * ω = 1 := by
      rw [Complex.conj_mul', hnorm]; simp
    have hnj : ∀ j a : ℕ, ‖(ω ^ j) ^ a‖ = 1 := by
      intro j a; rw [norm_pow, norm_pow, hnorm, one_pow, one_pow]
    have pair : ∀ (z : ℂ) (a b : ℕ) (ua ub : E),
        inner ℂ (z^a • ua) ((∑ k ∈ Finset.range (N+1), ((2:ℂ) * z^k) • C k - 1) (z^b • ub))
        = (starRingEnd ℂ) (z^a) * (z^b * (∑ k ∈ Finset.range (N+1),
            ((2:ℂ) * z^k) * inner ℂ ua (C k ub) - inner ℂ ua ub)) := by
      intro z a b ua ub
      simp only [map_smul, inner_smul_left, inner_smul_right, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, inner_sub_right, inner_sum]
      have e : ∑ x ∈ Finset.range (N + 1),
          2 * z ^ x * ((starRingEnd ℂ) (z ^ a) * inner ℂ ua ((C x) ub))
          = (starRingEnd ℂ) (z ^ a) * ∑ k ∈ Finset.range (N + 1),
              2 * z ^ k * inner ℂ ua ((C k) ub) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [e]; ring
    obtain ⟨q, hq⟩ : ∃ q : ℕ → E, ∀ j, q j =
        (ω ^ j) ^ (n+1) • u0 + (ω ^ j) ^ 1 • u1 + (ω ^ j) ^ 0 • u2 := ⟨_, fun _ => rfl⟩
    have hsum : ∑ j ∈ Finset.range M,
        inner ℂ (q j) ((∑ k ∈ Finset.range (N+1), ((2:ℂ) * (ω ^ j)^k) • C k - 1) (q j))
          = (M : ℂ) * Qc := by
      simp only [hq, map_add, inner_add_left, inner_add_right, pair, Finset.sum_add_distrib]
      have L := OMA.monoavg M ω hprim hconj N (n+1) hN hM
      rw [L (n+1) (n+1) le_rfl le_rfl, L (n+1) 1 le_rfl (by omega), L (n+1) 0 le_rfl (by omega),
        L 1 (n+1) (by omega) le_rfl, L 1 1 (by omega) (by omega), L 1 0 (by omega) (by omega),
        L 0 (n+1) (by omega) le_rfl, L 0 1 (by omega) (by omega), L 0 0 (by omega) (by omega)]
      have c1 : ¬ (n + 1 ≤ 1) := by omega
      have c2 : ¬ (n + 1 = 1) := by omega
      have c3 : ¬ (1 = n + 1) := by omega
      have c0 : n ≠ 0 := by omega
      rw [hQc]
      simp [hC0, c0]
      try ring
    have hlow : ∀ j ∈ Finset.range M, -(2 * r^(N+1) / (1 - r)) * B^2 ≤
        (inner ℂ (q j) ((∑ k ∈ Finset.range (N+1), ((2:ℂ) * (ω ^ j)^k) • C k - 1) (q j))).re := by
      intro j _
      have hqn : ‖q j‖ ≤ B := by
        rw [hq]
        calc _ ≤ ‖(ω ^ j) ^ (n+1) • u0‖ + ‖(ω ^ j) ^ 1 • u1‖ + ‖(ω ^ j) ^ 0 • u2‖ :=
              norm_add₃_le
          _ = B := by rw [norm_smul, norm_smul, norm_smul, hnj, hnj, hnj, hB]; ring
      have h1 := H N (ω ^ j) (by rw [norm_pow, hnorm, one_pow]) (q j)
      have h2 : ‖q j‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hqn 2
      have h3 : 0 ≤ 2 * r^(N+1) / (1 - r) := div_nonneg (by positivity) hden.le
      calc -(2 * r^(N+1) / (1 - r)) * B^2 ≤ -(2 * r^(N+1) / (1 - r)) * ‖q j‖^2 := by nlinarith
        _ ≤ _ := h1
    have hs := Finset.sum_le_sum hlow
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Complex.re_sum, hsum] at hs
    have hMre : ((M:ℂ) * Qc).re = (M:ℝ) * Qc.re := by simp
    rw [hMre] at hs
    have hMpos' : (0:ℝ) < M := by exact_mod_cast hMpos
    have h4 : -(2 * r^(N+1) / (1 - r)) * B^2 ≤ Qc.re := le_of_mul_le_mul_left hs hMpos'
    have h5 : 2 * r^(N+1) / (1 - r) * (1 - r) = 2 * r^(N+1) := div_mul_cancel₀ _ hden.ne'
    have h6 : -(2 * r^(N+1) / (1 - r)) * B^2 * (1 - r) = -(2 * r^(N+1)) * B^2 := by
      calc -(2 * r^(N+1) / (1 - r)) * B^2 * (1 - r)
          = -(2 * r^(N+1) / (1 - r) * (1 - r)) * B^2 := by ring
        _ = _ := by rw [h5]
    linarith [mul_le_mul_of_nonneg_right h4 hden.le]
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one
    (show 0 < (-Qc.re) * (1 - r) / (2 * B^2 + 1) from
      div_pos (mul_pos (by linarith) hden) (by positivity)) hr1
  have h1 := main (max N0 (n+1)) (le_max_right _ _)
  have h2 : r^(max N0 (n+1) + 1) ≤ r^N0 :=
    pow_le_pow_of_le_one hr0 hr1.le (le_trans (le_max_left _ _) (Nat.le_succ _))
  have h3 : r^N0 * (2 * B^2 + 1) < (-Qc.re) * (1 - r) := by
    rwa [lt_div_iff₀ (by positivity)] at hN0
  nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 2 * B^2), pow_nonneg hr0 N0]

theorem OMA.scalarBound (μ : ℂ) (r : ℝ) (hr1 : r < 1) (hμ : ‖μ‖ ≤ r) (N : ℕ) :
    -(2 * r^(N+1) / (1 - r)) ≤ (∑ k ∈ Finset.range (N+1), (2:ℂ) * μ^k - 1).re := by
  have hden : 0 < 1 - r := by linarith
  have hμ1 : ‖μ‖ < 1 := lt_of_le_of_lt hμ hr1
  have hne : (1 - μ) ≠ 0 := by
    intro h
    have h0 : μ = 1 := by linear_combination -h
    rw [h0] at hμ1; simp at hμ1
  have hgeo : (∑ k ∈ Finset.range (N+1), μ^k) * (1 - μ) = 1 - μ^(N+1) := geom_sum_mul_neg μ (N+1)
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = (1 - μ)⁻¹ := ⟨_, rfl⟩
  have hv1 : (1 - μ) * v = 1 := by rw [hv]; exact mul_inv_cancel₀ hne
  have hsum : ∑ k ∈ Finset.range (N+1), (2:ℂ) * μ^k - 1 = (1 + μ) * v - 2 * μ^(N+1) * v := by
    rw [← Finset.mul_sum]
    have e : ∑ k ∈ Finset.range (N+1), μ^k = (1 - μ^(N+1)) * v := by
      rw [← hgeo, mul_assoc, hv1, mul_one]
    rw [e]; linear_combination hv1
  rw [hsum, Complex.sub_re]
  have h1 : 0 ≤ ((1 + μ) * v).re := by
    have hn : μ.re * μ.re + μ.im * μ.im ≤ 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg μ]
    rw [hv, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal]
    apply mul_nonneg _ (inv_nonneg.mpr (Complex.normSq_nonneg _))
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      map_sub, map_one, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith
  have h2 : ‖2 * μ^(N+1) * v‖ ≤ 2 * r^(N+1) / (1 - r) := by
    rw [norm_mul, norm_mul, norm_pow, hv, norm_inv]
    have h3 : 1 - r ≤ ‖1 - μ‖ := by
      have := norm_sub_norm_le (1:ℂ) μ
      simp only [norm_one] at this; linarith
    have h4 : ‖1 - μ‖⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ hden h3
    have h5 : ‖μ‖^(N+1) ≤ r^(N+1) := pow_le_pow_left₀ (norm_nonneg _) hμ _
    have h6 : ‖(2:ℂ)‖ = 2 := by simp
    rw [h6, div_eq_mul_inv]
    have h7 : 0 ≤ ‖μ‖^(N+1) := by positivity
    have h8 : 0 ≤ ‖1 - μ‖⁻¹ := by positivity
    have h9 : 0 ≤ r^(N+1) := le_trans h7 h5
    calc 2 * ‖μ‖^(N+1) * ‖1 - μ‖⁻¹ ≤ 2 * r^(N+1) * ‖1 - μ‖⁻¹ := by nlinarith
      _ ≤ 2 * r^(N+1) * (1 - r)⁻¹ := by nlinarith
  have h3 := Complex.abs_re_le_norm (2 * μ^(N+1) * v)
  linarith [(abs_le.mp (h3.trans h2)).2]

theorem OMA.posLemma {X : Type} [TopologicalSpace X] [CompactSpace X]
    (A : Subalgebra ℂ C(X, ℂ)) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Φ : A →ₗ[ℂ] (E →L[ℂ] E)) (hone : Φ 1 = 1)
    (hcontr : ∀ f : A, ‖Φ f‖ ≤ ‖(f : C(X, ℂ))‖)
    (h : A) (ε : ℝ) (hε : 0 ≤ ε) (hre : ∀ x : X, -ε ≤ ((h : C(X, ℂ)) x).re) (q : E) :
    -ε * ‖q‖^2 ≤ (inner ℂ q (Φ h q)).re := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = ‖(h : C(X, ℂ))‖ + ε := ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (inner ℂ q (Φ h q)).re + ε * ‖q‖^2 := ⟨_, rfl⟩
  have hρneg : ρ < 0 := by rw [hρ]; linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ‖q‖^2 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have key : ∀ t : ℝ, 0 < t → (ρ - t * P)^2 ≤ (Bd^2 + t^2) * P^2 := by
    intro t ht
    obtain ⟨g, hg⟩ : ∃ g : A, g = h + ((ε - t : ℝ) : ℂ) • (1 : A) := ⟨_, rfl⟩
    have hgn : ‖(g : C(X, ℂ))‖ ≤ Real.sqrt (Bd^2 + t^2) := by
      rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
      intro x
      apply Real.le_sqrt_of_sq_le
      have hx1 := hre x
      have hx2 : ‖(h : C(X, ℂ)) x‖ ≤ ‖(h : C(X, ℂ))‖ := ContinuousMap.norm_coe_le_norm _ x
      obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (h : C(X, ℂ)) x := ⟨_, rfl⟩
      have hgx : (g : C(X, ℂ)) x = z + ((ε - t : ℝ) : ℂ) := by
        rw [hg, hz]; simp
      rw [← hz] at hx1 hx2
      have hzn : z.re * z.re + z.im * z.im = ‖z‖^2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      have hzre : z.re ≤ ‖z‖ := Complex.re_le_norm z
      have e : ‖(g : C(X, ℂ)) x‖^2 = (z.re + (ε - t)) * (z.re + (ε - t)) + z.im * z.im := by
        rw [hgx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
      rw [e]
      have hzn0 := norm_nonneg z
      have b1 : 0 ≤ t * (z.re + ε) := mul_nonneg ht.le (by linarith)
      have b2 : 0 ≤ ε * (‖z‖ - z.re) := mul_nonneg hε (by linarith)
      have b3 : (‖z‖ + ε)^2 ≤ Bd^2 := by
        rw [hBd]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith
    have hΦg : Φ g = Φ h + ((ε - t : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
      rw [hg, map_add, map_smul, hone]
    have h1 : ‖Φ g‖ ≤ Real.sqrt (Bd^2 + t^2) := (hcontr g).trans hgn
    have h2 : (inner ℂ q (Φ g q)).re = ρ - t * P := by
      rw [hΦg, hρ, hP]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right, Complex.add_re,
        Complex.re_ofReal_mul]
      have e2 : (inner ℂ q q).re = ‖q‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) q
      rw [e2]; ring
    have h3 : |(inner ℂ q (Φ g q)).re| ≤ Real.sqrt (Bd^2 + t^2) * P := by
      have a1 := Complex.abs_re_le_norm (inner ℂ q (Φ g q))
      have a2 : ‖inner ℂ q (Φ g q)‖ ≤ ‖q‖ * ‖Φ g q‖ := norm_inner_le_norm _ _
      have a3 : ‖Φ g q‖ ≤ Real.sqrt (Bd^2 + t^2) * ‖q‖ :=
        ((Φ g).le_opNorm q).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      have a4 : ‖q‖ * ‖Φ g q‖ ≤ ‖q‖ * (Real.sqrt (Bd^2 + t^2) * ‖q‖) :=
        mul_le_mul_of_nonneg_left a3 (norm_nonneg _)
      rw [hP]
      calc _ ≤ ‖q‖ * (Real.sqrt (Bd^2 + t^2) * ‖q‖) := a1.trans (a2.trans a4)
        _ = _ := by ring
    rw [h2] at h3
    have h4 : (ρ - t * P)^2 ≤ (Real.sqrt (Bd^2 + t^2) * P)^2 := by
      rw [← sq_abs (ρ - t * P)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h4
    exact h4
  have hs : 0 < -ρ := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (Bd^2 * P + 1) / (-ρ) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; exact div_pos (by positivity) hs
  have h1 := key t ht
  have h2 : t * (-ρ) = Bd^2 * P + 1 := by rw [htdef]; exact div_mul_cancel₀ _ hs.ne'
  have h3 : -ρ * t * P = (Bd^2 * P + 1) * P := by rw [← h2]; ring
  nlinarith [sq_nonneg ρ, mul_nonneg (sq_nonneg Bd) (sq_nonneg P), pow_pos hs 2]

theorem OMA.mainAbs {X : Type} [TopologicalSpace X] [CompactSpace X]
    (A : Subalgebra ℂ C(X, ℂ)) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E]
    (Θ : A → (E →L[ℂ] E)) (hmul : ∀ g g', Θ (g * g') = Θ g * Θ g') (hΘ1 : Θ 1 = 1)
    (hΘadd : ∀ g g', Θ (g + g') = Θ g + Θ g') (hΘsmul : ∀ (c : ℂ) g, Θ (c • g) = c • Θ g)
    (α : A → A) (Cb : ℝ) (hCb : ∀ g : A, ‖Θ g‖ ≤ Cb * ‖(g : C(X, ℂ))‖)
    (hadd : ∀ f g : A, α (f + g) = α f + α g)
    (hsmul : ∀ (c : ℂ) (f : A), α (c • f) = (starRingEnd ℂ c) • α f)
    (hcontr : ∀ f : A, ‖((α f : A) : C(X, ℂ))‖ ≤ ‖(f : C(X, ℂ))‖)
    (hsym : ∀ f : A, ‖Θ f + star (Θ (α f))‖ ≤ 2 * ‖(f : C(X, ℂ))‖)
    (hone : α 1 = 1) (f : A) (hf : ‖(f : C(X, ℂ))‖ < 1) : ‖Θ f‖ ≤ 2 := by
  let Φ : A →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun g => (1/2 : ℂ) • (Θ g + star (Θ (α g)))
      map_add' := by
        intro g g'
        simp only [hΘadd, hadd, star_add]
        rw [← smul_add]; congr 1; abel
      map_smul' := by
        intro c g
        simp only [hΘsmul, hsmul, star_smul, RingHom.id_apply, starRingEnd_apply, star_star]
        rw [← smul_add, smul_comm] }
  have hΦdef : ∀ g, Φ g = (1/2 : ℂ) • (Θ g + star (Θ (α g))) := fun g => rfl
  have hΦone : Φ 1 = 1 := by
    rw [hΦdef, hone, hΘ1, star_one, ← two_smul ℂ (1 : E →L[ℂ] E), smul_smul]
    norm_num
  have hΦcontr : ∀ g : A, ‖Φ g‖ ≤ ‖(g : C(X, ℂ))‖ := by
    intro g
    rw [hΦdef, norm_smul]
    have h1 := hsym g
    have h2 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    rw [h2]; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖(f : C(X, ℂ))‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  have hr1 : r < 1 := by rw [hr]; exact hf
  have hfx : ∀ x : X, ‖(f : C(X, ℂ)) x‖ ≤ r := by
    intro x; rw [hr]; exact ContinuousMap.norm_coe_le_norm _ x
  have hfk : ∀ k : ℕ, ‖((f^k : A) : C(X, ℂ))‖ ≤ 1 := by
    intro k
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    have e : ((f^k : A) : C(X, ℂ)) x = ((f : C(X, ℂ)) x)^k := by simp
    rw [e, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((hfx x).trans hr1.le)
  have hΘpow : ∀ k : ℕ, Θ (f^k) = (Θ f)^k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, hΘ1]
    | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
  have hΘbd : ∀ g : A, ‖Θ g‖ ≤ |Cb| * ‖(g : C(X, ℂ))‖ := fun g =>
    (hCb g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hC : ∀ k (v : E), (2:ℂ) • (Φ (f^k)) v
      = ((Θ f)^k) v + (ContinuousLinearMap.adjoint (Θ (α (f^k)))) v := by
    intro k v
    rw [hΦdef, ContinuousLinearMap.smul_apply, smul_smul, ContinuousLinearMap.add_apply, hΘpow,
      ContinuousLinearMap.star_eq_adjoint]
    norm_num
  have hcomm : ∀ k (v : E), (Θ (α (f^k))) ((Θ f) v) = (Θ f) ((Θ (α (f^k))) v) := by
    intro k v
    have e : Θ (α (f^k)) * Θ f = Θ f * Θ (α (f^k)) := by rw [← hmul, ← hmul, mul_comm]
    exact congrArg (fun T : E →L[ℂ] E => T v) e
  have hF : ∀ k, ‖Θ (α (f^k))‖ ≤ |Cb| := by
    intro k
    calc ‖Θ (α (f^k))‖ ≤ |Cb| * ‖((α (f^k) : A) : C(X, ℂ))‖ := hΘbd _
      _ ≤ |Cb| * 1 := mul_le_mul_of_nonneg_left ((hcontr _).trans (hfk k)) (abs_nonneg _)
      _ = |Cb| := mul_one _
  have hS : ∀ k, ‖(Θ f)^k‖ ≤ |Cb| := by
    intro k
    rw [← hΘpow]
    calc ‖Θ (f^k)‖ ≤ |Cb| * ‖((f^k : A) : C(X, ℂ))‖ := hΘbd _
      _ ≤ |Cb| * 1 := mul_le_mul_of_nonneg_left (hfk k) (abs_nonneg _)
      _ = |Cb| := mul_one _
  have H : ∀ (N : ℕ) (ζ : ℂ), ‖ζ‖ = 1 → ∀ q : E,
      -(2 * r^(N+1) / (1 - r)) * ‖q‖^2 ≤
        (inner ℂ q ((∑ k ∈ Finset.range (N+1), ((2:ℂ) * ζ^k) • Φ (f^k) - 1) q)).re := by
    intro N ζ hζ q
    have hre : ∀ x : X, -(2 * r^(N+1) / (1 - r)) ≤
        (((∑ k ∈ Finset.range (N+1), ((2:ℂ) * ζ^k) • f^k - 1 : A) : C(X, ℂ)) x).re := by
      intro x
      have hx : ((∑ k ∈ Finset.range (N+1), ((2:ℂ) * ζ^k) • f^k - 1 : A) : C(X, ℂ)) x
          = ∑ k ∈ Finset.range (N+1), (2:ℂ) * (ζ * (f : C(X, ℂ)) x)^k - 1 := by
        simp [mul_pow, mul_assoc]
      rw [hx]
      exact OMA.scalarBound (ζ * (f : C(X, ℂ)) x) r hr1
        (by rw [norm_mul, hζ, one_mul]; exact hfx x) N
    have hh := OMA.posLemma A Φ hΦone hΦcontr
      (∑ k ∈ Finset.range (N+1), ((2:ℂ) * ζ^k) • f^k - 1) (2 * r^(N+1) / (1 - r))
      (div_nonneg (by positivity) (by linarith)) hre q
    have e : Φ (∑ k ∈ Finset.range (N+1), ((2:ℂ) * ζ^k) • f^k - 1)
        = ∑ k ∈ Finset.range (N+1), ((2:ℂ) * ζ^k) • Φ (f^k) - 1 := by
      rw [map_sub, map_sum, hΦone]; simp only [map_smul]
    rw [e] at hh
    exact hh
  have hT := OMA.toeplitz (fun k => Φ (f^k)) (by simp only [pow_zero]; exact hΦone) r hr0 hr1 H
  have hpos : ∀ k, 1 ≤ k → ∀ (x y z : E) (c : ℝ),
       0 ≤ ‖z‖^2 + ‖y‖^2 + c^2 * ‖x‖^2 - 2 * c * (inner ℂ x (Φ (f^1) y)).re
           - 2 * (inner ℂ z (Φ (f^(k+1)) y)).re + 2 * c * (inner ℂ z (Φ (f^k) x)).re := by
    intro k hk x y z c
    have h := hT k hk (-z) (-((c:ℂ) • x)) y
    simp only [norm_neg, inner_neg_left, map_neg, inner_neg_right, neg_neg, norm_smul, map_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.neg_re, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
    linarith
  by_cases htriv : ‖Θ f‖ ≤ 2
  · exact htriv
  · rw [not_le] at htriv
    haveI : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
    have hTn : ‖ContinuousLinearMap.adjoint (Θ f)‖ = ‖Θ f‖ := LinearIsometryEquiv.norm_map _ _
    have hK : IsCompact ((fun x => ‖ContinuousLinearMap.adjoint (Θ f) x‖) ''
        Metric.closedBall (0:E) 1) :=
      (isCompact_closedBall 0 1).image
        (continuous_norm.comp (ContinuousLinearMap.adjoint (Θ f)).continuous)
    have hKne : ((fun x => ‖ContinuousLinearMap.adjoint (Θ f) x‖) ''
        Metric.closedBall (0:E) 1).Nonempty := ⟨_, ⟨0, by simp, rfl⟩⟩
    have hmem := hK.sSup_mem hKne
    rw [ContinuousLinearMap.sSup_unitClosedBall_eq_norm] at hmem
    obtain ⟨x, hxball, hxeq⟩ := hmem
    have hxeq' : ‖ContinuousLinearMap.adjoint (Θ f) x‖ = ‖ContinuousLinearMap.adjoint (Θ f)‖ :=
      hxeq
    have hx1 : ‖x‖ ≤ 1 := by simpa using hxball
    have hle := (ContinuousLinearMap.adjoint (Θ f)).le_opNorm x
    have hposn : 0 < ‖ContinuousLinearMap.adjoint (Θ f)‖ := by rw [hTn]; linarith
    have hx : ‖x‖ = 1 := by
      apply le_antisymm hx1
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [mul_pos hposn (sub_pos.mpr hlt)]
    exact OMA.core (Θ f) (fun k => Φ (f^k)) (fun k => Θ (α (f^k))) |Cb| hC hcomm hF hS hpos
      x hx (by rw [hxeq', hTn])

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_10422.main := by
  intro X _ _ _ A n θ α _hclosed _hsep hbdd hadd hsmul hcontr hsym hone f
  obtain ⟨Cb, hCb⟩ := hbdd
  simp only [OMA.S_arxiv_2011_10422.opNorm] at hCb hsym ⊢
  have key := OMA.mainAbs A (E := EuclideanSpace ℂ (Fin n))
    (fun g => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (θ g))
    (by intro g g'; simp only [map_mul]) (by simp only [map_one])
    (by intro g g'; simp only [map_add]) (by intro c g; simp only [map_smul])
    α Cb hCb hadd hsmul hcontr
    (by
      intro g
      have h := hsym g
      rw [map_add, ← Matrix.star_eq_conjTranspose, map_star] at h
      exact h)
    hone
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖(f : C(X, ℂ))‖ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (θ f)‖ :=
    ⟨_, rfl⟩
  rw [← hν, ← hs] at hlt
  have hν0 : 0 ≤ ν := by rw [hν]; exact norm_nonneg _
  have hs0 : 0 < s := by linarith
  rcases eq_or_lt_of_le hν0 with h0 | hνpos
  · have hf0 : f = 0 := by
      have e : (f : C(X, ℂ)) = 0 := norm_eq_zero.mp (by rw [← hν, ← h0])
      exact ZeroMemClass.coe_eq_zero.mp e
    rw [hs, hf0, map_zero, map_zero, norm_zero] at hs0
    exact lt_irrefl _ hs0
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 * ν / s + 1) / 2 := ⟨_, rfl⟩
    have hq1 : 2 * ν / s < 1 := by rw [div_lt_one hs0]; exact hlt
    have hq0 : 0 < 2 * ν / s := by positivity
    have ht0 : 0 < t := by rw [ht]; linarith
    have ht1 : t < 1 := by rw [ht]; linarith
    have hc0 : 0 < t / ν := div_pos ht0 hνpos
    have hg : ‖(((((t / ν : ℝ)) : ℂ) • f : A) : C(X, ℂ))‖ < 1 := by
      have e : (((((t / ν : ℝ)) : ℂ) • f : A) : C(X, ℂ))
          = (((t / ν : ℝ)) : ℂ) • (f : C(X, ℂ)) := rfl
      rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, ← hν,
        div_mul_cancel₀ _ hνpos.ne']
      exact ht1
    have h2 := key _ hg
    simp only [map_smul] at h2
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, ← hs] at h2
    have hsne : s ≠ 0 := hs0.ne'
    have hνne : ν ≠ 0 := hνpos.ne'
    have h3 : t / ν * s * ν = t * s := by field_simp
    have h4 : t * s = ν + s / 2 := by rw [ht]; field_simp
    have h5 := mul_le_mul_of_nonneg_right h2 hνpos.le
    rw [h3, h4] at h5
    linarith
