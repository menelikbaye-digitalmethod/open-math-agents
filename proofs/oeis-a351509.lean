import OMAStatements.S_oeis_a351509

-- Problem: A351509: G.f. A(x) = lim_{n->infinity} (P(n) - 1)/(2*x)^n, where P(1,x) = 1/sqrt(1-4*x), and P(n+1,x) = 1/sqrt(1 - 4*x + 4*x/P(n,x)) for n
-- Upstream: formal-conjectures statements/oeis-a351509.lean:0 (declaration OMA.S_oeis_a351509.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)

/-!
The asymptotic `a(m) ~ 4^m / m` was conjectured by Vaclav Kotesovec (OEIS A351509, Mar 05 2022).

Priority: the first complete (paper) proof was posted by @minimumnz in the desk notes of this
problem on 2026-11-29. That proof is complex-analytic and gives a sharper expansion. This file
claims no new result: it is a Lean formalization of the known statement, by a different, elementary
route.

Outline. In the variable `t = 4x`, `u n = 1 - 1 / P n` satisfies `(1 - u (n+1))^2 = 1 - t u n`,
`u 0 = 1`, and `a m = 4^m b m` with `b m = 2^n [t^(m+n)] u n` for `n > m`. With
`q j k = [z^k] (1 - sqrt (1-z))^j` the numbers `b` are sums `b s = ∑ k, m k s`, where
`m k s = 2 ∑ j, m j (s+1-k) q j k`. Then
* `∑_{s ≤ n} b s = H_{n+1} - T n` with `0 ≤ T n` and `T n` small (a Tauberian-type average);
* `q j (k+1) ≥ (1 - 20/k) q j k`, so `b` decreases slowly, up to the contribution of `k ≤ K`,
  which is exponentially small in `s / K`.
Averaging over windows of length `r^10` around `n ≈ r^12`, with `K = r^11`, gives `n b n → 1`.
-/

namespace OMA.A351509Proof

open PowerSeries

/-! ### Part 1: the weights `q j k = [z^k] (1 - sqrt (1 - z))^j` -/

/-- `Q j i = [z^(j+i)] (1 - sqrt (1 - z))^j`. -/
noncomputable def Q (j : ℕ) : ℕ → ℝ
  | 0 => (1 / 2) ^ j
  | i + 1 => Q j i * (((j : ℝ) + 2 * i + 1) * (j + 2 * i) / (4 * (i + 1) * (j + i + 1)))

noncomputable def q (j k : ℕ) : ℝ := if j ≤ k then Q j (k - j) else 0

lemma Q_nonneg (j i : ℕ) : 0 ≤ Q j i := by
  induction i with
  | zero => unfold Q; positivity
  | succ i ih => unfold Q; positivity

lemma Q_zero_succ (i : ℕ) : Q 0 (i + 1) = 0 := by
  induction i with
  | zero => simp [Q]
  | succ i ih => rw [Q, ih, zero_mul]

lemma Q_step (j i : ℕ) : Q j (i + 1) * (4 * (i + 1) * (j + i + 1))
    = Q j i * (((j : ℝ) + 2 * i + 1) * (j + 2 * i)) := by
  have h : (4 * ((i : ℝ) + 1) * (j + i + 1)) ≠ 0 := by positivity
  rw [Q]; field_simp

lemma Q_succ_left (j i : ℕ) :
    Q (j + 2) i * (2 * (j + 1) * (j + i + 2)) = Q (j + 1) i * ((j + 2) * (j + 1 + 2 * i)) := by
  induction i with
  | zero => simp [Q]; ring
  | succ i ih =>
    have h1 := Q_step (j + 2) i
    have h2 := Q_step (j + 1) i
    push_cast at *
    have a1 : (4 * ((i : ℝ) + 1) * (j + 2 + i + 1)) ≠ 0 := by positivity
    have a2 : (4 * ((i : ℝ) + 1) * (j + 1 + i + 1)) ≠ 0 := by positivity
    have a3 : (2 * ((j : ℝ) + 1) * (j + i + 2)) ≠ 0 := by positivity
    rw [← eq_div_iff a1] at h1
    rw [← eq_div_iff a2] at h2
    rw [← eq_div_iff a3] at ih
    rw [h1, h2, ih]
    field_simp
    ring

lemma Q_rec (j i : ℕ) : 2 * Q (j + 1) (i + 1) = Q j (i + 1) + Q (j + 2) i := by
  rcases j with _ | j
  · rw [Q_zero_succ]
    have h1 := Q_step 1 i
    have h2 := Q_succ_left 0 i
    push_cast at *
    have a2 : (4 * ((i : ℝ) + 1) * (1 + i + 1)) ≠ 0 := by positivity
    have a3 : (2 * ((0 : ℝ) + 1) * (0 + i + 2)) ≠ 0 := by positivity
    rw [← eq_div_iff a2] at h1
    rw [← eq_div_iff a3] at h2
    simp only [zero_add] at *
    rw [h1, h2]
    field_simp
    ring
  · have h1 := Q_step (j + 1) i
    have h2 := Q_step (j + 2) i
    have h3 := Q_succ_left j i
    have h4 := Q_succ_left (j + 1) i
    push_cast at *
    have a1 : (4 * ((i : ℝ) + 1) * (j + 1 + i + 1)) ≠ 0 := by positivity
    have a2 : (4 * ((i : ℝ) + 1) * (j + 2 + i + 1)) ≠ 0 := by positivity
    have a3 : (2 * ((j : ℝ) + 1) * (j + i + 2)) ≠ 0 := by positivity
    have a4 : (2 * ((j : ℝ) + 1 + 1) * (j + 1 + i + 2)) ≠ 0 := by positivity
    rw [← eq_div_iff a1] at h1
    rw [← eq_div_iff a2] at h2
    rw [← eq_div_iff a3] at h3
    rw [← eq_div_iff a4] at h4
    rw [show j + 1 + 1 = j + 2 from rfl, h1, h2, h4, show j + 1 + 1 = j + 2 from rfl, h3]
    field_simp
    ring

lemma q_nonneg (j k : ℕ) : 0 ≤ q j k := by
  unfold q; split_ifs
  · exact Q_nonneg _ _
  · exact le_rfl

lemma q_gt {j k : ℕ} (h : k < j) : q j k = 0 := by
  unfold q; rw [if_neg (by omega)]

lemma q_zero (k : ℕ) : q 0 k = if k = 0 then 1 else 0 := by
  unfold q
  rcases k with _ | k
  · simp [Q]
  · simp [Q_zero_succ]

lemma q_one_one : q 1 1 = 1 / 2 := by simp [q, Q]

lemma q_rec (j k : ℕ) : 2 * q (j + 1) (k + 1) = q j k + q (j + 2) (k + 1) := by
  rcases lt_trichotomy j k with h | h | h
  · obtain ⟨i, rfl⟩ : ∃ i, k = j + i + 1 := ⟨k - j - 1, by omega⟩
    unfold q
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show j + i + 1 + 1 - (j + 1) = i + 1 by omega, show j + i + 1 - j = i + 1 by omega,
      show j + i + 1 + 1 - (j + 2) = i by omega]
    exact Q_rec j i
  · subst h
    rw [q_gt (show j + 1 < j + 2 by omega)]
    simp [q, Q]; ring
  · rw [q_gt (show k + 1 < j + 1 by omega), q_gt h, q_gt (show k + 1 < j + 2 by omega)]; simp

lemma q_ratio {j k : ℕ} (hj : j ≤ k) (hk : 1 ≤ k) :
    (1 - 20 / (k : ℝ)) * q j k ≤ q j (k + 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h0 := Q_nonneg j i
  unfold q
  rw [if_pos (by omega), if_pos (by omega), show j + i + 1 - j = i + 1 by omega,
    show j + i - j = i by omega, Q, mul_comm]
  apply mul_le_mul_of_nonneg_left _ h0
  have hk' : (1 : ℝ) ≤ (j : ℝ) + i := by exact_mod_cast hk
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hi0 : (0 : ℝ) ≤ i := by positivity
  push_cast
  rw [le_div_iff₀ (by positivity), sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add',
    le_div_iff₀ (by linarith)]
  by_cases hs : (j : ℝ) + i ≤ 20
  · nlinarith [mul_nonneg hi0 hj0, mul_nonneg hi0 hi0, mul_nonneg hj0 hj0,
      mul_nonneg (mul_nonneg hi0 hj0) hj0, mul_nonneg (mul_nonneg hi0 hj0) hi0,
      mul_nonneg (mul_nonneg hj0 hj0) hj0, mul_nonneg (mul_nonneg hi0 hi0) hi0,
      mul_nonneg (sub_nonneg.2 hs) (by positivity : (0:ℝ) ≤ (i+1) * (j+i+1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ j + i) (by positivity : (0:ℝ) ≤ (j+2*i+1) * (j+2*i))]
  · push Not at hs
    by_cases hc : (j : ℝ) ≤ i
    · nlinarith [mul_nonneg hi0 hj0, mul_nonneg hi0 hi0, mul_nonneg hj0 hj0,
        mul_nonneg (mul_nonneg hi0 hj0) hj0, mul_nonneg (mul_nonneg hi0 hj0) hi0,
        mul_nonneg (mul_nonneg hj0 hj0) hj0, mul_nonneg (mul_nonneg hi0 hi0) hi0,
        mul_nonneg (sub_nonneg.2 hc) hi0, mul_nonneg (sub_nonneg.2 hc) hj0,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hc) hj0) hj0]
    · push Not at hc
      have hj10 : (10 : ℝ) < j := by linarith
      have : 4 * ((i : ℝ) + 1) * (j + i + 1) ≤ (j + 2 * i + 1) * (j + 2 * i) := by
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : (0:ℝ) ≤ j + i),
        mul_nonneg hi0 hj0, mul_nonneg hi0 hi0, (by positivity : (0:ℝ) ≤ 20 * (4 * ((i : ℝ) + 1) * (j + i + 1)))]

lemma q_ratio_iter {j k : ℕ} (hj : j ≤ k) (hk : 1 ≤ k) (i : ℕ) :
    (1 - 20 * i / (k : ℝ)) * q j k ≤ q j (k + i) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 := q_nonneg j k
    by_cases hn : 1 - 20 * ((i + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hn h0).trans (q_nonneg _ _)
    push Not at hn
    have h1 := q_ratio (j := j) (k := k + i) (by omega) (by omega)
    have h2 : 20 / ((k + i : ℕ) : ℝ) ≤ 20 / k := by
      apply div_le_div_of_nonneg_left (by norm_num) hk0
      push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have hx : 0 ≤ 20 * (i : ℝ) / k := by positivity
    have hy : 0 ≤ 20 / (k : ℝ) := by positivity
    have e : 20 * ((i + 1 : ℕ) : ℝ) / (k : ℝ) = 20 * i / k + 20 / k := by push_cast; ring
    rw [e] at hn ⊢
    calc (1 - (20 * (i : ℝ) / k + 20 / k)) * q j k
        ≤ (1 - 20 / k) * ((1 - 20 * i / k) * q j k) := by
          nlinarith [mul_nonneg (mul_nonneg hx hy) h0]
      _ ≤ (1 - 20 / k) * q j (k + i) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ (1 - 20 / ((k + i : ℕ) : ℝ)) * q j (k + i) :=
          mul_le_mul_of_nonneg_right (by linarith) (q_nonneg _ _)
      _ ≤ _ := h1

/-! ### Part 2: composition with the square root series -/

/-- If `(1 - W)^2 = 1 - v` (zero constant terms), then `W^j = ∑ q j k v^k` (coefficientwise). -/
lemma coeff_pow_expand {W v : ℝ⟦X⟧} (hW : coeff 0 W = 0) (hv : coeff 0 v = 0)
    (h : (1 - W) ^ 2 = 1 - v) (D : ℕ) :
    ∀ d ≤ D, ∀ j, coeff d (W ^ j) = coeff d (∑ k ∈ Finset.range (D + 1), C (q j k) * v ^ k) := by
  have dvdW : ∀ j, X ^ j ∣ W ^ j := fun j => pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simpa using hW)) j
  have dvdv : ∀ j, X ^ j ∣ v ^ j := fun j => pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simpa using hv)) j
  set R : ℕ → ℝ⟦X⟧ := fun j => ∑ k ∈ Finset.range (D + 1), C (q j k) * v ^ k with hR
  have Rrec : ∀ j, 2 * R (j + 1) = v * R j - C (q j D) * v ^ (D + 1) + R (j + 2) := by
    intro j
    simp only [hR]
    have e1 : v * ∑ k ∈ Finset.range (D + 1), C (q j k) * v ^ k - C (q j D) * v ^ (D + 1)
        = ∑ k ∈ Finset.range D, C (q j k) * v ^ (k + 1) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum,
        show v * (C (q j D) * v ^ D) = C (q j D) * v ^ (D + 1) by ring, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, Finset.sum_range_succ' _ D, Finset.sum_range_succ' _ D, q_gt (show 0 < j + 1 by omega),
      q_gt (show 0 < j + 2 by omega)]
    simp only [map_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_mul, ← map_add, ← q_rec, map_mul, ← mul_assoc]
    congr 2
  have Wrec : ∀ j, 2 * W ^ (j + 1) = v * W ^ j + W ^ (j + 2) := by
    intro j
    have : 2 * W = v + W ^ 2 := by linear_combination -h
    calc 2 * W ^ (j + 1) = (2 * W) * W ^ j := by ring
      _ = _ := by rw [this]; ring
  have lowv : ∀ d k, d < k → coeff d (v ^ k) = 0 := fun d k hdk =>
    (X_pow_dvd_iff.1 (dvdv k)) d hdk
  have big : ∀ d j, d < j → coeff d (W ^ j) = coeff d (R j) := by
    intro d j hdj
    rw [(X_pow_dvd_iff.1 (dvdW j)) d hdj]
    simp only [hR, map_sum, coeff_C_mul]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < j
    · rw [q_gt hk, zero_mul]
    · rw [lowv d k (by omega), mul_zero]
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have key : ∀ j, coeff d (W ^ (j + 1)) - coeff d (R (j + 1))
        = (1 / 2) * (coeff d (W ^ (j + 2)) - coeff d (R (j + 2))) := by
      intro j
      have hvv : coeff d (v * W ^ j) = coeff d (v * R j) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases h0 : p.1 = 0
        · rw [h0, hv]; simp
        · rw [ih p.2 (by omega) (by omega) j]
      have a := congrArg (coeff d) (Wrec j)
      have b := congrArg (coeff d) (Rrec j)
      have two : ∀ f : ℝ⟦X⟧, coeff d (2 * f) = 2 * coeff d f := by
        intro f
        rw [two_mul, map_add, two_mul]
      rw [two, map_add] at a b
      rw [map_sub, coeff_C_mul, lowv d (D + 1) (by omega)] at b
      linarith
    have down : ∀ r j, coeff d (W ^ (j + 1)) - coeff d (R (j + 1))
        = (1 / 2) ^ r * (coeff d (W ^ (j + 1 + r)) - coeff d (R (j + 1 + r))) := by
      intro r
      induction r with
      | zero => intro j; simp
      | succ r ihr =>
        intro j
        rw [ihr j, show j + 1 + r = (j + r) + 1 by ring, key (j + r),
          show j + 1 + (r + 1) = j + r + 2 by ring]
        ring
    intro j
    rcases j with _ | j
    · simp only [hR, pow_zero, q_zero]
      simp [Finset.sum_range_succ', coeff_one]
    · have := down (d + 1) j
      rw [big d (j + 1 + (d + 1)) (by omega), sub_self, mul_zero] at this
      exact sub_eq_zero.1 this

/-- The same with `v = X * u`. -/
lemma coeff_pow_expand_X {W u : ℝ⟦X⟧} (hW : coeff 0 W = 0)
    (h : (1 - W) ^ 2 = 1 - X * u) (d j : ℕ) {L : ℕ} (hL : d ≤ L) :
    coeff d (W ^ j) = ∑ k ∈ Finset.range (L + 1),
      if k ≤ d then q j k * coeff (d - k) (u ^ k) else 0 := by
  rw [coeff_pow_expand hW (by simp) h L d hL j, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, mul_pow, coeff_X_pow_mul']
  split_ifs <;> simp

lemma coeff_phi_pow {φ : ℝ⟦X⟧} (h0 : coeff 0 φ = 0) (h : (1 - φ) ^ 2 = 1 - X) (d j : ℕ) :
    coeff d (φ ^ j) = q j d := by
  rw [coeff_pow_expand_X (u := 1) h0 (by simpa using h) d j le_rfl, Finset.sum_range_succ,
    Finset.sum_eq_zero]
  · simp
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [if_pos hk.le, one_pow, coeff_one, if_neg (by omega), mul_zero]

lemma sum_succ_q {φ : ℝ⟦X⟧} (h0 : coeff 0 φ = 0) (h : (1 - φ) ^ 2 = 1 - X) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * q j k = 1 := by
  have key : ∀ J : ℕ, (∑ j ∈ Finset.range J, C ((j : ℝ) + 1) * φ ^ j) * (1 - φ) ^ 2
      = 1 - φ ^ J * (C ((J : ℝ) + 1) - C (J : ℝ) * φ) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      simp only [map_add, map_one]
      ring
  have e1 : (∑ j ∈ Finset.range (k + 1), C ((j : ℝ) + 1) * φ ^ j)
      = mk 1 * (1 - φ ^ (k + 1) * (C (((k + 1 : ℕ) : ℝ) + 1) - C ((k + 1 : ℕ) : ℝ) * φ)) := by
    rw [← key, h]
    linear_combination (-(∑ j ∈ Finset.range (k + 1), C ((j : ℝ) + 1) * φ ^ j)) *
      (mk_one_mul_one_sub_eq_one ℝ)
  have e2 := congrArg (coeff k) e1
  rw [mul_sub, map_sub] at e2
  have e3 : coeff k ((mk 1 : ℝ⟦X⟧) * (φ ^ (k + 1) *
      (C (((k + 1 : ℕ) : ℝ) + 1) - C ((k + 1 : ℕ) : ℝ) * φ))) = 0 := by
    refine (X_pow_dvd_iff.1 ?_) k (Nat.lt_succ_self k)
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right
      (pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simpa using h0)) _) _) _
  rw [e3, map_sum] at e2
  simp only [coeff_C_mul, coeff_phi_pow h0 h, sub_zero, mul_one] at e2
  rw [e2, coeff_mk]
  rfl

lemma sum_div_q {φ : ℝ⟦X⟧} (h0 : coeff 0 φ = 0) (h : (1 - φ) ^ 2 = 1 - X) (k : ℕ) :
    2 * ∑ j ∈ Finset.range (k + 1), (1 / ((j : ℝ) + 1)) * q (j + 1) (k + 1)
      = 1 / ((k : ℝ) + 1) := by
  have hd : 2 * ((1 - φ) * derivative ℝ φ) = 1 := by
    have := congrArg (derivative ℝ) h
    simp only [sq, Derivation.leibniz, map_sub, smul_eq_mul, derivative_X, map_one_eq_zero,
      Derivation.map_one_eq_zero] at this
    linear_combination -this
  have e1 : 2 * (∑ j ∈ Finset.range (k + 1), φ ^ j * derivative ℝ φ)
      = mk 1 * (1 - φ ^ (k + 1)) := by
    have g := geom_sum_mul_neg φ (k + 1)
    rw [← Finset.sum_mul, ← g]
    have hm := mk_one_mul_one_sub_eq_one ℝ
    rw [← h] at hm
    set S := ∑ j ∈ Finset.range (k + 1), φ ^ j
    linear_combination (-2 * S * derivative ℝ φ) * hm + (mk 1 * (1 - φ) * S) * hd
  have e2 := congrArg (coeff k) e1
  have e3 : coeff k ((mk 1 : ℝ⟦X⟧) * φ ^ (k + 1)) = 0 := by
    refine (X_pow_dvd_iff.1 ?_) k (Nat.lt_succ_self k)
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simpa using h0)) _) _
  rw [mul_sub, map_sub, e3, two_mul, map_add, ← two_mul, map_sum] at e2
  have e4 : ∀ j : ℕ, coeff k (φ ^ j * derivative ℝ φ)
      = (1 / ((j : ℝ) + 1)) * q (j + 1) (k + 1) * (k + 1) := by
    intro j
    have a : derivative ℝ (φ ^ (j + 1)) = C ((j : ℝ) + 1) * (φ ^ j * derivative ℝ φ) := by
      rw [derivative_pow]; simp [mul_assoc]
    have b := congrArg (coeff k) a
    rw [coeff_derivative, coeff_phi_pow h0 h, coeff_C_mul] at b
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linarith
  simp only [e4, ← Finset.sum_mul] at e2
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff this]
  simp at e2 ⊢
  linarith

/-! ### Part 3: the transfer matrix `M` and the coefficients of the iterates -/

noncomputable def M : ℕ → ℕ → ℕ → ℝ
  | 0, k, s => if k = 1 ∧ s = 0 then 1 else 0
  | i + 1, k, s => if k ≤ s + 1 then
      2 * ∑ j ∈ Finset.range (k + 1), M i j (s + 1 - k) * q j k else 0

lemma M_nonneg (i : ℕ) : ∀ k s, 0 ≤ M i k s := by
  induction i with
  | zero => intro k s; unfold M; split_ifs <;> norm_num
  | succ i ih =>
    intro k s; unfold M; split_ifs
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => mul_nonneg (ih _ _) (q_nonneg _ _))
    · exact le_rfl

lemma M_zero (i : ℕ) : ∀ s, M i 0 s = 0 := by
  induction i with
  | zero => intro s; simp [M]
  | succ i ih => intro s; simp [M, ih]

lemma M_one (i : ℕ) : ∀ s, M i 1 s = if s = 0 then 1 else 0 := by
  induction i with
  | zero => intro s; simp [M]
  | succ i ih =>
    intro s
    rw [M, if_pos (by omega), Finset.sum_range_succ, Finset.sum_range_one, M_zero, q_one_one, ih]
    simp

lemma M_big {i k s : ℕ} (h : s + 1 < k) : M i k s = 0 := by
  cases i with
  | zero => rw [M, if_neg (by omega)]
  | succ i => rw [M, if_neg (by omega)]

lemma shift_sum (A B : ℕ → ℝ) (p s : ℕ) :
    ∑ x ∈ Finset.range (s + 1), (if p + x ≤ s then A x * B (s - (p + x)) else 0)
      = ∑ y ∈ Finset.range (s + 1), (if p ≤ y then A (y - p) * B (s - y) else 0) := by
  by_cases hp : p ≤ s
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
    have l : ∑ x ∈ Finset.range (p + r + 1),
        (if p + x ≤ p + r then A x * B (p + r - (p + x)) else 0)
        = ∑ x ∈ Finset.range (r + 1), A x * B (r - x) := by
      rw [show p + r + 1 = (r + 1) + p by ring, Finset.sum_range_add, Finset.sum_eq_zero
        (s := Finset.range p), add_zero]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        rw [if_pos (by omega), show p + r - (p + x) = r - x by omega]
      · intro x _; rw [if_neg (by omega)]
    have r' : ∑ y ∈ Finset.range (p + r + 1),
        (if p ≤ y then A (y - p) * B (p + r - y) else 0)
        = ∑ x ∈ Finset.range (r + 1), A x * B (r - x) := by
      rw [show p + r + 1 = p + (r + 1) by ring, Finset.sum_range_add, Finset.sum_eq_zero
        (s := Finset.range p), zero_add]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [if_pos (by omega), show p + x - p = x by omega,
          show p + r - (p + x) = r - x by omega]
      · intro x hx; rw [Finset.mem_range] at hx; rw [if_neg (by omega)]
    rw [l, r']
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x hx; rw [Finset.mem_range] at hx; rw [if_neg (by omega)]
    · intro x hx; rw [if_neg (by omega)]

lemma M_sum_ext {i k L s : ℕ} (h : k ≤ L) :
    ∑ j ∈ Finset.range (L + 1), M i j s * q j k = ∑ j ∈ Finset.range (k + 1), M i j s * q j k := by
  symm
  apply Finset.sum_subset
  · intro x; simp only [Finset.mem_range]; omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    rw [q_gt (by omega), mul_zero]

lemma transfer {u : ℕ → ℝ⟦X⟧} (u0 : ∀ n, coeff 0 (u (n + 1)) = 0)
    (hu : ∀ n, (1 - u (n + 1)) ^ 2 = 1 - X * u n) (L : ℕ) : ∀ i s n, s + i + 1 ≤ L →
    2 ^ i * coeff (s + i) (u (n + i)) = ∑ s' ∈ Finset.range (s + 1),
      ∑ k ∈ Finset.range (L + 1), M i k s' * coeff (s - s') (u n ^ k) := by
  intro i
  induction i with
  | zero =>
    intro s n hL
    rw [Finset.sum_range_succ']
    rw [Finset.sum_eq_zero]
    · rw [Finset.sum_eq_single 1]
      · simp [M]
      · intro k _ hk; simp [M, hk]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro s' _; apply Finset.sum_eq_zero; intro k _; simp [M]
  | succ i ih =>
    intro s n hL
    rw [show s + (i + 1) = s + 1 + i by ring, show n + (i + 1) = n + 1 + i by ring, pow_succ',
      mul_assoc, ih (s + 1) (n + 1) (by omega), Finset.sum_comm, Finset.mul_sum, Finset.sum_comm]
    have e1 : ∀ j ∈ Finset.range (L + 1), 2 * ∑ s' ∈ Finset.range (s + 1 + 1),
        M i j s' * coeff (s + 1 - s') (u (n + 1) ^ j)
        = ∑ k ∈ Finset.range (L + 1), ∑ s' ∈ Finset.range (s + 1 + 1),
          if k ≤ s + 1 - s' then 2 * (M i j s' * q j k) * coeff (s + 1 - s' - k) (u n ^ k) else 0 := by
      intro j _
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [coeff_pow_expand_X (u0 n) (hu n) (s + 1 - s') j (L := L) (by omega), Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Finset.sum_comm]
    have e2 : ∀ s' ∈ Finset.range (s + 1 + 1), (∑ j ∈ Finset.range (L + 1),
        if k ≤ s + 1 - s' then 2 * (M i j s' * q j k) * coeff (s + 1 - s' - k) (u n ^ k) else 0)
        = if k ≤ s + 1 - s' then (2 * ∑ j ∈ Finset.range (k + 1), M i j s' * q j k) *
          coeff (s + 1 - s' - k) (u n ^ k) else 0 := by
      intro s' _
      split_ifs
      · rw [← Finset.sum_mul, ← Finset.mul_sum, M_sum_ext (by omega)]
      · simp
    rw [Finset.sum_congr rfl e2]
    rcases k with _ | p
    · simp [M_zero]
    · rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
      have := shift_sum (fun x => 2 * ∑ j ∈ Finset.range (p + 1 + 1), M i j x * q j (p + 1))
        (fun x => coeff x (u n ^ (p + 1))) p s
      convert this using 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        by_cases h : p + x ≤ s
        · rw [if_pos h, if_pos (by omega), show s + 1 - x - (p + 1) = s - (p + x) by omega]
        · rw [if_neg h, if_neg (by omega)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [M]
        by_cases h : p ≤ y
        · rw [if_pos h, if_pos (by omega), show y + 1 - (p + 1) = y - p by omega]
        · rw [if_neg h, if_neg (by omega), zero_mul]

lemma M_stab : ∀ s i k, s ≤ i → M i k s = M s k s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i k hi
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · rw [M_zero, M_zero]
      · rw [M_one, M_one]
    · rcases s with _ | t
      · rw [M_big (by omega), M_big (by omega)]
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [M, M]
        split_ifs
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ih _ (by omega) i j (by omega), ih _ (by omega) t j (by omega)]
        · rfl

noncomputable def m (k s : ℕ) : ℝ := M s k s

lemma m_nonneg (k s : ℕ) : 0 ≤ m k s := M_nonneg _ _ _
lemma m_zero (s : ℕ) : m 0 s = 0 := M_zero _ _
lemma m_one (s : ℕ) : m 1 s = if s = 0 then 1 else 0 := M_one _ _
lemma m_big {k s : ℕ} (h : s + 1 < k) : m k s = 0 := M_big h
lemma m_rec {k s : ℕ} (h2 : 2 ≤ k) (h : k ≤ s + 1) :
    m k s = 2 * ∑ j ∈ Finset.range (k + 1), m j (s + 1 - k) * q j k := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  unfold m
  rw [M, if_pos h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M_stab _ t j (by omega)]

noncomputable def b (s : ℕ) : ℝ := ∑ k ∈ Finset.range (s + 2), m k s

lemma b_eq {s N : ℕ} (h : s + 2 ≤ N) : ∑ k ∈ Finset.range N, m k s = b s := by
  symm
  apply Finset.sum_subset
  · intro x; simp only [Finset.mem_range]; omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    exact m_big (by omega)

lemma coeff_iter {u : ℕ → ℝ⟦X⟧} (u0 : ∀ n, coeff 0 (u (n + 1)) = 0)
    (hu : ∀ n, (1 - u (n + 1)) ^ 2 = 1 - X * u n) (h1 : u 0 = 1) {s n : ℕ} (hn : s ≤ n) :
    2 ^ n * coeff (s + n) (u n) = b s := by
  have := transfer u0 hu (s + n + 1) n s 0 le_rfl
  rw [zero_add] at this
  rw [this, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, ← b_eq (N := s + n + 1 + 1) (by omega)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1, one_pow, Nat.sub_self, M_stab _ _ _ hn]
    simp [m]
  · intro x hx
    rw [Finset.mem_range] at hx
    apply Finset.sum_eq_zero
    intro k _
    rw [h1, one_pow, coeff_one, if_neg (by omega), mul_zero]

/-! ### Part 4: estimates for `m` -/

/-- The two weight identities that we need. -/
structure Wt : Prop where
  h1 : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * q j k = 1
  h2 : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range (k + 1), (1 / (j : ℝ)) * q j k = 1 / (k : ℝ)

lemma Wt.of_phi {φ : ℝ⟦X⟧} (h0 : coeff 0 φ = 0) (h : (1 - φ) ^ 2 = 1 - X) : Wt where
  h1 := sum_succ_q h0 h
  h2 := by
    intro k
    rcases k with _ | k
    · simp
    · have := sum_div_q h0 h k
      rw [Finset.sum_range_succ']
      simpa using this

lemma sigma_le (w : Wt) {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    2 * ∑ j ∈ Finset.range (k + 1), q j k ≤
      a / k + (1 / (2 * a)) * (1 - ∑ j ∈ Finset.range (k + 1), q j k) := by
  have e1 : ∑ j ∈ Finset.range (k + 1), (j : ℝ) * q j k = 1 - ∑ j ∈ Finset.range (k + 1), q j k := by
    have := w.h1 k
    simp only [add_mul, one_mul, Finset.sum_add_distrib] at this
    linarith
  have e2 := w.h2 k
  rw [← e1, Finset.mul_sum, Finset.mul_sum, show a / (k : ℝ) = a * (1 / k) by ring, ← e2,
    ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases j with _ | j
  · rw [q_zero, if_neg (by omega)]; simp
  · rw [← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (q_nonneg _ _)
    have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    set x : ℝ := ((j + 1 : ℕ) : ℝ)
    rw [show a * 2 * (1 / x) + 1 / (2 * a) * x = (4 * a ^ 2 + x ^ 2) / (2 * a * x) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * a - x)]

lemma sum_q_nonneg (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range (k + 1), q j k :=
  Finset.sum_nonneg fun _ _ => q_nonneg _ _

lemma sigma_le_45 (w : Wt) {k : ℕ} (hk : 2 ≤ k) :
    2 * ∑ j ∈ Finset.range (k + 1), q j k ≤ 4 / 5 := by
  have := sigma_le w (by omega : 1 ≤ k) one_pos
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : (1 : ℝ) / k ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num) h2
  linarith

lemma sigma_le_sqrt (w : Wt) {k : ℕ} (hk : 1 ≤ k) :
    2 * ∑ j ∈ Finset.range (k + 1), q j k ≤ 2 / √(k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
  have h := sigma_le w hk hs
  have h0 := sum_q_nonneg k
  have e : √(k : ℝ) / k = 1 / √(k : ℝ) := by
    rw [div_eq_div_iff hk'.ne' hs.ne', Real.mul_self_sqrt hk'.le, one_mul]
  rw [e] at h
  have e3 : 1 / (2 * √(k : ℝ)) * (1 - ∑ j ∈ Finset.range (k + 1), q j k) ≤ 1 / (2 * √(k : ℝ)) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : 1 / (2 * √(k : ℝ)) * 1 ≤ 1 / √(k : ℝ) := by
    rw [mul_one]; apply one_div_le_one_div_of_le hs; linarith
  have e5 : 2 / √(k : ℝ) = 1 / √(k : ℝ) + 1 / √(k : ℝ) := by ring
  linarith

noncomputable def Z (y : ℝ) (k n : ℕ) : ℝ := ∑ s ∈ Finset.range (n + 1), m k s * y ^ s

lemma Z_nonneg {y : ℝ} (hy : 0 ≤ y) (k n : ℕ) : 0 ≤ Z y k n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (m_nonneg _ _) (pow_nonneg hy _)

lemma Z_zero (y : ℝ) (n : ℕ) : Z y 0 n = 0 := by simp [Z, m_zero]

lemma Z_one (y : ℝ) (n : ℕ) : Z y 1 n = 1 := by
  unfold Z
  rw [Finset.sum_range_succ']
  simp [m_one]

lemma Z_big (y : ℝ) {k n : ℕ} (h : n + 1 < k) : Z y k n = 0 := by
  unfold Z
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finset.mem_range] at hs
  rw [m_big (by omega), zero_mul]

lemma Z_rec (y : ℝ) {k n : ℕ} (h2 : 2 ≤ k) (h : k ≤ n + 1) :
    Z y k n = y ^ (k - 1) * (2 * ∑ j ∈ Finset.range (k + 1), Z y j (n + 1 - k) * q j k) := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
  unfold Z
  rw [show p + r + 1 = p + (r + 1) by ring, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
  · rw [show p + (r + 1) - (p + 1) + 1 = r + 1 by omega]
    have e : ∀ x ∈ Finset.range (r + 1), m (p + 1) (p + x) * y ^ (p + x)
        = ∑ j ∈ Finset.range (p + 1 + 1), y ^ p * (2 * (m j x * y ^ x * q j (p + 1))) := by
      intro x _
      rw [m_rec h2 (by omega), show p + x + 1 - (p + 1) = x by omega, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm, Nat.add_sub_cancel, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_mul]
  · intro s hs
    rw [Finset.mem_range] at hs
    rw [m_big (by omega), zero_mul]

lemma Z_le (w : Wt) {y : ℝ} (hy : 1 ≤ y) {K : ℕ} (hK : y ^ K ≤ 3 / 2) :
    ∀ n k, k ≤ K → Z y k n ≤ (k : ℝ) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · rw [Z_zero]; norm_num
      · rw [Z_one]; norm_num
    · rcases Nat.lt_or_ge (n + 1) k with hn | hn
      · rw [Z_big y hn]; positivity
      · rw [Z_rec y h2 hn]
        have e1 : ∑ j ∈ Finset.range (k + 1), Z y j (n + 1 - k) * q j k ≤ 1 := by
          rw [← w.h1 k]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          exact mul_le_mul_of_nonneg_right (ih _ (by omega) j (by omega)) (q_nonneg _ _)
        have e0 : 0 ≤ ∑ j ∈ Finset.range (k + 1), Z y j (n + 1 - k) * q j k :=
          Finset.sum_nonneg fun j _ => mul_nonneg (Z_nonneg (by linarith) _ _) (q_nonneg _ _)
        have e2 : y ^ (k - 1) ≤ 3 / 2 :=
          (pow_le_pow_right₀ hy (by omega)).trans hK
        have e3 : (2 : ℝ) ≤ k := by exact_mod_cast h2
        nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ y) (k - 1)]

noncomputable def τ (k n : ℕ) : ℝ := 1 / (k : ℝ) - Z 1 k n

lemma τ_le (k n : ℕ) : τ k n ≤ 1 / (k : ℝ) := by
  have := Z_nonneg zero_le_one k n
  unfold τ; linarith

lemma τ_zero (n : ℕ) : τ 0 n = 0 := by simp [τ, Z_zero]
lemma τ_one (n : ℕ) : τ 1 n = 0 := by simp [τ, Z_one]

lemma τ_rec (w : Wt) {k n : ℕ} (h2 : 2 ≤ k) (h : k ≤ n + 1) :
    τ k n = 2 * ∑ j ∈ Finset.range (k + 1), τ j (n + 1 - k) * q j k := by
  unfold τ
  rw [Z_rec 1 h2 h, ← w.h2 k, one_pow, one_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [sub_mul]

lemma τ_nonneg (w : Wt) : ∀ n k, 0 ≤ τ k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · rw [τ_zero]
      · rw [τ_one]
    · rcases Nat.lt_or_ge (n + 1) k with hn | hn
      · unfold τ; rw [Z_big 1 hn, sub_zero]; positivity
      · rw [τ_rec w h2 hn]
        exact mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun j _ => mul_nonneg (ih _ (by omega) j) (q_nonneg _ _))

lemma τ_sigma (w : Wt) {k n : ℕ} (h2 : 2 ≤ k) (h : k ≤ n + 1) {c : ℝ}
    (hc : ∀ j, τ j (n + 1 - k) ≤ c) :
    τ k n ≤ c * (2 * ∑ j ∈ Finset.range (k + 1), q j k) := by
  rw [τ_rec w h2 h, mul_left_comm, Finset.mul_sum (s := Finset.range (k + 1)) (a := c)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (q_nonneg _ _)

lemma τ_le_five (w : Wt) : ∀ n k, τ k n ≤ 5 / ((n : ℝ) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · rw [τ_zero]; positivity
      · rw [τ_one]; positivity
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    by_cases hk : (n : ℝ) + 1 ≤ 5 * k
    · refine (τ_le k n).trans ?_
      rw [div_le_div_iff₀ hk0 hn0]; linarith
    · push Not at hk
      have hkn : k ≤ n + 1 := by
        have : (k : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this.le
      have h := τ_sigma w h2 hkn (ih (n + 1 - k) (by omega))
      have hc : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - k := by
        rw [Nat.cast_sub hkn]; push_cast; ring
      rw [hc] at h
      have hpos : 0 < (n : ℝ) + 1 - k + 1 := by linarith
      refine h.trans ?_
      calc 5 / ((n : ℝ) + 1 - k + 1) * (2 * ∑ j ∈ Finset.range (k + 1), q j k)
          ≤ 5 / ((n : ℝ) + 1 - k + 1) * (4 / 5) :=
            mul_le_mul_of_nonneg_left (sigma_le_45 w h2) (by positivity)
        _ ≤ 5 / ((n : ℝ) + 1) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos hn0]; linarith

lemma sum_inv_sqrt_succ (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 1 / √(k : ℝ) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : √(N : ℝ) ≤ √((N + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hy : 0 < √((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hN1
    have hx : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    have e1 := Real.mul_self_sqrt hN
    have e2 := Real.mul_self_sqrt hN1.le
    set x := √(N : ℝ)
    set y := √((N + 1 : ℕ) : ℝ)
    push_cast at e2
    have : 1 / y ≤ 2 * y - 2 * x := by
      rw [div_le_iff₀ hy]
      nlinarith [sq_nonneg (y - x)]
    linarith

lemma sum_inv_sqrt (N : ℕ) : ∑ k ∈ Finset.range N, 1 / √(k : ℝ) ≤ 2 * √(N : ℝ) := by
  refine le_trans ?_ (sum_inv_sqrt_succ N)
  rw [Finset.sum_range_succ]
  linarith [(by positivity : 0 ≤ 1 / √(N : ℝ))]

noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 2), τ k n

lemma T_nonneg (w : Wt) (n : ℕ) : 0 ≤ T n := Finset.sum_nonneg fun k _ => τ_nonneg w n k

lemma T_le (w : Wt) {n D : ℕ} (hD : 1 ≤ D) (hDn : 2 * D ≤ n + 2) :
    T n ≤ 20 * √((n : ℝ) + 2) / D + 2 * D / ((n : ℝ) + 2) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨N, hN⟩ : ∃ N, n + 2 = N + D := ⟨n + 2 - D, by omega⟩
  unfold T
  rw [hN, Finset.sum_range_add]
  have a1 : ∑ k ∈ Finset.range N, τ k n ≤ 10 / D * (2 * √((n : ℝ) + 2)) := by
    calc ∑ k ∈ Finset.range N, τ k n ≤ ∑ k ∈ Finset.range N, 10 / D * (1 / √(k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rcases Nat.lt_or_ge k 2 with h2 | h2
          · interval_cases k
            · rw [τ_zero]; positivity
            · rw [τ_one]; positivity
          have h := τ_sigma w h2 (by omega : k ≤ n + 1) (τ_le_five w (n + 1 - k))
          refine h.trans ?_
          have hd : 5 / (((n + 1 - k : ℕ) : ℝ) + 1) ≤ 5 / D := by
            apply div_le_div_of_nonneg_left (by norm_num) hD0
            have : D ≤ n + 1 - k + 1 := by omega
            exact_mod_cast this
          calc _ ≤ 5 / (D : ℝ) * (2 / √(k : ℝ)) :=
                mul_le_mul hd (sigma_le_sqrt w (by omega))
                  (mul_nonneg (by norm_num) (sum_q_nonneg k)) (by positivity)
            _ = _ := by ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (sum_inv_sqrt N).trans ?_
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.sqrt_le_sqrt
          have : N ≤ n + 2 := by omega
          exact_mod_cast this
  have a2 : ∑ x ∈ Finset.range D, τ (N + x) n ≤ D * (2 / ((n : ℝ) + 2)) := by
    calc ∑ x ∈ Finset.range D, τ (N + x) n ≤ ∑ x ∈ Finset.range D, 2 / ((n : ℝ) + 2) := by
          refine Finset.sum_le_sum fun x _ => (τ_le _ _).trans ?_
          have hp : 0 < N + x := by omega
          have hp' : (0 : ℝ) < ((N + x : ℕ) : ℝ) := by exact_mod_cast hp
          rw [div_le_div_iff₀ hp' (by positivity)]
          have : n + 2 ≤ 2 * (N + x) := by omega
          have : (n : ℝ) + 2 ≤ 2 * ((N + x : ℕ) : ℝ) := by exact_mod_cast this
          linarith
      _ = _ := by simp
  have e : 20 * √((n : ℝ) + 2) / D + 2 * D / ((n : ℝ) + 2)
      = 10 / D * (2 * √((n : ℝ) + 2)) + D * (2 / ((n : ℝ) + 2)) := by ring
  rw [e]; exact add_le_add a1 a2

lemma sum_b (n : ℕ) : ∑ s ∈ Finset.range (n + 1), b s
    = ∑ k ∈ Finset.range (n + 2), 1 / (k : ℝ) - T n := by
  unfold T
  rw [← Finset.sum_sub_distrib]
  have e : ∀ s ∈ Finset.range (n + 1), b s = ∑ k ∈ Finset.range (n + 2), m k s := by
    intro s hs
    rw [Finset.mem_range] at hs
    exact (b_eq (by omega)).symm
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [τ, Z]

lemma small_le (w : Wt) {K : ℕ} (hK : 1 ≤ K) (s : ℕ) :
    ∑ k ∈ Finset.range (K + 1), m k s ≤ ((K : ℝ) + 1) ^ 2 * Real.exp (-(s : ℝ) / (4 * K)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set y := Real.exp (1 / (4 * (K : ℝ))) with hy
  have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
  have hyK : y ^ K ≤ 3 / 2 := by
    rw [hy, ← Real.exp_nat_mul, show (K : ℝ) * (1 / (4 * K)) = 1 / 4 by field_simp]
    have h := Real.exp_one_lt_d9
    have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hc
    push Not at hc
    have : (3 / 2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    rw [h4] at this
    norm_num at this h
    linarith
  have hb : ∀ k ∈ Finset.range (K + 1), m k s ≤ ((K : ℝ) + 1) * Real.exp (-(s : ℝ) / (4 * K)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 := Z_le w hy1 hyK s k (by omega)
    have h2 : m k s * y ^ s ≤ Z y k s :=
      Finset.single_le_sum (f := fun s => m k s * y ^ s)
        (fun i _ => mul_nonneg (m_nonneg _ _) (by positivity)) (Finset.mem_range.2 (by omega))
    have h3 : (k : ℝ) ≤ K := by exact_mod_cast (by omega : k ≤ K)
    have h4 : y ^ s * Real.exp (-(s : ℝ) / (4 * K)) = 1 := by
      rw [hy, ← Real.exp_nat_mul, ← Real.exp_add,
        show (s : ℝ) * (1 / (4 * K)) + -(s : ℝ) / (4 * K) = 0 by ring, Real.exp_zero]
    calc m k s = m k s * y ^ s * Real.exp (-(s : ℝ) / (4 * K)) := by rw [mul_assoc, h4, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma m_shift {k s : ℕ} (h2 : 2 ≤ k) (h : k ≤ s + 1) (i : ℕ) :
    (1 - 20 * i / (k : ℝ)) * m k s ≤ m (k + i) (s + i) := by
  rw [m_rec h2 h, m_rec (by omega) (by omega), show s + i + 1 - (k + i) = s + 1 - k by omega,
    mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ j ∈ Finset.range (k + 1), (1 - 20 * i / (k : ℝ)) * (m j (s + 1 - k) * q j k)
      ≤ ∑ j ∈ Finset.range (k + 1), m j (s + 1 - k) * q j (k + i) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (q_ratio_iter (by omega) (by omega) i) (m_nonneg _ _)
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x; simp only [Finset.mem_range]; omega
        · intro x _ _; exact mul_nonneg (m_nonneg _ _) (q_nonneg _ _)

lemma b_shift (w : Wt) {K s i : ℕ} (hK : 1 ≤ K) (hi : 20 * i ≤ K) :
    (1 - 20 * i / (K : ℝ)) * (b s - ((K : ℝ) + 1) ^ 2 * Real.exp (-(s : ℝ) / (4 * K))) ≤ b (s + i) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hi' : 20 * (i : ℝ) / K ≤ 1 := by
    rw [div_le_one hK0]; exact_mod_cast hi
  have a1 : b s ≤ ∑ k ∈ Finset.range (K + 1), m k s + ∑ k ∈ Finset.Ico (K + 1) (s + 2), m k s := by
    unfold b
    rcases Nat.le_total (K + 1) (s + 2) with h | h
    · rw [Finset.sum_range_add_sum_Ico _ h]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x; simp only [Finset.mem_range]; omega
      · intro x _ _; exact m_nonneg _ _
  have a2 := small_le w hK s
  calc _ ≤ (1 - 20 * i / (K : ℝ)) * ∑ k ∈ Finset.Ico (K + 1) (s + 2), m k s :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ ∑ k ∈ Finset.Ico (K + 1) (s + 2), m (k + i) (s + i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        refine le_trans ?_ (m_shift (by omega) (by omega) i)
        apply mul_le_mul_of_nonneg_right _ (m_nonneg _ _)
        have : 20 * (i : ℝ) / k ≤ 20 * i / K := by
          apply div_le_div_of_nonneg_left (by positivity) hK0
          exact_mod_cast (by omega : K ≤ k)
        linarith
    _ = ∑ k ∈ Finset.Ico (K + 1 + i) (s + 2 + i), m k (s + i) :=
        Finset.sum_Ico_add' (fun k => m k (s + i)) (K + 1) (s + 2) i
    _ ≤ b (s + i) := by
        unfold b
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x; simp only [Finset.mem_range, Finset.mem_Ico]; omega
        · intro x _ _; exact m_nonneg _ _

/-! ### Part 5: the asymptotics of `b` -/

lemma harm_upper {a w : ℕ} (ha : 1 ≤ a) :
    ∑ x ∈ Finset.range w, 1 / ((a + x : ℕ) : ℝ) ≤ w / (a : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  calc _ ≤ ∑ x ∈ Finset.range w, 1 / (a : ℝ) := by
        refine Finset.sum_le_sum fun x _ => one_div_le_one_div_of_le ha' ?_
        exact_mod_cast Nat.le_add_right a x
    _ = _ := by simp [div_eq_mul_inv]

lemma harm_lower {a w c : ℕ} (ha : 1 ≤ a) (hc : a + w ≤ c + 1) :
    w / (c : ℝ) ≤ ∑ x ∈ Finset.range w, 1 / ((a + x : ℕ) : ℝ) := by
  calc w / (c : ℝ) = ∑ x ∈ Finset.range w, 1 / (c : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => one_div_le_one_div_of_le ?_ ?_
        · exact_mod_cast (by omega : 0 < a + x)
        · rw [Finset.mem_range] at hx
          exact_mod_cast (by omega : a + x ≤ c)

/-- The upper window inequality. -/
lemma upper (hw : Wt) {K w n : ℕ} (hK : 1 ≤ K) (hwK : 20 * w ≤ K) (hn : 1 ≤ n) :
    (1 - 20 * w / (K : ℝ)) * (w * (b n - ((K : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) / (4 * K))))
      ≤ w / (n : ℝ) + T n := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set ε := ((K : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) / (4 * K)) with hε
  have hsum : ∑ x ∈ Finset.range w, b (n + 1 + x) ≤ w / (n : ℝ) + T n := by
    have s1 := sum_b (n + w)
    have s2 := sum_b n
    rw [show n + w + 1 = n + 1 + w by ring, Finset.sum_range_add, s2,
      show n + w + 2 = n + 2 + w by ring, Finset.sum_range_add _ (n + 2) w] at s1
    have h1 := harm_upper (w := w) (by omega : 1 ≤ n + 2)
    have h2 := T_nonneg hw (n + w)
    have h3 : (w : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ w / (n : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn)
      push_cast; linarith
    linarith
  by_cases hneg : b n - ε ≤ 0
  · have : 20 * (w : ℝ) / K ≤ 1 := by rw [div_le_one hK0]; exact_mod_cast hwK
    have h1 : (1 - 20 * w / (K : ℝ)) * (w * (b n - ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
    have h2 := T_nonneg hw n
    have h3 : 0 ≤ (w : ℝ) / n := by positivity
    linarith
  push Not at hneg
  refine le_trans ?_ hsum
  calc (1 - 20 * w / (K : ℝ)) * (w * (b n - ε))
      = ∑ x ∈ Finset.range w, (1 - 20 * w / (K : ℝ)) * (b n - ε) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_range] at hx
      have h := b_shift hw (s := n) (i := x + 1) hK (by omega)
      rw [show n + 1 + x = n + (x + 1) by ring]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hneg.le) h
      have : 20 * ((x + 1 : ℕ) : ℝ) / K ≤ 20 * w / K := by
        apply div_le_div_of_nonneg_right _ hK0.le
        have : ((x + 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast hx
        linarith
      linarith

/-- The lower window inequality. -/
lemma lower (hw : Wt) {K w n : ℕ} (hK : 1 ≤ K) (hwK : 20 * w ≤ K) (hn : w + 1 ≤ n) :
    (1 - 20 * w / (K : ℝ)) * (w / (n : ℝ) - T (n - 1)
      - w * (((K : ℝ) + 1) ^ 2 * Real.exp (-((n : ℝ) - w) / (4 * K)))) ≤ w * b n := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 20 * (w : ℝ) / K ≤ 1 := by rw [div_le_one hK0]; exact_mod_cast hwK
  set ε := ((K : ℝ) + 1) ^ 2 * Real.exp (-((n : ℝ) - w) / (4 * K)) with hε
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 + w := ⟨n - w - 1, by omega⟩
  have hsum : w / ((p + 1 + w : ℕ) : ℝ) - T (p + 1 + w - 1)
      ≤ ∑ x ∈ Finset.range w, b (p + 1 + x) := by
    have s1 := sum_b (p + w)
    have s2 := sum_b p
    rw [show p + w + 1 = p + 1 + w by ring, Finset.sum_range_add, s2,
      show p + w + 2 = p + 2 + w by ring, Finset.sum_range_add _ (p + 2) w] at s1
    have h1 := harm_lower (w := w) (c := p + 1 + w) (by omega : 1 ≤ p + 2) (by omega)
    have h2 := T_nonneg hw p
    rw [show p + 1 + w - 1 = p + w by omega]
    linarith
  calc _ ≤ (1 - 20 * w / (K : ℝ)) * (∑ x ∈ Finset.range w, b (p + 1 + x) - w * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = ∑ x ∈ Finset.range w, (1 - 20 * w / (K : ℝ)) * (b (p + 1 + x) - ε) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
    _ ≤ ∑ x ∈ Finset.range w, b (p + 1 + w) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_range] at hx
      have h := b_shift hw (s := p + 1 + x) (i := w - x) hK (by omega)
      rw [show p + 1 + x + (w - x) = p + 1 + w by omega] at h
      have hb0 : 0 ≤ b (p + 1 + w) := Finset.sum_nonneg fun _ _ => m_nonneg _ _
      set ε' := ((K : ℝ) + 1) ^ 2 * Real.exp (-((p + 1 + x : ℕ) : ℝ) / (4 * K)) with hε'
      have hee : ε' ≤ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2
        apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast; linarith [(Nat.cast_nonneg x : (0:ℝ) ≤ x)]
      by_cases hneg : b (p + 1 + x) - ε ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg).trans hb0
      push Not at hneg
      have hwx : 20 * ((w - x : ℕ) : ℝ) / K ≤ 20 * w / K := by
        apply div_le_div_of_nonneg_right _ hK0.le
        have : ((w - x : ℕ) : ℝ) ≤ w := by exact_mod_cast Nat.sub_le w x
        linarith
      refine le_trans ?_ h
      exact mul_le_mul (by linarith) (by linarith) hneg.le (by linarith)
    _ = w * b (p + 1 + w) := by simp

/-- The error term. -/
noncomputable def err (r : ℕ) : ℝ := 8000000 / r + 2 ^ 18 * ((r : ℝ) ^ 34 * Real.exp (-((1 / 8) * (r : ℝ))))

lemma err_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun r : ℕ => (8000000 : ℝ) / r) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ 34 * Real.exp (-((1 / 8) * x))) Filter.atTop (nhds 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 34).comp
      (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    have := this.const_mul ((8 : ℝ) ^ 34)
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp, id]
    ring
  have h3 := (h2.comp tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ 18)
  have := h1.add h3
  rw [mul_zero, add_zero] at this
  exact this

lemma T_bound (hw : Wt) {r n n' : ℕ} (hr : 2 ≤ r) (h1 : r ^ 12 ≤ n) (h2 : n ≤ 4096 * r ^ 12)
    (hn' : n' ≤ n) (hn'' : n ≤ n' + 1) : (n : ℝ) / r ^ 10 * T n' ≤ 8000000 / r := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hp : (2:ℕ) ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
  have hp9 : 1 ≤ r ^ 9 := Nat.one_le_pow _ _ (by omega)
  have h12 : r ^ 12 = r ^ 9 * r ^ 3 := by ring
  have hD : 2 * r ^ 9 ≤ n' + 2 := by nlinarith
  have h := T_le hw hp9 hD
  have hn0 : (0 : ℝ) < (n' : ℝ) + 2 := by positivity
  have hnn : (n : ℝ) ≤ (n' : ℝ) + 2 := by exact_mod_cast (by omega : n ≤ n' + 2)
  have hu : (n' : ℝ) + 2 ≤ 8192 * r ^ 12 := by
    have : n' + 2 ≤ 8192 * r ^ 12 := by nlinarith
    exact_mod_cast this
  have hs : √((n' : ℝ) + 2) ≤ 91 * r ^ 6 := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · calc (n' : ℝ) + 2 ≤ 8192 * r ^ 12 := hu
        _ ≤ (91 * (r : ℝ) ^ 6) ^ 2 := by
          nlinarith [pow_pos hr0 12]
  have hnR : (n : ℝ) ≤ 4096 * r ^ 12 := by exact_mod_cast h2
  push_cast at h
  have a1 : 20 * √((n' : ℝ) + 2) / (r : ℝ) ^ 9 ≤ 1820 / r ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 20 * √((n' : ℝ) + 2) * (r : ℝ) ^ 3 ≤ 20 * (91 * r ^ 6) * r ^ 3 := by gcongr
      _ = _ := by ring
  have a2 : 2 * (r : ℝ) ^ 9 / ((n' : ℝ) + 2) ≤ 2 / r ^ 3 := by
    have : (r : ℝ) ^ 12 ≤ (n' : ℝ) + 2 := by exact_mod_cast (by omega : r ^ 12 ≤ n' + 2)
    rw [div_le_div_iff₀ hn0 (by positivity)]
    nlinarith
  have hT : T n' ≤ 1822 / r ^ 3 := by
    have : (1822 : ℝ) / r ^ 3 = 1820 / r ^ 3 + 2 / r ^ 3 := by ring
    linarith
  calc (n : ℝ) / r ^ 10 * T n' ≤ (4096 * r ^ 12) / r ^ 10 * (1822 / r ^ 3) := by
        apply mul_le_mul _ hT (T_nonneg hw _) (by positivity)
        exact div_le_div_of_nonneg_right hnR (by positivity)
    _ = 4096 * 1822 / (r : ℝ) := by field_simp
    _ ≤ 8000000 / (r : ℝ) := div_le_div_of_nonneg_right (by norm_num) hr0.le

lemma eps_bound {r n : ℕ} (hr : 100 ≤ r) (h1 : r ^ 12 ≤ n) (h2 : n ≤ 4096 * r ^ 12)
    {z : ℝ} (hz : (n : ℝ) - r ^ 10 ≤ z) :
    (n : ℝ) * ((((r ^ 11 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-z / (4 * ((r ^ 11 : ℕ) : ℝ))))
      ≤ 2 ^ 18 * ((r : ℝ) ^ 34 * Real.exp (-((1 / 8) * (r : ℝ)))) := by
  have hr1 : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hn1 : (r : ℝ) ^ 12 ≤ n := by exact_mod_cast h1
  have hn2 : (n : ℝ) ≤ 4096 * r ^ 12 := by exact_mod_cast h2
  have h11 : (1 : ℝ) ≤ (r : ℝ) ^ 11 := one_le_pow₀ (by linarith)
  push_cast
  have e1 : Real.exp (-z / (4 * (r : ℝ) ^ 11)) ≤ Real.exp (-((1 / 8) * (r : ℝ))) := by
    apply Real.exp_le_exp.2
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (r : ℝ) ^ 10 ≤ r ^ 12 := by
      have : (r : ℝ) ^ 12 = r ^ 10 * r ^ 2 := by ring
      rw [this]
      nlinarith [pow_pos hr0 10]
    have e : -(1 / 8 * (r : ℝ)) * (4 * r ^ 11) = -(r ^ 12 / 2) := by ring
    rw [e]; linarith
  have e2 : ((r : ℝ) ^ 11 + 1) ^ 2 ≤ 4 * r ^ 22 := by
    calc ((r : ℝ) ^ 11 + 1) ^ 2 ≤ (2 * r ^ 11) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity); linarith
      _ = _ := by ring
  calc _ ≤ (4096 * (r : ℝ) ^ 12) * ((4 * r ^ 22) * Real.exp (-((1 / 8) * (r : ℝ)))) := by gcongr
    _ = 2 ^ 14 * ((r : ℝ) ^ 34 * Real.exp (-((1 / 8) * (r : ℝ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma main_bounds (hw : Wt) {r n : ℕ} (hr : 100 ≤ r) (h1 : r ^ 12 ≤ n) (h2 : n ≤ 4096 * r ^ 12) :
    (1 - 20 / (r : ℝ)) * (n * b n - err r) ≤ 1 + err r ∧
      (1 - 20 / (r : ℝ)) * (1 - err r) ≤ n * b n := by
  have hr1 : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hK : 1 ≤ r ^ 11 := Nat.one_le_pow _ _ (by omega)
  have hw1 : 1 ≤ r ^ 10 := Nat.one_le_pow _ _ (by omega)
  have hwK : 20 * r ^ 10 ≤ r ^ 11 := by
    have : r ^ 11 = r * r ^ 10 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have hwn : r ^ 10 + 1 ≤ n := by
    have : r ^ 12 = r ^ 2 * r ^ 10 := by ring
    nlinarith
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw0 : (0 : ℝ) < (r : ℝ) ^ 10 := by positivity
  have hfr : 20 * ((r ^ 10 : ℕ) : ℝ) / ((r ^ 11 : ℕ) : ℝ) = 20 / r := by
    push_cast; field_simp
  have hc : 0 ≤ 1 - 20 / (r : ℝ) := by
    have : 20 / (r : ℝ) ≤ 1 := by rw [div_le_one hr0]; linarith
    linarith
  have U := upper hw hK hwK hn
  have Lo := lower hw hK hwK hwn
  have Bu := T_bound hw (n' := n) (by omega) h1 h2 le_rfl (by omega)
  have Bl := T_bound hw (n' := n - 1) (by omega) h1 h2 (by omega) (by omega)
  have Eu := eps_bound hr h1 h2 (z := n) (by linarith)
  have El := eps_bound hr h1 h2 (z := (n : ℝ) - ((r ^ 10 : ℕ) : ℝ)) (by push_cast; exact le_rfl)
  rw [hfr] at U Lo
  set ε₁ := (((r ^ 11 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) / (4 * ((r ^ 11 : ℕ) : ℝ)))
  set ε₂ := (((r ^ 11 : ℕ) : ℝ) + 1) ^ 2 *
    Real.exp (-((n : ℝ) - ((r ^ 10 : ℕ) : ℝ)) / (4 * ((r ^ 11 : ℕ) : ℝ)))
  push_cast at U Lo
  have hp : 0 ≤ 8000000 / (r : ℝ) := by positivity
  have hp2 : 0 ≤ 2 ^ 18 * ((r : ℝ) ^ 34 * Real.exp (-((1 / 8) * (r : ℝ)))) := by positivity
  have hq : 0 ≤ (n : ℝ) / r ^ 10 := by positivity
  constructor
  · have U' := mul_le_mul_of_nonneg_left U hq
    have e1 : (n : ℝ) / r ^ 10 * ((1 - 20 / (r : ℝ)) * (r ^ 10 * (b n - ε₁)))
        = (1 - 20 / (r : ℝ)) * (n * b n - n * ε₁) := by field_simp
    have e2 : (n : ℝ) / r ^ 10 * (r ^ 10 / n + T n) = 1 + n / r ^ 10 * T n := by field_simp
    rw [e1, e2] at U'
    have : (1 - 20 / (r : ℝ)) * (n * b n - err r) ≤ (1 - 20 / (r : ℝ)) * (n * b n - n * ε₁) :=
      mul_le_mul_of_nonneg_left (by unfold err; linarith) hc
    unfold err at this ⊢
    linarith
  · have L' := mul_le_mul_of_nonneg_left Lo hq
    have e1 : (n : ℝ) / r ^ 10 * ((1 - 20 / (r : ℝ)) * (r ^ 10 / n - T (n - 1) - r ^ 10 * ε₂))
        = (1 - 20 / (r : ℝ)) * (1 - n / r ^ 10 * T (n - 1) - n * ε₂) := by field_simp
    have e2 : (n : ℝ) / r ^ 10 * (r ^ 10 * b n) = n * b n := by field_simp
    rw [e1, e2] at L'
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) L'
    unfold err; linarith

lemma b_tendsto (hw : Wt) : Filter.Tendsto (fun n : ℕ => (n : ℝ) * b n) Filter.atTop (nhds 1) := by
  let r : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 12)⌋₊
  have hrt : Filter.Tendsto r Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop)
  have hpow : ∀ n : ℕ, ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 12 = n := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hlow : ∀ n, r n ^ 12 ≤ n := by
    intro n
    have h : ((r n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := Nat.floor_le (by positivity)
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 12
    rw [hpow] at this
    exact_mod_cast this
  have hup : ∀ n, 1 ≤ r n → n ≤ 4096 * r n ^ 12 := by
    intro n h1
    have h : (n : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 * (r n : ℝ) := by
      have a : (n : ℝ) ^ ((1 : ℝ) / 12) < (r n : ℝ) + 1 := Nat.lt_floor_add_one _
      have c : (1 : ℝ) ≤ r n := by exact_mod_cast h1
      linarith
    have := pow_le_pow_left₀ (by positivity) h 12
    rw [hpow, mul_pow] at this
    norm_num at this
    exact_mod_cast this
  have hev : ∀ᶠ n in Filter.atTop, 100 ≤ r n := hrt.eventually_ge_atTop 100
  have he : Filter.Tendsto (fun n => err (r n)) Filter.atTop (nhds 0) := err_tendsto.comp hrt
  have hd : Filter.Tendsto (fun n => 1 - 20 / (r n : ℝ)) Filter.atTop (nhds 1) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (20 : ℝ)).comp hrt).const_sub 1
    simpa using this
  have lo : Filter.Tendsto (fun n => (1 - 20 / (r n : ℝ)) * (1 - err (r n))) Filter.atTop (nhds 1) := by
    simpa using hd.mul (he.const_sub 1)
  have hi : Filter.Tendsto (fun n => (1 + err (r n)) / (1 - 20 / (r n : ℝ)) + err (r n))
      Filter.atTop (nhds 1) := by
    simpa using ((he.const_add 1).div hd one_ne_zero).add he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [hev] with n hn
    exact (main_bounds hw hn (hlow n) (hup n (by omega))).2
  · filter_upwards [hev] with n hn
    have h := (main_bounds hw hn (hlow n) (hup n (by omega))).1
    have hc : 0 < 1 - 20 / (r n : ℝ) := by
      have hr1 : (100 : ℝ) ≤ r n := by exact_mod_cast hn
      have : 20 / (r n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have : (n : ℝ) * b n - err (r n) ≤ (1 + err (r n)) / (1 - 20 / (r n : ℝ)) := by
      rw [le_div_iff₀ hc]; linarith
    linarith

/-! ### Part 6: the power series family -/

open OMA.S_oeis_a351509 in
/-- The inverse of `P n` over the reals, in the variable `t = 4x`. -/
noncomputable def V (P : ℕ → PowerSeries ℚ) (n : ℕ) : ℝ⟦X⟧ :=
  rescale (1 / 4 : ℝ) (map (Rat.castHom ℝ) ((P n)⁻¹))

noncomputable def u (P : ℕ → PowerSeries ℚ) : ℕ → ℝ⟦X⟧
  | 0 => 1
  | n + 1 => 1 - V P (n + 1)

open OMA.S_oeis_a351509 in
lemma coeffP {P : ℕ → PowerSeries ℚ} (hP : IsP P) (n : ℕ) : coeff 0 (P (n + 1)) = 1 := by
  rcases n with _ | n
  · exact hP.1.1
  · exact (hP.2 (n + 1) (by omega)).1

open OMA.S_oeis_a351509 in
lemma mulinv {P : ℕ → PowerSeries ℚ} (hP : IsP P) (n : ℕ) : P (n + 1) * (P (n + 1))⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  have := coeffP hP n
  rw [coeff_zero_eq_constantCoeff_apply] at this
  rw [this]; norm_num

open OMA.S_oeis_a351509 in
lemma sqinv {P : ℕ → PowerSeries ℚ} (hP : IsP P) (n : ℕ) {F : PowerSeries ℚ}
    (h : P (n + 1) ^ 2 * F = 1) : (P (n + 1))⁻¹ ^ 2 = F := by
  have a := mulinv hP n
  set p := P (n + 1)
  calc p⁻¹ ^ 2 = p⁻¹ ^ 2 * (p ^ 2 * F) := by rw [h, mul_one]
    _ = (p * p⁻¹) ^ 2 * F := by ring
    _ = F := by rw [a]; ring

open OMA.S_oeis_a351509 in
lemma u_rec {P : ℕ → PowerSeries ℚ} (hP : IsP P) (n : ℕ) :
    (1 - u P (n + 1)) ^ 2 = 1 - X * u P n := by
  have hX : rescale (1 / 4 : ℝ) (4 * X) = X := by
    ext d
    rw [coeff_rescale, show (4 : ℝ⟦X⟧) = C (4 : ℝ) from (map_ofNat C 4).symm, coeff_C_mul, coeff_X]
    split_ifs with h
    · subst h; norm_num
    · simp
  have hm4 : map (Rat.castHom ℝ) (4 : PowerSeries ℚ) = 4 := map_ofNat _ 4
  show (1 - (1 - V P (n + 1))) ^ 2 = _
  rw [sub_sub_cancel]
  rcases n with _ | n
  · show V P 1 ^ 2 = 1 - X * 1
    have := sqinv hP 0 hP.1.2
    unfold V
    rw [← map_pow, ← map_pow, this, map_sub, map_one, map_mul, hm4, map_X, map_sub, map_one, hX, mul_one]
  · show V P (n + 2) ^ 2 = 1 - X * (1 - V P (n + 1))
    have := sqinv hP (n + 1) (hP.2 (n + 1) (by omega)).2
    have e : V P (n + 2) ^ 2 = rescale (1 / 4 : ℝ) (map (Rat.castHom ℝ)
        (1 - 4 * X + 4 * X * (P (n + 1))⁻¹)) := by
      unfold V
      rw [← map_pow, ← map_pow, this]
    rw [e]
    rw [map_add, map_sub, map_mul _ (4 * X), map_mul _ 4 X, hm4, map_X, map_one, map_add, map_sub,
      map_mul _ (4 * X), map_one, hX]
    unfold V
    ring

open OMA.S_oeis_a351509 in
lemma u_zero {P : ℕ → PowerSeries ℚ} (hP : IsP P) (n : ℕ) : coeff 0 (u P (n + 1)) = 0 := by
  have a : coeff 0 ((P (n + 1))⁻¹) = 1 := by
    have := congrArg (coeff 0) (mulinv hP n)
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeffP hP n] at this
    simpa using this
  show coeff 0 (1 - V P (n + 1)) = 0
  unfold V
  rw [map_sub, coeff_rescale, coeff_map, a]
  simp

open OMA.S_oeis_a351509 in
lemma u_dvd {P : ℕ → PowerSeries ℚ} (hP : IsP P) (n : ℕ) : X ^ n ∣ u P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := u_rec hP n
    have h0 := u_zero hP n
    have hc : constantCoeff (2 - u P (n + 1)) ≠ 0 := by
      rw [coeff_zero_eq_constantCoeff_apply] at h0
      rw [map_sub, h0, map_ofNat]; norm_num
    have hi := PowerSeries.mul_inv_cancel _ hc
    have e : u P (n + 1) = X * u P n * (2 - u P (n + 1))⁻¹ := by
      calc u P (n + 1) = (u P (n + 1) * (2 - u P (n + 1))) * (2 - u P (n + 1))⁻¹ := by
            rw [mul_assoc, hi, mul_one]
        _ = _ := by congr 1; linear_combination -h
    rw [e, pow_succ']
    exact Dvd.dvd.mul_right (mul_dvd_mul_left X ih) _

open OMA.S_oeis_a351509 in
lemma coeff_P {P : ℕ → PowerSeries ℚ} (hP : IsP P) {s n : ℕ} (hn : s < n) :
    ((coeff (s + n) (P n) / 2 ^ n : ℚ) : ℝ) = 4 ^ s * b s := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set p : ℝ⟦X⟧ := rescale (1 / 4 : ℝ) (map (Rat.castHom ℝ) (P (n + 1))) with hp
  have hpV : p * V P (n + 1) = 1 := by
    rw [hp, V, ← map_mul, ← map_mul, mulinv hP n, map_one, map_one]
  have hu : u P (n + 1) = 1 - V P (n + 1) := rfl
  have e : p = 1 + u P (n + 1) + u P (n + 1) ^ 2 * p := by
    rw [hu]; linear_combination (2 - V P (n + 1)) * hpV
  have c := congrArg (coeff (s + (n + 1))) e
  have hd : X ^ (2 * (n + 1)) ∣ u P (n + 1) ^ 2 * p := by
    rw [mul_comm 2, pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (u_dvd hP (n + 1)) 2) _
  rw [map_add, map_add, (X_pow_dvd_iff.1 hd) _ (by omega), coeff_one, if_neg (by omega), zero_add,
    add_zero, hp, coeff_rescale, coeff_map] at c
  have i := coeff_iter (u_zero hP) (u_rec hP) rfl hn.le
  rw [← c] at i
  rw [← i]
  push_cast
  simp only [Rat.coe_castHom, one_div, inv_pow]
  rw [pow_add (4 : ℝ) s (n + 1), show (4 : ℝ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) by
    rw [← mul_pow]; norm_num]
  field_simp

open OMA.S_oeis_a351509 in
lemma a_eq {P : ℕ → PowerSeries ℚ} {a : ℕ → ℝ} (hP : IsP P) (ha : IsLimitSeq P a) (s : ℕ) :
    a s = 4 ^ s * b s := by
  refine tendsto_nhds_unique (ha s) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop s] with n hn
  exact (coeff_P hP hn).symm

end OMA.A351509Proof

open OMA.A351509Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a351509.main := by
  intro P a hP ha
  have hw : Wt := Wt.of_phi (u_zero hP 0) (by simpa [u] using u_rec hP 0)
  have hb := b_tendsto hw
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine hb.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply]
    rw [a_eq hP ha]
    field_simp
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
