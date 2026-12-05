import OMAReductions.R_oeis_a039825_R1

-- Step oeis-a039825.R1.H1: hypothesis H1 of reduction oeis-a039825.R1
-- Credit: @Williamnowak

/-!
The odd-index Euler summation, in finite form.

Fix `L` and put `g N = ∏_{N < k ≤ L} (1 - X ^ (2 k))` and
`b K = ∑_{N ≤ L} X ^ ((3 + 2 K) N) * g N` in `ℤ[X]`. Since `(1 - X ^ (2 N)) * g N = g (N - 1)`,
the sum telescopes: `(1 - X ^ (3 + 2 K)) * b K = b (K + 1) - X ^ ((3 + 2 K) (L + 1))`.
Iterating, `b 0 * ∏_{K < J} (1 - X ^ (3 + 2 K))` agrees with `b J`, hence with `g 0`, up to
terms of degree at least `min (3 + 2 J) (3 (L + 1))`.

With `L = m + 2` and `J = m + 1` this says `b 0 * Q = (1 - X) * P` modulo `X ^ (2 m + 5)`, where
`P` and `Q` are the two products of the statement, and the coefficient of `X ^ (2 m + 1)` in `b 0`
is the coefficient sum `coeffAt (m + 2)` (only odd `N = 2 n - 1` contribute).
-/

namespace OMA.A039825

open Polynomial Finset OMA.S_oeis_a039825

/-- `g L N = ∏_{N < k ≤ L} (1 - X ^ (2 k))`. -/
noncomputable def g (L N : ℕ) : ℤ[X] := ∏ k ∈ Icc (N + 1) L, (1 - X ^ (2 * k))

/-- `b L K = ∑_{N ≤ L} X ^ ((3 + 2 K) N) * g L N`. -/
noncomputable def b (L K : ℕ) : ℤ[X] := ∑ N ∈ range (L + 1), X ^ ((3 + 2 * K) * N) * g L N

lemma g_self (L : ℕ) : g L L = 1 := by
  simp [g]

lemma g_pred {L N : ℕ} (hN : N < L) : (1 - X ^ (2 * (N + 1))) * g L (N + 1) = g L N := by
  unfold g
  have h : Icc (N + 1) L = insert (N + 1) (Icc (N + 1 + 1) L) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [h, prod_insert (by simp)]

lemma rec (L K : ℕ) :
    (1 - X ^ (3 + 2 * K)) * b L K = b L (K + 1) - X ^ ((3 + 2 * K) * (L + 1)) := by
  have h1 : b L K - b L (K + 1) =
      ∑ N ∈ range (L + 1), X ^ ((3 + 2 * K) * N) * ((1 - X ^ (2 * N)) * g L N) := by
    unfold b
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun N _ => ?_
    rw [show (3 + 2 * (K + 1)) * N = (3 + 2 * K) * N + 2 * N by ring, pow_add]
    ring
  have h2 : ∑ N ∈ range (L + 1), X ^ ((3 + 2 * K) * N) * ((1 - X ^ (2 * N)) * g L N) =
      X ^ (3 + 2 * K) * ∑ N ∈ range L, X ^ ((3 + 2 * K) * N) * g L N := by
    rw [sum_range_succ', mul_sum]
    simp only [mul_zero, pow_zero, sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun N hN => ?_
    rw [g_pred (mem_range.1 hN),
      show (3 + 2 * K) * (N + 1) = (3 + 2 * K) + (3 + 2 * K) * N by ring, pow_add]
    ring
  have h3 : b L K = ∑ N ∈ range L, X ^ ((3 + 2 * K) * N) * g L N + X ^ ((3 + 2 * K) * L) := by
    unfold b
    rw [sum_range_succ, g_self, mul_one]
  have h4 : (X : ℤ[X]) ^ ((3 + 2 * K) * (L + 1)) = X ^ (3 + 2 * K) * X ^ ((3 + 2 * K) * L) := by
    rw [← pow_add]
    congr 1
    ring
  rw [h4]
  linear_combination (h1.trans h2) - X ^ (3 + 2 * K) * h3

lemma tel (L J : ℕ) :
    (X : ℤ[X]) ^ (3 * (L + 1)) ∣ b L 0 * ∏ K ∈ range J, (1 - X ^ (3 + 2 * K)) - b L J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [prod_range_succ]
    have e : b L 0 * ((∏ K ∈ range J, (1 - X ^ (3 + 2 * K))) * (1 - X ^ (3 + 2 * J))) -
        b L (J + 1) =
        (b L 0 * (∏ K ∈ range J, (1 - X ^ (3 + 2 * K))) - b L J) * (1 - X ^ (3 + 2 * J)) -
          X ^ (3 * (L + 1)) * X ^ (2 * J * (L + 1)) := by
      have h4 : (X : ℤ[X]) ^ ((3 + 2 * J) * (L + 1)) =
          X ^ (3 * (L + 1)) * X ^ (2 * J * (L + 1)) := by
        rw [← pow_add]
        congr 1
        ring
      linear_combination rec L J + h4
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_right ih _) (dvd_mul_right _ _)

lemma b_mod (L J : ℕ) : (X : ℤ[X]) ^ (3 + 2 * J) ∣ b L J - g L 0 := by
  unfold b
  rw [sum_range_succ']
  simp only [mul_zero, pow_zero, one_mul, add_sub_cancel_right]
  refine dvd_sum fun N _ => Dvd.dvd.mul_right ?_ _
  exact pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))

lemma main_dvd (m : ℕ) : (X : ℤ[X]) ^ (2 * m + 5) ∣
    b (m + 2) 0 * ∏ K ∈ range (m + 1), (1 - X ^ (3 + 2 * K)) - g (m + 2) 0 := by
  have h1 := (pow_dvd_pow (X : ℤ[X]) (by omega : 2 * m + 5 ≤ 3 * (m + 2 + 1))).trans
    (tel (m + 2) (m + 1))
  have h2 := (pow_dvd_pow (X : ℤ[X]) (by omega : 2 * m + 5 ≤ 3 + 2 * (m + 1))).trans
    (b_mod (m + 2) (m + 1))
  have h := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at h

lemma coeff_g (L N i : ℕ) : (g L N).coeff i =
    if 2 ∣ i then (∏ k ∈ Icc (N + 1) L, (1 - X ^ k : ℤ[X])).coeff (i / 2) else 0 := by
  have h : g L N = expand ℤ 2 (∏ k ∈ Icc (N + 1) L, (1 - X ^ k)) := by
    unfold g
    rw [map_prod]
    refine prod_congr rfl fun k _ => ?_
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
  rw [h, coeff_expand (by norm_num)]

lemma coeff_b (m : ℕ) : (b (m + 2) 0).coeff (2 * m + 1) =
    ∑ N ∈ range (m + 3), if 3 * N ≤ 2 * m + 1 then
      (if 2 ∣ 2 * m + 1 - 3 * N then
        (∏ k ∈ Icc (N + 1) (m + 2), (1 - X ^ k : ℤ[X])).coeff ((2 * m + 1 - 3 * N) / 2) else 0)
      else 0 := by
  unfold b
  rw [finsetSum_coeff]
  refine sum_congr rfl fun N _ => ?_
  rw [show (3 + 2 * 0) * N = 3 * N by ring, coeff_X_pow_mul', coeff_g]

lemma link (m : ℕ) : coeffAt (m + 2) = (b (m + 2) 0).coeff (2 * m + 1) := by
  have key : ∀ n : ℕ, 1 ≤ n →
      (if 3 * n ≤ m + 2 then
        (∏ k ∈ Icc (2 * n) (m + 2), (1 - X ^ k : ℤ[X])).coeff (m + 2 - 3 * n) else 0) =
      (if 3 * (2 * n - 1) ≤ 2 * m + 1 then
        (if 2 ∣ 2 * m + 1 - 3 * (2 * n - 1) then
          (∏ k ∈ Icc (2 * n - 1 + 1) (m + 2), (1 - X ^ k : ℤ[X])).coeff
            ((2 * m + 1 - 3 * (2 * n - 1)) / 2) else 0)
        else 0) := by
    intro n hn
    have e1 : 2 * n - 1 + 1 = 2 * n := by omega
    by_cases h3 : 3 * n ≤ m + 2
    · have e2 : 3 * (2 * n - 1) ≤ 2 * m + 1 := by omega
      have e3 : 2 ∣ 2 * m + 1 - 3 * (2 * n - 1) := by omega
      have e4 : (2 * m + 1 - 3 * (2 * n - 1)) / 2 = m + 2 - 3 * n := by omega
      rw [if_pos h3, if_pos e2, if_pos e3, e1, e4]
    · have e2 : ¬ 3 * (2 * n - 1) ≤ 2 * m + 1 := by omega
      rw [if_neg h3, if_neg e2]
  rw [coeff_b]
  unfold coeffAt
  simp only [coeff_X_pow_mul']
  refine sum_bij_ne_zero (fun n _ _ => 2 * n - 1) ?_ ?_ ?_ ?_
  · intro n hn h
    have h3 : 3 * n ≤ m + 2 := by
      by_contra hc
      exact h (if_neg hc)
    have := (mem_Icc.1 hn).1
    exact mem_range.2 (by omega)
  · intro n₁ h₁ _ n₂ h₂ _ e
    have := (mem_Icc.1 h₁).1
    have := (mem_Icc.1 h₂).1
    omega
  · intro N hN h
    have hN' := mem_range.1 hN
    have hle : 3 * N ≤ 2 * m + 1 := by
      by_contra hc
      exact h (if_neg hc)
    have hdvd : 2 ∣ 2 * m + 1 - 3 * N := by
      by_contra hc
      exact h (by rw [if_pos hle, if_neg hc])
    have e5 : 2 * ((N + 1) / 2) - 1 = N := by omega
    refine ⟨(N + 1) / 2, mem_Icc.2 ⟨by omega, by omega⟩, ?_, e5⟩
    rw [key _ (by omega), e5]
    exact h
  · intro n hn _
    exact key n (mem_Icc.1 hn).1

/-- The ring homomorphism from integer polynomials to rational power series. -/
noncomputable def φ : ℤ[X] →+* PowerSeries ℚ :=
  (Polynomial.coeToPowerSeries.ringHom).comp (mapRingHom (Int.castRingHom ℚ))

lemma φ_X : φ X = PowerSeries.X := by
  simp [φ]

lemma coeff_φ (p : ℤ[X]) (i : ℕ) : PowerSeries.coeff i (φ p) = (p.coeff i : ℚ) := by
  simp [φ]

lemma prod_Icc_one {M : Type*} [CommMonoid M] (f : ℕ → M) (L : ℕ) :
    ∏ k ∈ Icc 1 L, f k = ∏ j ∈ range L, f (j + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h : Icc 1 (L + 1) = insert (L + 1) (Icc 1 L) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [h, prod_insert (by simp), prod_range_succ, ih, mul_comm]

theorem final (m : ℕ) :
    (coeffAt (m + 2) : ℚ) = PowerSeries.coeff (2 * m + 1) ((1 - PowerSeries.X) *
      ((∏ j ∈ Finset.range (m + 2), (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℚ)) *
        (∏ j ∈ Finset.range (m + 2), (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℚ))⁻¹)) := by
  set P : PowerSeries ℚ := ∏ j ∈ range (m + 2), (1 - PowerSeries.X ^ (2 * (j + 1))) with hP
  set Q : PowerSeries ℚ := ∏ j ∈ range (m + 2), (1 - PowerSeries.X ^ (2 * j + 1)) with hQ
  obtain ⟨r, hr⟩ := main_dvd m
  have hφ := congrArg φ hr
  simp only [map_sub, map_mul, map_prod, map_pow, map_one, φ_X] at hφ
  have hg : φ (g (m + 2) 0) = P := by
    unfold g
    simp only [map_prod, map_sub, map_one, map_pow, φ_X, zero_add]
    rw [hP]
    exact prod_Icc_one (fun k => (1 - PowerSeries.X ^ (2 * k) : PowerSeries ℚ)) (m + 2)
  rw [hg] at hφ
  have hQP : (1 - PowerSeries.X) *
      ∏ K ∈ range (m + 1), (1 - PowerSeries.X ^ (3 + 2 * K) : PowerSeries ℚ) = Q := by
    have h0 : (1 - PowerSeries.X ^ (2 * 0 + 1) : PowerSeries ℚ) = 1 - PowerSeries.X := by
      norm_num
    have hK : ∀ K ∈ range (m + 1), (1 - PowerSeries.X ^ (3 + 2 * K) : PowerSeries ℚ) =
        1 - PowerSeries.X ^ (2 * (K + 1) + 1) := fun K _ => by
      rw [show 2 * (K + 1) + 1 = 3 + 2 * K by ring]
    have hsplit : (∏ j ∈ range (m + 2), (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℚ)) =
        (∏ K ∈ range (m + 1), (1 - PowerSeries.X ^ (2 * (K + 1) + 1))) *
          (1 - PowerSeries.X ^ (2 * 0 + 1)) := prod_range_succ' _ _
    rw [hQ, hsplit, prod_congr rfl hK, h0, mul_comm]
  have hc : PowerSeries.constantCoeff Q = 1 := by
    rw [hQ, map_prod]
    exact prod_eq_one fun j _ => by simp
  have hQinv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q (by rw [hc]; exact one_ne_zero)
  have hQ'' : (1 - PowerSeries.X) *
      (∏ K ∈ range (m + 1), (1 - PowerSeries.X ^ (3 + 2 * K) : PowerSeries ℚ)) * Q⁻¹ = 1 := by
    rw [hQP, hQinv]
  have key : (1 - PowerSeries.X) * (P * Q⁻¹) =
      φ (b (m + 2) 0) - PowerSeries.X ^ (2 * m + 5) * (φ r * (1 - PowerSeries.X) * Q⁻¹) := by
    linear_combination (-(1 - PowerSeries.X) * Q⁻¹) * hφ + φ (b (m + 2) 0) * hQ''
  rw [key, map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero, coeff_φ, link]

end OMA.A039825

theorem OMA.solution : OMA.R_oeis_a039825_R1.H1 := by
  intro m P Q
  exact OMA.A039825.final m
