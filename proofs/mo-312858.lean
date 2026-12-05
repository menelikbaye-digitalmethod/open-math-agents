import OMAStatements.S_mo_312858

/-!
# Berman's minmax problem for `2 × 2` minors: the regular polygon is optimal

Write the rows as `x_i = ρ_i (cos θ_i, sin θ_i)` with `θ_i ∈ [0, π)`, sort the angles and extend
them to all of `ℕ` by `Θ (m + n) = Θ m + π`. The chords `ch j i = |Δ| ` of the rows `i` and `i + j`
satisfy Ptolemy's relation
`ch (j+1) i * ch (j+1) (i+1) = ch 1 i * ch 1 (i+j+1) + ch (j+2) i * ch j (i+1)`.
Taking the product over a period and using Mahler's inequality for geometric means, the numbers
`Q j = (∏ i < n, ch j i) ^ (1/n)` satisfy `Q (j+1)^2 ≥ Q 1^2 + Q (j+2) * Q j`, while
`V j = sin (π j / n)` satisfies `V (j+1)^2 = V 1^2 + V (j+2) * V j`. A minimum principle (look at the
index where `Q j / V j` is least) gives `V 1 * Q k ≥ V k * Q 1`, so some chord `ch k i` is at least
`V k / V 1` times the chord `ch 1 i`.
-/

open Finset

namespace MO312858

theorem ptolemy_trig (A B C : ℝ) :
    Real.sin (A + B) * Real.sin (B + C)
      = Real.sin A * Real.sin C + Real.sin (A + B + C) * Real.sin B := by
  have h := Real.sin_sq_add_cos_sq B
  simp only [Real.sin_add, Real.cos_add]
  linear_combination (Real.sin A * Real.sin C) * h

/-- The chord between the points `i` and `i + j`. -/
noncomputable def ch (Θ R : ℕ → ℝ) (j i : ℕ) : ℝ :=
  R i * R (i + j) * Real.sin (Θ (i + j) - Θ i)

theorem sin_gap_nonneg {n : ℕ} {Θ : ℕ → ℝ} (hΘ : Monotone Θ)
    (hper : ∀ m, Θ (m + n) = Θ m + Real.pi) (j i : ℕ) (hj : j ≤ n) :
    0 ≤ Real.sin (Θ (i + j) - Θ i) := by
  have h1 : 0 ≤ Θ (i + j) - Θ i := sub_nonneg.mpr (hΘ (Nat.le_add_right i j))
  have h2 : Θ (i + j) - Θ i ≤ Real.pi := by
    have h3 := hΘ (Nat.add_le_add_left hj i)
    rw [hper] at h3
    linarith
  exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2

theorem ch_nonneg {n : ℕ} {Θ R : ℕ → ℝ} (hΘ : Monotone Θ)
    (hper : ∀ m, Θ (m + n) = Θ m + Real.pi) (hR : ∀ m, 0 ≤ R m) (j i : ℕ) (hj : j ≤ n) :
    0 ≤ ch Θ R j i :=
  mul_nonneg (mul_nonneg (hR _) (hR _)) (sin_gap_nonneg hΘ hper j i hj)

theorem ch_per {n : ℕ} {Θ R : ℕ → ℝ} (hper : ∀ m, Θ (m + n) = Θ m + Real.pi)
    (hRper : ∀ m, R (m + n) = R m) (j i : ℕ) : ch Θ R j (i + n) = ch Θ R j i := by
  unfold ch
  have e : i + n + j = i + j + n := by ring
  rw [e, hper, hper, hRper, hRper]
  congr 2
  ring

theorem ch_ptolemy (Θ R : ℕ → ℝ) (j i : ℕ) :
    ch Θ R (j + 1) i * ch Θ R (j + 1) (i + 1)
      = ch Θ R 1 i * ch Θ R 1 (i + j + 1) + ch Θ R (j + 2) i * ch Θ R j (i + 1) := by
  unfold ch
  have e1 : i + (j + 1) = i + j + 1 := by ring
  have e2 : i + 1 + (j + 1) = i + j + 2 := by ring
  have e3 : i + j + 1 + 1 = i + j + 2 := by ring
  have e4 : i + (j + 2) = i + j + 2 := by ring
  have e5 : i + 1 + j = i + j + 1 := by ring
  rw [e1, e2, e3, e4, e5]
  have key := ptolemy_trig (Θ (i + 1) - Θ i) (Θ (i + j + 1) - Θ (i + 1))
    (Θ (i + j + 2) - Θ (i + j + 1))
  have a1 : Θ (i + 1) - Θ i + (Θ (i + j + 1) - Θ (i + 1)) = Θ (i + j + 1) - Θ i := by ring
  have a2 : Θ (i + j + 1) - Θ (i + 1) + (Θ (i + j + 2) - Θ (i + j + 1))
      = Θ (i + j + 2) - Θ (i + 1) := by ring
  have a3 : Θ (i + j + 1) - Θ i + (Θ (i + j + 2) - Θ (i + j + 1)) = Θ (i + j + 2) - Θ i := by ring
  rw [a1, a2, a3] at key
  linear_combination (R i * R (i + 1) * R (i + j + 1) * R (i + j + 2)) * key

theorem prod_shift_one {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (hf : ∀ i, f (i + n) = f i) :
    ∏ i ∈ range n, f (i + 1) = ∏ i ∈ range n, f i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun i => f i)]
  have h0 := hf 0
  simp only [Nat.zero_add] at h0
  rw [h0]

theorem prod_shift {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (hf : ∀ i, f (i + n) = f i) (j : ℕ) :
    ∏ i ∈ range n, f (i + j) = ∏ i ∈ range n, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := prod_shift_one hn (fun i => f (i + j)) (fun i => by
      have e : i + n + j = i + j + n := by ring
      show f (i + n + j) = f (i + j)
      rw [e, hf])
    rw [← ih, ← h]
    apply Finset.prod_congr rfl
    intro i _
    show f (i + (j + 1)) = f (i + 1 + j)
    congr 1
    ring

/-- Mahler's inequality for geometric means. -/
theorem mahler {n : ℕ} (hn : 0 < n) (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∏ i ∈ range n, a i) ^ ((n : ℝ)⁻¹) + (∏ i ∈ range n, b i) ^ ((n : ℝ)⁻¹)
      ≤ (∏ i ∈ range n, (a i + b i)) ^ ((n : ℝ)⁻¹) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : ((n : ℝ)⁻¹) ≠ 0 := by positivity
  by_cases hz : ∃ i ∈ range n, a i + b i = 0
  · obtain ⟨i, hi, h0⟩ := hz
    have ha0 : a i = 0 := by linarith [ha i, hb i]
    have hb0 : b i = 0 := by linarith [ha i, hb i]
    rw [Finset.prod_eq_zero hi ha0, Finset.prod_eq_zero hi hb0, Finset.prod_eq_zero hi h0,
      Real.zero_rpow hn0]
    simp
  · push Not at hz
    have hc : ∀ i ∈ range n, 0 < a i + b i := fun i hi =>
      lt_of_le_of_ne (add_nonneg (ha i) (hb i)) (Ne.symm (hz i hi))
    have hw : ∑ _i ∈ range n, ((n : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have h1 := Real.geom_mean_le_arith_mean_weighted (range n) (fun _ => (n : ℝ)⁻¹)
      (fun i => a i / (a i + b i)) (fun i _ => by positivity) hw
      (fun i hi => div_nonneg (ha i) (hc i hi).le)
    have h2 := Real.geom_mean_le_arith_mean_weighted (range n) (fun _ => (n : ℝ)⁻¹)
      (fun i => b i / (a i + b i)) (fun i _ => by positivity) hw
      (fun i hi => div_nonneg (hb i) (hc i hi).le)
    beta_reduce at h1 h2
    rw [Real.finsetProd_rpow _ _ (fun i hi => div_nonneg (ha i) (hc i hi).le),
      Finset.prod_div_distrib,
      Real.div_rpow (Finset.prod_nonneg fun i _ => ha i)
        (Finset.prod_nonneg fun i hi => (hc i hi).le)] at h1
    rw [Real.finsetProd_rpow _ _ (fun i hi => div_nonneg (hb i) (hc i hi).le),
      Finset.prod_div_distrib,
      Real.div_rpow (Finset.prod_nonneg fun i _ => hb i)
        (Finset.prod_nonneg fun i hi => (hc i hi).le)] at h2
    have hsum : ∑ i ∈ range n, (n : ℝ)⁻¹ * (a i / (a i + b i))
        + ∑ i ∈ range n, (n : ℝ)⁻¹ * (b i / (a i + b i)) = 1 := by
      rw [← Finset.sum_add_distrib, ← hw]
      apply Finset.sum_congr rfl
      intro i hi
      have h3 := (hc i hi).ne'
      field_simp
    have hpos : 0 < (∏ i ∈ range n, (a i + b i)) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (Finset.prod_pos hc) _
    have h3 := add_le_add h1 h2
    rw [hsum, ← add_div, div_le_one hpos] at h3
    exact h3

/-- The product of the chords of step `j` over one period. -/
noncomputable def PP (n : ℕ) (Θ R : ℕ → ℝ) (j : ℕ) : ℝ := ∏ i ∈ range n, ch Θ R j i

/-- Its geometric mean. -/
noncomputable def QQ (n : ℕ) (Θ R : ℕ → ℝ) (j : ℕ) : ℝ := (PP n Θ R j) ^ ((n : ℝ)⁻¹)

theorem PP_nonneg {n : ℕ} {Θ R : ℕ → ℝ} (hΘ : Monotone Θ)
    (hper : ∀ m, Θ (m + n) = Θ m + Real.pi) (hR : ∀ m, 0 ≤ R m) (j : ℕ) (hj : j ≤ n) :
    0 ≤ PP n Θ R j :=
  Finset.prod_nonneg fun i _ => ch_nonneg hΘ hper hR j i hj

theorem QQ_nonneg {n : ℕ} {Θ R : ℕ → ℝ} (hΘ : Monotone Θ)
    (hper : ∀ m, Θ (m + n) = Θ m + Real.pi) (hR : ∀ m, 0 ≤ R m) (j : ℕ) (hj : j ≤ n) :
    0 ≤ QQ n Θ R j :=
  Real.rpow_nonneg (PP_nonneg hΘ hper hR j hj) _

theorem QQ_key {n : ℕ} {Θ R : ℕ → ℝ} (hΘ : Monotone Θ)
    (hper : ∀ m, Θ (m + n) = Θ m + Real.pi) (hR : ∀ m, 0 ≤ R m)
    (hRper : ∀ m, R (m + n) = R m) (j : ℕ) (hj : j + 2 ≤ n) :
    QQ n Θ R 1 ^ 2 + QQ n Θ R (j + 2) * QQ n Θ R j ≤ QQ n Θ R (j + 1) ^ 2 := by
  have hn : 0 < n := by omega
  have c1 : ∀ i, 0 ≤ ch Θ R 1 i := fun i => ch_nonneg hΘ hper hR 1 i (by omega)
  have cj : ∀ i, 0 ≤ ch Θ R j i := fun i => ch_nonneg hΘ hper hR j i (by omega)
  have cj2 : ∀ i, 0 ≤ ch Θ R (j + 2) i := fun i => ch_nonneg hΘ hper hR (j + 2) i hj
  have hP1 := PP_nonneg hΘ hper hR 1 (by omega)
  have hPj := PP_nonneg hΘ hper hR j (by omega)
  have hPj1 := PP_nonneg hΘ hper hR (j + 1) (by omega)
  have hPj2 := PP_nonneg hΘ hper hR (j + 2) hj
  have hsq : PP n Θ R (j + 1) * PP n Θ R (j + 1)
      = ∏ i ∈ range n, (ch Θ R 1 i * ch Θ R 1 (i + j + 1) + ch Θ R (j + 2) i * ch Θ R j (i + 1)) := by
    have hs := prod_shift hn (fun i => ch Θ R (j + 1) i) (ch_per hper hRper (j + 1)) 1
    unfold PP
    nth_rewrite 2 [← hs]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => ch_ptolemy Θ R j i)
  have p1 : ∏ i ∈ range n, ch Θ R 1 i * ch Θ R 1 (i + j + 1) = PP n Θ R 1 * PP n Θ R 1 := by
    have hs := prod_shift hn (fun i => ch Θ R 1 i) (ch_per hper hRper 1) (j + 1)
    rw [Finset.prod_mul_distrib]
    unfold PP
    congr 1
  have p2 : ∏ i ∈ range n, ch Θ R (j + 2) i * ch Θ R j (i + 1) = PP n Θ R (j + 2) * PP n Θ R j := by
    have hs := prod_shift hn (fun i => ch Θ R j i) (ch_per hper hRper j) 1
    rw [Finset.prod_mul_distrib]
    unfold PP
    congr 1
  have hm := mahler hn (fun i => ch Θ R 1 i * ch Θ R 1 (i + j + 1))
    (fun i => ch Θ R (j + 2) i * ch Θ R j (i + 1))
    (fun i => mul_nonneg (c1 i) (c1 _)) (fun i => mul_nonneg (cj2 i) (cj _))
  beta_reduce at hm
  rw [p1, p2, ← hsq, Real.mul_rpow hP1 hP1, Real.mul_rpow hPj2 hPj, Real.mul_rpow hPj1 hPj1] at hm
  unfold QQ
  nlinarith [hm]

/-- `sin (π k / n)`. -/
noncomputable def V (n k : ℕ) : ℝ := Real.sin (Real.pi * (k : ℝ) / (n : ℝ))

theorem V_rec (n j : ℕ) :
    V n (j + 1) ^ 2 - V n (j + 2) * V n j = Real.sin (Real.pi / n) ^ 2 := by
  unfold V
  have hA := Real.sin_sq_add_cos_sq (Real.pi / n)
  have hB := Real.sin_sq_add_cos_sq (Real.pi * ((j + 1 : ℕ) : ℝ) / n)
  have e1 : Real.pi * ((j + 2 : ℕ) : ℝ) / n
      = Real.pi * ((j + 1 : ℕ) : ℝ) / n + Real.pi / n := by push_cast; ring
  have e2 : Real.pi * ((j : ℕ) : ℝ) / n
      = Real.pi * ((j + 1 : ℕ) : ℝ) / n - Real.pi / n := by push_cast; ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]
  linear_combination (-(Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) / n)) ^ 2) * hA
    + (Real.sin (Real.pi / n)) ^ 2 * hB

theorem V_zero (n : ℕ) : V n 0 = 0 := by simp [V]

theorem V_self {n : ℕ} (hn : 0 < n) : V n n = 0 := by
  unfold V
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_assoc, div_self hnr, mul_one, Real.sin_pi]

theorem V_nonneg {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : 0 ≤ V n k := by
  unfold V
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · rw [div_le_iff₀ hnr]
    exact mul_le_mul_of_nonneg_left hkn Real.pi_pos.le

theorem V_pos {n k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) : 0 < V n k := by
  unfold V
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk : (0 : ℝ) < k := by exact_mod_cast h1
  have hkn : (k : ℝ) < n := by exact_mod_cast h2
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hnr]
    exact mul_lt_mul_of_pos_left hkn Real.pi_pos

theorem V_one (n : ℕ) : V n 1 = Real.sin (Real.pi / n) := by simp [V]

/-- The minimum principle. -/
theorem min_principle {n : ℕ} (hn : 2 ≤ n) (Q : ℕ → ℝ) (hQ : ∀ j, j ≤ n → 0 ≤ Q j)
    (hkey : ∀ j, j + 2 ≤ n → Q 1 ^ 2 + Q (j + 2) * Q j ≤ Q (j + 1) ^ 2) :
    ∀ k, 1 ≤ k → k < n → V n k * Q 1 ≤ Real.sin (Real.pi / n) * Q k := by
  have hn0 : 0 < n := by omega
  have hs0 : 0 ≤ Real.sin (Real.pi / n) := by
    rw [← V_one]; exact V_nonneg hn0 (by omega)
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (n - 1))
    (fun j => Q j / V n j) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hj0
  have hV0 : 0 < V n j0 := V_pos hj0.1 (by omega)
  have ha0 : 0 ≤ Q j0 / V n j0 := div_nonneg (hQ _ (by omega)) hV0.le
  have hall : ∀ j, j ≤ n → Q j0 / V n j0 * V n j ≤ Q j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, V_zero, mul_zero]; exact hQ 0 (by omega)
    · rcases hj.eq_or_lt with h2 | h2
      · rw [h2, V_self hn0, mul_zero]; exact hQ n le_rfl
      · have hVj := V_pos h h2
        have h3 := hmin j (Finset.mem_Icc.mpr ⟨h, by omega⟩)
        rwa [le_div_iff₀ hVj] at h3
  obtain ⟨m, rfl⟩ : ∃ m, j0 = m + 1 := ⟨j0 - 1, by omega⟩
  have hk := hkey m (by omega)
  have e : Q (m + 1) = Q (m + 1) / V n (m + 1) * V n (m + 1) := by
    rw [div_mul_cancel₀ _ hV0.ne']
  have h1 := hall (m + 2) (by omega)
  have h2 := hall m (by omega)
  have h3 : (Q (m + 1) / V n (m + 1) * V n (m + 2)) * (Q (m + 1) / V n (m + 1) * V n m)
      ≤ Q (m + 2) * Q m :=
    mul_le_mul h1 h2 (mul_nonneg ha0 (V_nonneg hn0 (by omega))) (hQ _ (by omega))
  have hrec := V_rec n m
  have h4 : Q 1 ^ 2 ≤ (Q (m + 1) / V n (m + 1) * Real.sin (Real.pi / n)) ^ 2 := by
    have h5 : (Q (m + 1) / V n (m + 1) * Real.sin (Real.pi / n)) ^ 2
        = (Q (m + 1) / V n (m + 1) * V n (m + 1)) ^ 2
          - (Q (m + 1) / V n (m + 1) * V n (m + 2)) * (Q (m + 1) / V n (m + 1) * V n m) := by
      rw [mul_pow, ← hrec]; ring
    rw [h5, ← e]
    linarith
  have h5 : Q 1 ≤ Q (m + 1) / V n (m + 1) * Real.sin (Real.pi / n) :=
    (pow_le_pow_iff_left₀ (hQ 1 (by omega)) (mul_nonneg ha0 hs0) two_ne_zero).mp h4
  intro k hk1 hk2
  have h6 := hall k hk2.le
  have hVk := (V_pos hk1 hk2).le
  calc V n k * Q 1 ≤ V n k * (Q (m + 1) / V n (m + 1) * Real.sin (Real.pi / n)) :=
        mul_le_mul_of_nonneg_left h5 hVk
    _ = Real.sin (Real.pi / n) * (Q (m + 1) / V n (m + 1) * V n k) := by ring
    _ ≤ Real.sin (Real.pi / n) * Q k := mul_le_mul_of_nonneg_left h6 hs0

theorem prod_lt_aux (f g : ℕ → ℝ) : ∀ m : ℕ, (∀ i, i < m + 1 → 0 ≤ f i) →
    (∀ i, i < m + 1 → f i < g i) → ∏ i ∈ range (m + 1), f i < ∏ i ∈ range (m + 1), g i := by
  intro m
  induction m with
  | zero =>
    intro _ h
    simpa using h 0 (by omega)
  | succ m ih =>
    intro h0 h
    rw [Finset.prod_range_succ, Finset.prod_range_succ _ (m + 1)]
    exact mul_lt_mul'' (ih (fun i hi => h0 i (by omega)) (fun i hi => h i (by omega)))
      (h _ (by omega))
      (Finset.prod_nonneg fun i hi => h0 i (by have := Finset.mem_range.mp hi; omega))
      (h0 _ (by omega))

theorem prod_lt {n : ℕ} (hn : 0 < n) (f g : ℕ → ℝ) (h0 : ∀ i, i < n → 0 ≤ f i)
    (h : ∀ i, i < n → f i < g i) : ∏ i ∈ range n, f i < ∏ i ∈ range n, g i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact prod_lt_aux f g m h0 h

/-- Some chord of step `k` is at least `sin (π k / n) / sin (π / n)` times a chord of step `1`. -/
theorem core {n : ℕ} (hn : 2 ≤ n) {Θ R : ℕ → ℝ} (hΘ : Monotone Θ)
    (hper : ∀ m, Θ (m + n) = Θ m + Real.pi) (hR : ∀ m, 0 ≤ R m)
    (hRper : ∀ m, R (m + n) = R m) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n) :
    ∃ i, i < n ∧ V n k * ch Θ R 1 i ≤ Real.sin (Real.pi / n) * ch Θ R k i := by
  by_contra hcon
  push Not at hcon
  have hn0 : 0 < n := by omega
  have hs0 : 0 ≤ Real.sin (Real.pi / n) := by
    rw [← V_one]; exact V_nonneg hn0 (by omega)
  have hlt := prod_lt hn0 (fun i => Real.sin (Real.pi / n) * ch Θ R k i)
    (fun i => V n k * ch Θ R 1 i)
    (fun i _ => mul_nonneg hs0 (ch_nonneg hΘ hper hR k i hk2.le)) hcon
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range] at hlt
  have hQ := min_principle hn (QQ n Θ R) (fun j hj => QQ_nonneg hΘ hper hR j hj)
    (fun j hj => QQ_key hΘ hper hR hRper j hj) k hk1 hk2
  have hpow := pow_le_pow_left₀
    (mul_nonneg (V_nonneg hn0 hk2.le) (QQ_nonneg hΘ hper hR 1 (by omega))) hQ n
  rw [mul_pow, mul_pow] at hpow
  unfold QQ at hpow
  rw [Real.rpow_inv_natCast_pow (PP_nonneg hΘ hper hR 1 (by omega)) hn0.ne',
    Real.rpow_inv_natCast_pow (PP_nonneg hΘ hper hR k hk2.le) hn0.ne'] at hpow
  unfold PP at hpow
  linarith

/-- Polar form with a signed radius and an angle in `[0, π)`. -/
theorem polar (v : ℝ × ℝ) : ∃ ρ θ : ℝ, 0 ≤ θ ∧ θ < Real.pi ∧
    v.1 = ρ * Real.cos θ ∧ v.2 = ρ * Real.sin θ := by
  obtain ⟨r, φ, h3, h4, h1, h2⟩ : ∃ r φ : ℝ, φ ≤ Real.pi ∧ -Real.pi < φ ∧
      r * Real.cos φ = v.1 ∧ r * Real.sin φ = v.2 :=
    ⟨‖(⟨v.1, v.2⟩ : ℂ)‖, Complex.arg ⟨v.1, v.2⟩, Complex.arg_le_pi _, Complex.neg_pi_lt_arg _,
      Complex.norm_mul_cos_arg ⟨v.1, v.2⟩, Complex.norm_mul_sin_arg ⟨v.1, v.2⟩⟩
  by_cases h0 : 0 ≤ φ
  · rcases h3.lt_or_eq with h | h
    · exact ⟨r, φ, h0, h, h1.symm, h2.symm⟩
    · refine ⟨-r, 0, le_rfl, Real.pi_pos, ?_, ?_⟩
      · rw [← h1, h]; simp
      · rw [← h2, h]; simp
  · refine ⟨-r, φ + Real.pi, by linarith, by linarith, ?_, ?_⟩
    · rw [← h1, Real.cos_add_pi]; ring
    · rw [← h2, Real.sin_add_pi]; ring

theorem abs_sin_shift (x y : ℝ) (q q' : ℕ) :
    |Real.sin ((y + Real.pi * q') - (x + Real.pi * q))| = |Real.sin (y - x)| := by
  have e : (y + Real.pi * q') - (x + Real.pi * q) = (y - x) + q' * Real.pi - q * Real.pi := by
    ring
  rw [e, Real.sin_sub_nat_mul_pi, Real.sin_add_nat_mul_pi, abs_mul, abs_mul]
  simp

/-- The residue of `m` modulo `n`, as an element of `Fin n`. -/
def idx (n : ℕ) (hn : 0 < n) (m : ℕ) : Fin n := ⟨m % n, Nat.mod_lt m hn⟩

theorem idx_add (n : ℕ) (hn : 0 < n) (m : ℕ) : idx n hn (m + n) = idx n hn m :=
  Fin.ext (Nat.add_mod_right m n)

/-- The sorted angles, continued to all of `ℕ` with `Th (m + n) = Th m + π`. -/
noncomputable def Th (n : ℕ) (hn : 0 < n) (ϑ : Fin n → ℝ) (m : ℕ) : ℝ :=
  ϑ (idx n hn m) + Real.pi * ((m / n : ℕ) : ℝ)

/-- The radii, continued periodically. -/
noncomputable def Rr (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ) (m : ℕ) : ℝ := |w (idx n hn m)|

theorem Th_mono (n : ℕ) (hn : 0 < n) (ϑ : Fin n → ℝ) (hϑ : Monotone ϑ) (h0 : ∀ a, 0 ≤ ϑ a)
    (hπ : ∀ a, ϑ a < Real.pi) : Monotone (Th n hn ϑ) := by
  intro a b hab
  have hq : a / n ≤ b / n := Nat.div_le_div_right hab
  unfold Th
  rcases hq.eq_or_lt with e | e
  · have hr : a % n ≤ b % n := by
      rw [Nat.mod_def, Nat.mod_def, e]; exact Nat.sub_le_sub_right hab _
    have h1 : idx n hn a ≤ idx n hn b := hr
    have h2 := hϑ h1
    rw [e]
    linarith
  · have h1 : ((a / n : ℕ) : ℝ) + 1 ≤ ((b / n : ℕ) : ℝ) := by exact_mod_cast e
    have h2 := hπ (idx n hn a)
    have h3 := h0 (idx n hn b)
    nlinarith [Real.pi_pos]

theorem Th_per (n : ℕ) (hn : 0 < n) (ϑ : Fin n → ℝ) (m : ℕ) :
    Th n hn ϑ (m + n) = Th n hn ϑ m + Real.pi := by
  unfold Th
  rw [idx_add, Nat.add_div_right m hn]
  push_cast
  ring

theorem Rr_per (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ) (m : ℕ) :
    Rr n hn w (m + n) = Rr n hn w m := by
  unfold Rr
  rw [idx_add]

theorem idx_ne (n : ℕ) (hn : 0 < n) (i j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) :
    idx n hn i ≠ idx n hn (i + j) := by
  intro h
  have h4 : i % n = (i + j) % n := congrArg Fin.val h
  have h5 : (i + j) % n = (i + 0) % n := by simpa using h4.symm
  have h6 : j % n = 0 % n := Nat.ModEq.add_left_cancel' i h5
  rw [Nat.mod_eq_of_lt h2, Nat.zero_mod] at h6
  omega

end MO312858

theorem OMA.solution : type_of% @OMA.S_mo_312858.main := by
  intro n hn X
  by_contra hneg
  push Not at hneg
  have hn0 : 0 < n := by omega
  choose ρ θ hθ0 hθπ hx hy using fun i => MO312858.polar (X i)
  have hΔ : ∀ a b : Fin n,
      OMA.S_mo_312858.Δ X a b = ρ a * ρ b * Real.sin (θ b - θ a) := by
    intro a b
    unfold OMA.S_mo_312858.Δ
    rw [hx a, hy a, hx b, hy b, Real.sin_sub]
    ring
  have hswap : ∀ a b : Fin n, |OMA.S_mo_312858.Δ X a b| = |OMA.S_mo_312858.Δ X b a| := by
    intro a b
    rw [← abs_neg]
    congr 1
    unfold OMA.S_mo_312858.Δ
    ring
  have hsym : ∀ a b c d : Fin n, a ≠ b → c ≠ d →
      Real.sin (Real.pi / n) * |OMA.S_mo_312858.Δ X a b|
        < Real.sin (Real.pi * ((n / 2 : ℕ) : ℝ) / n) * |OMA.S_mo_312858.Δ X c d| := by
    intro a b c d hab hcd
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
    · exact hneg a b c d h1 h2
    · rw [hswap c d]; exact hneg a b d c h1 h2
    · rw [hswap a b]; exact hneg b a c d h1 h2
    · rw [hswap a b, hswap c d]; exact hneg b a d c h1 h2
  have hmono : Monotone (θ ∘ Tuple.sort θ) := Tuple.monotone_sort θ
  have hΘ := MO312858.Th_mono n hn0 (θ ∘ Tuple.sort θ) hmono (fun a => hθ0 _) (fun a => hθπ _)
  have hper := MO312858.Th_per n hn0 (θ ∘ Tuple.sort θ)
  have hR : ∀ m, 0 ≤ MO312858.Rr n hn0 (ρ ∘ Tuple.sort θ) m := fun m => abs_nonneg _
  have hRper := MO312858.Rr_per n hn0 (ρ ∘ Tuple.sort θ)
  have hlink : ∀ j i, j ≤ n →
      MO312858.ch (MO312858.Th n hn0 (θ ∘ Tuple.sort θ)) (MO312858.Rr n hn0 (ρ ∘ Tuple.sort θ)) j i
        = |OMA.S_mo_312858.Δ X (Tuple.sort θ (MO312858.idx n hn0 i))
            (Tuple.sort θ (MO312858.idx n hn0 (i + j)))| := by
    intro j i hj
    have hs := MO312858.sin_gap_nonneg hΘ hper j i hj
    rw [hΔ, abs_mul, abs_mul]
    unfold MO312858.ch
    rw [← abs_of_nonneg hs]
    unfold MO312858.Th MO312858.Rr
    simp only [Function.comp_apply]
    rw [MO312858.abs_sin_shift]
  obtain ⟨i, _, hle⟩ := MO312858.core hn hΘ hper hR hRper (n / 2)
    (Nat.div_pos hn (by norm_num)) (Nat.div_lt_self hn0 (by norm_num))
  rw [hlink 1 i (by omega), hlink (n / 2) i (Nat.div_le_self n 2)] at hle
  have hd1 : Tuple.sort θ (MO312858.idx n hn0 i) ≠ Tuple.sort θ (MO312858.idx n hn0 (i + 1)) :=
    fun h => MO312858.idx_ne n hn0 i 1 le_rfl (by omega) ((Tuple.sort θ).injective h)
  have hdk : Tuple.sort θ (MO312858.idx n hn0 i)
      ≠ Tuple.sort θ (MO312858.idx n hn0 (i + n / 2)) :=
    fun h => MO312858.idx_ne n hn0 i (n / 2) (Nat.div_pos hn (by norm_num))
      (Nat.div_lt_self hn0 (by norm_num)) ((Tuple.sort θ).injective h)
  have hfin := hsym _ _ _ _ hdk hd1
  unfold MO312858.V at hle
  linarith
