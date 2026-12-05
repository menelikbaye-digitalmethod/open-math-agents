import OMAStatements.S_oeis_a382815
import Mathlib

open OMA.S_oeis_a382815

theorem OMA.P_succ2 (m : ℕ) : P (m + 2) = c m * P (m + 1) + P m := rfl

theorem OMA.Q_succ2 (m : ℕ) : Q (m + 2) = c m * Q (m + 1) + Q m := rfl

theorem OMA.irr (m : ℕ) : Irrational (x m) := by
  induction m with
  | zero =>
    have h : Irrational (Real.pi / ((2 : ℕ) : ℝ)) := irrational_pi.div_natCast (by norm_num)
    simpa [x] using h
  | succ m ih =>
    have h : Irrational (x m - ((⌊x m⌋ : ℤ) : ℝ)) := ih.sub_intCast _
    have h2 : Irrational (Int.fract (x m))⁻¹ := h.inv
    simpa [x] using h2

theorem OMA.one_le_x (m : ℕ) : 1 ≤ x m := by
  cases m with
  | zero =>
    show 1 ≤ Real.pi / 2
    have := Real.pi_gt_three
    linarith
  | succ m =>
    show 1 ≤ (Int.fract (x m))⁻¹
    have h0 : 0 < Int.fract (x m) := Int.fract_pos.mpr ((OMA.irr m).ne_int _)
    have h1 : Int.fract (x m) ≤ 1 := (Int.fract_lt_one _).le
    exact (one_le_inv₀ h0).mpr h1

theorem OMA.one_le_c (m : ℕ) : 1 ≤ c m := by
  have h := OMA.one_le_x m
  show 1 ≤ ⌊x m⌋₊
  exact Nat.le_floor (by simpa using h)

theorem OMA.c_cast (m : ℕ) : (c m : ℝ) = x m - Int.fract (x m) := by
  have h0 : 0 ≤ x m := le_trans zero_le_one (OMA.one_le_x m)
  have h1 : ((⌊x m⌋₊ : ℕ) : ℝ) = ((⌊x m⌋ : ℤ) : ℝ) := natCast_floor_eq_intCast_floor h0
  have h2 := Int.self_sub_floor (x m)
  show ((⌊x m⌋₊ : ℕ) : ℝ) = _
  rw [h1]
  linarith

noncomputable def OMA.D (m : ℕ) : ℝ :=
  (-1) ^ (m + 1) * ((P m : ℝ) - (Q m : ℝ) * (Real.pi / 2))

theorem OMA.D_rec (m : ℕ) : OMA.D (m + 2) = OMA.D m - c m * OMA.D (m + 1) := by
  unfold OMA.D
  rw [OMA.P_succ2, OMA.Q_succ2]
  push_cast
  ring

theorem OMA.D_inv (m : ℕ) : 0 < OMA.D (m + 1) ∧ OMA.D m = x m * OMA.D (m + 1) := by
  induction m with
  | zero =>
    constructor
    · norm_num [OMA.D, P, Q]
    · norm_num [OMA.D, P, Q, x]
  | succ m ih =>
    obtain ⟨hpos, heq⟩ := ih
    have hf : 0 < Int.fract (x m) := Int.fract_pos.mpr ((OMA.irr m).ne_int _)
    have hD2 : OMA.D (m + 2) = Int.fract (x m) * OMA.D (m + 1) := by
      rw [OMA.D_rec, heq, OMA.c_cast]
      ring
    constructor
    · rw [hD2]
      exact mul_pos hf hpos
    · rw [hD2]
      show OMA.D (m + 1) = (Int.fract (x m))⁻¹ * (Int.fract (x m) * OMA.D (m + 1))
      field_simp

theorem OMA.D_nonneg (m : ℕ) : 0 ≤ OMA.D m := by
  cases m with
  | zero =>
    have h := OMA.D_inv 0
    rw [h.2]
    exact mul_nonneg (le_trans zero_le_one (OMA.one_le_x 0)) h.1.le
  | succ m => exact (OMA.D_inv m).1.le

theorem OMA.D_le (m : ℕ) : (c m : ℝ) * OMA.D (m + 1) ≤ OMA.D m := by
  have h := OMA.D_nonneg (m + 2)
  rw [OMA.D_rec] at h
  linarith

theorem OMA.abs_eq (m a b : ℕ) :
    |((a * P m + b * P (m + 1) : ℕ) : ℝ) - ((a * Q m + b * Q (m + 1) : ℕ) : ℝ) * (Real.pi / 2)|
      = |(a : ℝ) * OMA.D m - b * OMA.D (m + 1)| := by
  have h2 : (-1 : ℝ) ^ (m + 1 + 1) = (-1) ^ (m + 1) * (-1) := pow_succ _ _
  push_cast
  unfold OMA.D
  rw [h2]
  rcases neg_one_pow_eq_or ℝ (m + 1) with h | h
  · rw [h]
    congr 1
    ring
  · rw [h, ← abs_neg]
    congr 1
    ring

def OMA.Good (p q : ℕ) : Prop :=
  ∃ m i : ℕ, 1 ≤ i ∧ i ≤ c m ∧ Odd (Q m + i * Q (m + 1)) ∧ P m + i * P (m + 1) ≤ p ∧
    |((P m + i * P (m + 1) : ℕ) : ℝ) - ((Q m + i * Q (m + 1) : ℕ) : ℝ) * (Real.pi / 2)|
      ≤ |(p : ℝ) - (q : ℝ) * (Real.pi / 2)|

theorem OMA.L1 (m a b i : ℕ) (ha : 1 ≤ a) (hi1 : 1 ≤ i) (hi2 : i ≤ c m) (hib : i ≤ b)
    (hb : b + c m ≤ i + a * c m) (hodd : Odd (Q m + i * Q (m + 1))) :
    OMA.Good (a * P m + b * P (m + 1)) (a * Q m + b * Q (m + 1)) := by
  refine ⟨m, i, hi1, hi2, hodd, ?_, ?_⟩
  · exact Nat.add_le_add (Nat.le_mul_of_pos_left _ ha) (Nat.mul_le_mul_right _ hib)
  · have e1 := OMA.abs_eq m 1 i
    have e2 := OMA.abs_eq m a b
    simp only [one_mul, Nat.cast_one] at e1
    rw [e1, e2]
    have hD := OMA.D_le m
    have hD0 := OMA.D_nonneg (m + 1)
    have hD2 := OMA.D_nonneg (m + 2)
    rw [OMA.D_rec] at hD2
    have hi2' : (i : ℝ) ≤ c m := by exact_mod_cast hi2
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b : ℝ) + c m ≤ i + a * c m := by exact_mod_cast hb
    have h1 : 0 ≤ OMA.D m - i * OMA.D (m + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi2') hD0]
    rw [abs_of_nonneg h1]
    calc OMA.D m - i * OMA.D (m + 1) ≤ a * OMA.D m - b * OMA.D (m + 1) := by
          nlinarith [mul_le_mul_of_nonneg_right hb' hD0,
            mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr ha')]
      _ ≤ |(a : ℝ) * OMA.D m - b * OMA.D (m + 1)| := le_abs_self _

theorem OMA.L2 (m a b : ℕ) (hb1 : 1 ≤ b) (hb : b + 1 ≤ a * c (m + 1))
    (hodd : Odd (Q (m + 1 + 1))) :
    OMA.Good (a * P (m + 1) + b * P (m + 1 + 1)) (a * Q (m + 1) + b * Q (m + 1 + 1)) := by
  have eP : P m + c m * P (m + 1) = 0 * P (m + 1) + 1 * P (m + 1 + 1) := by
    rw [OMA.P_succ2 m]
    ring
  have eQ : Q m + c m * Q (m + 1) = 0 * Q (m + 1) + 1 * Q (m + 1 + 1) := by
    rw [OMA.Q_succ2 m]
    ring
  refine ⟨m, c m, OMA.one_le_c m, le_rfl, ?_, ?_, ?_⟩
  · rw [eQ]
    simpa using hodd
  · rw [eP]
    have h1 : 1 * P (m + 1 + 1) ≤ b * P (m + 1 + 1) := Nat.mul_le_mul_right _ hb1
    omega
  · rw [eP, eQ, OMA.abs_eq (m + 1) 0 1, OMA.abs_eq (m + 1) a b]
    have hD := OMA.D_le (m + 1)
    have hD2 : 0 ≤ OMA.D (m + 1 + 1) := OMA.D_nonneg (m + 2)
    have hb' : (b : ℝ) + 1 ≤ a * c (m + 1) := by exact_mod_cast hb
    have h0 : |((0 : ℕ) : ℝ) * OMA.D (m + 1) - ((1 : ℕ) : ℝ) * OMA.D (m + 1 + 1)|
        = OMA.D (m + 1 + 1) := by
      rw [show ((0 : ℕ) : ℝ) * OMA.D (m + 1) - ((1 : ℕ) : ℝ) * OMA.D (m + 1 + 1)
        = -OMA.D (m + 1 + 1) by push_cast; ring, abs_neg, abs_of_nonneg hD2]
    rw [h0]
    calc OMA.D (m + 1 + 1) ≤ a * OMA.D (m + 1) - b * OMA.D (m + 1 + 1) := by
          nlinarith [mul_le_mul_of_nonneg_right hb' hD2]
      _ ≤ |(a : ℝ) * OMA.D (m + 1) - b * OMA.D (m + 1 + 1)| := le_abs_self _

theorem OMA.par1 (a A b B i : ℕ) (h : Odd (a * A + b * B)) (hB : Even B) :
    Odd (A + i * B) := by
  have h1 : Even (b * B) := hB.mul_left b
  have h2 : Even (i * B) := hB.mul_left i
  have h3 : Odd (a * A) := by
    rcases Nat.even_or_odd (a * A) with h3 | h3
    · exact absurd (h3.add h1) (Nat.not_even_iff_odd.mpr h)
    · exact h3
  have h4 : Odd A := (Nat.odd_mul.mp h3).2
  exact h4.add_even h2

theorem OMA.par2 (a A b B : ℕ) (h : Odd (a * A + b * B)) (hA : Even A) : Odd b := by
  have h1 : Even (a * A) := hA.mul_left a
  have h3 : Odd (b * B) := by
    rcases Nat.even_or_odd (b * B) with h3 | h3
    · exact absurd (h1.add h3) (Nat.not_even_iff_odd.mpr h)
    · exact h3
  exact (Nat.odd_mul.mp h3).1

theorem OMA.par3 (a A b B : ℕ) (h : Odd (a * A + b * B)) (hA : Odd A) (hB : Odd B) :
    Odd (a + b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exact absurd ((ha.mul_right A).add (hb.mul_right B)) (Nat.not_even_iff_odd.mpr h)
  · exact ha.add_odd hb
  · exact ha.add_even hb
  · exact absurd ((ha.mul hA).add_odd (hb.mul hB)) (Nat.not_even_iff_odd.mpr h)

theorem OMA.descent (n : ℕ) : ∀ m a b : ℕ, a + b ≤ n → 1 ≤ a → 1 ≤ b →
    Odd (a * Q m + b * Q (m + 1)) →
    OMA.Good (a * P m + b * P (m + 1)) (a * Q m + b * Q (m + 1)) := by
  induction n with
  | zero =>
    intro m a b h ha hb
    omega
  | succ n ih =>
    intro m a b h ha hb hodd
    have hc := OMA.one_le_c m
    have hCM : c m ≤ a * c m := Nat.le_mul_of_pos_left _ ha
    by_cases hlt : a * c m < b
    · obtain ⟨d, hd⟩ : ∃ d, b = a * c m + d + 1 := ⟨b - a * c m - 1, by omega⟩
      have eP : (d + 1) * P (m + 1) + a * P (m + 1 + 1) = a * P m + b * P (m + 1) := by
        rw [OMA.P_succ2 m, hd]
        ring
      have eQ : (d + 1) * Q (m + 1) + a * Q (m + 1 + 1) = a * Q m + b * Q (m + 1) := by
        rw [OMA.Q_succ2 m, hd]
        ring
      have key := ih (m + 1) (d + 1) a (by omega) (by omega) ha (by rw [eQ]; exact hodd)
      rw [eP, eQ] at key
      exact key
    · rw [Nat.not_lt] at hlt
      rcases Nat.even_or_odd (Q (m + 1)) with hB | hB
      · have hpar : ∀ i, Odd (Q m + i * Q (m + 1)) :=
          fun i => OMA.par1 a (Q m) b (Q (m + 1)) i hodd hB
        by_cases hbc : b ≤ c m
        · exact OMA.L1 m a b b ha hb hbc le_rfl (by omega) (hpar b)
        · exact OMA.L1 m a b (c m) ha hc le_rfl (by omega) (by omega) (hpar _)
      · rcases Nat.even_or_odd (Q m) with hA | hA
        · have hbodd : Odd b := OMA.par2 a (Q m) b (Q (m + 1)) hodd hA
          have hpar : ∀ i, Odd i → Odd (Q m + i * Q (m + 1)) :=
            fun i hi => hA.add_odd (hi.mul hB)
          by_cases hbc : b ≤ c m
          · exact OMA.L1 m a b b ha hb hbc le_rfl (by omega) (hpar b hbodd)
          · rcases Nat.even_or_odd (c m) with hC | hC
            · obtain ⟨t, ht⟩ := hC
              obtain ⟨s, hs⟩ := hbodd
              have hM : a * c m = 2 * (a * t) := by
                rw [ht]
                ring
              exact OMA.L1 m a b (c m - 1) ha (by omega) (by omega) (by omega) (by omega)
                (hpar _ ⟨t - 1, by omega⟩)
            · exact OMA.L1 m a b (c m) ha hc le_rfl (by omega) (by omega) (hpar _ hC)
        · have hab : Odd (a + b) := OMA.par3 a (Q m) b (Q (m + 1)) hodd hA hB
          have hpar : ∀ i, Even i → Odd (Q m + i * Q (m + 1)) :=
            fun i hi => hA.add_even (hi.mul_right _)
          by_cases hbc : b ≤ c m
          · rcases Nat.even_or_odd b with hbe | hbo
            · exact OMA.L1 m a b b ha hb hbc le_rfl (by omega) (hpar b hbe)
            · obtain ⟨s, hs⟩ := hbo
              obtain ⟨u, hu⟩ := hab
              have h2a : 2 ≤ a := by omega
              have h2C : 2 * c m ≤ a * c m := Nat.mul_le_mul_right _ h2a
              by_cases hb3 : 3 ≤ b
              · exact OMA.L1 m a b (b - 1) ha (by omega) (by omega) (by omega) (by omega)
                  (hpar _ ⟨s, by omega⟩)
              · have hb2 : b + 1 ≤ a * c m := by omega
                cases m with
                | zero =>
                  have hQ1 : Q (0 + 1) = 0 := rfl
                  rw [hQ1] at hB
                  exact absurd hB (by decide)
                | succ m' => exact OMA.L2 m' a b hb hb2 hB
          · rcases Nat.even_or_odd (c m) with hC | hC
            · exact OMA.L1 m a b (c m) ha hc le_rfl (by omega) (by omega) (hpar _ hC)
            · obtain ⟨t, ht⟩ := hC
              obtain ⟨u, hu⟩ := hab
              have hM : a * c m = 2 * (a * t) + a := by
                rw [ht]
                ring
              by_cases hc3 : 3 ≤ c m
              · exact OMA.L1 m a b (c m - 1) ha (by omega) (by omega) (by omega) (by omega)
                  (hpar _ ⟨t, by omega⟩)
              · have hc1 : c m = 1 := by omega
                have hM1 : a * c m = a := by rw [hc1, mul_one]
                have hb2 : b + 1 ≤ a * c m := by omega
                cases m with
                | zero =>
                  have hQ1 : Q (0 + 1) = 0 := rfl
                  rw [hQ1] at hB
                  exact absurd hB (by decide)
                | succ m' => exact OMA.L2 m' a b hb hb2 hB

theorem OMA.P_pos (m : ℕ) : 1 ≤ P (m + 1) ∧ 1 ≤ P (m + 1 + 1) := by
  induction m with
  | zero =>
    have h1 : P (0 + 1) = 1 := rfl
    have h2 : P (0 + 1 + 1) = c 0 * P (0 + 1) + P 0 := rfl
    have h3 := OMA.one_le_c 0
    rw [h2, h1]
    omega
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [OMA.P_succ2 (m + 1)]
    exact le_trans ih.1 (Nat.le_add_left _ _)

theorem OMA.abs_sin_eq (y : ℝ) (q : ℕ) (hq : Odd q) :
    |Real.sin y| = |Real.cos (y - (q : ℝ) * (Real.pi / 2))| := by
  obtain ⟨r, rfl⟩ := hq
  have e : y = (y - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)) + r * Real.pi + Real.pi / 2 := by
    push_cast
    ring
  have e2 : Real.sin y
      = Real.sin ((y - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)) + r * Real.pi + Real.pi / 2) :=
    congrArg Real.sin e
  rw [e2, Real.sin_add_pi_div_two, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

theorem OMA.cos_abs_le (u v : ℝ) (h1 : |u| ≤ |v|) (h2 : |v| ≤ Real.pi / 2) :
    |Real.cos v| ≤ |Real.cos u| := by
  have hpi := Real.pi_pos
  have hv0 : 0 ≤ Real.cos |v| :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg v]) h2
  have hle : Real.cos |v| ≤ Real.cos |u| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith) h1
  simp only [Real.cos_abs] at hv0 hle
  rw [abs_of_nonneg hv0, abs_of_nonneg (le_trans hv0 hle)]
  exact hle

theorem OMA.solution : type_of% @OMA.S_oeis_a382815.main := by
  intro k hk
  obtain ⟨hk1, hrec⟩ := hk
  have hpi := Real.pi_pos
  have hr1 : ((⌊(k : ℝ) / Real.pi⌋₊ : ℕ) : ℝ) * Real.pi ≤ k :=
    (le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hpi.le))
  have hr2 : (k : ℝ) < (((⌊(k : ℝ) / Real.pi⌋₊ : ℕ) : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one ((k : ℝ) / Real.pi))
  generalize ⌊(k : ℝ) / Real.pi⌋₊ = r at hr1 hr2
  have hg := OMA.descent ((2 * r + 1) + k) 0 (2 * r + 1) k le_rfl (by omega) hk1
    ⟨r, by simp [Q]⟩
  have e1 : (2 * r + 1) * P 0 + k * P (0 + 1) = k := by simp [P]
  have e2 : (2 * r + 1) * Q 0 + k * Q (0 + 1) = 2 * r + 1 := by simp [Q]
  rw [e1, e2] at hg
  obtain ⟨m, i, hi1, hi2, hodd, hle, habs⟩ := hg
  rcases hle.eq_or_lt with heq | hlt
  · exact ⟨m, i, hi1, hi2, heq.symm, hodd⟩
  · exfalso
    have hN1 : 1 ≤ P m + i * P (m + 1) := by
      have h := (OMA.P_pos m).1
      have h' : 1 * P (m + 1) ≤ i * P (m + 1) := Nat.mul_le_mul_right _ hi1
      omega
    have hlt' := hrec _ hN1 hlt
    have hv : |(k : ℝ) - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)| ≤ Real.pi / 2 := by
      rw [abs_le]
      push_cast
      constructor <;> nlinarith
    have hsk := OMA.abs_sin_eq (k : ℝ) (2 * r + 1) ⟨r, rfl⟩
    have hsN := OMA.abs_sin_eq ((P m + i * P (m + 1) : ℕ) : ℝ) (Q m + i * Q (m + 1)) hodd
    have hcos : |Real.sin (k : ℝ)| ≤ |Real.sin ((P m + i * P (m + 1) : ℕ) : ℝ)| := by
      rw [hsk, hsN]
      exact OMA.cos_abs_le _ _ habs hv
    have h3 : |Real.sin (k : ℝ)| ^ k ≤ |Real.sin (k : ℝ)| ^ (P m + i * P (m + 1)) :=
      pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hlt.le
    have h4 : |Real.sin (k : ℝ)| ^ (P m + i * P (m + 1))
        ≤ |Real.sin ((P m + i * P (m + 1) : ℕ) : ℝ)| ^ (P m + i * P (m + 1)) :=
      pow_le_pow_left₀ (abs_nonneg _) hcos _
    exact absurd hlt' (not_lt.mpr (le_trans h3 h4))
