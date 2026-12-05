import OMAStatements.S_mo_429432
import Mathlib

open Filter OMA.S_mo_429432

private lemma digitSum_zero (a : ℕ) : digitSum a 0 = 0 := by
  rw [digitSum]
  simp

private lemma digitSum_eq {a b : ℕ} (hb : b ≠ 0) :
    digitSum a b = a / b + digitSum b (a % b) := by
  rw [digitSum]
  simp [hb]

private lemma digitSum_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < digitSum a b := by
  rw [digitSum_eq hb.ne']
  by_cases h : b ≤ a
  · exact Nat.add_pos_left (Nat.div_pos h hb) _
  · have hmod : a % b = a := Nat.mod_eq_of_lt (by omega)
    rw [hmod, digitSum_eq ha.ne']
    exact Nat.add_pos_right _ (Nat.add_pos_left (Nat.div_pos (by omega) ha) _)

private lemma le_mul_digitSum {a b : ℕ} (hb : 0 < b) : a ≤ b * digitSum a b := by
  rw [digitSum_eq hb.ne']
  by_cases h : a % b = 0
  · have hdiv := Nat.div_add_mod a b
    rw [h, add_zero] at hdiv
    calc a = b * (a / b) := hdiv.symm
      _ ≤ b * (a / b + digitSum b (a % b)) := Nat.mul_le_mul_left b (Nat.le_add_right _ _)
  · have hpos : 0 < digitSum b (a % b) := digitSum_pos hb (Nat.pos_of_ne_zero h)
    have hmod : a % b < b := Nat.mod_lt a hb
    have hdiv := Nat.div_add_mod a b
    have h1 : b * (a / b) + b ≤ b * (a / b + digitSum b (a % b)) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b hpos) _
    omega

private lemma le_mul_digitSum_sub {b r : ℕ} (hr : 0 < r) (hrb : r < b) :
    b ≤ r * digitSum b (b - r) := by
  by_cases h : b - r ≤ r
  · exact le_trans (le_mul_digitSum (by omega)) (Nat.mul_le_mul_right _ h)
  · have hbr : 0 < b - r := by omega
    have hdiv : b / (b - r) = 1 := by
      have h1 := Nat.div_add_mod b (b - r)
      have h2 := Nat.mod_lt b hbr
      rcases Nat.lt_trichotomy (b / (b - r)) 1 with hlt | heq | hgt
      · have h0 : b / (b - r) = 0 := Nat.lt_one_iff.mp hlt
        rw [h0, mul_zero, zero_add] at h1
        omega
      · exact heq
      · have h2le : 2 ≤ b / (b - r) := hgt
        have : (b - r) * 2 ≤ (b - r) * (b / (b - r)) := Nat.mul_le_mul_left _ h2le
        omega
    have hmod : b % (b - r) = r := by
      have := Nat.div_add_mod b (b - r)
      rw [hdiv] at this
      omega
    rw [digitSum_eq hbr.ne', hdiv, hmod]
    have hle : b - r ≤ r * digitSum (b - r) r := le_mul_digitSum hr
    rw [Nat.mul_add, Nat.mul_one]
    omega

private lemma lt_mul_digitSum_of_lt {a b N : ℕ} (hN : 3 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hab : a < N * b) : b < (N * b - a) * digitSum a b := by
  set r := N * b - a
  have hr : 0 < r := by omega
  have hNb : b * (N - 1) + b = N * b := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega), mul_comm]
  rcases Nat.lt_trichotomy r b with hlt | heq | hgt
  · have hdecomp : a = b * (N - 1) + (b - r) := by omega
    have hdiv : a / b = N - 1 := by
      rw [hdecomp, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : a % b = b - r := by
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [digitSum_eq hb.ne', hdiv, hmod, Nat.mul_add]
    have hsub : b ≤ r * digitSum b (b - r) := le_mul_digitSum_sub hr hlt
    have hpos : 0 < r * (N - 1) := Nat.mul_pos hr (by omega)
    omega
  · have ha_eq : a = b * (N - 1) := by omega
    have hdiv : a / b = N - 1 := by rw [ha_eq, Nat.mul_div_cancel_left (N - 1) hb]
    have hmod : a % b = 0 := by rw [ha_eq, Nat.mul_mod_right]
    rw [digitSum_eq hb.ne', hdiv, hmod, digitSum_zero, add_zero, heq]
    have : b * 2 ≤ b * (N - 1) := Nat.mul_le_mul_left b (by omega)
    omega
  · have hpos : 1 ≤ digitSum a b := digitSum_pos ha hb
    have : r * 1 ≤ r * digitSum a b := Nat.mul_le_mul_left r hpos
    omega

private lemma step_lt_of_lt {a b N : ℕ} (hN : 3 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hlt : (a : ℝ) / b < (N : ℝ)) :
    (a : ℝ) / b + 1 / (digitSum a b : ℝ) < (N : ℝ) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hdR : (0 : ℝ) < digitSum a b := Nat.cast_pos.mpr (digitSum_pos ha hb)
  have habR : (a : ℝ) < (N : ℝ) * b := (div_lt_iff₀ hbR).mp hlt
  have hab : a < N * b := by exact_mod_cast habR
  have hmul : b < (N * b - a) * digitSum a b := lt_mul_digitSum_of_lt hN ha hb hab
  have hmulR : (b : ℝ) < ((N * b - a : ℕ) : ℝ) * (digitSum a b : ℝ) := by exact_mod_cast hmul
  rw [Nat.cast_sub (le_of_lt hab), Nat.cast_mul] at hmulR
  have hdiv : 1 / (digitSum a b : ℝ) < ((N : ℝ) * b - a) / b := by
    rw [div_lt_div_iff₀ hdR hbR]
    linarith
  have hsub : ((N : ℝ) * b - a) / b = (N : ℝ) - (a : ℝ) / b := by
    field_simp
  linarith

private lemma orbit_converges {x : ℕ → ℝ} (hx : IsOrbit x) :
    ∃ l : ℝ, Tendsto x atTop (nhds l) := by
  have hmono : Monotone x := by
    refine monotone_nat_of_le_succ fun n => ?_
    rcases hx n with ⟨a, b, ha, hb, -, hstep⟩
    rw [hstep]
    have hd : (0 : ℝ) < digitSum a b := Nat.cast_pos.mpr (digitSum_pos ha hb)
    linarith [one_div_pos.mpr hd]
  let N : ℕ := max (Nat.floor (x 0) + 1) 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have hx0 : x 0 < (N : ℝ) := by
    have h1 : x 0 < (Nat.floor (x 0) : ℝ) + 1 := Nat.lt_floor_add_one (x 0)
    have h2 : Nat.floor (x 0) + 1 ≤ N := le_max_left _ _
    have h2R : ((Nat.floor (x 0) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2
    push_cast at h2R
    linarith
  have hlt : ∀ n, x n < (N : ℝ) := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rcases hx n with ⟨a, b, ha, hb, hxn, hstep⟩
      rw [hstep, hxn]
      exact step_lt_of_lt hN3 ha hb (hxn ▸ ih)
  have hbdd : BddAbove (Set.range x) := ⟨(N : ℝ), by
    rintro _ ⟨n, rfl⟩
    exact le_of_lt (hlt n)⟩
  exact ⟨⨆ n, x n, tendsto_atTop_ciSup hmono hbdd⟩

private def syl : ℕ → ℕ
  | 0 => 3
  | n + 1 => syl n * (syl n + 1)

private lemma syl_ge (n : ℕ) : n + 3 ≤ syl n := by
  induction n with
  | zero => simp [syl]
  | succ n ih =>
    simp only [syl]
    nlinarith

private lemma digitSum_mul_sub_one {k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m) :
    digitSum (k * m - 1) m = m + k - 1 := by
  have hm0 : 0 < m := by omega
  have hdecomp : k * m - 1 = m * (k - 1) + (m - 1) := by
    have hkm : m * (k - 1) + m = k * m := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega), mul_comm]
    omega
  have hdiv1 : (k * m - 1) / m = k - 1 := by
    rw [hdecomp, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod1 : (k * m - 1) % m = m - 1 := by
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm1_pos : 0 < m - 1 := by omega
  have hdiv2 : m / (m - 1) = 1 := by
    calc m / (m - 1) = ((m - 1) * 1 + 1) / (m - 1) := by congr 1; omega
      _ = 1 := by rw [Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod2 : m % (m - 1) = 1 := by
    calc m % (m - 1) = ((m - 1) * 1 + 1) % (m - 1) := by congr 1; omega
      _ = 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hds1 : digitSum (m - 1) 1 = m - 1 := by
    rw [digitSum_eq (by omega), Nat.div_one, Nat.mod_one, digitSum_zero, add_zero]
  rw [digitSum_eq hm0.ne', hdiv1, hmod1, digitSum_eq hm1_pos.ne', hdiv2, hmod2, hds1]
  omega

private lemma exists_orbit_tendsto_nat {k : ℕ} (hk : 2 ≤ k) :
    ∃ x : ℕ → ℝ, IsOrbit x ∧ Tendsto x atTop (nhds (k : ℝ)) := by
  let m : ℕ → ℕ := fun n => (k - 1) * syl n
  let x : ℕ → ℝ := fun n => (k : ℝ) - 1 / (m n : ℝ)
  have hm_ge : ∀ n, n + 3 ≤ m n := fun n => by
    dsimp only [m]
    have h1 : 1 ≤ k - 1 := by omega
    have h2 : n + 3 ≤ syl n := syl_ge n
    have h3 : 1 * syl n ≤ (k - 1) * syl n := Nat.mul_le_mul_right (syl n) h1
    omega
  refine ⟨x, ?_, ?_⟩
  · intro n
    have hm3 : 3 ≤ m n := by have := hm_ge n; omega
    have hkm2 : 2 ≤ k * m n := by nlinarith
    refine ⟨k * m n - 1, m n, by omega, by omega, ?_, ?_⟩
    · have hmR : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [x]
      rw [Nat.cast_sub (by omega : 1 ≤ k * m n), Nat.cast_mul k (m n), Nat.cast_one]
      field_simp
    · have hds : digitSum (k * m n - 1) (m n) = (k - 1) * (syl n + 1) := by
        rw [digitSum_mul_sub_one hk hm3]
        simp only [m]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hds]
      have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsyl : (syl n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := syl_ge n; omega)
      have hsyl1 : (syl n : ℝ) + 1 ≠ 0 := by positivity
      simp only [x, m, syl]
      push_cast
      field_simp
      ring
  · have hinv : Tendsto (fun n => (1 : ℝ) / (m n : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hle : ((n : ℝ) + 1) ≤ (m n : ℝ) := by
        have h := hm_ge n
        exact_mod_cast (by omega : n + 1 ≤ m n)
      exact one_div_le_one_div_of_le (by positivity) hle
    simpa [x] using tendsto_const_nhds.sub hinv

theorem OMA.solution : type_of% @OMA.S_mo_429432.main :=
  ⟨fun _ hx => orbit_converges hx, fun _ hk => exists_orbit_tendsto_nat hk⟩
