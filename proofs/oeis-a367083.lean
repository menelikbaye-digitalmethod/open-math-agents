import OMAStatements.S_oeis_a367083
import Mathlib

namespace OMA.A367083P
open OMA.S_oeis_a367083 Filter Topology

/-! ## numerics -/

lemma log4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

lemma alpha_lo : (527:ℝ)/665 < alpha := by
  have h1 : Real.log ((4:ℝ)^527) < Real.log ((3:ℝ)^665) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (show (4:ℕ)^527 < 3^665 by rw [show 527 = 17*31 by rfl, show 665 = 35*19 by rfl, pow_mul, pow_mul]; norm_num))
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  unfold alpha
  rw [lt_div_iff₀ log4_pos]
  linarith

lemma alpha_hi : alpha < (485:ℝ)/612 := by
  have h1 : Real.log ((3:ℝ)^612) < Real.log ((4:ℝ)^485) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (show (3:ℕ)^612 < 4^485 by rw [show 612 = 36*17 by rfl, show 485 = 5*97 by rfl, pow_mul, pow_mul]; norm_num))
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  unfold alpha
  rw [div_lt_iff₀ log4_pos]
  linarith

lemma beta_lo : (127:ℝ)/612 < beta := by unfold beta; linarith [alpha_hi]
lemma beta_hi : beta < (138:ℝ)/665 := by unfold beta; linarith [alpha_lo]
lemma beta_pos : 0 < beta := by linarith [beta_lo]

lemma c_lo : (665:ℝ)/138 < c := by
  show _ < 1/beta
  calc (665:ℝ)/138 = 1/(138/665) := by norm_num
    _ < 1/beta := one_div_lt_one_div_of_lt beta_pos beta_hi

lemma c_hi : c < (612:ℝ)/127 := by
  show 1/beta < _
  calc 1/beta < 1/((127:ℝ)/612) := one_div_lt_one_div_of_lt (by norm_num) beta_lo
    _ = 612/127 := by norm_num

lemma delta_lo : (23:ℝ)/127 < delta := by unfold delta; linarith [c_hi]
lemma delta_hi : delta < (25:ℝ)/138 := by unfold delta; linarith [c_lo]
lemma delta_pos : 0 < delta := by linarith [delta_lo]

lemma id_lo : (138:ℝ)/25 < 1/delta := by
  calc (138:ℝ)/25 = 1/(25/138) := by norm_num
    _ < 1/delta := one_div_lt_one_div_of_lt delta_pos delta_hi

lemma id_hi : 1/delta < (127:ℝ)/23 := by
  calc 1/delta < 1/((23:ℝ)/127) := one_div_lt_one_div_of_lt (by norm_num) delta_lo
    _ = 127/23 := by norm_num

lemma zeta_eq : zeta = 6 - 1/delta := by unfold zeta eps; ring
lemma zeta_lo : (11:ℝ)/23 < zeta := by rw [zeta_eq]; linarith [id_hi]
lemma zeta_hi : zeta < (12:ℝ)/25 := by rw [zeta_eq]; linarith [id_lo]
lemma zeta_pos : 0 < zeta := by linarith [zeta_lo]

lemma iz_lo : (25:ℝ)/12 < 1/zeta := by
  calc (25:ℝ)/12 = 1/(12/25) := by norm_num
    _ < 1/zeta := one_div_lt_one_div_of_lt zeta_pos zeta_hi

lemma iz_hi : 1/zeta < (23:ℝ)/11 := by
  calc 1/zeta < 1/((11:ℝ)/23) := one_div_lt_one_div_of_lt (by norm_num) zeta_lo
    _ = 23/11 := by norm_num

lemma om_lo : (1:ℝ)/12 < omegaSlope := by unfold omegaSlope; linarith [iz_lo]
lemma om_hi : omegaSlope < (1:ℝ)/11 := by unfold omegaSlope; linarith [iz_hi]
lemma om_pos : 0 < omegaSlope := by linarith [om_lo]

lemma io_lo : (11:ℝ) < 1/omegaSlope := by
  calc (11:ℝ) = 1/(1/11) := by norm_num
    _ < 1/omegaSlope := one_div_lt_one_div_of_lt om_pos om_hi

lemma io_hi : 1/omegaSlope < (12:ℝ) := by
  calc 1/omegaSlope < 1/((1:ℝ)/12) := one_div_lt_one_div_of_lt (by norm_num) om_lo
    _ = 12 := by norm_num

lemma alpha_pos : 0 < alpha := by linarith [alpha_lo]
lemma alpha_lt1 : alpha < 1 := by linarith [alpha_hi]

lemma fl (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (h1 : (n:ℝ) ≤ x) (h2 : x < n + 1) : ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff hx).2 ⟨h1, h2⟩

lemma fl_alpha : ⌊alpha⌋₊ = 0 := fl _ _ alpha_pos.le (by simp; exact alpha_pos.le)
  (by simp; exact alpha_lt1)
lemma fl_c : ⌊c⌋₊ = 4 := fl _ _ (by linarith [c_lo]) (by push_cast; linarith [c_lo])
  (by push_cast; linarith [c_hi])
lemma fl_id : ⌊1/delta⌋₊ = 5 := fl _ _ (by linarith [id_lo]) (by push_cast; linarith [id_lo])
  (by push_cast; linarith [id_hi])
lemma fl_iz : ⌊1/zeta⌋₊ = 2 := fl _ _ (by linarith [iz_lo]) (by push_cast; linarith [iz_lo])
  (by push_cast; linarith [iz_hi])
lemma fl_io : ⌊1/omegaSlope⌋₊ = 11 := fl _ _ (by linarith [io_lo])
  (by push_cast; linarith [io_lo]) (by push_cast; linarith [io_hi])
lemma fl_om : ⌊omegaSlope⌋₊ = 0 := fl _ _ om_pos.le (by simp; exact om_pos.le)
  (by push_cast; linarith [om_hi])

/-! ## irrationality -/

lemma keyR (i j : ℕ) : (4:ℕ)^j ≤ 3^i ↔ (j:ℝ) * Real.log 4 ≤ i * Real.log 3 := by
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]

lemma keyR2 (i j : ℕ) : (3:ℕ)^i ≤ 4^j ↔ (i:ℝ) * Real.log 3 ≤ j * Real.log 4 := by
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]

lemma key (i j : ℕ) : (4:ℕ)^j ≤ 3^i ↔ (j:ℝ) ≤ i * alpha := by
  rw [keyR, show (i:ℝ) * alpha = i * Real.log 3 / Real.log 4 by unfold alpha; ring,
    le_div_iff₀ log4_pos]

lemma key2 (i j : ℕ) : (3:ℕ)^i ≤ 4^j ↔ (i:ℝ) * alpha ≤ j := by
  rw [keyR2, show (i:ℝ) * alpha = i * Real.log 3 / Real.log 4 by unfold alpha; ring,
    div_le_iff₀ log4_pos]

lemma ne43 {i j : ℕ} (hj : 1 ≤ j) : (4:ℕ)^j ≠ 3^i := by
  intro h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have ho : Odd (3^i) := Odd.pow (by decide)
  rw [← h, pow_succ] at ho
  exact absurd (Nat.odd_mul.1 ho).2 (by decide)

lemma alpha_irr : Irrational alpha := by
  rintro ⟨r, hr⟩
  have hd : (r.den:ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have h1 : (r.num:ℝ) = alpha * r.den := by
    rw [← hr, Rat.cast_def, div_mul_cancel₀ _ hd]
  have hdp : (0:ℝ) < r.den := Nat.cast_pos.2 r.den_pos
  have hnum : (0:ℝ) < r.num := by rw [h1]; exact mul_pos alpha_pos hdp
  have hnum' : 0 < r.num := Int.cast_pos.1 hnum
  have hp : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum'.le
  have hpR : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← hp]; rfl
  have hp1 : 1 ≤ r.num.toNat := by omega
  have e1 := (key r.den r.num.toNat).2 (by rw [hpR, h1, mul_comm])
  have e2 := (key2 r.den r.num.toNat).2 (by rw [hpR, h1, mul_comm])
  exact ne43 hp1 (le_antisymm e1 e2)

lemma irr_sub (q : ℚ) {x : ℝ} (h : Irrational x) : Irrational ((q:ℝ) - x) := by
  rintro ⟨r, hr⟩; apply h; exact ⟨q - r, by push_cast; linarith⟩

lemma irr_subr (q : ℚ) {x : ℝ} (h : Irrational x) : Irrational (x - q) := by
  rintro ⟨r, hr⟩; apply h; exact ⟨r + q, by push_cast; linarith⟩

lemma irr_inv {x : ℝ} (h : Irrational x) : Irrational (1/x) := by
  rintro ⟨r, hr⟩; apply h; exact ⟨r⁻¹, by push_cast; rw [hr]; simp⟩

lemma om_irr : Irrational omegaSlope := by
  have hb : Irrational beta := by
    have := irr_sub 1 alpha_irr
    unfold beta; push_cast at this; exact this
  have hc : Irrational c := irr_inv hb
  have hd : Irrational delta := by
    have := irr_sub 5 hc
    unfold delta; push_cast at this; exact this
  have hid : Irrational (1/delta) := irr_inv hd
  have he : Irrational eps := by
    have := irr_subr 5 hid
    unfold eps; push_cast at this; exact this
  have hz : Irrational zeta := by
    have := irr_sub 1 he
    unfold zeta; push_cast at this; exact this
  have hiz : Irrational (1/zeta) := irr_inv hz
  have := irr_subr 2 hiz
  unfold omegaSlope; push_cast at this; exact this

lemma irr_ne {x : ℝ} (hx : Irrational x) (n m : ℕ) (hn : n ≠ 0) : (n:ℝ) * x ≠ m := by
  intro h
  apply hx
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨(m:ℚ)/n, ?_⟩
  push_cast
  rw [← h]
  field_simp

/-! ## Beatty machinery -/

lemma F0 (x : ℝ) : F x 0 = 0 := by simp [F]
lemma F1 (x : ℝ) : F x 1 = ⌊x⌋₊ := by simp [F]

lemma G0 (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    F x m + ⌊x⌋₊ ≤ F x (m+1) ∧ F x (m+1) ≤ F x m + ⌊x⌋₊ + 1 := by
  unfold F
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hx)
  have h2 := Nat.lt_floor_add_one ((m:ℝ)*x)
  have h3 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (m+1)) hx)
  have h4 := Nat.lt_floor_add_one (((m+1:ℕ):ℝ)*x)
  have h5 := Nat.floor_le hx
  have h6 := Nat.lt_floor_add_one x
  set p := ⌊(m:ℝ)*x⌋₊
  set q := ⌊((m+1:ℕ):ℝ)*x⌋₊
  set k := ⌊x⌋₊
  push_cast at h3 h4
  constructor
  · have : ((p + k : ℕ):ℝ) < ((q + 1 : ℕ):ℝ) := by push_cast; nlinarith
    have := Nat.cast_lt.1 this
    omega
  · have : ((q : ℕ):ℝ) < ((p + k + 2 : ℕ):ℝ) := by push_cast; nlinarith
    have := Nat.cast_lt.1 this
    omega

lemma Fmono {x : ℝ} (hx : 0 ≤ x) : Monotone (F x) := by
  intro a b h
  unfold F
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hx)

lemma Fge {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : ⌊x⌋₊ * m ≤ F x m := by
  induction m with
  | zero => simp
  | succ n ih =>
    have := (G0 x hx n).1
    rw [Nat.mul_succ]; omega

lemma Gfwd (x y : ℝ) (k : ℕ) (hx : 0 ≤ x) (hk : ⌊x⌋₊ = k) (hy : y * ((k:ℝ)+1-x) = 1)
    (m t : ℕ) (ht : F y t = m) : F x (m+1) = F x m + k ∧ t + F x m = m*(k+1) := by
  have g0 := G0 x hx m
  rw [hk] at g0
  have hxk := Nat.floor_le hx
  have hxk2 := Nat.lt_floor_add_one x
  rw [hk] at hxk hxk2
  have hg : 0 < (k:ℝ)+1-x := by linarith
  have hy0 : 0 < y := by
    by_contra hc
    push_neg at hc
    nlinarith
  unfold F at *
  have hty : 0 ≤ (t:ℝ)*y := mul_nonneg (Nat.cast_nonneg _) hy0.le
  rw [Nat.floor_eq_iff hty] at ht
  obtain ⟨ht1, ht2⟩ := ht
  have hp1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hx)
  have hp2 := Nat.lt_floor_add_one ((m:ℝ)*x)
  have hq1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (m+1)) hx)
  have hq2 := Nat.lt_floor_add_one (((m+1:ℕ):ℝ)*x)
  set p := ⌊(m:ℝ)*x⌋₊
  set q := ⌊((m+1:ℕ):ℝ)*x⌋₊
  push_cast at hq1 hq2
  have e1 : (t:ℝ) = (t:ℝ)*y*((k:ℝ)+1-x) := by rw [mul_assoc, hy, mul_one]
  have r1 : (m:ℝ)*((k:ℝ)+1-x) ≤ t := by
    rw [e1]; exact mul_le_mul_of_nonneg_right ht1 hg.le
  have r2 : (t:ℝ) < ((m:ℝ)+1)*((k:ℝ)+1-x) := by
    rw [e1]; exact mul_lt_mul_of_pos_right ht2 hg
  have c1 : m*(k+1) < t + p + 1 := by
    have : ((m*(k+1):ℕ):ℝ) < ((t + p + 1 : ℕ):ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have c2 : t + q < m*(k+1) + k + 1 := by
    have : ((t+q:ℕ):ℝ) < ((m*(k+1)+k+1 : ℕ):ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  constructor <;> omega

lemma Gbwd (x y : ℝ) (k : ℕ) (hx : 0 ≤ x) (hk : ⌊x⌋₊ = k) (hy : y * ((k:ℝ)+1-x) = 1)
    (m : ℕ) (h : F x (m+1) = F x m + k) : ∃ t, F y t = m ∧ t + F x m = m*(k+1) := by
  have hxk := Nat.floor_le hx
  have hxk2 := Nat.lt_floor_add_one x
  rw [hk] at hxk hxk2
  have hg : 0 < (k:ℝ)+1-x := by linarith
  have hy0 : 0 < y := by
    by_contra hc
    push_neg at hc
    nlinarith
  unfold F at *
  have hp1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hx)
  have hp2 := Nat.lt_floor_add_one ((m:ℝ)*x)
  have hq1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (m+1)) hx)
  have hq2 := Nat.lt_floor_add_one (((m+1:ℕ):ℝ)*x)
  set p := ⌊(m:ℝ)*x⌋₊
  set q := ⌊((m+1:ℕ):ℝ)*x⌋₊
  push_cast at hq1 hq2
  have hqR : (q:ℝ) = p + k := by exact_mod_cast h
  have hpm : p ≤ m*(k+1) := by
    have : (p:ℝ) ≤ ((m*(k+1):ℕ):ℝ) := by
      push_cast
      have : (m:ℝ)*x ≤ m*(k+1) := mul_le_mul_of_nonneg_left hxk2.le (Nat.cast_nonneg m)
      linarith
    exact_mod_cast this
  refine ⟨m*(k+1) - p, ?_, by omega⟩
  have ht : ((m*(k+1) - p : ℕ):ℝ) = (m:ℝ)*(k+1) - p := by
    rw [Nat.cast_sub hpm]; push_cast; ring
  rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hy0.le), ht]
  constructor
  · have hh : (m:ℝ) * ((k:ℝ)+1-x) ≤ m*(k+1) - p := by nlinarith
    calc (m:ℝ) = m*(y*((k:ℝ)+1-x)) := by rw [hy, mul_one]
      _ = (m*((k:ℝ)+1-x))*y := by ring
      _ ≤ (m*(k+1) - p)*y := mul_le_mul_of_nonneg_right hh hy0.le
  · have hh : (m:ℝ)*(k+1) - p < ((m:ℝ)+1)*((k:ℝ)+1-x) := by nlinarith
    calc ((m:ℝ)*(k+1) - p)*y < (((m:ℝ)+1)*((k:ℝ)+1-x))*y := mul_lt_mul_of_pos_right hh hy0
      _ = ((m:ℝ)+1)*(y*((k:ℝ)+1-x)) := by ring
      _ = (m:ℝ)+1 := by rw [hy, mul_one]

/-! ## counting and limits -/

lemma cv_succ (w : ℕ → ℕ) (v n : ℕ) :
    countValue w v (n+1) = countValue w v n + if w n = v then 1 else 0 := by
  unfold countValue
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

lemma CI1 (B : ℕ → ℕ) (k : ℕ) (hB : ∀ i, B i + k ≤ B (i+1) ∧ B (i+1) ≤ B i + k + 1)
    (w : ℕ → ℕ) (v : ℕ) (hw : ∀ i, w i = v ↔ B (i+1) = B i + k) (n : ℕ) :
    countValue w v n + B n = (k+1)*n + B 0 := by
  induction n with
  | zero => simp [countValue]
  | succ n ih =>
    rw [cv_succ]
    have e : (k+1)*(n+1) = (k+1)*n + k + 1 := by ring
    have := hB n
    by_cases h : w n = v
    · have := (hw n).1 h; simp only [h, if_true]; omega
    · have := mt (hw n).2 h; simp only [h, if_false]; omega

lemma CI2 (B : ℕ → ℕ) (k : ℕ) (hB : ∀ i, B i + k ≤ B (i+1) ∧ B (i+1) ≤ B i + k + 1)
    (w : ℕ → ℕ) (v : ℕ) (hw : ∀ i, w i = v ↔ B (i+1) = B i + k + 1) (n : ℕ) :
    countValue w v n + k*n + B 0 = B n := by
  induction n with
  | zero => simp [countValue]
  | succ n ih =>
    rw [cv_succ]
    have e : k*(n+1) = k*n + k := by ring
    have := hB n
    by_cases h : w n = v
    · have := (hw n).1 h; simp only [h, if_true]; omega
    · have := mt (hw n).2 h; simp only [h, if_false]; omega

lemma Lsq (f : ℕ → ℝ) (r K : ℝ) (h : ∀ n, |f n - r*n| ≤ K) :
    Tendsto (fun n:ℕ => f n / n) atTop (nhds r) := by
  have h1 : Tendsto (fun n : ℕ => r + (f n - r*n)/n) atTop (nhds (r+0)) := by
    apply tendsto_const_nhds.add
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards with n
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    gcongr
    exact h n
  rw [add_zero] at h1
  apply h1.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [sub_div, mul_div_assoc, div_self hn']; ring

lemma Fbound (x : ℝ) (hx : 0 ≤ x) (s n : ℕ) : |(F x (n+s) : ℝ) - x*n| ≤ s*x+1 := by
  unfold F
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (n+s)) hx)
  have h2 := Nat.lt_floor_add_one (((n+s:ℕ):ℝ)*x)
  push_cast at h1 h2 ⊢
  have h3 : (0:ℝ) ≤ s*x := mul_nonneg (Nat.cast_nonneg s) hx
  rw [abs_le]; constructor <;> nlinarith

lemma FL (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : ⌊x⌋₊ = k) (s : ℕ) (w : ℕ → ℕ) (v1 v2 : ℕ)
    (hw1 : ∀ i, w i = v1 ↔ F x (i+1+s) = F x (i+s) + k)
    (hw2 : ∀ i, w i = v2 ↔ F x (i+1+s) = F x (i+s) + k + 1) :
    frequency w v1 ((k:ℝ)+1-x) ∧ frequency w v2 (x - k) := by
  have hB : ∀ i, F x (i+s) + k ≤ F x (i+1+s) ∧ F x (i+1+s) ≤ F x (i+s) + k + 1 := by
    intro i
    have := G0 x hx (i+s)
    rw [hk, show i+s+1 = i+1+s by omega] at this
    exact this
  constructor
  · unfold frequency
    apply Lsq _ _ (s*x+1 + F x (0+s))
    intro n
    have h1 := CI1 (fun i => F x (i+s)) k hB w v1 hw1 n
    have h2 : (countValue w v1 n : ℝ) + F x (n+s) = ((k:ℝ)+1)*n + F x (0+s) := by
      exact_mod_cast h1
    have h3 := abs_le.1 (Fbound x hx s n)
    have h4 : (0:ℝ) ≤ F x (0+s) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> nlinarith
  · unfold frequency
    apply Lsq _ _ (s*x+1 + F x (0+s))
    intro n
    have h1 := CI2 (fun i => F x (i+s)) k hB w v2 hw2 n
    have h2 : (countValue w v2 n : ℝ) + k*n + F x (0+s) = F x (n+s) := by
      exact_mod_cast h1
    have h3 := abs_le.1 (Fbound x hx s n)
    have h4 : (0:ℝ) ≤ F x (0+s) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> nlinarith

/-! ## powers -/

lemma lt43 {i j : ℕ} (hj : 1 ≤ j) : (4:ℕ)^j < 3^i ↔ j ≤ F alpha i := by
  rw [show (4:ℕ)^j < 3^i ↔ (4:ℕ)^j ≤ 3^i from
    ⟨le_of_lt, fun h => lt_of_le_of_ne h (ne43 hj)⟩, key, F,
    Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) alpha_pos.le)]

lemma idx (i : ℕ) : (earlier (3^i)).card = i + F alpha i := by
  have hset : earlier (3^i) = (Finset.range i).image (fun a => 3^a) ∪
      (Finset.Icc 1 (F alpha i)).image (fun j => 4^j) := by
    ext v
    simp only [earlier, Finset.mem_filter, Finset.mem_range, inMerge, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hv, ⟨a, rfl⟩ | ⟨j, rfl⟩⟩
      · left
        refine ⟨a, ?_, rfl⟩
        by_contra hc
        push_neg at hc
        have := Nat.pow_le_pow_right (by norm_num : 3 > 0) hc
        omega
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · left
          refine ⟨0, ?_, by simp⟩
          rcases Nat.eq_zero_or_pos i with rfl | h
          · simp at hv
          · exact h
        · right; exact ⟨j, ⟨hj, (lt43 hj).1 hv⟩, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact ⟨Nat.pow_lt_pow_right (by norm_num) ha, Or.inl ⟨a, rfl⟩⟩
      · exact ⟨(lt43 hj1).2 hj2, Or.inr ⟨j, rfl⟩⟩
  have hd : Disjoint ((Finset.range i).image (fun a => 3^a))
      ((Finset.Icc 1 (F alpha i)).image (fun j => 4^j)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hv hv'
    obtain ⟨a, _, rfl⟩ := hv
    obtain ⟨j, ⟨hj, _⟩, hj'⟩ := hv'
    exact ne43 hj hj'
  rw [hset, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (Nat.pow_right_injective (le_refl 2) |>.comp
      (fun a b h => h) |> fun _ => Nat.pow_right_injective (by norm_num)),
    Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num)),
    Finset.card_range, Nat.card_Icc]
  omega

lemma oddAt_iff (k : ℕ) : oddAt k ↔ ∃ i, i + F alpha i = k := by
  constructor
  · rintro ⟨v, hv, hc, hodd⟩
    rcases hv with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨i, by rw [← idx i]; exact hc⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · have := idx 0
        rw [pow_zero] at this hc
        exact ⟨0, by omega⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ] at hodd
        exact absurd (Nat.odd_mul.1 hodd).2 (by decide)
  · rintro ⟨i, h⟩
    exact ⟨3^i, Or.inl ⟨i, rfl⟩, by rw [idx]; exact h, Odd.pow (by decide)⟩

/-! ## the layers -/

lemma hy_lemma (z w : ℝ) (hz : z ≠ 0) (h : w = z) : 1/z * w = 1 := by
  rw [h]; field_simp

lemma c_nn : 0 ≤ c := by linarith [c_lo]
lemma id_nn : 0 ≤ 1/delta := by linarith [id_lo]
lemma iz_nn : 0 ≤ 1/zeta := by linarith [iz_lo]
lemma io_nn : 0 ≤ 1/omegaSlope := by linarith [io_lo]

lemma hy0 : c * (((0:ℕ):ℝ)+1-alpha) = 1 :=
  hy_lemma beta _ beta_pos.ne' (by unfold beta; push_cast; ring)
lemma hy1 : 1/delta * (((4:ℕ):ℝ)+1-c) = 1 :=
  hy_lemma delta _ delta_pos.ne' (by unfold delta; push_cast; ring)
lemma hy2 : 1/zeta * (((5:ℕ):ℝ)+1-1/delta) = 1 :=
  hy_lemma zeta _ zeta_pos.ne' (by rw [zeta_eq]; push_cast; ring)
lemma hy3 : 1/(12 - 1/omegaSlope) * (((11:ℕ):ℝ)+1-1/omegaSlope) = 1 :=
  hy_lemma _ _ (by linarith [io_hi]) (by push_cast; ring)

lemma hbF : hit beta = F c := rfl

lemma fourAt_eq (t : ℕ) : fourAt t = 2*t + F omegaSlope t := by
  unfold fourAt hit F
  rw [show (t:ℝ)*(1/zeta) = t*omegaSlope + ((2*t:ℕ):ℝ) by unfold omegaSlope; push_cast; ring,
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg _) om_pos.le)]
  ring

lemma fourAt_sm : StrictMono fourAt := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := (G0 omegaSlope om_pos.le n).1
  rw [fourAt_eq, fourAt_eq]; omega

lemma shortAt_sm : StrictMono shortAt := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := (G0 (1/delta) id_nn n).1
  rw [fl_id] at this
  show F (1/delta) n < F (1/delta) (n+1)
  omega

lemma runLen_iff4 (i : ℕ) : runLen i = 4 ↔ F (1/delta) (i+1) = F (1/delta) i + 5 := by
  have := G0 (1/delta) id_nn i
  rw [fl_id] at this
  show F (1/delta) (i+1) - F (1/delta) i - 1 = 4 ↔ _
  omega

lemma runLen_iff5 (i : ℕ) : runLen i = 5 ↔ F (1/delta) (i+1) = F (1/delta) i + 5 + 1 := by
  have := G0 (1/delta) id_nn i
  rw [fl_id] at this
  show F (1/delta) (i+1) - F (1/delta) i - 1 = 5 ↔ _
  omega

lemma runLen45 (i : ℕ) : runLen i = 4 ∨ runLen i = 5 := by
  have := G0 (1/delta) id_nn i
  rw [fl_id] at this
  show F (1/delta) (i+1) - F (1/delta) i - 1 = 4 ∨ F (1/delta) (i+1) - F (1/delta) i - 1 = 5
  omega

lemma runLen4_iff (i : ℕ) : runLen i = 4 ↔ ∃ j, fourAt j = i := by
  rw [runLen_iff4]
  constructor
  · intro h
    obtain ⟨t, ht, -⟩ := Gbwd (1/delta) (1/zeta) 5 id_nn fl_id hy2 i h
    exact ⟨t, ht⟩
  · rintro ⟨j, hj⟩
    exact (Gfwd (1/delta) (1/zeta) 5 id_nn fl_id hy2 i j hj).1

lemma groupLen_iff7 (i : ℕ) : groupLen i = 7 ↔ F c (i+1) = F c i + 4 := by
  have := G0 c c_nn i
  have h2 := Fge c_nn i
  rw [fl_c] at this h2
  show 2 * F c (i+1) - (i+1) - (2 * F c i - i) = 7 ↔ _
  omega

lemma groupLen_iff9 (i : ℕ) : groupLen i = 9 ↔ F c (i+1) = F c i + 4 + 1 := by
  have := G0 c c_nn i
  have h2 := Fge c_nn i
  rw [fl_c] at this h2
  show 2 * F c (i+1) - (i+1) - (2 * F c i - i) = 9 ↔ _
  omega

lemma groupLen79 (i : ℕ) : groupLen i = 7 ∨ groupLen i = 9 := by
  have := G0 c c_nn i
  have h2 := Fge c_nn i
  rw [fl_c] at this h2
  show 2 * F c (i+1) - (i+1) - (2 * F c i - i) = 7 ∨ 2 * F c (i+1) - (i+1) - (2 * F c i - i) = 9
  omega

lemma groupLen7_iff (i : ℕ) : groupLen i = 7 ↔ ∃ j, shortAt j = i := by
  rw [groupLen_iff7]
  constructor
  · intro h
    obtain ⟨t, ht, -⟩ := Gbwd c (1/delta) 4 c_nn fl_c hy1 i h
    exact ⟨t, ht⟩
  · rintro ⟨j, hj⟩
    exact (Gfwd c (1/delta) 4 c_nn fl_c hy1 i j hj).1

lemma dg_eq (j : ℕ) : doubleGap j =
    2 * (F (1/omegaSlope) (j+1+1) - F (1/omegaSlope) (j+1)) + 1 := by
  have := (G0 (1/omegaSlope) io_nn (j+1)).1
  show 2 * F (1/omegaSlope) (j+1+1) + (j+1+1) - (2 * F (1/omegaSlope) (j+1) + (j+1)) = _
  omega

lemma doubleGap_iff23 (j : ℕ) :
    doubleGap j = 23 ↔ F (1/omegaSlope) (j+1+1) = F (1/omegaSlope) (j+1) + 11 := by
  have := G0 (1/omegaSlope) io_nn (j+1)
  rw [fl_io] at this
  rw [dg_eq]; omega

lemma doubleGap_iff25 (j : ℕ) :
    doubleGap j = 25 ↔ F (1/omegaSlope) (j+1+1) = F (1/omegaSlope) (j+1) + 11 + 1 := by
  have := G0 (1/omegaSlope) io_nn (j+1)
  rw [fl_io] at this
  rw [dg_eq]; omega

lemma double_iff (i : ℕ) : runLen i = 5 ∧ runLen (i+1) = 5 ↔ ∃ j, doubleAt j = i := by
  have h4 : ∀ i, runLen i = 5 ↔ ¬ ∃ j, fourAt j = i := by
    intro i
    rw [← runLen4_iff]
    rcases runLen45 i with h | h <;> rw [h] <;> simp
  rw [h4, h4]
  have hE : ∀ t, F omegaSlope t ≤ F omegaSlope (t+1) ∧ F omegaSlope (t+1) ≤ F omegaSlope t + 1 := by
    intro t
    have := G0 omegaSlope om_pos.le t
    rw [fl_om] at this
    omega
  constructor
  · rintro ⟨hi1, hi2⟩
    have hex : ∃ u, i < fourAt u := ⟨i+1, by rw [fourAt_eq]; omega⟩
    set u := Nat.find hex with hu
    have hspec : i < fourAt u := Nat.find_spec hex
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, fourAt_eq, F0] at hspec
      omega
    obtain ⟨t, ht⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
    have hmin : ¬ i < fourAt t := Nat.find_min hex (by omega)
    rw [ht] at hspec
    have hne1 : fourAt t ≠ i := fun h => hi1 ⟨t, h⟩
    have hne2 : fourAt (t+1) ≠ i + 1 := fun h => hi2 ⟨t+1, h⟩
    rw [fourAt_eq] at hspec hmin hne1 hne2
    have := hE t
    have hEs : F omegaSlope (t+1) = F omegaSlope t + 1 := by omega
    have hi : i = 2*t + F omegaSlope t + 1 := by omega
    refine ⟨F omegaSlope t, ?_⟩
    -- hit omegaSlope (j+1) = t
    have hk : hit omegaSlope (F omegaSlope t + 1) = t := by
      show ⌊((F omegaSlope t + 1 : ℕ):ℝ) * (1/omegaSlope)⌋₊ = t
      have ha : (t:ℝ) * omegaSlope < (F omegaSlope t : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb : ((F omegaSlope t + 1 : ℕ):ℝ) ≤ ((t+1:ℕ):ℝ) * omegaSlope := by
        rw [← hEs]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) om_pos.le)
      have hb' : (((F omegaSlope t + 1 : ℕ)):ℝ) ≠ ((t+1 : ℕ):ℝ) * omegaSlope :=
        fun h => irr_ne om_irr (t+1) (F omegaSlope t + 1) (by omega) h.symm
      have hb2 : (((F omegaSlope t + 1 : ℕ)):ℝ) < ((t+1 : ℕ):ℝ) * omegaSlope :=
        lt_of_le_of_ne hb hb'
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) io_nn), mul_one_div,
        le_div_iff₀ om_pos, div_lt_iff₀ om_pos]
      push_cast at ha hb2 ⊢
      constructor <;> linarith
    show 2 * hit omegaSlope (F omegaSlope t + 1) + (F omegaSlope t + 1) = i
    rw [hk]; omega
  · rintro ⟨j, rfl⟩
    set t := hit omegaSlope (j+1) with htdef
    have hfl : (t:ℝ) ≤ ((j+1:ℕ):ℝ) * (1/omegaSlope) ∧ ((j+1:ℕ):ℝ) * (1/omegaSlope) < t + 1 := by
      rw [← Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) io_nn)]
      rfl
    rw [mul_one_div, le_div_iff₀ om_pos, div_lt_iff₀ om_pos] at hfl
    obtain ⟨hf1, hf2⟩ := hfl
    have hne : (t:ℝ) * omegaSlope ≠ ((j+1:ℕ):ℝ) := by
      rcases Nat.eq_zero_or_pos t with h0 | hp
      · rw [h0]; push_cast; intro h; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      · exact irr_ne om_irr t (j+1) (by omega)
    have hlt : (t:ℝ) * omegaSlope < ((j+1:ℕ):ℝ) := lt_of_le_of_ne hf1 hne
    have hw1 := om_hi
    have hEt : F omegaSlope t = j := by
      unfold F
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) om_pos.le)]
      push_cast at hlt hf2 ⊢
      constructor <;> nlinarith
    have hEt1 : F omegaSlope (t+1) = j + 1 := by
      unfold F
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) om_pos.le)]
      push_cast at hlt hf2 ⊢
      constructor <;> nlinarith
    have hd : doubleAt j = 2*t + j + 1 := by
      show 2 * hit omegaSlope (j+1) + (j+1) = _
      rw [← htdef]; ring
    rw [hd]
    have hsm := fourAt_sm
    have f1 := fourAt_eq t
    have f2 := fourAt_eq (t+1)
    rw [hEt] at f1
    rw [hEt1] at f2
    constructor
    · rintro ⟨u, hu⟩
      have a1 : t < u := hsm.lt_iff_lt.1 (by omega)
      have a2 : u < t + 1 := hsm.lt_iff_lt.1 (by omega)
      omega
    · rintro ⟨u, hu⟩
      have a1 : t < u := hsm.lt_iff_lt.1 (by omega)
      have a2 : u < t + 1 := hsm.lt_iff_lt.1 (by omega)
      omega

lemma oddPair_iff (k : ℕ) : oddPair k ↔ ∃ n, boundary n = k := by
  unfold oddPair
  rw [oddAt_iff, oddAt_iff]
  have hfa := fun m => G0 alpha alpha_pos.le m
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
    have hmono := Fmono alpha_pos.le
    have h1 := hfa i
    rw [fl_alpha] at h1
    by_cases hle : i' ≤ i
    · have := hmono hle; omega
    · have h2 := hmono (show i+1 ≤ i' by omega)
      have hz : F alpha (i+1) = F alpha i + 0 := by omega
      obtain ⟨t, ht, ht2⟩ := Gbwd alpha c 0 alpha_pos.le fl_alpha hy0 i hz
      refine ⟨t, ?_⟩
      show 2 * F c t - t = k
      rw [ht]; omega
  · rintro ⟨n, rfl⟩
    obtain ⟨h1, h2⟩ := Gfwd alpha c 0 alpha_pos.le fl_alpha hy0 (F c n) n rfl
    refine ⟨⟨F c n, ?_⟩, ⟨F c n + 1, ?_⟩⟩
    · show _ = 2 * F c n - n; omega
    · show _ = 2 * F c n - n + 1; omega

lemma fours_card (n : ℕ) : groupLen n = 2 * (foursInGroup n).card + 1 := by
  obtain ⟨a1, a2⟩ := Gfwd alpha c 0 alpha_pos.le fl_alpha hy0 (F c n) n rfl
  obtain ⟨b1, b2⟩ := Gfwd alpha c 0 alpha_pos.le fl_alpha hy0 (F c (n+1)) (n+1) rfl
  have g := G0 c c_nn n
  rw [fl_c] at g
  have hset : foursInGroup n = Finset.Ico (F alpha (F c n)) (F alpha (F c (n+1))) := by
    ext j
    simp only [foursInGroup, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    rw [show hit beta n = F c n from rfl, show hit beta (n+1) = F c (n+1) from rfl]
    have e1 := lt43 (i := F c (n+1)) (show 1 ≤ j+1 by omega)
    have e2 := lt43 (i := F c n) (show 1 ≤ j+1 by omega)
    have e3 : (3:ℕ)^(F c n) < 4^(j+1) ↔ ¬ (4:ℕ)^(j+1) < 3^(F c n) := by
      constructor
      · intro h h'; omega
      · intro h
        push_neg at h
        exact lt_of_le_of_ne h (ne43 (by omega)).symm
    rw [e3, e1, e2]
    omega
  rw [hset, Nat.card_Ico]
  show 2 * F c (n+1) - (n+1) - (2 * F c n - n) = _
  omega

end OMA.A367083P

open OMA.S_oeis_a367083 OMA.A367083P in
theorem OMA.solution : type_of% @OMA.S_oeis_a367083.main := by
  have fsm : StrictMono doubleAt := by
    apply strictMono_nat_of_lt_succ
    intro n
    have := (G0 (1/omegaSlope) io_nn (n+1)).1
    show 2 * F (1/omegaSlope) (n+1) + (n+1) < 2 * F (1/omegaSlope) (n+1+1) + (n+1+1)
    omega
  have hgl := FL c c_nn 4 fl_c 0 groupLen 7 9
    (fun i => by rw [groupLen_iff7]; simp only [add_zero])
    (fun i => by rw [groupLen_iff9]; simp only [add_zero])
  have hrl := FL (1/delta) id_nn 5 fl_id 0 runLen 4 5
    (fun i => by rw [runLen_iff4]; simp only [add_zero])
    (fun i => by rw [runLen_iff5]; simp only [add_zero])
  have hdl := FL (1/omegaSlope) io_nn 11 fl_io 1 doubleGap 23 25
    (fun i => by rw [doubleGap_iff23])
    (fun i => by rw [doubleGap_iff25])
  refine ⟨oddPair_iff, ?_, ?_, fours_card, groupLen79, groupLen7_iff, shortAt_sm, ?_, runLen45,
    runLen4_iff, fourAt_sm, ?_, double_iff, fsm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have := (G0 c c_nn n).1
    have h2 := Fge c_nn n
    rw [fl_c] at this h2
    show 2 * F c n - n < 2 * F c (n+1) - (n+1)
    omega
  · intro j
    have hex : ∃ i, 4^j < 3^i := ⟨2*j+1, by
      have h1 : 4^j ≤ 9^j := Nat.pow_le_pow_left (by norm_num) j
      have h2 : 3^(2*j+1) = 9^j * 3 := by rw [pow_succ, pow_mul]; norm_num
      have h3 : 0 < 9^j := by positivity
      omega⟩
    have hi : 4^j < 3^(Nat.find hex) := Nat.find_spec hex
    have h0 : Nat.find hex ≠ 0 := by
      intro h; rw [h] at hi; have : 0 < 4^j := by positivity
      simp at hi
    obtain ⟨i', hi'⟩ : ∃ i', Nat.find hex = i' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ 4^j < 3^i' := Nat.find_min hex (by omega)
    rw [hi'] at hi
    refine ⟨i'+1, hi, ?_⟩
    rw [pow_succ, pow_succ]
    omega
  · intro j i h1 h2
    rcases groupLen79 i with h | h
    · obtain ⟨j', rfl⟩ := (groupLen7_iff _).1 h
      have a1 := shortAt_sm.lt_iff_lt.1 h1
      have a2 := shortAt_sm.lt_iff_lt.1 h2
      omega
    · exact h
  · intro i h
    rcases runLen45 (i+1) with h' | h'
    · exfalso
      obtain ⟨j, hj⟩ := (runLen4_iff i).1 h
      obtain ⟨j', hj'⟩ := (runLen4_iff (i+1)).1 h'
      have a1 : j < j' := fourAt_sm.lt_iff_lt.1 (by omega)
      have a2 := fourAt_sm.monotone (show j+1 ≤ j' by omega)
      have := (G0 omegaSlope om_pos.le j).1
      rw [fourAt_eq, fourAt_eq] at a2
      rw [fourAt_eq] at hj
      rw [fourAt_eq] at hj'
      omega
    · exact h'
  · intro j
    have := G0 (1/omegaSlope) io_nn (j+1)
    rw [fl_io] at this
    rw [dg_eq]; omega
  · intro j
    rw [doubleGap_iff23]
    constructor
    · intro h
      obtain ⟨t, ht, -⟩ := Gbwd (1/omegaSlope) _ 11 io_nn fl_io hy3 (j+1) h
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact (Gfwd (1/omegaSlope) _ 11 io_nn fl_io hy3 (j+1) t ht).1
  · have hc1 : hit beta 1 = 4 := by rw [hbF, F1, fl_c]
    have hc0 : hit beta 0 = 0 := by rw [hbF, F0]
    have hd1 : shortAt 1 = 5 := by show F _ 1 = 5; rw [F1, fl_id]
    have hd2 : shortAt 2 = 11 := by
      show F _ 2 = 11
      unfold F
      apply fl _ _ (mul_nonneg (Nat.cast_nonneg _) id_nn) <;> push_cast <;> nlinarith [id_lo, id_hi]
    have hd0 : shortAt 0 = 0 := by show F _ 0 = 0; rw [F0]
    have hz0 : fourAt 0 = 0 := by rw [fourAt_eq, F0]
    have ho1 : hit omegaSlope 1 = 11 := by show F _ 1 = 11; rw [F1, fl_io]
    refine ⟨?_, ?_, hd0, ?_, ?_, hz0, ?_⟩
    · simp [boundary, hc0]
    · simp [groupLen, boundary, hc0, hc1]
    · simp [runLen, hd0, hd1]
    · show shortAt (1+1) - shortAt 1 - 1 = 5
      rw [hd2, hd1]
    · simp [doubleAt, ho1]
  · rw [show (5:ℝ) - c = ((4:ℕ):ℝ)+1-c by push_cast; ring]; exact hgl.1
  · rw [show c - (4:ℝ) = c - ((4:ℕ):ℝ) by push_cast; ring]; exact hgl.2
  · rw [show (1:ℝ) - eps = ((5:ℕ):ℝ)+1-1/delta by unfold eps; push_cast; ring]; exact hrl.1
  · rw [show eps = 1/delta - ((5:ℕ):ℝ) by unfold eps; push_cast; ring]; exact hrl.2
  · rw [show (12:ℝ) - 1/omegaSlope = ((11:ℕ):ℝ)+1-1/omegaSlope by push_cast; ring]; exact hdl.1
  · rw [show 1/omegaSlope - (11:ℝ) = 1/omegaSlope - ((11:ℕ):ℝ) by push_cast; ring]; exact hdl.2
