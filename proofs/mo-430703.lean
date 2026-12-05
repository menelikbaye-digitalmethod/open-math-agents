import OMAStatements.S_mo_430703
import Mathlib

namespace OMA.P_mo_430703

open Filter Set MeasureTheory Metric
open scoped Topology NNReal ENNReal

/-- distance to the nearest integer -/
noncomputable def phi (t : ℝ) : ℝ := |t - round t|

lemma phi_nonneg (t : ℝ) : 0 ≤ phi t := abs_nonneg _

lemma phi_le (t : ℝ) : phi t ≤ 1 / 2 := abs_sub_round t

lemma phi_le_abs (t : ℝ) (z : ℤ) : phi t ≤ |t - z| := round_le t z

lemma phi_lip (s t : ℝ) : |phi s - phi t| ≤ |s - t| := by
  have h1 : phi s ≤ |s - t| + phi t := by
    have := phi_le_abs s (round t)
    unfold phi at *
    rcases abs_cases (s - t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases (t - round t) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases abs_cases (s - round t) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> linarith
  have h2 : phi t ≤ |s - t| + phi s := by
    have := phi_le_abs t (round s)
    unfold phi at *
    rcases abs_cases (s - t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases (s - round s) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases abs_cases (t - round s) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> linarith
  rw [abs_le]; constructor <;> linarith

lemma phi_add_int (t : ℝ) (z : ℤ) : phi (t + z) = phi t := by
  unfold phi; rw [round_add_intCast]; push_cast; ring_nf

lemma phi_eq (w : ℝ) (z : ℤ) (h : |w - z| ≤ 1 / 2) : phi w = |w - z| := by
  apply le_antisymm (phi_le_abs w z)
  by_cases hz : round w = z
  · unfold phi; rw [hz]
  · have h1 : (1 : ℝ) ≤ |(round w : ℝ) - z| := by
      have : (1 : ℤ) ≤ |round w - z| := Int.one_le_abs (sub_ne_zero.mpr hz)
      exact_mod_cast this
    unfold phi
    rcases abs_cases (w - z) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases abs_cases (w - round w) with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rcases abs_cases ((round w : ℝ) - z) with ⟨e'', _⟩ | ⟨e'', _⟩ <;> linarith

lemma phi_cont : Continuous phi := by
  have : LipschitzWith 1 phi := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    simpa using phi_lip s t
  exact this.continuous

/-- relative half width of the removed intervals at level m -/
noncomputable def a (m : ℕ) : ℝ := 1 / (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2))

lemma a_pos (m : ℕ) : 0 < a m := by unfold a; positivity

lemma a_sum (n : ℕ) : ∑ i ∈ Finset.range n, a i = (1 / 8) * (1 - 1 / ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold a
    push_cast
    field_simp
    ring

lemma a_sum_le (n : ℕ) : ∑ i ∈ Finset.range n, a i ≤ 1 / 8 := by
  rw [a_sum]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma a_summable : Summable a :=
  summable_of_sum_range_le (fun n => (a_pos n).le) a_sum_le

lemma a_tsum : ∑' m, a m ≤ 1 / 8 :=
  Real.tsum_le_of_sum_range_le (fun n => (a_pos n).le) a_sum_le

/-- tent of height a m around the grid of mesh 2^-m -/
noncomputable def T (m : ℕ) (t : ℝ) : ℝ := max 0 (a m - phi (2 ^ m * t))

lemma T_nonneg (m : ℕ) (t : ℝ) : 0 ≤ T m t := le_max_left _ _

lemma T_le (m : ℕ) (t : ℝ) : T m t ≤ a m :=
  max_le (a_pos m).le (by linarith [phi_nonneg (2 ^ m * t)])

lemma T_cont (m : ℕ) : Continuous (T m) :=
  continuous_const.max (continuous_const.sub (phi_cont.comp (continuous_const.mul continuous_id)))

noncomputable def psi (t : ℝ) : ℝ := ∑' m, T m t

lemma T_summ (t : ℝ) : Summable (fun m => T m t) :=
  Summable.of_nonneg_of_le (fun m => T_nonneg m t) (fun m => T_le m t) a_summable

lemma psi_cont : Continuous psi := by
  apply continuous_tsum (u := a) T_cont a_summable
  intro n x
  rw [Real.norm_eq_abs, abs_of_nonneg (T_nonneg n x)]
  exact T_le n x

lemma psi_nonneg (t : ℝ) : 0 ≤ psi t := tsum_nonneg (fun m => T_nonneg m t)

lemma psi_ge (m : ℕ) (t : ℝ) : T m t ≤ psi t :=
  (T_summ t).le_tsum m (fun j _ => T_nonneg j t)

/-- the set avoiding all the removed intervals -/
def K : Set ℝ := {t | ∀ m : ℕ, a m ≤ phi (2 ^ m * t)}

lemma psi_zero {t : ℝ} (ht : t ∈ K) : psi t = 0 := by
  unfold psi
  have e : (fun m => T m t) = fun _ => 0 := by
    funext m
    exact max_eq_left (by linarith [ht m])
  rw [e]; exact tsum_zero

noncomputable def Phi (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, psi t

lemma Phi_deriv (x : ℝ) : HasDerivAt Phi (psi x) x :=
  (psi_cont.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Phi_diff : Differentiable ℝ Phi := fun x => (Phi_deriv x).differentiableAt

lemma Phi_deriv_eq : deriv Phi = psi := funext fun x => (Phi_deriv x).deriv

lemma Phi_c1 : ContDiff ℝ 1 Phi :=
  contDiff_one_iff_deriv.mpr ⟨Phi_diff, by rw [Phi_deriv_eq]; exact psi_cont⟩

lemma Phi_mono : Monotone Phi :=
  monotone_of_deriv_nonneg Phi_diff (fun x => by rw [Phi_deriv_eq]; exact psi_nonneg x)

lemma gap (x y : ℝ) (hx : x ∈ K) (hy : y ∈ K) (m : ℕ) (h : 2 * (1 / 2 : ℝ) ^ m ≤ y - x) :
    a m ^ 2 * (1 / 2) ^ m / 2 ≤ Phi y - Phi x := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hinv : (1 / 2 : ℝ) ^ m = 1 / 2 ^ m := by rw [one_div_pow]
  have ha := a_pos m
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊(2 : ℝ) ^ m * x⌋ + 1 := ⟨_, rfl⟩
  have j1 : (2 : ℝ) ^ m * x < j := by rw [hj]; push_cast; exact Int.lt_floor_add_one _
  have j2 : (j : ℝ) ≤ 2 ^ m * x + 1 := by
    rw [hj]; push_cast; linarith [Int.floor_le ((2 : ℝ) ^ m * x)]
  have hy2 : (2 : ℝ) ^ m * x + 2 ≤ 2 ^ m * y := by
    rw [hinv] at h
    have e : (2 : ℝ) ^ m * (2 * (1 / 2 ^ m)) = 2 := by field_simp
    have := mul_le_mul_of_nonneg_left h h2.le
    rw [e] at this
    linarith
  have kx := le_trans (hx m) (phi_le_abs _ j)
  rw [abs_of_neg (by linarith)] at kx
  have ky := le_trans (hy m) (phi_le_abs _ j)
  rw [abs_of_pos (by linarith)] at ky
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ((j : ℝ) - a m / 2) / 2 ^ m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((j : ℝ) + a m / 2) / 2 ^ m := ⟨_, rfl⟩
  have hpm : p * 2 ^ m = (j : ℝ) - a m / 2 := by rw [hp]; field_simp
  have hqm : q * 2 ^ m = (j : ℝ) + a m / 2 := by rw [hq]; field_simp
  have hxp : x ≤ p := by
    by_contra hc; push_neg at hc
    have := mul_lt_mul_of_pos_right hc h2
    linarith
  have hqy : q ≤ y := by
    by_contra hc; push_neg at hc
    have := mul_lt_mul_of_pos_right hc h2
    linarith
  have hpq : p ≤ q := by
    by_contra hc; push_neg at hc
    have := mul_lt_mul_of_pos_right hc h2
    linarith
  have hm := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc p q)
    Phi_diff.continuous.continuousOn Phi_diff.differentiableOn (C := a m / 2) (fun t ht => by
      rw [interior_Icc] at ht
      rw [Phi_deriv_eq]
      refine le_trans ?_ (psi_ge m t)
      have t1 := mul_lt_mul_of_pos_right ht.1 h2
      have t2 := mul_lt_mul_of_pos_right ht.2 h2
      have h1 : phi (2 ^ m * t) ≤ |2 ^ m * t - j| := phi_le_abs _ j
      have h3 : |2 ^ m * t - j| ≤ a m / 2 := by
        rw [abs_le]; constructor <;> linarith
      unfold T
      exact le_max_of_le_right (by linarith)) p (left_mem_Icc.mpr hpq) q (right_mem_Icc.mpr hpq) hpq
  have m1 := Phi_mono hxp
  have m2 := Phi_mono hqy
  have e : a m / 2 * (q - p) = a m ^ 2 * (1 / 2) ^ m / 2 := by
    rw [hinv, hp, hq]; field_simp; ring
  linarith

lemma scale (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) :
    ∃ m : ℕ, 2 * (1 / 2 : ℝ) ^ m ≤ u ∧ u < 4 * (1 / 2) ^ m := by
  have ex : ∃ m : ℕ, 2 * (1 / 2 : ℝ) ^ m ≤ u := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := u / 2) (y := (1 / 2 : ℝ)) (by positivity)
      (by norm_num)
    exact ⟨m, by linarith⟩
  classical
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
  · exfalso
    have hs := Nat.find_spec ex
    rw [h, pow_zero] at hs
    linarith
  · obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 := ⟨Nat.find ex - 1, by omega⟩
    have hmin := Nat.find_min ex (m := n) (by omega)
    push_neg at hmin
    rw [hn, pow_succ]; linarith

lemma poly_exp (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ((m : ℝ) + 2) ^ 4 * ρ ^ m ≤ B := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := ρ)
    (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨B0, hB0⟩ := ht.bddAbove_range
  have hb : ∀ n : ℕ, (n : ℝ) ^ 4 * ρ ^ n ≤ B0 := fun n => hB0 ⟨n, rfl⟩
  refine ⟨B0 / ρ ^ 2, ?_, fun m => ?_⟩
  · have := hb 0
    simp at this
    exact div_nonneg this (by positivity)
  · have := hb (m + 2)
    rw [le_div_iff₀ (by positivity)]
    push_cast at this
    calc ((m : ℝ) + 2) ^ 4 * ρ ^ m * ρ ^ 2 = ((m : ℝ) + 2) ^ 4 * ρ ^ (m + 2) := by ring
      _ ≤ B0 := this

lemma anti (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K ∩ Icc (0 : ℝ) 1, ∀ y ∈ K ∩ Icc (0 : ℝ) 1, x < y →
      y - x ≤ C * (Phi y - Phi x) ^ r := by
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (1 / 2 : ℝ) ^ r := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; exact Real.rpow_pos_of_pos (by norm_num) r
  have hβ : 1 / 2 < β := by
    have := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hr1
    rwa [Real.rpow_one, ← hβdef] at this
  obtain ⟨B, hB0, hB⟩ := poly_exp ((1 / 2) / β) (by positivity)
    (by rw [div_lt_one hβ0]; exact hβ)
  refine ⟨512 * B, by positivity, ?_⟩
  intro x hx y hy hxy
  obtain ⟨m, hm1, hm2⟩ := scale (y - x) (by linarith) (by linarith [hx.2.1, hy.2.2])
  have hg := gap x y hx.1 hy.1 m hm1
  have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP16 : (16 : ℝ) ≤ ((m : ℝ) + 2) ^ 4 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 4
    norm_num at this
    linarith
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 128 * ((m : ℝ) + 2) ^ 4 := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hPdef]; linarith
  have hP0 : 0 < P := by linarith
  have hL : (1 / 2 : ℝ) ^ m / P ≤ Phi y - Phi x := by
    refine le_trans ?_ hg
    have ha : 1 / (8 * ((m : ℝ) + 2) ^ 2) ≤ a m := by
      unfold a
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h3 : (1 / (8 * ((m : ℝ) + 2) ^ 2)) ^ 2 ≤ a m ^ 2 :=
      pow_le_pow_left₀ (by positivity) ha 2
    have e : (1 / 2 : ℝ) ^ m / P = (1 / (8 * ((m : ℝ) + 2) ^ 2)) ^ 2 * (1 / 2) ^ m / 2 := by
      rw [hPdef]; field_simp; ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_right h3 hp.le
    linarith
  have hL0 : 0 ≤ (1 / 2 : ℝ) ^ m / P := by positivity
  have hr : ((1 / 2 : ℝ) ^ m / P) ^ r ≤ (Phi y - Phi x) ^ r := Real.rpow_le_rpow hL0 hL hr0.le
  have e1 : ((1 / 2 : ℝ) ^ m) ^ r = β ^ m := by
    rw [hβdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have e2 : P ^ r ≤ P := by
    have := Real.rpow_le_rpow_of_exponent_le hP1 hr1.le
    rwa [Real.rpow_one] at this
  have hPr0 : 0 < P ^ r := Real.rpow_pos_of_pos hP0 r
  have e3 : β ^ m / P ≤ ((1 / 2 : ℝ) ^ m / P) ^ r := by
    rw [Real.div_rpow hp.le hP0.le, e1]
    exact div_le_div_of_nonneg_left (by positivity) hPr0 e2
  have hBm := hB m
  rw [div_pow] at hBm
  have hβm : (0 : ℝ) < β ^ m := by positivity
  have hBm' : ((m : ℝ) + 2) ^ 4 * (1 / 2) ^ m ≤ B * β ^ m := by
    have e : ((m : ℝ) + 2) ^ 4 * ((1 / 2) ^ m / β ^ m) = ((m : ℝ) + 2) ^ 4 * (1 / 2) ^ m / β ^ m := by
      ring
    rw [e, div_le_iff₀ hβm] at hBm
    exact hBm
  have step : 4 * (1 / 2 : ℝ) ^ m ≤ 512 * B * (β ^ m / P) := by
    have e : 512 * B * (β ^ m / P) = 4 * (B * β ^ m) / ((m : ℝ) + 2) ^ 4 := by
      rw [hPdef]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  calc y - x ≤ 4 * (1 / 2 : ℝ) ^ m := hm2.le
    _ ≤ 512 * B * (β ^ m / P) := step
    _ ≤ 512 * B * ((1 / 2 : ℝ) ^ m / P) ^ r := by gcongr
    _ ≤ 512 * B * (Phi y - Phi x) ^ r := by gcongr

/-- the bounded part of K -/
def K1 : Set ℝ := K ∩ Icc 0 1

lemma anti' (r : ℝ≥0) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ x ∈ K1, ∀ y ∈ K1, |x - y| ≤ C * |Phi x - Phi y| ^ (r : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := anti r (by exact_mod_cast hr0) (by exact_mod_cast hr1)
  refine ⟨⟨C, hC0⟩, ?_⟩
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · have := hC x hx y hy h
    have hm := Phi_mono h.le
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith), neg_sub, neg_sub]
    exact this
  · subst h
    simp only [sub_self, abs_zero]
    positivity
  · have := hC y hy x hx h
    have hm := Phi_mono h.le
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
    exact this

lemma K1_pos : volume K1 ≠ 0 := by
  intro h0
  have cov : Icc (0 : ℝ) 1 ⊆ K1 ∪ ⋃ m : ℕ, ⋃ j ∈ Finset.range (2 ^ m + 1),
      Ioo (((j : ℝ) - a m) / 2 ^ m) (((j : ℝ) + a m) / 2 ^ m) := by
    intro t ht
    by_cases hK : t ∈ K
    · left; exact ⟨hK, ht⟩
    · right
      unfold K at hK
      simp only [mem_setOf_eq, not_forall, not_le] at hK
      obtain ⟨m, hm⟩ := hK
      have h2 : (0 : ℝ) < 2 ^ m := by positivity
      unfold phi at hm
      have ha1 : a m ≤ 1 / 16 := by
        unfold a
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [abs_lt] at hm
      have t0 : 0 ≤ (2 : ℝ) ^ m * t := mul_nonneg h2.le ht.1
      have t1 : (2 : ℝ) ^ m * t ≤ 2 ^ m := by nlinarith [ht.2]
      have hj0 : (0 : ℤ) ≤ round ((2 : ℝ) ^ m * t) := by
        have : (-1 : ℝ) < (round ((2 : ℝ) ^ m * t) : ℝ) := by linarith [hm.1, hm.2]
        have : (-1 : ℤ) < round ((2 : ℝ) ^ m * t) := by exact_mod_cast this
        omega
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hj0
      rw [hj] at hm
      simp only [Int.cast_natCast] at hm
      have hjlt : (j : ℝ) < ((2 ^ m + 1 : ℕ) : ℝ) := by push_cast; linarith [hm.1, hm.2]
      have hjlt' : j < 2 ^ m + 1 := by exact_mod_cast hjlt
      simp only [mem_iUnion, mem_Ioo, Finset.mem_range]
      refine ⟨m, j, hjlt', ?_, ?_⟩
      · rw [div_lt_iff₀ h2]; linarith [hm.1, hm.2]
      · rw [lt_div_iff₀ h2]; linarith [hm.1, hm.2]
  have hm : ∀ m : ℕ, volume (⋃ j ∈ Finset.range (2 ^ m + 1),
      Ioo (((j : ℝ) - a m) / 2 ^ m) (((j : ℝ) + a m) / 2 ^ m)) ≤ ENNReal.ofReal (4 * a m) := by
    intro m
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have ha := a_pos m
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    have e : ∀ j : ℕ, ((j : ℝ) + a m) / 2 ^ m - ((j : ℝ) - a m) / 2 ^ m = 2 * a m / 2 ^ m :=
      fun j => by ring
    simp only [Real.volume_Ioo, e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ((2 ^ m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * a m / 2 ^ m)
        = ENNReal.ofReal (((2 ^ m + 1 : ℕ) : ℝ) * (2 * a m / 2 ^ m)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (4 * a m) := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e2 : ((2 : ℝ) ^ m + 1) * (2 * a m / 2 ^ m) = 2 * a m + 2 * a m / 2 ^ m := by
            field_simp
          have h1 : 2 * a m / 2 ^ m ≤ 2 * a m :=
            div_le_self (by linarith) (one_le_pow₀ (by norm_num))
          rw [e2]; linarith
  have total : volume (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 2) := by
    calc volume (Icc (0 : ℝ) 1) ≤ volume (K1 ∪ ⋃ m : ℕ, ⋃ j ∈ Finset.range (2 ^ m + 1),
          Ioo (((j : ℝ) - a m) / 2 ^ m) (((j : ℝ) + a m) / 2 ^ m)) := measure_mono cov
      _ ≤ volume K1 + volume (⋃ m : ℕ, ⋃ j ∈ Finset.range (2 ^ m + 1),
          Ioo (((j : ℝ) - a m) / 2 ^ m) (((j : ℝ) + a m) / 2 ^ m)) := measure_union_le _ _
      _ ≤ 0 + ∑' m : ℕ, ENNReal.ofReal (4 * a m) :=
          add_le_add (le_of_eq h0) (le_trans (measure_iUnion_le _) (ENNReal.tsum_le_tsum hm))
      _ = ENNReal.ofReal (∑' m : ℕ, 4 * a m) := by
          rw [zero_add, ENNReal.ofReal_tsum_of_nonneg (fun m => by have := a_pos m; linarith)
            (a_summable.mul_left 4)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left]; linarith [a_tsum]
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at total
  norm_num at total

lemma holder_of_dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (C r : ℝ≥0)
    (g : X → Y) (s : Set X)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r g s := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (g x) (g y)) ≤ ENNReal.ofReal (C * dist x y ^ (r : ℝ)) :=
        ENNReal.ofReal_le_ofReal (h x hx y hy)
    _ = ENNReal.ofReal C * ENNReal.ofReal (dist x y ^ (r : ℝ)) := ENNReal.ofReal_mul C.coe_nonneg
    _ = C * ENNReal.ofReal (dist x y) ^ (r : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

/-- the map acting by Phi on every coordinate -/
noncomputable def f (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => Phi (x i))

lemma f_c1 (d : ℕ) : ContDiff ℝ 1 (f d) := by
  rw [contDiff_euclidean]
  intro i
  exact Phi_c1.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

lemma f_crit (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i, x i ∈ K) :
    fderiv ℝ (f d) x = 0 := by
  have hdiff : DifferentiableAt ℝ (f d) x := (f_c1 d).differentiable (by norm_num) x
  apply ContinuousLinearMap.ext
  intro v
  ext i
  have h1 : HasFDerivAt (fun y => (f d y) i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp (fderiv ℝ (f d) x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp x
      hdiff.hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => Phi (y i))
      ((psi (x i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x :=
    HasDerivAt.comp_hasFDerivAt (f := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (h₂ := Phi) (h₂' := psi (x i)) x (Phi_deriv (x i))
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L v) h3
  simp only [psi_zero (hx i), zero_smul] at h4
  simpa using h4

lemma upper (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg : ContDiff ℝ 1 g) : dimH (g '' {x | fderiv ℝ g x = 0}) ≤ d := by
  calc dimH (g '' {x | fderiv ℝ g x = 0}) ≤ dimH {x | fderiv ℝ g x = 0} :=
        hg.contDiffOn.dimH_image_le convex_univ (subset_univ _)
    _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin d))) := dimH_mono (subset_univ _)
    _ = d := by rw [Real.dimH_univ_eq_finrank]; simp

lemma lower_r (d : ℕ) (r : ℝ≥0) (hr0 : 0 < r) (hr1 : r < 1) :
    (d : ℝ≥0∞) ≤ dimH (f d '' {x | fderiv ℝ (f d) x = 0}) / r := by
  obtain ⟨C, hC⟩ := anti' r hr0 hr1
  obtain ⟨S, hS⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin d)), S = {x | ∀ i, x i ∈ K1} := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ),
      g = fun u i => Function.invFunOn Phi K1 (u i) := ⟨_, rfl⟩
  have hSA : S ⊆ {x | fderiv ℝ (f d) x = 0} := by
    intro x hx
    rw [hS] at hx
    exact f_crit d x (fun i => (hx i).1)
  have gmem : ∀ x ∈ S, ∀ i, g (f d x) i ∈ K1 ∧ Phi (g (f d x) i) = Phi (x i) := by
    intro x hx i
    rw [hS] at hx
    rw [hg]
    exact ⟨Function.invFunOn_mem ⟨x i, hx i, rfl⟩, Function.invFunOn_eq ⟨x i, hx i, rfl⟩⟩
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hhol : HolderOnWith C r g (f d '' S) := by
    apply holder_of_dist
    rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩
    rw [dist_pi_le_iff (by positivity)]
    intro i
    obtain ⟨m1, e1⟩ := gmem x hx i
    obtain ⟨m2, e2⟩ := gmem y hy i
    have h1 := hC _ m1 _ m2
    rw [e1, e2] at h1
    rw [Real.dist_eq]
    refine le_trans h1 ?_
    have h2 : |Phi (x i) - Phi (y i)| ≤ dist (f d x) (f d y) := by
      rw [dist_eq_norm]
      have := PiLp.norm_apply_le (f d x - f d y) i
      simpa [f, Real.norm_eq_abs] using this
    gcongr
  have himg : Set.pi univ (fun _ : Fin d => K1) ⊆ g '' (f d '' S) := by
    intro w hw
    have hw' : ∀ i, w i ∈ K1 := fun i => hw i (mem_univ i)
    have hxS : (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) ∈ S := by rw [hS]; exact hw'
    refine ⟨f d (WithLp.toLp 2 w), ⟨_, hxS, rfl⟩, ?_⟩
    funext i
    obtain ⟨m1, e1⟩ := gmem _ hxS i
    have h1 := hC _ m1 _ (hw' i)
    have e1' : Phi (g (f d (WithLp.toLp 2 w)) i) = Phi (w i) := e1
    rw [e1', sub_self, abs_zero, Real.zero_rpow hr0'.ne', mul_zero] at h1
    have := abs_nonneg (g (f d (WithLp.toLp 2 w)) i - w i)
    have h0 : |g (f d (WithLp.toLp 2 w)) i - w i| = 0 := le_antisymm h1 this
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  have hvol : μH[((d : ℝ≥0) : ℝ)] (Set.pi univ (fun _ : Fin d => K1)) ≠ 0 := by
    have e : ((d : ℝ≥0) : ℝ) = (Fintype.card (Fin d) : ℝ) := by simp
    rw [e, hausdorffMeasure_pi_real, volume_pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => K1_pos)
  have hd1 : ((d : ℝ≥0) : ℝ≥0∞) ≤ dimH (Set.pi univ (fun _ : Fin d => K1)) :=
    le_dimH_of_hausdorffMeasure_ne_zero hvol
  calc (d : ℝ≥0∞) = ((d : ℝ≥0) : ℝ≥0∞) := by simp
    _ ≤ dimH (Set.pi univ (fun _ : Fin d => K1)) := hd1
    _ ≤ dimH (g '' (f d '' S)) := dimH_mono himg
    _ ≤ dimH (f d '' S) / r := hhol.dimH_image_le hr0
    _ ≤ dimH (f d '' {x | fderiv ℝ (f d) x = 0}) / r :=
        ENNReal.div_le_div_right (dimH_mono (image_mono hSA)) _

lemma lower (d : ℕ) : (d : ℝ≥0∞) ≤ dimH (f d '' {x | fderiv ℝ (f d) x = 0}) := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro q hq
  by_cases hq0 : q = 0
  · rw [hq0]; simp
  have hqd : q < (d : ℝ≥0) := by exact_mod_cast hq
  have hd0 : (0 : ℝ≥0) < (d : ℝ≥0) := lt_of_le_of_lt (by positivity : (0 : ℝ≥0) ≤ q) hqd
  have hr0 : 0 < q / (d : ℝ≥0) := div_pos (pos_iff_ne_zero.mpr hq0) hd0
  have hr1 : q / (d : ℝ≥0) < 1 := (div_lt_one hd0).mpr hqd
  have h := lower_r d (q / (d : ℝ≥0)) hr0 hr1
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hr0.ne')) (Or.inl ENNReal.coe_ne_top)]
    at h
  have e : (d : ℝ≥0) * (q / (d : ℝ≥0)) = q := by field_simp
  calc (q : ℝ≥0∞) = (((d : ℝ≥0) * (q / (d : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by rw [e]
    _ = (d : ℝ≥0∞) * ((q / (d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]; simp
    _ ≤ _ := h

lemma c2part (d : ℕ) (hd : 0 < d) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg : ContDiff ℝ 2 g) : dimH (g '' {x | fderiv ℝ g x = 0}) ≠ d := by
  intro hdim
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have key : dimH (g '' {x | fderiv ℝ g x = 0}) ≤ dimH {x | fderiv ℝ g x = 0} / (2 : ℝ≥0) := by
    apply dimH_image_le_of_locally_holder_on (by norm_num)
    intro x hx
    obtain ⟨Kc, t, ht, hK⟩ := hg'.contDiffAt.exists_lipschitzOnWith (x := x)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨Kc, {x | fderiv ℝ g x = 0} ∩ ball x ε,
      inter_mem_nhdsWithin _ (ball_mem_nhds x hε), ?_⟩
    apply holder_of_dist
    intro y hy z hz
    have hconv : Convex ℝ (ball x ε ∩ closedBall y (dist z y)) :=
      (convex_ball x ε).inter (convex_closedBall y _)
    have hb : ∀ w ∈ ball x ε ∩ closedBall y (dist z y), ‖fderiv ℝ g w‖ ≤ Kc * dist z y := by
      intro w hw
      have h1 := hK.dist_le_mul w (hball hw.1) y (hball hy.2)
      have hy0 : fderiv ℝ g y = 0 := hy.1
      rw [hy0, dist_zero_right] at h1
      refine le_trans h1 ?_
      exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hw.2) Kc.coe_nonneg
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hg1.differentiable (by norm_num)) w) hb
      (⟨hy.2, mem_closedBall.mpr (by rw [dist_self]; exact dist_nonneg)⟩)
      (⟨hz.2, mem_closedBall.mpr le_rfl⟩)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    refine le_trans hmv ?_
    have e : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast, ← dist_eq_norm, dist_comm y z]
    apply le_of_eq; ring
  have hA : dimH {x | fderiv ℝ g x = 0} ≤ d := by
    calc dimH {x | fderiv ℝ g x = 0} ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin d))) :=
          dimH_mono (subset_univ _)
      _ = d := by rw [Real.dimH_univ_eq_finrank]; simp
  have h2 : (d : ℝ≥0∞) ≤ (d : ℝ≥0∞) / (2 : ℝ≥0) := by
    calc (d : ℝ≥0∞) = dimH (g '' {x | fderiv ℝ g x = 0}) := hdim.symm
      _ ≤ dimH {x | fderiv ℝ g x = 0} / (2 : ℝ≥0) := key
      _ ≤ (d : ℝ≥0∞) / (2 : ℝ≥0) := ENNReal.div_le_div_right hA _
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.coe_ne_top)] at h2
  have h3 : ((d * 2 : ℕ) : ℝ≥0∞) ≤ ((d : ℕ) : ℝ≥0∞) := by
    push_cast
    simpa using h2
  have h4 : d * 2 ≤ d := by exact_mod_cast h3
  omega

end OMA.P_mo_430703

open OMA.P_mo_430703 in
theorem OMA.solution : type_of% @OMA.S_mo_430703.main := by
  intro d
  constructor
  · exact ⟨f d, f_c1 d, le_antisymm (upper d (f d) (f_c1 d)) (lower d)⟩
  · rintro hd ⟨g, hg, hdim⟩
    exact c2part d hd g hg hdim
