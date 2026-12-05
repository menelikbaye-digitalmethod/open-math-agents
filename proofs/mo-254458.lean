import OMAStatements.S_mo_254458
import Mathlib

namespace OMA.P254458

/-- The norm form. -/
def N (a b c : ℤ) : ℤ := a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c

/-- Descent: the norm form vanishes only at zero. -/
lemma N_eq_zero : ∀ (m : ℕ) (a b c : ℤ), a.natAbs + b.natAbs + c.natAbs ≤ m →
    N a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro m
  induction m with
  | zero => intro a b c h _; omega
  | succ m ih =>
    intro a b c hm h
    unfold N at h
    have ha : Even a := by
      have : Even (a ^ 3) := ⟨-b ^ 3 - 2 * c ^ 3 + 3 * a * b * c, by linarith⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨a', rfl⟩ := ha
    have hb : Even b := by
      have : Even (b ^ 3) := ⟨-2 * a' ^ 3 - c ^ 3 + 3 * a' * b * c, by linarith⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨b', rfl⟩ := hb
    have hc : Even c := by
      have : Even (c ^ 3) := ⟨-a' ^ 3 - 2 * b' ^ 3 + 3 * a' * b' * c, by linarith⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨c', rfl⟩ := hc
    by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h0; simp
    · have := ih a' b' c' (by omega) (by unfold N; linarith)
      exact absurd this h0

/-- A real t with t^3 = 2, t > 0. -/
structure Cbrt (t : ℝ) : Prop where
  pos : 0 < t
  cube : t ^ 3 = 2

lemma Cbrt.one_lt {t : ℝ} (h : Cbrt t) : 1 < t := by
  by_contra hc
  have h1 : t ≤ 1 := not_lt.mp hc
  have := h.pos; have := h.cube
  nlinarith [mul_nonneg h.pos.le h.pos.le, pow_le_one₀ h.pos.le h1 (n := 3)]

lemma Cbrt.lt {t : ℝ} (h : Cbrt t) : t < 1.3 := by
  by_contra hc
  have h1 : (1.3 : ℝ) ≤ t := not_lt.mp hc
  have h2 : (1.3 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  rw [h.cube] at h2; norm_num at h2

/-- The norm factorization over the reals. -/
lemma N_real {t : ℝ} (h : Cbrt t) (a b c : ℤ) :
    ((N a b c : ℤ) : ℝ) = (a + b * t + c * t ^ 2) *
      (((a - b * t) ^ 2 + (b * t - c * t ^ 2) ^ 2 + (c * t ^ 2 - a) ^ 2) / 2) := by
  have h3 := h.cube
  unfold N; push_cast
  linear_combination (-(b:ℝ) ^ 3 - (c:ℝ) ^ 3 * t ^ 3 - 2 * c ^ 3 + 3 * a * b * c) * h3

lemma inj {t : ℝ} (h : Cbrt t) (a b c : ℤ) (h0 : (a : ℝ) + b * t + c * t ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have := N_real h a b c
  rw [h0, zero_mul] at this
  exact N_eq_zero _ a b c le_rfl (by exact_mod_cast this)

lemma mul_N (a b c d e f : ℤ) :
    N (a * d + 2 * b * f + 2 * c * e) (a * e + b * d + 2 * c * f) (a * f + b * e + c * d) =
      N a b c * N d e f := by
  unfold N; ring

lemma mul_phi {t : ℝ} (h : Cbrt t) (a b c d e f : ℤ) :
    (((a * d + 2 * b * f + 2 * c * e : ℤ) : ℝ) + ((a * e + b * d + 2 * c * f : ℤ) : ℝ) * t
      + ((a * f + b * e + c * d : ℤ) : ℝ) * t ^ 2) =
      (a + b * t + c * t ^ 2) * (d + e * t + f * t ^ 2) := by
  have h3 := h.cube
  push_cast
  linear_combination (-(b:ℝ) * f - c * e - c * f * t) * h3

/-- Triples representing natural powers of a norm one element. -/
lemma pow_triple {t : ℝ} (h : Cbrt t) (d e f : ℤ) (hN : N d e f = 1) (m : ℕ) :
    ∃ p q r : ℤ, N p q r = 1 ∧ (p : ℝ) + q * t + r * t ^ 2 = (d + e * t + f * t ^ 2) ^ m := by
  induction m with
  | zero => exact ⟨1, 0, 0, by norm_num [N], by simp⟩
  | succ m ih =>
    obtain ⟨p, q, r, h1, h2⟩ := ih
    refine ⟨_, _, _, ?_, mul_phi h p q r d e f |>.trans ?_⟩
    · rw [mul_N, h1, hN, one_mul]
    · rw [h2]; exact (pow_succ _ _).symm

lemma eps_inv {t : ℝ} (h : Cbrt t) : (1 + t + t ^ 2)⁻¹ = t - 1 := by
  have h3 := h.cube
  have hp := h.pos
  have : (1 + t + t ^ 2) ≠ 0 := by positivity
  apply inv_eq_of_mul_eq_one_right
  linear_combination h3

lemma zpow_triple {t : ℝ} (h : Cbrt t) (n : ℤ) :
    ∃ p q r : ℤ, N p q r = 1 ∧ (p : ℝ) + q * t + r * t ^ 2 = (1 + t + t ^ 2) ^ n := by
  rcases n with m | m
  · obtain ⟨p, q, r, h1, h2⟩ := pow_triple h 1 1 1 (by norm_num [N]) m
    refine ⟨p, q, r, h1, ?_⟩
    rw [h2]; push_cast; simp
  · obtain ⟨p, q, r, h1, h2⟩ := pow_triple h (-1) 1 0 (by norm_num [N]) (m + 1)
    refine ⟨p, q, r, h1, ?_⟩
    rw [h2, Int.negSucc_eq, zpow_neg, ← inv_zpow, eps_inv h]
    have : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]; push_cast; ring

/-- The key size lemma: a norm one element in [1, eps) is 1. -/
lemma key {t : ℝ} (h : Cbrt t) (a b c : ℤ) (hN : N a b c = 1)
    (h1 : 1 ≤ (a : ℝ) + b * t + c * t ^ 2) (h2 : (a : ℝ) + b * t + c * t ^ 2 < 1 + t + t ^ 2) :
    a = 1 ∧ b = 0 ∧ c = 0 := by
  have ht1 := h.one_lt
  have ht2 := h.lt
  have hR := N_real h a b c
  rw [hN] at hR; push_cast at hR
  set u := (a : ℝ) + b * t + c * t ^ 2 with hu
  set x := (a : ℝ) with hx
  set y := (b : ℝ) * t with hy
  set z := (c : ℝ) * t ^ 2 with hz
  have h2' : (a : ℝ) + b * t + c * t ^ 2 < 1 + t + t ^ 2 := h2
  have hQ : ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 ≤ 1 := by
    set Q := ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 with hQd
    have hQ0 : 0 ≤ Q := by positivity
    nlinarith
  have hu4 : u < 4 := by nlinarith
  have hxx : (3 * x - u) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg ((x - y) + (z - x)), sq_nonneg (y - z)]
  have hyy : (3 * y - u) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg ((y - z) + (x - y)), sq_nonneg (z - x)]
  have hzz : (3 * z - u) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg ((z - x) + (y - z)), sq_nonneg (x - y)]
  have bx := abs_le_of_sq_le_sq' (by linarith : (3 * x - u) ^ 2 ≤ 2 ^ 2) (by norm_num)
  have bY := abs_le_of_sq_le_sq' (by linarith : (3 * y - u) ^ 2 ≤ 2 ^ 2) (by norm_num)
  have bz := abs_le_of_sq_le_sq' (by linarith : (3 * z - u) ^ 2 ≤ 2 ^ 2) (by norm_num)
  have ht2' : 1 < t ^ 2 := by nlinarith
  have ha0 : 0 ≤ a := by
    by_contra hc
    have : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
    linarith [bx.1]
  have ha1 : a ≤ 1 := by
    by_contra hc
    have : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
    linarith [bx.2]
  have hb0 : 0 ≤ b := by
    by_contra hc
    have : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
    have : y ≤ -1 := by rw [hy]; nlinarith
    linarith [bY.1]
  have hb1 : b ≤ 1 := by
    by_contra hc
    have : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
    have : 2 ≤ y := by rw [hy]; nlinarith
    linarith [bY.2]
  have hc0 : 0 ≤ c := by
    by_contra hc
    have : (c : ℝ) ≤ -1 := by exact_mod_cast (by omega : c ≤ -1)
    have : z ≤ -1 := by rw [hz]; nlinarith
    linarith [bz.1]
  have hc1 : c ≤ 1 := by
    by_contra hc
    have : (2 : ℝ) ≤ c := by exact_mod_cast (by omega : 2 ≤ c)
    have : 2 ≤ z := by rw [hz]; nlinarith
    linarith [bz.2]
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  have ec : c = 0 ∨ c = 1 := by omega
  rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ec with rfl | rfl <;>
    simp [N] at hN ⊢
  simp at h2'

lemma four_rpow {t : ℝ} (ht : t = (2 : ℝ) ^ ((1 : ℝ) / 3)) :
    Cbrt t ∧ (4 : ℝ) ^ ((1 : ℝ) / 3) = t ^ 2 := by
  have hc : Cbrt t := by
    refine ⟨by rw [ht]; positivity, ?_⟩
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨hc, ?_⟩
  have h4 : (4 : ℝ) = t ^ 2 * t ^ 2 * t ^ 2 := by
    have := hc.cube; nlinarith
  have hp := hc.pos
  have ht2 : 0 ≤ t ^ 2 := by positivity
  rw [h4, Real.mul_rpow (by positivity) ht2, Real.mul_rpow ht2 ht2,
    ← Real.rpow_add' ht2 (by norm_num), ← Real.rpow_add' ht2 (by norm_num)]
  norm_num

theorem main' : ∀ a b c : ℤ,
    a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 ↔
    ∃ n : ℤ, (a : ℝ) + b * (2 : ℝ) ^ ((1 : ℝ) / 3) + c * (4 : ℝ) ^ ((1 : ℝ) / 3) =
      (1 + (2 : ℝ) ^ ((1 : ℝ) / 3) + (4 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by
  intro a b c
  obtain ⟨h, h4⟩ := four_rpow (t := (2 : ℝ) ^ ((1 : ℝ) / 3)) rfl
  rw [h4]
  generalize (2 : ℝ) ^ ((1 : ℝ) / 3) = t at h
  have ht1 := h.one_lt
  have hε : 1 < 1 + t + t ^ 2 := by nlinarith
  constructor
  · intro hN
    have hN' : N a b c = 1 := hN
    have hR := N_real h a b c
    rw [hN'] at hR; push_cast at hR
    have hu : 0 < (a : ℝ) + b * t + c * t ^ 2 := by
      by_contra hc
      have hc' := not_lt.mp hc
      have : 0 ≤ ((a - b * t) ^ 2 + (b * t - c * t ^ 2) ^ 2 + (c * t ^ 2 - a) ^ 2) / 2 := by
        positivity
      nlinarith
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hu hε
    obtain ⟨p, q, r, hp1, hp2⟩ := zpow_triple h (-n)
    have hεn : 0 < (1 + t + t ^ 2) ^ n := zpow_pos (by linarith) n
    have hk := key h _ _ _ (by rw [mul_N, hN', hp1, one_mul] : N (a * p + 2 * b * r + 2 * c * q)
      (a * q + b * p + 2 * c * r) (a * r + b * q + c * p) = 1)
      (by
        rw [mul_phi h, hp2, zpow_neg, ← div_eq_mul_inv, le_div_iff₀ hεn]; linarith)
      (by
        rw [mul_phi h, hp2, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ hεn]
        rw [zpow_add_one₀ (by linarith), mul_comm ((1 + t + t ^ 2) ^ n)] at hn2; exact hn2)
    have hm := mul_phi h a b c p q r
    rw [hk.1, hk.2.1, hk.2.2, hp2, zpow_neg] at hm
    refine ⟨n, ?_⟩
    field_simp at hm
    push_cast at hm
    linarith
  · rintro ⟨n, hn⟩
    obtain ⟨p, q, r, hp1, hp2⟩ := zpow_triple h n
    have := inj h (a - p) (b - q) (c - r) (by push_cast; linarith)
    have ea : a = p := by omega
    have eb : b = q := by omega
    have ec : c = r := by omega
    subst ea eb ec
    exact hp1

end OMA.P254458

theorem OMA.solution : type_of% @OMA.S_mo_254458.main := OMA.P254458.main'
