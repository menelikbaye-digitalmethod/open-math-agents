import OMAStatements.S_oeis_a301483
import Mathlib

-- Problem: OEIS A301483, Barker's conjecture a(n) = 4 a(n-1) - 2 a(n-3) - a(n-4) for n > 4
-- Statement: statements/oeis-a301483.lean (declaration OMA.S_oeis_a301483.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Let c be the cube root of 2 and beta = 1/(c - 1) = c^2 + c + 1, a root of
-- x^3 = 3x^2 + 3x + 1. Let b(0..2) = 1, 3, 11 and b(n+3) = 3b(n+2) + 3b(n+1) + b(n) - 1. Put
-- g(n) = beta b(n) - b(n+1) - e with e = (c^2 + c)/6. Then g(n+2) = s g(n+1) - q g(n) with
-- s = 2 - c - c^2 and q = c - 1, and the form N(n) = g(n+1)^2 - s g(n) g(n+1) + q g(n)^2
-- satisfies N(n+1) = q N(n). Since N(n) >= (q - s^2/4) g(n)^2 and 0 < q < 1, this gives
-- |g(n)| < e for all n, so 0 < beta b(n) - b(n+1) < 2e < 1 and b(n+1) = floor(beta b(n)).
-- Thus a(n+1) = b(n), and the recurrence of b gives the claim.

namespace OMA.A301483

open OMA.S_oeis_a301483

/-- The sequence given by the conjectured recurrence, with index shifted by one. -/
def b : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 11
  | n + 3 => 3 * b (n + 2) + 3 * b (n + 1) + b n - 1

lemma b_rec (n : ℕ) : b (n + 3) = 3 * b (n + 2) + 3 * b (n + 1) + b n - 1 := rfl

/-- The distance of `β b n - b (n + 1)` from its limit `(c ^ 2 + c) / 6`, where `β = c^2 + c + 1`. -/
noncomputable def g (c : ℝ) (n : ℕ) : ℝ :=
  (c ^ 2 + c + 1) * (b n : ℝ) - (b (n + 1) : ℝ) - (c ^ 2 + c) / 6

lemma g_rec (c : ℝ) (hc : c ^ 3 = 2) (n : ℕ) :
    g c (n + 2) = (2 - c - c ^ 2) * g c (n + 1) - (c - 1) * g c n := by
  have hb : (b (n + 3) : ℝ) = 3 * (b (n + 2) : ℝ) + 3 * (b (n + 1) : ℝ) + (b n : ℝ) - 1 := by
    exact_mod_cast b_rec n
  simp only [g]
  rw [show n + 2 + 1 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring]
  linear_combination ((c + 2) * (b (n + 1) : ℝ) + (b n : ℝ) - (c + 3) / 6) * hc - hb

/-- The quadratic form that the recurrence multiplies by `c - 1`. -/
noncomputable def Nf (c : ℝ) (n : ℕ) : ℝ :=
  g c (n + 1) ^ 2 - (2 - c - c ^ 2) * g c n * g c (n + 1) + (c - 1) * g c n ^ 2

lemma Nf_succ (c : ℝ) (hc : c ^ 3 = 2) (n : ℕ) : Nf c (n + 1) = (c - 1) * Nf c n := by
  simp only [Nf]
  rw [show n + 1 + 1 = n + 2 by ring, g_rec c hc n]
  ring

lemma c_bounds (c : ℝ) (hc0 : 0 < c) (hc : c ^ 3 = 2) : 12599 / 10000 < c ∧ c < 126 / 100 := by
  constructor
  · by_contra h
    rw [not_lt] at h
    have h2 : c ^ 2 ≤ (12599 / 10000) ^ 2 := by nlinarith
    have h3 : c ^ 3 ≤ (12599 / 10000) ^ 3 := by nlinarith
    rw [hc] at h3
    norm_num at h3
  · by_contra h
    rw [not_lt] at h
    have h2 : (126 / 100 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith
    have h3 : (126 / 100 : ℝ) ^ 3 ≤ c ^ 3 := by nlinarith
    rw [hc] at h3
    norm_num at h3

lemma g_zero (c : ℝ) : g c 0 = (5 * c ^ 2 + 5 * c - 12) / 6 := by
  simp only [g, b]
  push_cast
  ring

lemma g_one (c : ℝ) : g c 1 = (17 * c ^ 2 + 17 * c - 48) / 6 := by
  simp only [g, b]
  push_cast
  ring

lemma Nf_zero (c : ℝ) (hc : c ^ 3 = 2) : Nf c 0 = 7 / 6 * c ^ 2 + 1 / 6 * c - 2 := by
  simp only [Nf]
  rw [show 0 + 1 = 1 by rfl, g_zero, g_one]
  linear_combination ((-15) + (-5 / 4) * c + (70 / 9) * c ^ 2 + (85 / 36) * c ^ 3) * hc

/-- The key estimate: `|g n| < (c ^ 2 + c) / 6` for every `n`. -/
lemma g_bound (c : ℝ) (hc0 : 0 < c) (hc : c ^ 3 = 2) (n : ℕ) :
    g c n ^ 2 < ((c ^ 2 + c) / 6) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := c_bounds c hc0 hc
  have hc2lo : (12599 / 10000 : ℝ) ^ 2 < c ^ 2 := by nlinarith
  have hc2hi : c ^ 2 < (126 / 100 : ℝ) ^ 2 := by nlinarith
  -- kappa = (c - 1) - (2 - c - c^2)^2 / 4
  have hkap : (c - 1) - (2 - c - c ^ 2) ^ 2 / 4 = 3 / 4 * c ^ 2 + 3 / 2 * c - 3 := by
    linear_combination (-(c + 2) / 4) * hc
  have hkpos : 0 < 3 / 4 * c ^ 2 + 3 / 2 * c - 3 := by nlinarith
  have hq0 : 0 < c - 1 := by linarith
  have hq1 : c - 1 < 1 := by linarith
  -- kappa * g^2 <= N
  have hsq : ∀ m, (3 / 4 * c ^ 2 + 3 / 2 * c - 3) * g c m ^ 2 ≤ Nf c m := by
    intro m
    have : Nf c m - ((c - 1) - (2 - c - c ^ 2) ^ 2 / 4) * g c m ^ 2
        = (g c (m + 1) - (2 - c - c ^ 2) * g c m / 2) ^ 2 := by
      simp only [Nf]
      ring
    rw [hkap] at this
    nlinarith [sq_nonneg (g c (m + 1) - (2 - c - c ^ 2) * g c m / 2)]
  have hN0 : ∀ m, 0 ≤ Nf c m := fun m =>
    le_trans (mul_nonneg hkpos.le (sq_nonneg _)) (hsq m)
  have hNle : ∀ m, Nf c m ≤ Nf c 0 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Nf_succ c hc m]
      nlinarith [hN0 m]
  cases n with
  | zero =>
    rw [g_zero]
    have hd : ((c ^ 2 + c) / 6) ^ 2 - ((5 * c ^ 2 + 5 * c - 12) / 6) ^ 2
        = 8 / 3 * c ^ 2 + 2 * c - 20 / 3 := by
      linear_combination ((-4 / 3) + (-2 / 3) * c) * hc
    nlinarith
  | succ m =>
    have h1 : (3 / 4 * c ^ 2 + 3 / 2 * c - 3) * g c (m + 1) ^ 2 ≤ (c - 1) * Nf c 0 := by
      refine le_trans (hsq (m + 1)) ?_
      rw [Nf_succ c hc m]
      exact mul_le_mul_of_nonneg_left (hNle m) hq0.le
    have hF : (3 / 4 * c ^ 2 + 3 / 2 * c - 3) * ((c ^ 2 + c) / 6) ^ 2
        - (c - 1) * (7 / 6 * c ^ 2 + 1 / 6 * c - 2)
        = 13 / 12 * c ^ 2 + 53 / 24 * c - 9 / 2 := by
      linear_combination ((-5 / 4) + (1 / 48) * c + (1 / 12) * c ^ 2 + (1 / 48) * c ^ 3) * hc
    have hFpos : 0 < 13 / 12 * c ^ 2 + 53 / 24 * c - 9 / 2 := by nlinarith
    rw [Nf_zero c hc] at h1
    have h2 : (3 / 4 * c ^ 2 + 3 / 2 * c - 3) * g c (m + 1) ^ 2
        < (3 / 4 * c ^ 2 + 3 / 2 * c - 3) * ((c ^ 2 + c) / 6) ^ 2 := by linarith
    exact lt_of_mul_lt_mul_left h2 hkpos.le

/-- The sequence `b` satisfies the floor recurrence. -/
lemma floor_b (c : ℝ) (hc0 : 0 < c) (hc : c ^ 3 = 2) (n : ℕ) :
    ⌊(b n : ℝ) / (c - 1)⌋ = b (n + 1) := by
  obtain ⟨hlo, hhi⟩ := c_bounds c hc0 hc
  have hinv : (b n : ℝ) / (c - 1) = (c ^ 2 + c + 1) * (b n : ℝ) := by
    have hne : c - 1 ≠ 0 := by linarith
    rw [div_eq_iff hne]
    linear_combination (-(b n : ℝ)) * hc
  rw [hinv, Int.floor_eq_iff]
  have hg := g_bound c hc0 hc n
  have hepos : 0 < (c ^ 2 + c) / 6 := by positivity
  have habs : |g c n| < |(c ^ 2 + c) / 6| := sq_lt_sq.mp hg
  rw [abs_of_pos hepos, abs_lt] at habs
  have hehalf : (c ^ 2 + c) / 6 < 1 / 2 := by nlinarith
  have hgdef : g c n = (c ^ 2 + c + 1) * (b n : ℝ) - (b (n + 1) : ℝ) - (c ^ 2 + c) / 6 := rfl
  constructor <;> linarith [habs.1, habs.2]

lemma cube_root :
    0 < (2 : ℝ) ^ ((1 : ℝ) / 3) ∧ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma a_eq_b (n : ℕ) : a (n + 1) = b n := by
  obtain ⟨hc0, hc⟩ := cube_root
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : a (n + 1 + 1) = ⌊(a (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋ := rfl
    rw [h, ih]
    exact floor_b _ hc0 hc n

theorem result (n : ℕ) (hn : 4 < n) : a n = 4 * a (n - 1) - 2 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show 4 + m + 1 = (m + 4) + 1 by ring, show (m + 4) + 1 - 1 = (m + 3) + 1 by omega,
    show (m + 4) + 1 - 3 = (m + 1) + 1 by omega, show (m + 4) + 1 - 4 = m + 1 by omega,
    a_eq_b, a_eq_b, a_eq_b, a_eq_b]
  have h1 := b_rec (m + 1)
  have h2 := b_rec m
  rw [show m + 1 + 3 = m + 4 by ring, show m + 1 + 2 = m + 3 by ring,
    show m + 1 + 1 = m + 2 by ring] at h1
  omega

lemma a_vals : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 11 ∧ a 4 = 42 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 by rfl, a_eq_b]
    rfl
  · rw [show (3 : ℕ) = 2 + 1 by rfl, a_eq_b]
    rfl
  · rw [show (4 : ℕ) = 3 + 1 by rfl, a_eq_b]
    rfl

open PowerSeries in
theorem gf : ((1 - X) * (1 - 3 * X - 3 * X ^ 2 - X ^ 3) * PowerSeries.mk a =
      (X * (1 - X - X ^ 2) : PowerSeries ℤ)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a_vals
  have hD : ((1 - X) * (1 - 3 * X - 3 * X ^ 2 - X ^ 3) : PowerSeries ℤ)
      = 1 - X ^ 1 - X ^ 1 - X ^ 1 - X ^ 1 + X ^ 3 + X ^ 3 + X ^ 4 := by ring
  have hR : (X * (1 - X - X ^ 2) : PowerSeries ℤ) = X ^ 1 - X ^ 2 - X ^ 3 := by ring
  rw [hD, hR]
  ext n
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | m
  · simp [h0]
  · simp [h0, h1]
  · simp [h1, h2]
  · simp [h0, h2, h3]
  · simp [h0, h1, h3, h4]
  · have h := result (m + 5) (by omega)
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    rw [e1, e3, e4] at h
    have c1 : (1 : ℕ) ≤ m + 5 := by omega
    have c3 : (3 : ℕ) ≤ m + 5 := by omega
    have c4 : (4 : ℕ) ≤ m + 5 := by omega
    have n1 : ¬ (m + 5 = 1) := by omega
    have n2 : ¬ (m + 5 = 2) := by omega
    have n3 : ¬ (m + 5 = 3) := by omega
    simp only [show m + 1 + 1 + 1 + 1 + 1 = m + 5 by ring, if_pos c1, if_pos c3, if_pos c4,
      if_neg n1, if_neg n2, if_neg n3, e1, e3, e4]
    linarith

end OMA.A301483

theorem OMA.solution : type_of% @OMA.S_oeis_a301483.main :=
  ⟨OMA.A301483.gf, fun n hn => OMA.A301483.result n hn⟩
