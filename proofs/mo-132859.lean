import OMAStatements.S_mo_132859
import Mathlib

namespace OMA.P132859

lemma pos_root (a b c x : ℝ) (ha : 0 < a) (hc : c < a) (hb : -(a + c) < b)
    (hx : a * x ^ 2 + b * x + c = 0) (h1 : 1 ≤ x) : False := by
  have e1 : b * x > -(a + c) * x := by nlinarith
  have e2 : 0 ≤ a * x - c := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1) e2]

lemma real_root (a b c x : ℝ) (ha : 0 < a) (hc : |c| < a) (hb : |b| < a + c)
    (hx : a * x ^ 2 + b * x + c = 0) : |x| < 1 := by
  rw [abs_lt] at hc hb
  by_contra h
  push_neg at h
  rcases le_abs'.mp h with h1 | h1
  · refine pos_root a (-b) c (-x) ha hc.2 (by linarith) (by nlinarith) (by linarith)
  · exact pos_root a b c x ha hc.2 (by linarith) hx h1

lemma bwd (a b c : ℝ) (ha : 0 < a) (hc : |c| < a) (hb : |b| < a + c) (z : ℂ)
    (h : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : ‖z‖ < 1 := by
  have hc' := hc
  rw [abs_lt] at hc'
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  by_cases hy : z.im = 0
  · rw [hy] at h1
    have hx : a * z.re ^ 2 + b * z.re + c = 0 := by nlinarith
    have := real_root a b c z.re ha hc hb hx
    have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hy]
    rw [hz, Complex.norm_real, Real.norm_eq_abs]
    exact this
  · have h3 : 2 * a * z.re + b = 0 := by
      have : z.im * (2 * a * z.re + b) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · exact h
    have h4 : a * (z.re ^ 2 + z.im ^ 2) = c := by
      have hb' : b = -(2 * a * z.re) := by linarith
      subst hb'
      nlinarith
    have h5 : z.re ^ 2 + z.im ^ 2 < 1 := by nlinarith
    have h6 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]

lemma fwd (a b c : ℝ) (ha : 0 < a)
    (h : ∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) :
    |c| < a ∧ |b| < a + c := by
  by_cases hD : 0 ≤ b ^ 2 - 4 * a * c
  · set s := Real.sqrt (b ^ 2 - 4 * a * c) with hsdef
    have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hD
    have root : ∀ r : ℝ, 2 * a * r + b = s ∨ 2 * a * r + b = -s → a * r ^ 2 + b * r + c = 0 := by
      intro r hr
      have : 4 * a * (a * r ^ 2 + b * r + c) = (2 * a * r + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
      have h0 : 4 * a * (a * r ^ 2 + b * r + c) = 0 := by
        rw [this]; rcases hr with hr | hr <;> rw [hr] <;> nlinarith
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact h
    have hlt : ∀ r : ℝ, a * r ^ 2 + b * r + c = 0 → |r| < 1 := by
      intro r hr
      have := h (r : ℂ) (by exact_mod_cast hr)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    set r1 := (-b + s) / (2 * a) with hr1
    set r2 := (-b - s) / (2 * a) with hr2
    have e1 : 2 * a * r1 + b = s := by rw [hr1]; field_simp; ring
    have e2 : 2 * a * r2 + b = -s := by rw [hr2]; field_simp; ring
    have l1 := hlt r1 (root r1 (Or.inl e1))
    have l2 := hlt r2 (root r2 (Or.inr e2))
    rw [abs_lt] at l1 l2
    have vb : b = -(a * (r1 + r2)) := by nlinarith
    have vc : c = a * (r1 * r2) := by
      have key : (2*a*r1+b)*(2*a*r2+b) = -(s^2) := by rw [e1,e2]; ring
      have key2 : (2*a*r1+b)*(2*a*r2+b) = -(b^2-4*a*c) := by rw [key, hs]
      have hb2 : a*(r1+r2) = -b := by linarith
      have : 4 * a * (c - a * (r1 * r2)) = 0 := by linear_combination (-1)*key2 + (2*b)*hb2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have p1 : 0 < (1 - r1) * (1 - r2) := mul_pos (by linarith) (by linarith)
    have p2 : 0 < (1 + r1) * (1 + r2) := mul_pos (by linarith) (by linarith)
    have q1 : 0 < a * ((1 - r1) * (1 - r2)) := mul_pos ha p1
    have q2 : 0 < a * ((1 + r1) * (1 + r2)) := mul_pos ha p2
    have m1 : |r1 * r2| < 1 := by
      rw [abs_mul]
      have a1 : |r1| < 1 := abs_lt.mpr l1
      have a2 : |r2| < 1 := abs_lt.mpr l2
      nlinarith [abs_nonneg r1, abs_nonneg r2]
    refine ⟨?_, ?_⟩
    · rw [vc, abs_mul, abs_of_pos ha]
      nlinarith
    · rw [abs_lt]
      constructor <;> nlinarith
  · push_neg at hD
    set t := Real.sqrt (4 * a * c - b ^ 2) with htdef
    have ht : t ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt (by linarith)
    have hac : 0 < c := by nlinarith [sq_nonneg b]
    let z : ℂ := ⟨-b / (2 * a), t / (2 * a)⟩
    have hz : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 := by
      apply Complex.ext
      · simp [z, pow_two]
        field_simp
        nlinarith [ht]
      · simp [z, pow_two]
        field_simp
        ring
    have hn := h z hz
    have h6 : ‖z‖ ^ 2 = (-b / (2 * a)) ^ 2 + (t / (2 * a)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    have h7 : ‖z‖ ^ 2 = c / a := by
      rw [h6]; field_simp; nlinarith [ht]
    have h8 : c < a := by
      have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      rw [h7, div_lt_one ha] at this
      exact this
    refine ⟨by rw [abs_of_pos hac]; exact h8, ?_⟩
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (a - c)]

end OMA.P132859

open OMA.S_mo_132859 in
theorem OMA.solution : type_of% @OMA.S_mo_132859.main := by
  intro a b c ha
  constructor
  · exact OMA.P132859.fwd a b c ha
  · rintro ⟨hc, hb⟩ z hz
    exact OMA.P132859.bwd a b c ha hc hb z hz
