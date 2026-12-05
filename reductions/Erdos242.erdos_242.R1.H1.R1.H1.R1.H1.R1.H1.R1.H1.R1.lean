import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @EmmettOsborne


/-!
General Type II family for the Erdős–Straus equation (proved here, written from scratch).
If `q ∣ 4c²dp + 1` and `q ≡ -1 (mod 4cd)`, then with `q = 4acd - 1` and cofactor
`4bcd - 1` one has `cp + a + b = 4abcd`, and
`4/p = 1/(abd) + 1/(acdp) + 1/(bcdp)`.
The cases (c,d) = (1,1) recover the `4p+1` family already on main.
-/

namespace OMA.Erdos242TypeIIGeneral

/-- Core identity: from `c*p + a + b = 4*a*b*c*d` with `a < b` get a strict solution. -/
theorem of_typeII_rel {p a b c d : ℕ} (hp : 0 < p) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hab : a < b) (h : c * p + a + b = 4 * a * b * c * d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hb : 0 < b := by omega
  -- b < c*p
  have hbcp : b < c * p := by
    have h1 : 4 * a * b * c * d ≥ 4 * b := by
      have : a * c * d ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    omega
  refine ⟨a * b * d, a * c * d * p, b * c * d * p, ?_, ?_, ?_, ?_⟩
  · have : 0 < a * b * d := by positivity
    omega
  · have h2 : a * d * b < a * d * (c * p) := Nat.mul_lt_mul_of_pos_left hbcp (by positivity)
    calc a * b * d = a * d * b := by ring
      _ < a * d * (c * p) := h2
      _ = a * c * d * p := by ring
  · have h2 : a * (c * d * p) < b * (c * d * p) := Nat.mul_lt_mul_of_pos_right hab (by positivity)
    calc a * c * d * p = a * (c * d * p) := by ring
      _ < b * (c * d * p) := h2
      _ = b * c * d * p := by ring
  · have hR : (c : ℚ) * p + a + b = 4 * a * b * c * d := by exact_mod_cast h
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    calc (4 : ℚ) / p = (4 * a * b * c * d) / (a * b * d * (c * p)) := by
          field_simp
      _ = ((c : ℚ) * p + a + b) / (a * b * d * (c * p)) := by rw [hR]
      _ = _ := by
          field_simp
          ring

end OMA.Erdos242TypeIIGeneral

namespace OMA.Erdos242TypeIIGeneral

/-- Divisor form: a divisor `q ≡ -1 (mod 4cd)` of `4c²dp+1` that is not its square root
gives a strict solution. -/
theorem of_typeII_divisor {p c d q : ℕ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d)
    (hq : q % (4 * c * d) = 4 * c * d - 1) (hdvd : q ∣ 4 * c ^ 2 * d * p + 1)
    (hsq : q * q ≠ 4 * c ^ 2 * d * p + 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨t, ht⟩ := hdvd
  have hm0 : 0 < 4 * c * d := by positivity
  set m := 4 * c * d with hm
  have hqa : q + 1 = m * (q / m + 1) := by
    have := Nat.div_add_mod q m; rw [Nat.mul_add, mul_one]; omega
  set a := q / m + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have hN : 4 * c ^ 2 * d * p + 1 = m * (c * p) + 1 := by rw [hm]; ring
  -- (m a - 1) t = m c p + 1  ⇒  t + 1 = m (a t - c p)
  have hZ : (t : ℤ) + 1 = m * (a * t - c * p) := by
    have e1 : (q : ℤ) = m * a - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hqa; push_cast at this; linarith
    have e3 : (q : ℤ) * t = m * (c * p) + 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) (ht.symm.trans hN); push_cast at this; linarith
    rw [e1] at e3; linear_combination -e3
  have hdvdt : m ∣ t + 1 := by
    have : (m : ℤ) ∣ ((t + 1 : ℕ) : ℤ) := ⟨_, by push_cast; exact hZ⟩
    exact_mod_cast this
  obtain ⟨b, hb⟩ := hdvdt
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  have hrelZ : (m : ℤ) * (m * a * b) = m * (a + b + c * p) := by
    have e1 : (q : ℤ) = m * a - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hqa; push_cast at this; linarith
    have e2 : (t : ℤ) = m * b - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hb; push_cast at this; linarith
    have e3 : (q : ℤ) * t = m * (c * p) + 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) (ht.symm.trans hN); push_cast at this; linarith
    rw [e1, e2] at e3; linear_combination e3
  have hrel : m * a * b = a + b + c * p := by
    have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
    exact_mod_cast mul_left_cancel₀ hmZ hrelZ
  have hrel' : c * p + a + b = 4 * a * b * c * d := by
    have : m * a * b = 4 * a * b * c * d := by rw [hm]; ring
    omega
  have hne : a ≠ b := by
    intro h
    apply hsq
    rw [h] at hqa
    have : q = t := by omega
    rw [ht, this]
  rcases lt_or_gt_of_ne hne with h | h
  · exact of_typeII_rel hp ha0 hc hd h hrel'
  · exact of_typeII_rel hp hb0 hc hd h (by linarith [hrel'])

end OMA.Erdos242TypeIIGeneral



namespace OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.Erdos242TypeIIGeneral

/-- Residual after every generalized Type II family with c²d ≤ 144, p ≡ 1 (mod 7). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%24 = 1 →
    (p%840 = 1 ∨ p%840 = 121 ∨ p%840 = 169 ∨ p%840 = 289 ∨ p%840 = 361 ∨ p%840 = 529) →
    (p%11 = 1 ∨ p%11 = 2 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 6 ∨ p%11 = 9) →
    (p%13 = 1 ∨ p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 4 ∨ p%13 = 5 ∨
      p%13 = 7 ∨ p%13 = 9 ∨ p%13 = 10 ∨ p%13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    p % 7 = 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z

/-- Residual after every generalized Type II family with c²d ≤ 144, p ≡ 2, 4 (mod 7). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%24 = 1 →
    (p%840 = 1 ∨ p%840 = 121 ∨ p%840 = 169 ∨ p%840 = 289 ∨ p%840 = 361 ∨ p%840 = 529) →
    (p%11 = 1 ∨ p%11 = 2 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 6 ∨ p%11 = 9) →
    (p%13 = 1 ∨ p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 4 ∨ p%13 = 5 ∨
      p%13 = 7 ∨ p%13 = 9 ∨ p%13 = 10 ∨ p%13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    (p % 7 = 2 ∨ p % 7 = 4) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p hp a1 a2 a3 a4 a5 a6 a7
  by_cases hall : ∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1
  · have h7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
      clear hall a3 a4 a5 a6 a7 h1 h2
      rcases a2 with h | h | h | h | h | h <;> omega
    rcases h7 with h | h | h
    · exact h1 p hp a1 a2 a3 a4 a5 a6 a7 hall h
    · exact h2 p hp a1 a2 a3 a4 a5 a6 a7 hall (Or.inl h)
    · exact h2 p hp a1 a2 a3 a4 a5 a6 a7 hall (Or.inr h)
  · push Not at hall
    obtain ⟨c, d, hc, hd, -, q, hq, hm, hs⟩ := hall
    exact of_typeII_divisor hp.pos hc hd hm hq hs

end OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
