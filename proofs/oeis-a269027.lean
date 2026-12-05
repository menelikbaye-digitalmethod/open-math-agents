import OMAStatements.S_oeis_a269027

-- Problem: oeis-a269027, Shevelev's block structure of the negabinary Thue-Morse sequence.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Let D(n) be the digit sum of the base -2 expansion. D(n) = (n mod 2) + D(-(n div 2)) for all n.
-- Let [L_k, U_k] be the integers with at most k negabinary digits (U_0 = L_0 = 0,
-- U_{k+1} = 1 - 2 L_k, L_{k+1} = -2 U_k). For r in [L_k, U_k] and any c,
-- D((-2)^k c + r) = D(c) + D(r) (induction on k). With D(1) = 1, D(2) = 2, D(-1) = 2, D(-2) = 1:
-- for even k, 2^k + m = (-2)^k + m when m <= U_k and 2^k + m = 2 (-2)^k + r, m = (-2)^k + r with
-- r = m - 2^k in [L_k, U_k] otherwise; for odd k the same with -1 and -2 in place of 1 and 2.
-- The threshold 2^k - 2 (2^(k-1) - 1)/3 of the statement is U_k + 1.

namespace A269027Aux

open OMA.S_oeis_a269027

def D (n : ℤ) : ℕ := (negDigits n).sum

theorem nd_eq (n : ℤ) :
    negDigits n = if n = 0 then [] else (n % 2).toNat :: negDigits (-(n / 2)) := by
  rw [negDigits]

theorem nd0 : negDigits 0 = [] := by rw [nd_eq]; simp

theorem D0 : D 0 = 0 := by simp [D, nd0]

theorem Dsum (n : ℤ) : D n = (n % 2).toNat + D (-(n / 2)) := by
  by_cases h : n = 0
  · subst h; simp [D, nd0]
  · unfold D; rw [nd_eq n, if_neg h, List.sum_cons]

theorem D1 : D 1 = 1 := by rw [Dsum]; norm_num [D0]
theorem Dm1 : D (-1) = 2 := by rw [Dsum]; norm_num [D1]
theorem D2 : D 2 = 2 := by rw [Dsum]; norm_num [Dm1]
theorem Dm2 : D (-2) = 1 := by rw [Dsum]; norm_num [D1]

def UL : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => (1 - 2 * (UL k).2, -2 * (UL k).1)

theorem shift : ∀ k : ℕ, ∀ c r : ℤ, (UL k).2 ≤ r → r ≤ (UL k).1 →
    D ((-2) ^ k * c + r) = D c + D r
  | 0 => by
    intro c r h1 h2
    simp only [UL] at h1 h2
    have : r = 0 := by omega
    subst this
    simp [D0]
  | k + 1 => by
    intro c r h1 h2
    simp only [UL] at h1 h2
    have e0 : (-2 : ℤ) ^ (k + 1) * c + r = 2 * (-((-2) ^ k * c)) + r := by ring
    rw [e0, Dsum (2 * (-((-2) ^ k * c)) + r), Dsum r]
    have e2 : -((2 * (-((-2) ^ k * c)) + r) / 2) = (-2) ^ k * c + (-(r / 2)) := by omega
    have e3 : (2 * (-((-2) ^ k * c)) + r) % 2 = r % 2 := by omega
    rw [e2, e3, shift k c (-(r / 2)) (by omega) (by omega)]
    ring

theorem UL_even : ∀ j : ℕ, 3 * (UL (2 * j)).1 = 4 ^ j - 1 ∧ 3 * (UL (2 * j)).2 = -2 * (4 ^ j - 1)
  | 0 => by simp [UL]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := UL_even j
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [UL]
    rw [pow_succ]
    constructor <;> linarith

theorem UL_odd (j : ℕ) : 3 * (UL (2 * j + 1)).1 = 4 ^ (j + 1) - 1 ∧
    3 * (UL (2 * j + 1)).2 = -2 * (4 ^ j - 1) := by
  obtain ⟨h1, h2⟩ := UL_even j
  simp only [UL]
  rw [pow_succ]
  constructor <;> linarith

theorem pow4_mod (j : ℕ) : 4 ^ j % 3 = 1 := by
  rw [Nat.pow_mod]; norm_num

theorem a_eq (n : ℕ) : a n = D (n : ℤ) % 2 := rfl

theorem even_case (k : ℕ) (hk : Even k) (m : ℕ) (hm : m < 2 ^ k) :
    a (2 ^ k + m) = 1 - a m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by obtain ⟨t, ht⟩ := hk; omega⟩
  obtain ⟨hU, hL⟩ := UL_even j
  have h4 : (2 : ℤ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  have h4n : (2 : ℕ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  have hneg : (-2 : ℤ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  rw [h4n] at hm ⊢
  have hm' : (m : ℤ) < 4 ^ j := by exact_mod_cast hm
  rw [a_eq, a_eq]
  push_cast
  by_cases hc : (m : ℤ) ≤ (UL (2 * j)).1
  · have := shift (2 * j) 1 m (by omega) hc
    rw [hneg, mul_one, D1] at this
    rw [this]
    omega
  · set r : ℤ := (m : ℤ) - 4 ^ j with hr
    have hr1 : (UL (2 * j)).2 ≤ r := by omega
    have hr2 : r ≤ (UL (2 * j)).1 := by omega
    have s1 := shift (2 * j) 1 r hr1 hr2
    have s2 := shift (2 * j) 2 r hr1 hr2
    rw [hneg, mul_one, D1, show (4 : ℤ) ^ j + r = m by omega] at s1
    rw [hneg, D2, show (4 : ℤ) ^ j * 2 + r = 4 ^ j + m by omega] at s2
    rw [s1, s2]
    omega

theorem odd_case (k : ℕ) (hk : Odd k) (m : ℕ) (hm : m < 2 ^ k) :
    a (2 ^ k + m) = if m < 2 ^ k - 2 * (2 ^ (k - 1) - 1) / 3 then a m else 1 - a m := by
  obtain ⟨j, rfl⟩ := hk
  obtain ⟨hU, hL⟩ := UL_odd j
  have h4n : (2 : ℕ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
  have hneg : (-2 : ℤ) ^ (2 * j + 1) = -(2 * 4 ^ j) := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have hk1 : (2 : ℕ) ^ (2 * j + 1 - 1) = 4 ^ j := by
    rw [show 2 * j + 1 - 1 = 2 * j by omega, pow_mul]; norm_num
  have hmod := pow4_mod j
  have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  rw [h4n] at hm
  rw [h4n, hk1]
  have hm' : (m : ℤ) < 2 * 4 ^ j := by exact_mod_cast hm
  have hU' : 3 * (UL (2 * j + 1)).1 = 4 * 4 ^ j - 1 := by rw [hU, pow_succ]; ring
  have hcast : ((4 ^ j : ℕ) : ℤ) = (4 : ℤ) ^ j := by push_cast; ring
  have hmod' : ((4 : ℤ) ^ j) % 3 = 1 := by
    rw [← hcast]; exact_mod_cast hmod
  rw [a_eq, a_eq]
  push_cast
  by_cases hc : (m : ℤ) ≤ (UL (2 * j + 1)).1
  · have hlt : m < 2 * 4 ^ j - 2 * (4 ^ j - 1) / 3 := by
      have : (3 * m : ℤ) ≤ 4 * 4 ^ j - 1 := by omega
      have h3 : (3 * m : ℕ) ≤ 4 * 4 ^ j - 1 := by
        have := this; rw [← hcast] at this; omega
      omega
    rw [if_pos hlt]
    have := shift (2 * j + 1) (-1) m (by omega) hc
    rw [hneg, Dm1, show -(2 * (4 : ℤ) ^ j) * -1 + m = 2 * 4 ^ j + m by ring] at this
    rw [this]
    omega
  · have hlt : ¬ m < 2 * 4 ^ j - 2 * (4 ^ j - 1) / 3 := by
      have : 4 * (4 : ℤ) ^ j - 1 < 3 * m := by omega
      have h3 : 4 * 4 ^ j - 1 < 3 * m := by
        have := this; rw [← hcast] at this; omega
      omega
    rw [if_neg hlt]
    set r : ℤ := (m : ℤ) - 2 * 4 ^ j with hr
    have hr1 : (UL (2 * j + 1)).2 ≤ r := by omega
    have hr2 : r ≤ (UL (2 * j + 1)).1 := by omega
    have s1 := shift (2 * j + 1) (-1) r hr1 hr2
    have s2 := shift (2 * j + 1) (-2) r hr1 hr2
    rw [hneg, Dm1, show -(2 * (4 : ℤ) ^ j) * -1 + r = m by omega] at s1
    rw [hneg, Dm2, show -(2 * (4 : ℤ) ^ j) * -2 + r = 2 * 4 ^ j + m by omega] at s2
    rw [s1, s2]
    omega

theorem main' : a 0 = 0 ∧
    (∀ k : ℕ, Even k → ∀ m : ℕ, m < 2 ^ k → a (2 ^ k + m) = 1 - a m) ∧
    (∀ k : ℕ, Odd k → ∀ m : ℕ, m < 2 ^ k →
      a (2 ^ k + m) = if m < 2 ^ k - 2 * (2 ^ (k - 1) - 1) / 3 then a m else 1 - a m) := by
  refine ⟨?_, even_case, odd_case⟩
  rw [a_eq]; push_cast; rw [D0]

end A269027Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a269027.main := A269027Aux.main'
