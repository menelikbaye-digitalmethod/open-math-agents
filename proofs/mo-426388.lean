import OMAStatements.S_mo_426388
import Mathlib

-- Disproof: positivity on all (-1)-classes survives permuting the points and the quadratic
-- transformation centred at three of them. With the b_i sorted, that transformation lowers a while
-- a < b_7 + b_8 + b_9; once a is at least that sum, b_i >= 1 forces L^2 = 0 or L^2 >= 3.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_426388
open OMA.S_mo_426388

lemma sum9 (f : Fin 9 → ℤ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [add_assoc]
  rfl

/-- The class `a h - sum b_i e_i` has square two and is positive on every (-1)-class. -/
def Good (a : ℤ) (b : Fin 9 → ℤ) : Prop :=
  inter a b a b = 2 ∧ ∀ (a' : ℤ) (b' : Fin 9 → ℤ), inter a' b' a' b' = -1 →
    3 * a' - ∑ i, b' i = 1 → 0 < inter a b a' b'

lemma inter_perm (π : Equiv.Perm (Fin 9)) (a : ℤ) (b : Fin 9 → ℤ) (a' : ℤ)
    (b' : Fin 9 → ℤ) : inter a (b ∘ π) a' b' = inter a b a' (b' ∘ π.symm) := by
  have h := Equiv.sum_comp π (fun i => b i * b' (π.symm i))
  simp only [Equiv.symm_apply_apply] at h
  simp only [inter, Function.comp_apply]
  rw [h]

lemma good_perm (π : Equiv.Perm (Fin 9)) {a : ℤ} {b : Fin 9 → ℤ} (h : Good a b) :
    Good a (b ∘ π) := by
  obtain ⟨h1, h2⟩ := h
  have hb : (b ∘ π) ∘ π.symm = b := by
    funext i
    simp
  refine ⟨?_, ?_⟩
  · rw [inter_perm, hb]
    exact h1
  · intro a' b' hn hk
    rw [inter_perm]
    apply h2
    · have hb' : (b' ∘ π.symm) ∘ π.symm.symm = b' := by
        funext i
        simp
      rw [inter_perm, hb']
      exact hn
    · have := Equiv.sum_comp π.symm b'
      simp only [Function.comp_apply]
      rw [this]
      exact hk

/-- The coefficient of `h` after the quadratic transformation centred at the last three points. -/
def cA (a : ℤ) (b : Fin 9 → ℤ) : ℤ := 2 * a - b 6 - b 7 - b 8

/-- The point coefficients after the quadratic transformation centred at the last three points. -/
def cB (a : ℤ) (b : Fin 9 → ℤ) : Fin 9 → ℤ :=
  ![b 0, b 1, b 2, b 3, b 4, b 5, a - b 7 - b 8, a - b 6 - b 8, a - b 6 - b 7]

lemma inter_cr (a : ℤ) (b : Fin 9 → ℤ) (a' : ℤ) (b' : Fin 9 → ℤ) :
    inter (cA a b) (cB a b) a' b' = inter a b (cA a' b') (cB a' b') := by
  simp [inter, cA, cB, sum9]
  ring

lemma norm_cr (a : ℤ) (b : Fin 9 → ℤ) :
    inter (cA a b) (cB a b) (cA a b) (cB a b) = inter a b a b := by
  simp [inter, cA, cB, sum9]
  ring

lemma deg_cr (a : ℤ) (b : Fin 9 → ℤ) :
    3 * cA a b - ∑ i, cB a b i = 3 * a - ∑ i, b i := by
  simp [cA, cB, sum9]
  ring

lemma good_cr {a : ℤ} {b : Fin 9 → ℤ} (h : Good a b) : Good (cA a b) (cB a b) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [norm_cr]; exact h1, ?_⟩
  intro a' b' hn hk
  rw [inter_cr]
  apply h2
  · rw [norm_cr]; exact hn
  · rw [deg_cr]; exact hk

lemma good_pos {a : ℤ} {b : Fin 9 → ℤ} (h : Good a b) : 0 < b 0 ∧ 0 < a := by
  have e0 := h.2 0 ![-1, 0, 0, 0, 0, 0, 0, 0, 0] (by simp [inter, sum9]) (by simp [sum9])
  have e1 := h.2 0 ![0, -1, 0, 0, 0, 0, 0, 0, 0] (by simp [inter, sum9]) (by simp [sum9])
  have l01 := h.2 1 ![1, 1, 0, 0, 0, 0, 0, 0, 0] (by simp [inter, sum9]) (by simp [sum9])
  simp [inter, sum9] at e0 e1 l01
  constructor <;> linarith

lemma final {a : ℤ} {c : Fin 9 → ℤ} (hg : Good a c) (hm : Monotone c)
    (hle : c 6 + c 7 + c 8 ≤ a) : False := by
  have hp := (good_pos hg).1
  have hn := hg.1
  simp only [inter, sum9] at hn
  have m01 : c 0 ≤ c 1 := hm (by decide)
  have m12 : c 1 ≤ c 2 := hm (by decide)
  have m23 : c 2 ≤ c 3 := hm (by decide)
  have m34 : c 3 ≤ c 4 := hm (by decide)
  have m45 : c 4 ≤ c 5 := hm (by decide)
  have m56 : c 5 ≤ c 6 := hm (by decide)
  have m67 : c 6 ≤ c 7 := hm (by decide)
  have m78 : c 7 ≤ c 8 := hm (by decide)
  have q0 : c 0 * c 0 ≤ c 6 * c 6 := mul_self_le_mul_self (by linarith) (by linarith)
  have q1 : c 1 * c 1 ≤ c 6 * c 6 := mul_self_le_mul_self (by linarith) (by linarith)
  have q2 : c 2 * c 2 ≤ c 6 * c 6 := mul_self_le_mul_self (by linarith) (by linarith)
  have q3 : c 3 * c 3 ≤ c 6 * c 6 := mul_self_le_mul_self (by linarith) (by linarith)
  have q4 : c 4 * c 4 ≤ c 6 * c 6 := mul_self_le_mul_self (by linarith) (by linarith)
  have q5 : c 5 * c 5 ≤ c 6 * c 6 := mul_self_le_mul_self (by linarith) (by linarith)
  have p67 : c 6 * c 6 ≤ c 6 * c 7 := mul_le_mul_of_nonneg_left m67 (by linarith)
  have p68 : c 6 * c 6 ≤ c 6 * c 8 := mul_le_mul_of_nonneg_left (m67.trans m78) (by linarith)
  have p78 : c 6 * c 6 ≤ c 7 * c 8 := mul_le_mul m67 (m67.trans m78) (by linarith) (by linarith)
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hA : (c 6 + c 7 + c 8 + 1) * (c 6 + c 7 + c 8 + 1) ≤ a * a :=
      mul_self_le_mul_self (by linarith) (by linarith)
    linarith
  · subst heq
    rcases lt_or_eq_of_le (m67.trans m78) with h68 | h68
    · have h68' : c 6 + 1 ≤ c 8 := by omega
      have f2 : c 6 * (c 6 + 1) ≤ c 7 * c 8 := mul_le_mul m67 h68' (by linarith) (by linarith)
      have f3 : c 6 * (c 6 + 1) ≤ c 6 * c 8 := mul_le_mul_of_nonneg_left h68' (by linarith)
      linarith
    · have h7 : c 7 = c 6 := le_antisymm (by linarith) m67
      have h8 : c 8 = c 6 := h68.symm
      rw [h7, h8] at hn
      rcases lt_or_eq_of_le (show c 0 ≤ c 6 by linarith) with h06 | h06
      · have h06' : c 0 + 1 ≤ c 6 := by omega
        have f0 : (c 0 + 1) * (c 0 + 1) ≤ c 6 * c 6 := mul_self_le_mul_self (by linarith) h06'
        linarith
      · have e1 : c 1 = c 6 := le_antisymm (by linarith) (by linarith)
        have e2 : c 2 = c 6 := le_antisymm (by linarith) (by linarith)
        have e3 : c 3 = c 6 := le_antisymm (by linarith) (by linarith)
        have e4 : c 4 = c 6 := le_antisymm (by linarith) (by linarith)
        have e5 : c 5 = c 6 := le_antisymm (by linarith) (by linarith)
        rw [e1, e2, e3, e4, e5, h06] at hn
        linarith

lemma no_good : ∀ (n : ℕ) (a : ℤ) (b : Fin 9 → ℤ), a ≤ n → Good a b → False := by
  intro n
  induction n with
  | zero =>
    intro a b ha hg
    have := (good_pos hg).2
    push_cast at ha
    linarith
  | succ n ih =>
    intro a b ha hg
    have hgc : Good a (b ∘ Tuple.sort b) := good_perm _ hg
    have hm : Monotone (b ∘ Tuple.sort b) := Tuple.monotone_sort b
    by_cases hle : (b ∘ Tuple.sort b) 6 + (b ∘ Tuple.sort b) 7 + (b ∘ Tuple.sort b) 8 ≤ a
    · exact final hgc hm hle
    · have hlt := not_le.mp hle
      apply ih (cA a (b ∘ Tuple.sort b)) (cB a (b ∘ Tuple.sort b)) _ (good_cr hgc)
      simp only [cA]
      push_cast at ha
      linarith

theorem solution : ¬ (∃ (a : ℤ) (b : Fin 9 → ℤ), inter a b a b = 2 ∧
    ∀ (a' : ℤ) (b' : Fin 9 → ℤ), inter a' b' a' b' = -1 → 3 * a' - ∑ i, b' i = 1 →
      0 < inter a b a' b') := by
  rintro ⟨a, b, h1, h2⟩
  exact no_good a.toNat a b (Int.self_le_toNat a) ⟨h1, h2⟩

end OMA.P_mo_426388

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426388.main) := OMA.P_mo_426388.solution
