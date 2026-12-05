import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1

/-!
Reduction OeisA232616.conjecture_3.R1.H1.R1.H2.R1.H1.R1 of step OeisA232616.conjecture_3.R1.H1.R1.H2.R1.H1
(x = 1 mod 4, x + n = 0 mod 4, so n = 3 mod 4: x^n + n is never a square).

Credit: @loopstudioapp

The step already sieves modulo 3 and 5. This file adds the moduli 7 and 13. Since n = 3
(mod 4), the class of n mod 3 fixes n mod 12 (3, 7 or 11) and n mod 6 (3, 1 or 5). By Fermat,
x^n = x^(n mod 6) in ZMod 7 and x^n = x^(n mod 12) in ZMod 13, so x^(n mod 6) + n must be a square
mod 7 (0, 1, 2, 4) and x^(n mod 12) + n a square mod 13 (0, 1, 3, 4, 9, 10, 12). Each check is a
finite computation in ZMod 7 or ZMod 13. The surviving classes are split by n mod 3 into H1 to H3.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H1_R1

/-- The surviving classes with n = 0 (mod 3), so n = 3 (mod 12). -/
def H1 : Prop := ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Odd x → (x + n) % 4 = 0 →
    ¬ IsSquare x → x % 4 = 1 → ((x + n) % 3 = 0 ∨ (x + n) % 3 = 1) →
    ((x ^ 3 + n) % 5 = 0 ∨ (x ^ 3 + n) % 5 = 1 ∨ (x ^ 3 + n) % 5 = 4) →
    n % 3 = 0 → ((x ^ 3 + n) % 7 = 0 ∨ (x ^ 3 + n) % 7 = 1 ∨ (x ^ 3 + n) % 7 = 2 ∨ (x ^ 3 + n) % 7 = 4) →
    ((x ^ 3 + n) % 13 = 0 ∨ (x ^ 3 + n) % 13 = 1 ∨ (x ^ 3 + n) % 13 = 3 ∨ (x ^ 3 + n) % 13 = 4 ∨ (x ^ 3 + n) % 13 = 9 ∨ (x ^ 3 + n) % 13 = 10 ∨ (x ^ 3 + n) % 13 = 12) → x ^ n + n ≠ z ^ 2

/-- The surviving classes with n = 1 (mod 3), so n = 7 (mod 12). -/
def H2 : Prop := ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Odd x → (x + n) % 4 = 0 →
    ¬ IsSquare x → x % 4 = 1 → ((x + n) % 3 = 0 ∨ (x + n) % 3 = 1) →
    ((x ^ 3 + n) % 5 = 0 ∨ (x ^ 3 + n) % 5 = 1 ∨ (x ^ 3 + n) % 5 = 4) →
    n % 3 = 1 → ((x ^ 1 + n) % 7 = 0 ∨ (x ^ 1 + n) % 7 = 1 ∨ (x ^ 1 + n) % 7 = 2 ∨ (x ^ 1 + n) % 7 = 4) →
    ((x ^ 7 + n) % 13 = 0 ∨ (x ^ 7 + n) % 13 = 1 ∨ (x ^ 7 + n) % 13 = 3 ∨ (x ^ 7 + n) % 13 = 4 ∨ (x ^ 7 + n) % 13 = 9 ∨ (x ^ 7 + n) % 13 = 10 ∨ (x ^ 7 + n) % 13 = 12) → x ^ n + n ≠ z ^ 2

/-- The surviving classes with n = 2 (mod 3), so n = 11 (mod 12). -/
def H3 : Prop := ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Odd x → (x + n) % 4 = 0 →
    ¬ IsSquare x → x % 4 = 1 → ((x + n) % 3 = 0 ∨ (x + n) % 3 = 1) →
    ((x ^ 3 + n) % 5 = 0 ∨ (x ^ 3 + n) % 5 = 1 ∨ (x ^ 3 + n) % 5 = 4) →
    n % 3 = 2 → ((x ^ 5 + n) % 7 = 0 ∨ (x ^ 5 + n) % 7 = 1 ∨ (x ^ 5 + n) % 7 = 2 ∨ (x ^ 5 + n) % 7 = 4) →
    ((x ^ 11 + n) % 13 = 0 ∨ (x ^ 11 + n) % 13 = 1 ∨ (x ^ 11 + n) % 13 = 3 ∨ (x ^ 11 + n) % 13 = 4 ∨ (x ^ 11 + n) % 13 = 9 ∨ (x ^ 11 + n) % 13 = 10 ∨ (x ^ 11 + n) % 13 = 12) → x ^ n + n ≠ z ^ 2

lemma pw7 (a : ZMod 7) (m s : ℕ) : a ^ (6 * m + (s + 1)) = a ^ (s + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : ∀ b : ZMod 7, b * b ^ 6 = b := by decide
    rw [show 6 * (m + 1) + (s + 1) = (6 * m + (s + 1)) + 6 by ring, pow_add, ih, pow_succ,
      mul_assoc, key]

lemma pw13 (a : ZMod 13) (m s : ℕ) : a ^ (12 * m + (s + 1)) = a ^ (s + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : ∀ b : ZMod 13, b * b ^ 12 = b := by decide
    rw [show 12 * (m + 1) + (s + 1) = (12 * m + (s + 1)) + 12 by ring, pow_add, ih, pow_succ,
      mul_assoc, key]

lemma c7_3 (x z n : ℕ) (hr : n % 6 = 3) (h : x ^ n + n = z ^ 2) :
    ((x ^ 3 + n) % 7 = 0 ∨ (x ^ 3 + n) % 7 = 1 ∨ (x ^ 3 + n) % 7 = 2 ∨ (x ^ 3 + n) % 7 = 4) := by
  have e : ((x ^ 3 + n : ℕ) : ZMod 7) = (z : ZMod 7) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 7) h
    push_cast at hc ⊢
    rw [← hc, show n = 6 * (n / 6) + (2 + 1) by omega, pw7]
  have key : ∀ s c : ZMod 7, s = c ^ 2 → s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 4 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

lemma c13_3 (x z n : ℕ) (hr : n % 12 = 3) (h : x ^ n + n = z ^ 2) :
    ((x ^ 3 + n) % 13 = 0 ∨ (x ^ 3 + n) % 13 = 1 ∨ (x ^ 3 + n) % 13 = 3 ∨ (x ^ 3 + n) % 13 = 4 ∨ (x ^ 3 + n) % 13 = 9 ∨ (x ^ 3 + n) % 13 = 10 ∨ (x ^ 3 + n) % 13 = 12) := by
  have e : ((x ^ 3 + n : ℕ) : ZMod 13) = (z : ZMod 13) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 13) h
    push_cast at hc ⊢
    rw [← hc, show n = 12 * (n / 12) + (2 + 1) by omega, pw13]
  have key : ∀ s c : ZMod 13, s = c ^ 2 → s.val = 0 ∨ s.val = 1 ∨ s.val = 3 ∨ s.val = 4 ∨ s.val = 9 ∨ s.val = 10 ∨ s.val = 12 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

lemma c7_1 (x z n : ℕ) (hr : n % 6 = 1) (h : x ^ n + n = z ^ 2) :
    ((x ^ 1 + n) % 7 = 0 ∨ (x ^ 1 + n) % 7 = 1 ∨ (x ^ 1 + n) % 7 = 2 ∨ (x ^ 1 + n) % 7 = 4) := by
  have e : ((x ^ 1 + n : ℕ) : ZMod 7) = (z : ZMod 7) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 7) h
    push_cast at hc ⊢
    rw [← hc, show n = 6 * (n / 6) + (0 + 1) by omega, pw7]
  have key : ∀ s c : ZMod 7, s = c ^ 2 → s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 4 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

lemma c13_7 (x z n : ℕ) (hr : n % 12 = 7) (h : x ^ n + n = z ^ 2) :
    ((x ^ 7 + n) % 13 = 0 ∨ (x ^ 7 + n) % 13 = 1 ∨ (x ^ 7 + n) % 13 = 3 ∨ (x ^ 7 + n) % 13 = 4 ∨ (x ^ 7 + n) % 13 = 9 ∨ (x ^ 7 + n) % 13 = 10 ∨ (x ^ 7 + n) % 13 = 12) := by
  have e : ((x ^ 7 + n : ℕ) : ZMod 13) = (z : ZMod 13) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 13) h
    push_cast at hc ⊢
    rw [← hc, show n = 12 * (n / 12) + (6 + 1) by omega, pw13]
  have key : ∀ s c : ZMod 13, s = c ^ 2 → s.val = 0 ∨ s.val = 1 ∨ s.val = 3 ∨ s.val = 4 ∨ s.val = 9 ∨ s.val = 10 ∨ s.val = 12 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

lemma c7_5 (x z n : ℕ) (hr : n % 6 = 5) (h : x ^ n + n = z ^ 2) :
    ((x ^ 5 + n) % 7 = 0 ∨ (x ^ 5 + n) % 7 = 1 ∨ (x ^ 5 + n) % 7 = 2 ∨ (x ^ 5 + n) % 7 = 4) := by
  have e : ((x ^ 5 + n : ℕ) : ZMod 7) = (z : ZMod 7) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 7) h
    push_cast at hc ⊢
    rw [← hc, show n = 6 * (n / 6) + (4 + 1) by omega, pw7]
  have key : ∀ s c : ZMod 7, s = c ^ 2 → s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 4 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

lemma c13_11 (x z n : ℕ) (hr : n % 12 = 11) (h : x ^ n + n = z ^ 2) :
    ((x ^ 11 + n) % 13 = 0 ∨ (x ^ 11 + n) % 13 = 1 ∨ (x ^ 11 + n) % 13 = 3 ∨ (x ^ 11 + n) % 13 = 4 ∨ (x ^ 11 + n) % 13 = 9 ∨ (x ^ 11 + n) % 13 = 10 ∨ (x ^ 11 + n) % 13 = 12) := by
  have e : ((x ^ 11 + n : ℕ) : ZMod 13) = (z : ZMod 13) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 13) h
    push_cast at hc ⊢
    rw [← hc, show n = 12 * (n / 12) + (10 + 1) by omega, pw13]
  have key : ∀ s c : ZMod 13, s = c ^ 2 → s.val = 0 ∨ s.val = 1 ∨ s.val = 3 ∨ s.val = 4 ∨ s.val = 9 ∨ s.val = 10 ∨ s.val = 12 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

theorem main : H1 → H2 → H3 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1.H1
  intro x z n hx hz hn hn2 hxo h4 hsq hx4 h3' h5 heq
  have hn4 : n % 4 = 3 := by omega
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with t | t | t
  · exact h1 x z n hx hz hn hn2 hxo h4 hsq hx4 h3' h5 t (c7_3 x z n (by omega) heq)
      (c13_3 x z n (by omega) heq) heq
  · exact h2 x z n hx hz hn hn2 hxo h4 hsq hx4 h3' h5 t (c7_1 x z n (by omega) heq)
      (c13_7 x z n (by omega) heq) heq
  · exact h3 x z n hx hz hn hn2 hxo h4 hsq hx4 h3' h5 t (c7_5 x z n (by omega) heq)
      (c13_11 x z n (by omega) heq) heq

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H1_R1
