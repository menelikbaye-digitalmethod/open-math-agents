import OMAStatements.S_arxiv_2012_04625
import Mathlib

open OMA.S_arxiv_2012_04625

lemma x1_rec (b : ℕ) (hb : 2 ≤ b) (k m : ℕ) (hm : m < b) :
    signFlip b (b * k + m) = -(b : ℤ) * signFlip b k + m := by
  unfold signFlip
  by_cases h : m = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [mul_zero, add_zero, Nat.digits_zero, Nat.cast_zero]
    rw [show Nat.ofDigits (-(b : ℤ)) [] = 0 from rfl]
    ring
  · have hxy : m ≠ 0 ∨ k ≠ 0 := by tauto
    rw [show b * k + m = m + b * k by ring, Nat.digits_add b (by omega) m k hm hxy]
    simp only [Nat.ofDigits]
    ring

lemma x1_inj (b : ℕ) (hb : 2 ≤ b) :
    ∀ N n n' : ℕ, n + n' ≤ N → signFlip b n = signFlip b n' → n = n' := by
  intro N
  induction N with
  | zero => intro n n' h _; omega
  | succ N ih =>
    intro n n' hN he
    have e1 := x1_rec b hb (n / b) (n % b) (Nat.mod_lt _ (by omega))
    have e2 := x1_rec b hb (n' / b) (n' % b) (Nat.mod_lt _ (by omega))
    rw [Nat.div_add_mod] at e1 e2
    rw [e1, e2] at he
    have hr : n % b < b := Nat.mod_lt _ (by omega)
    have hr' : n' % b < b := Nat.mod_lt _ (by omega)
    set D := signFlip b (n / b) - signFlip b (n' / b) with hD
    have hbz : (2 : ℤ) ≤ b := by exact_mod_cast hb
    have key : ((n % b : ℕ) : ℤ) - ((n' % b : ℕ) : ℤ) = (b : ℤ) * D := by
      rw [hD]; linarith
    have hr1 : ((n % b : ℕ) : ℤ) < b := by exact_mod_cast hr
    have hr1' : ((n' % b : ℕ) : ℤ) < b := by exact_mod_cast hr'
    have h0 : (0 : ℤ) ≤ ((n % b : ℕ) : ℤ) := by positivity
    have h0' : (0 : ℤ) ≤ ((n' % b : ℕ) : ℤ) := by positivity
    have hD0 : D = 0 := by
      rcases lt_trichotomy D 0 with h | h | h
      · have : D ≤ -1 := by omega
        nlinarith
      · exact h
      · have : 1 ≤ D := by omega
        nlinarith
    have hmod : n % b = n' % b := by
      rw [hD0, mul_zero] at key
      omega
    have hq : signFlip b (n / b) = signFlip b (n' / b) := by
      rw [hD] at hD0; linarith
    by_cases hz : n = 0 ∧ n' = 0
    · omega
    · have hlt : n / b + n' / b < n + n' := by
        have a1 : n / b ≤ n := Nat.div_le_self n b
        have a2 : n' / b ≤ n' := Nat.div_le_self n' b
        rcases Nat.eq_zero_or_pos n with h | h
        · have : n' / b < n' := Nat.div_lt_self (by omega) (by omega)
          omega
        · have : n / b < n := Nat.div_lt_self h (by omega)
          omega
      have := ih (n / b) (n' / b) (by omega) hq
      have d1 := Nat.div_add_mod n b
      have d2 := Nat.div_add_mod n' b
      rw [this] at d1
      omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_04625.main := by
  intro b hb
  refine ⟨?_, x1_rec b hb⟩
  intro n n' h
  exact x1_inj b hb (n + n') n n' le_rfl h
