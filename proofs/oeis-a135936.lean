import OMAStatements.S_oeis_a135936
import Mathlib.Tactic

namespace OMA.P_oeis_a135936

open OMA.S_oeis_a135936

/-- Auxiliary closed form for the `(n - 2m)`-th coefficient of `B_n(x)`. -/
private def barFormula (n m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m *
    ((Nat.choose (n - m) m : ℤ) - if m = 0 then 0 else 3 * (Nat.choose (n - m - 1) (m - 1) : ℤ))

private lemma boubaker_coeff_eq :
    ∀ n m : ℕ, 2 * m ≤ n → (boubaker n).coeff (n - 2 * m) = barFormula n m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hm
    match n with
    | 0 =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp [boubaker, barFormula]
    | 1 =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp [boubaker, barFormula]
    | 2 =>
      have hcases : m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [boubaker, barFormula]
      · simp [boubaker, barFormula]
    | k + 3 =>
      -- Unfold boubaker (k + 3) = X * boubaker (k + 2) - boubaker (k + 1)
      have hrec : boubaker (k + 3) = Polynomial.X * boubaker (k + 2) - boubaker (k + 1) := rfl
      rw [hrec, Polynomial.coeff_sub]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [mul_zero, Nat.sub_zero, Polynomial.coeff_X_mul]
        have h1 := ih (k + 2) (by omega) 0 (by omega)
        simp only [mul_zero, Nat.sub_zero] at h1
        -- Also need coeff (boubaker (k + 1)) (k + 3) = 0 since natDegree ≤ k + 1
        have hdeg : ∀ r : ℕ, ∀ d : ℕ, r < d → (boubaker r).coeff d = 0 := by
          intro r
          induction r using Nat.strong_induction_on with
          | h r ihr =>
            intro d hd
            match r with
            | 0 =>
              rw [boubaker, Polynomial.coeff_one, if_neg (by omega)]
            | 1 =>
              rw [boubaker, Polynomial.coeff_X, if_neg (by omega)]
            | 2 =>
              rw [boubaker, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega)]
              have hc : (2 : Polynomial ℤ).coeff d = 0 := by
                rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by rfl, Polynomial.coeff_C, if_neg (by omega)]
              rw [hc, add_zero]
            | s + 3 =>
              have hr : boubaker (s + 3) = Polynomial.X * boubaker (s + 2) - boubaker (s + 1) := rfl
              rw [hr, Polynomial.coeff_sub]
              cases d with
              | zero => omega
              | succ d' =>
                rw [Polynomial.coeff_X_mul, ihr (s + 2) (by omega) d' (by omega),
                    ihr (s + 1) (by omega) (d' + 1) (by omega), sub_zero]
        rw [h1, hdeg (k + 1) (k + 3) (by omega), sub_zero]
        simp [barFormula]
      · -- m ≥ 1
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        simp only [Nat.succ_eq_add_one] at *
        by_cases htop : 2 * (m' + 1) = k + 3
        · -- Then k + 3 - 2*(m' + 1) = 0, so coeff_X_mul_zero = 0!
          have hz : k + 3 - 2 * (m' + 1) = 0 := by omega
          rw [hz, Polynomial.coeff_X_mul_zero, zero_sub]
          have hsub : k + 1 - 2 * m' = 0 := by omega
          have h2 := ih (k + 1) (by omega) m' (by omega)
          rw [hsub] at h2
          rw [h2]
          unfold barFormula
          have hpow : (-1 : ℤ) ^ (m' + 1) = -(-1 : ℤ) ^ m' := by rw [pow_succ]; ring
          have hc1 : Nat.choose (k + 3 - (m' + 1)) (m' + 1) = Nat.choose (k + 1 - m') m' := by
            have ha : k + 3 - (m' + 1) = m' + 1 := by omega
            have hb : k + 1 - m' = m' := by omega
            rw [ha, hb, Nat.choose_self, Nat.choose_self]
          by_cases hm'0 : m' = 0
          · subst hm'0; omega
          · have hc2 : Nat.choose (k + 3 - (m' + 1) - 1) (m' + 1 - 1) =
                Nat.choose (k + 1 - m' - 1) (m' - 1) := by
              have ha : k + 3 - (m' + 1) - 1 = m' := by omega
              have hb : k + 1 - m' - 1 = m' - 1 := by omega
              rw [ha, hb, show m' + 1 - 1 = m' by omega, Nat.choose_self, Nat.choose_self]
            rw [if_neg hm'0, if_neg (by omega : ¬(m' + 1 = 0)), hpow, hc1, hc2]
            ring
        · -- Strictly positive degree: k + 3 - 2*(m' + 1) = (k + 2 - 2*(m' + 1)) + 1
          have hpos : k + 3 - 2 * (m' + 1) = (k + 2 - 2 * (m' + 1)) + 1 := by omega
          have hsub2 : k + 3 - 2 * (m' + 1) = k + 1 - 2 * m' := by omega
          rw [hpos, Polynomial.coeff_X_mul, ← hpos, hsub2]
          have h1 := ih (k + 2) (by omega) (m' + 1) (by omega)
          have h2 := ih (k + 1) (by omega) m' (by omega)
          rw [h1, h2]
          unfold barFormula
          have hpow : (-1 : ℤ) ^ (m' + 1) = -(-1 : ℤ) ^ m' := by rw [pow_succ]; ring
          have hpasc1 :
              Nat.choose (k + 3 - (m' + 1)) (m' + 1) =
                Nat.choose (k + 2 - (m' + 1)) (m' + 1) + Nat.choose (k + 1 - m') m' := by
            have ha : k + 3 - (m' + 1) = (k + 1 - m') + 1 := by omega
            have hb : k + 2 - (m' + 1) = k + 1 - m' := by omega
            rw [ha, hb, Nat.choose_succ_succ]
            ring
          by_cases hm'0 : m' = 0
          · subst hm'0
            simp only [if_neg (by omega : ¬(0 + 1 = 0)), ite_true]
            have ha : k + 3 - 1 = k + 2 := by omega
            have hb : k + 2 - 1 = k + 1 := by omega
            have hc : k + 1 - 0 = k + 1 := by omega
            simp only [show (0 : ℕ) + 1 = 1 by rfl, show (1 : ℕ) - 1 = 0 by rfl,
                       ha, hb, hc, Nat.choose_one_right, Nat.choose_zero_right]
            push_cast
            ring
          · obtain ⟨m'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'0
            simp only [Nat.succ_eq_add_one] at *
            have hpasc2 :
                Nat.choose (k + 3 - (m'' + 1 + 1) - 1) (m'' + 1) =
                  Nat.choose (k + 2 - (m'' + 1 + 1) - 1) (m'' + 1) +
                  Nat.choose (k + 1 - (m'' + 1) - 1) m'' := by
              have ha : k + 3 - (m'' + 1 + 1) - 1 = (k - m'' - 1) + 1 := by omega
              have hb : k + 2 - (m'' + 1 + 1) - 1 = k - m'' - 1 := by omega
              have hc : k + 1 - (m'' + 1) - 1 = k - m'' - 1 := by omega
              rw [ha, hb, hc, Nat.choose_succ_succ]
              ring
            simp only [if_neg (by omega : ¬(m'' + 1 + 1 = 0)),
                       if_neg (by omega : ¬(m'' + 1 = 0)),
                       show m'' + 1 + 1 - 1 = m'' + 1 by omega,
                       show m'' + 1 - 1 = m'' by omega]
            rw [hpow, hpasc1, hpasc2]
            push_cast
            ring

private lemma prove_main :
    ∀ n m : ℕ, 2 * m ≤ n →
      a135936 n m = (-1 : ℤ) ^ m *
        ((Nat.choose (n - m) m : ℤ) - if m = 0 then 0 else 3 * (Nat.choose (n - m - 1) (m - 1) : ℤ)) ∧
      a135936 n m = 4 * a115139 (n + 1) m - 3 * a132460 n m := by
  intro n m hm
  have h1 : a135936 n m = barFormula n m := boubaker_coeff_eq n m hm
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold barFormula a115139 a132460
  rw [show n + 1 - 1 - m = n - m by omega]
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp [hm0]; ring

end OMA.P_oeis_a135936

theorem OMA.solution : type_of% @OMA.S_oeis_a135936.main :=
  OMA.P_oeis_a135936.prove_main
