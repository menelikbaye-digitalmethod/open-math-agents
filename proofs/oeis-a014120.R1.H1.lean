import OMAReductions.R_oeis_a014120_R1
-- Step oeis-a014120.R1.H1: hypothesis H1 of reduction oeis-a014120.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a014120

namespace OMA.P_oeis_a014120_R1_H1

def g : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => if n = 0 then 1 else (if n % 10 = 0 then 1 else n % 10) * g k (n / 10)

def chk : ℕ → ℕ → Bool
  | 0, n => decide (n < 10)
  | k+1, n => decide (10 ≤ n) && chk k (g n n)

theorem f_eq : ∀ k n, n ≤ k → f n = g k n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [f, g]
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [f, g]
    · have hd : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
        Nat.digits_def' (by norm_num) hpos
      have hk : n / 10 ≤ k := by omega
      have ih' := ih (n / 10) hk
      have hne : n ≠ 0 := by omega
      unfold f at ih' ⊢
      rw [hd, List.filter_cons]
      simp only [g, hne, if_false]
      simp only [ne_eq, decide_not] at ih'
      by_cases hm : n % 10 = 0
      · simp [hm, ih']
      · simp [hm, ih']

theorem chk_spec : ∀ k n, chk k n = true → f^[k] n < 10 ∧ ∀ j < k, 10 ≤ f^[j] n := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [chk, decide_eq_true_eq] at h
    exact ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro n h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← f_eq n n le_rfl] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih (f n) h2
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact ih1
    · intro j hj
      rcases j with _ | j
      · simpa using h1
      · rw [Function.iterate_succ_apply]
        exact ih2 j (by omega)

theorem chk_N21 : chk 21 N21 = true := by decide +kernel


end OMA.P_oeis_a014120_R1_H1

theorem OMA.solution : OMA.R_oeis_a014120_R1.H1 :=
  OMA.P_oeis_a014120_R1_H1.chk_spec 21 N21 OMA.P_oeis_a014120_R1_H1.chk_N21
