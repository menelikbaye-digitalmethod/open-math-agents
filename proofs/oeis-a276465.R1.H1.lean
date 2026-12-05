import OMAReductions.R_oeis_a276465_R1
import Mathlib

/-- Thousand times the decimal fraction of d, valid for d at most 100. -/
def oma_aux_w (d : ℕ) : ℕ := if d < 10 then 100 * d else if d < 100 then 10 * d else d

theorem oma_aux_frac (d : ℕ) (hd : d ≤ 100) :
    OMA.S_oeis_a276465.frac d = (oma_aux_w d : ℚ) / 1000 := by
  unfold OMA.S_oeis_a276465.frac oma_aux_w
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    simp
  · have hne : d ≠ 0 := by omega
    rw [Nat.length_digits 10 d (by norm_num) hne]
    by_cases h1 : d < 10
    · rw [Nat.log_of_lt h1, if_pos h1]
      push_cast
      ring
    · by_cases h2 : d < 100
      · have ha : 10 ^ 1 ≤ d := by
          rw [pow_one]
          omega
        have hb : d < 10 ^ (1 + 1) := by
          norm_num
          omega
        have hl : Nat.log 10 d = 1 := Nat.log_eq_of_pow_le_of_lt_pow ha hb
        rw [hl, if_neg h1, if_pos h2]
        push_cast
        ring
      · have h3 : d = 100 := by omega
        subst h3
        have hl : Nat.log 10 100 = 2 :=
          Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
        rw [hl, if_neg h1, if_neg h2]
        norm_num

/-- Sum of the weights of the divisors of n among 1..k. -/
def oma_aux_T (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oma_aux_T n k + (if (k + 1) ∣ n then oma_aux_w (k + 1) else 0)

theorem oma_aux_T_eq (n k : ℕ) :
    ∑ d ∈ Finset.Ico 1 (k + 1), (if d ∣ n then oma_aux_w d else 0) = oma_aux_T n k := by
  induction k with
  | zero => simp [oma_aux_T]
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    rfl

theorem oma_aux_S (n : ℕ) (hn : n ≤ 100) :
    OMA.S_oeis_a276465.S n = (oma_aux_T n n : ℚ) / 1000 := by
  unfold OMA.S_oeis_a276465.S
  rw [← oma_aux_T_eq n n, Nat.cast_sum, Finset.sum_div]
  rw [show n.divisors = (Finset.Ico 1 (n + 1)).filter (fun d => d ∣ n) from rfl,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d ≤ 100 := by
    have := Finset.mem_Ico.mp hd
    omega
  split_ifs with h
  · exact oma_aux_frac d hd'
  · simp

theorem oma_aux_check : ∀ n : ℕ, n < 101 → 0 < n → oma_aux_T n n % 1000 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a276465_R1.H1 := by
  intro n hn hpos
  constructor
  · rintro ⟨z, hz⟩
    exfalso
    rw [oma_aux_S n hn] at hz
    have h1 : ((oma_aux_T n n : ℤ) : ℚ) = ((1000 * z : ℤ) : ℚ) := by
      push_cast
      linarith
    have h2 : (oma_aux_T n n : ℤ) = 1000 * z := by exact_mod_cast h1
    have h3 : oma_aux_T n n % 1000 = 0 := by omega
    exact oma_aux_check n (by omega) hpos h3
  · intro h
    omega
