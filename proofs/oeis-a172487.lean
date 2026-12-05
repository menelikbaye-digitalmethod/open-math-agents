import OMAStatements.S_oeis_a172487
import Mathlib

open OMA.S_oeis_a172487

private lemma twin_mod_six {p : ℕ} (hp : InA172487 p) (h : 3 < p) : p % 6 = 5 := by
  obtain ⟨k, hk⟩ := hp.1.2.1
  have : ¬ 3 ∣ p := fun d => by have := hp.2.1.eq_one_or_self_of_dvd 3 d; omega
  have : ¬ 3 ∣ p + 2 := fun d => by have := hp.2.2.eq_one_or_self_of_dvd 3 d; omega
  have : p % 6 = 1 ∨ p % 6 = 3 ∨ p % 6 = 5 := by omega
  rcases this with hmod | hmod | hmod <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a172487.main := by
  intro n hn h3 hnext
  have hne : Nat.nth InA172487 n ≠ 0 := hnext.2.1.ne_zero
  have hlt : a n < a (n + 1) :=
    Nat.nth_lt_nth' (by omega) fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hne hf
  have := twin_mod_six (p := a n) (Nat.nth_mem_of_ne_zero (show a n ≠ 0 by omega)) h3
  have := twin_mod_six hnext (by omega)
  omega
