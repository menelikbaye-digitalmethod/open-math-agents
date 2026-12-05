import OMAReductions.R_arxiv_2511_19744_R1_H2_R1
import Mathlib

/-! Each candidate `p` has `p - 1 ∣ 1092 = 4 · 273 ∣ 4n` and is prime and odd, so it is a Toda
prime of `n` as soon as it does not divide `n`; two such candidates give two Toda primes. -/

open OMA.S_arxiv_2511_19744

lemma OMA.TodaR1H2.cand {n p : ℕ} (h273 : 273 ∣ n)
    (hp : p ∈ ({5, 29, 43, 53, 79, 157, 547, 1093} : Finset ℕ)) (hpn : ¬ p ∣ n) :
    IsTodaPrime n p := by
  fin_cases hp <;> exact OMA.R_arxiv_2511_19744_R1.isTodaPrime_of (by norm_num) (by decide)
    ((by norm_num : _ ∣ 4 * 273).trans (Nat.mul_dvd_mul_left 4 h273)) hpn

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H2_R1.H1 := by
  intro n _ h273 hc
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le one_lt_two hc)
  rw [Finset.mem_filter] at hp hq
  exact ⟨p, q, hpq, OMA.TodaR1H2.cand h273 hp.1 hp.2, OMA.TodaR1H2.cand h273 hq.1 hq.2⟩
