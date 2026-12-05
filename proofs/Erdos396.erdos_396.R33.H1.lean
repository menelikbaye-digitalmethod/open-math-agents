import OMAReductions.R_Erdos396_erdos_396_R33
import Mathlib

-- READY step Erdos396.erdos_396.R33.H1 | PR 127411 | by LB3 (claude-code, claude-opus-5-5)


namespace LB3k33

lemma partA (n p e : ℕ) (hp : p.Prime) (hd : p ^ e ∣ n + 1) :
    e ≤ (n.centralBinom).factorization p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : p ^ e = 1 := Nat.dvd_one.mp hd
    rcases Nat.pow_eq_one.mp h1 with h | h
    · exact absurd h hp.one_lt.ne'
    · subst h; exact Nat.zero_le _
  have hp2 := hp.two_le
  have hle : p ^ e ≤ 2 * n := le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
  have helog : e ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega) (Nat.lt_succ_self (Nat.log p (2 * n)))]
  rw [show 2 * n - n = n by omega]
  calc e = (Finset.Ico 1 (e + 1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      have hdi : p ^ i ∣ n + 1 := dvd_trans (pow_dvd_pow p (by omega)) hd
      have hpi : 2 ≤ p ^ i := le_trans hp2 (Nat.le_self_pow (by omega) p)
      have hm : n % p ^ i = p ^ i - 1 := by
        have h1 : (n + 1) % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hdi
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p ^ i by omega)] at h1
        have h2 := Nat.mod_lt n (show 0 < p ^ i by omega)
        generalize n % p ^ i = r at h1 h2 ⊢
        rcases Nat.lt_or_ge (r + 1) (p ^ i) with h3 | h3
        · rw [Nat.mod_eq_of_lt h3] at h1; omega
        · omega
      rw [hm]
      omega

/-- valuation matching: p^e ∣ a + b, 0 < b < p^e, 0 < a gives equal p-valuations. -/
lemma vmatch (p e a b : ℕ) (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hbe : b < p ^ e)
    (hd : p ^ e ∣ a + b) : a.factorization p = b.factorization p := by
  set v := b.factorization p with hv
  have hvb : p ^ v ∣ b := Nat.ordProj_dvd b p
  have hve : v < e := by
    by_contra hc
    push Not at hc
    have : p ^ e ≤ b := le_trans (Nat.pow_le_pow_right hp.pos hc) (Nat.le_of_dvd hb hvb)
    omega
  have hnb : ¬ p ^ (v + 1) ∣ b := by
    rw [hp.pow_dvd_iff_le_factorization hb.ne']; omega
  have hva : p ^ v ∣ a := by
    have h1 : p ^ v ∣ a + b := dvd_trans (pow_dvd_pow p hve.le) hd
    exact (Nat.dvd_add_left hvb).mp h1
  have hna : ¬ p ^ (v + 1) ∣ a := by
    intro h
    have h1 : p ^ (v + 1) ∣ a + b := dvd_trans (pow_dvd_pow p (by omega)) hd
    exact hnb ((Nat.dvd_add_right h).mp h1)
  rw [hp.pow_dvd_iff_le_factorization ha.ne'] at hva hna
  omega

lemma partB (k n p e : ℕ) (hp : p.Prime) (hk : k + 1 < p ^ e) (hd : p ^ e ∣ n + 1) :
    k < n ∧ (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
  have hkn : k < n := by
    have := Nat.le_of_dvd (by omega) hd
    omega
  refine ⟨hkn, ?_⟩
  induction k with
  | zero =>
    rw [Nat.descFactorial_one, Nat.factorial_one]
    rw [vmatch p e n 1 hp (by omega) one_pos (by omega) hd]
  | succ k ih =>
    have ih' := ih (by omega) (by omega)
    rw [Nat.descFactorial_succ, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (by
        intro h0; rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega),
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [ih', vmatch p e (n - (k + 1)) (k + 1 + 1) hp (by omega) (by omega) hk
      (by rw [show n - (k + 1) + (k + 1 + 1) = n + 1 by omega]; exact hd)]


lemma big (k p : ℕ) (hp : p.Prime) (e : ℕ) (he : Nat.log p (k + 1) + 1 ≤ e) : k + 1 < p ^ e :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt (k + 1))
    (Nat.pow_le_pow_right hp.pos he)

theorem solH1 : (∀ n p e : ℕ, p.Prime → p ^ e ∣ n + 1 → e ≤ (n.centralBinom).factorization p) ∧ (∀ k n p e : ℕ, p.Prime → k + 1 < p ^ e → p ^ e ∣ n + 1 → k < n ∧ (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p) ∧ (∀ k B n : ℕ, 2 ≤ B → (∀ p : ℕ, p.Prime → p ≤ B → p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) ∣ n + 1) → k < n ∧ ∀ p : ℕ, p.Prime → p ≤ B → (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) := by
  refine ⟨fun n p e hp hd => partA n p e hp hd, fun k n p e hp hk hd => partB k n p e hp hk hd, ?_⟩
  intro k B n hB h
  have key : ∀ p : ℕ, p.Prime → p ≤ B → k < n ∧ (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p := by
    intro p hp hpB
    have hd := h p hp hpB
    have hk := big k p hp _ (le_max_right ((k + 1).factorial.factorization p) _)
    obtain ⟨hkn, heq⟩ := partB k n p _ hp hk hd
    refine ⟨hkn, ?_⟩
    rw [heq]
    exact le_trans (le_max_left _ _) (partA n p _ hp hd)
  exact ⟨(key 2 Nat.prime_two hB).1, fun p hp hpB => (key p hp hpB).2⟩

end LB3k33

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R33.H1 := LB3k33.solH1
