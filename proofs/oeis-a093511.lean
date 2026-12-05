import OMAStatements.S_oeis_a093511

/-!
Proof of McEachen's A093511 prime-bookend conjecture (June 12, 2024).
Sources: https://oeis.org/A093511 and its revision 5, containing genit.
The one-sided CA convention is from Adorjan (2004), Section 5, Remark 8.
Credit: @rgoldman73-dev (Codex).

For any consecutive primes p<q, p>=5, evaluate Rule 45 at the two
bookends and at the interior positions. The interior's middle prime
indicator is zero, and the outer indicators can be one only at p and q.
The four cases give precisely the proposed twin/non-twin rule.
Euclid's theorem and a maximal prime below n place every n>=6 in one
such interval. The five small positive positions are checked separately.
Equality of the two member predicates gives equality of their increasing
enumerations, without any finite cutoff.
-/

namespace OMA.A093511Proof
open OMA.S_oeis_a093511

lemma prime_neighbors (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ (p - 1).Prime ∧ ¬ (p + 1).Prime := by
  have hodd := hp.eq_two_or_odd
  constructor
  · intro h
    have hodd' := h.eq_two_or_odd
    omega
  · intro h
    have hodd' := h.eq_two_or_odd
    omega

lemma local_rule (p q n : ℕ) (h5 : 5 ≤ p) (hc : consecutive p q)
    (hl : p + 1 ≤ n) (hr : n ≤ q + 1) :
    cell n ↔ (q = p + 2 ∨ (n ≠ p + 2 ∧ n ≠ q)) := by
  rcases hc with ⟨hp, hq, hpq, hgap⟩
  have hq5 : 5 ≤ q := by omega
  have ho1 := hp.eq_two_or_odd
  have ho2 := hq.eq_two_or_odd
  have hdist : p + 2 ≤ q := by omega
  rcases prime_neighbors p hp h5 with ⟨hpm, hpp⟩
  rcases prime_neighbors q hq hq5 with ⟨hqm, hqp⟩
  by_cases hleft : n = p + 1
  · subst n
    have hsub : p + 1 - 2 = p - 1 := by omega
    have hkeep : q = p + 2 ∨ (p + 1 ≠ p + 2 ∧ p + 1 ≠ q) := by omega
    norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow, cell, primeBit, hsub, hp, hpm, hpp, hkeep]
    omega
  by_cases hright : n = q + 1
  · subst n
    have hsub : q + 1 - 2 = q - 1 := by omega
    have hkeep : q = p + 2 ∨ (q + 1 ≠ p + 2 ∧ q + 1 ≠ q) := by omega
    norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow, cell, primeBit, hsub, hq, hqm, hqp, hkeep]
    omega
  have hn1 : ¬ (n - 1).Prime := hgap _ (by omega) (by omega)
  have hn2 : (n - 2).Prime ↔ n = p + 2 := by
    constructor
    · intro h
      by_contra hne
      exact hgap _ (by omega) (by omega) h
    · intro h
      simpa [h] using hp
  have hn : n.Prime ↔ n = q := by
    constructor
    · intro h
      by_contra hne
      exact hgap _ (by omega) (by omega) h
    · intro h
      simpa [h] using hq
  simp only [cell, primeBit, hn1, if_false, hn2, hn]
  split_ifs <;> norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega

lemma bracket (n : ℕ) (hn : 6 ≤ n) :
    ∃ p q : ℕ, 5 ≤ p ∧ consecutive p q ∧ p + 1 ≤ n ∧ n ≤ q + 1 := by
  let p := Nat.findGreatest Nat.Prime (n - 1)
  have hp : p.Prime := Nat.findGreatest_spec (by omega : 5 ≤ n - 1) (by norm_num)
  have hp5 : 5 ≤ p := Nat.le_findGreatest (by omega : 5 ≤ n - 1) (by norm_num)
  have hple : p ≤ n - 1 := Nat.findGreatest_le _
  have ex := Nat.exists_infinite_primes (p + 1)
  let q := Nat.find ex
  have hqspec : p + 1 ≤ q ∧ q.Prime := Nat.find_spec ex
  have hqgt : n - 1 < q := by
    by_contra h
    have hf := Nat.findGreatest_is_greatest (by omega : p < q) (by omega : q ≤ n - 1)
    exact hf hqspec.2
  refine ⟨p, q, hp5, ⟨hp, hqspec.2, by omega, ?_⟩, by omega, by omega⟩
  intro r hpr hrq hprime
  exact Nat.find_min ex hrq ⟨by omega, hprime⟩

lemma tail_equiv (n : ℕ) (hn : 6 ≤ n) : transformed n ↔ bookend n := by
  constructor
  · intro h
    obtain ⟨p, q, hp, hc, hl, hr⟩ := bracket n hn
    exact ⟨p, q, hp, hc, hl, hr, (local_rule p q n hp hc hl hr).mp h.2⟩
  · rintro ⟨p, q, hp, hc, hl, hr, h⟩
    exact ⟨by omega, (local_rule p q n hp hc hl hr).mpr h⟩

lemma members_equiv (n : ℕ) : transformed n ↔ constructed n := by
  by_cases hn : 6 ≤ n
  · have h1 : n ≠ 1 := by omega
    have h3 : n ≠ 3 := by omega
    have h5 : n ≠ 5 := by omega
    simpa [constructed, h1, h3, h5] using tail_equiv n hn
  · have hb : ¬ bookend n := by
      rintro ⟨p, q, hp, hc, hl, hr, h⟩
      omega
    interval_cases n <;> norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow, transformed, cell, primeBit, constructed, hb]

theorem result (n : ℕ) : a n = b n := by
  have h : transformed = constructed := funext fun m => propext (members_equiv m)
  simp [a, b, h]

end OMA.A093511Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a093511.main := by
  intro n _hn
  exact OMA.A093511Proof.result n
