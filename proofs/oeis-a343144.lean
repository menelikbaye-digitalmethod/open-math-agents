import OMAStatements.S_oeis_a343144
import Mathlib

namespace ZetaAux

lemma card_div_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) : (q ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]

lemma isSquare_of_odd_card {m : ℕ} (hm : m ≠ 0) (h : Odd m.divisors.card) : IsSquare m := by
  by_cases hall : ∀ p, Even (m.factorization p)
  · have key : m = (∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)) ^ 2 := by
      rw [← Finset.prod_pow]
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul]
      congr 1
      obtain ⟨r, hr⟩ := hall p
      omega
    exact ⟨_, key.trans (sq _)⟩
  · exfalso
    push Not at hall
    obtain ⟨p, hp⟩ := hall
    rw [Nat.not_even_iff_odd] at hp
    have hne : m.factorization p ≠ 0 := by
      rintro h0; rw [h0] at hp; exact absurd hp (by decide)
    have hmem : p ∈ m.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
    have hdvd : (m.factorization p + 1) ∣ m.divisors.card := by
      rw [Nat.card_divisors hm]
      exact Finset.dvd_prod_of_mem _ hmem
    have hev : Even (m.factorization p + 1) := hp.add_one
    have : Even m.divisors.card := (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hev).trans hdvd))
    exact (Nat.not_even_iff_odd.mpr h) this

lemma eq_prime_pow_of_card_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (h : m.divisors.card = p) :
    ∃ q, q.Prime ∧ m = q ^ (p - 1) := by
  have hm1 : m ≠ 1 := by
    rintro rfl; simp at h; exact hp.one_lt.ne h
  obtain ⟨q, hq⟩ : m.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [Nat.primeFactors_eq_empty] at he
    omega
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have honly : ∀ r ∈ m.primeFactors, r = q := by
    intro r hr
    by_contra hrq
    have hsub : ({q, r} : Finset ℕ) ⊆ m.primeFactors := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => m.factorization x + 1) hsub
    rw [← Nat.card_divisors hm, h, Finset.prod_pair (Ne.symm hrq)] at hd
    have h1 : m.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hq
    have h2 : m.factorization r ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr
    rcases (Nat.dvd_prime hp).mp hd with h3 | h3
    · have := Nat.eq_one_of_mul_eq_one_right h3; omega
    · have hpp := hp
      rw [← h3] at hpp
      rcases Nat.prime_mul_iff.mp hpp with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
  have hfac : m.factorization = Finsupp.single q (m.factorization q) := by
    ext r
    by_cases hrq : r = q
    · subst hrq; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hrq)]
      by_contra hne
      have : r ∈ m.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact hrq (honly r this)
  have hmq := Nat.eq_pow_of_factorization_eq_single hm hfac
  refine ⟨q, hqp, ?_⟩
  have hc := card_div_prime_pow hqp (m.factorization q)
  rw [← hmq, h] at hc
  rw [hmq]; congr 1; omega

end ZetaAux

open OMA.S_oeis_a343144 in
theorem OMA.solution : type_of% @OMA.S_oeis_a343144.main := by
  refine ⟨?_, ?_⟩
  · intro n _ hn
    have hne : {m : ℕ | 0 < m ∧ tau m = n ∧ tau (m + 1) = n + 1}.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      exact hn (by unfold a; rw [he, Nat.sInf_empty])
    have hmem := Nat.sInf_mem hne
    change 0 < a n ∧ tau (a n) = n ∧ tau (a n + 1) = n + 1 at hmem
    obtain ⟨h0, h1, h2⟩ := hmem
    rcases Nat.even_or_odd n with he | ho
    · right
      exact ZetaAux.isSquare_of_odd_card (by omega) (by unfold tau at h2; rw [h2]; exact he.add_one)
    · left
      exact ZetaAux.isSquare_of_odd_card (by omega) (by unfold tau at h1; rw [h1]; exact ho)
  · intro p hp
    have hS : ∀ m, m ∈ {m : ℕ | 0 < m ∧ tau m = p ∧ tau (m + 1) = p + 1} ↔
        ∃ q ∈ {q : ℕ | q.Prime ∧ tau (q ^ (p - 1) + 1) = p + 1}, m = q ^ (p - 1) := by
      intro m
      constructor
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hq, rfl⟩ := ZetaAux.eq_prime_pow_of_card_prime (by omega) hp h1
        exact ⟨q, ⟨hq, h2⟩, rfl⟩
      · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
        refine ⟨pow_pos hq.pos _, ?_, h2⟩
        unfold tau; rw [ZetaAux.card_div_prime_pow hq]; have := hp.two_le; omega
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq⟩
      have hT : {q : ℕ | q.Prime ∧ tau (q ^ (p - 1) + 1) = p + 1}.Nonempty := ⟨q, hq⟩
      have hq0 := Nat.sInf_mem hT
      have hin : (sInf {q : ℕ | q.Prime ∧ tau (q ^ (p - 1) + 1) = p + 1}) ^ (p - 1) ∈
          {m : ℕ | 0 < m ∧ tau m = p ∧ tau (m + 1) = p + 1} := (hS _).mpr ⟨_, hq0, rfl⟩
      apply le_antisymm
      · exact Nat.sInf_le hin
      · have hSm := Nat.sInf_mem ⟨_, hin⟩
        obtain ⟨r, hr, hreq⟩ := (hS _).mp hSm
        unfold a; rw [hreq]
        exact Nat.pow_le_pow_left (Nat.sInf_le hr) _
    · intro hno
      have he : {m : ℕ | 0 < m ∧ tau m = p ∧ tau (m + 1) = p + 1} = ∅ := by
        ext m
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hm
        obtain ⟨q, hq, _⟩ := (hS m).mp hm
        exact hno ⟨q, hq⟩
      unfold a; rw [he, Nat.sInf_empty]
