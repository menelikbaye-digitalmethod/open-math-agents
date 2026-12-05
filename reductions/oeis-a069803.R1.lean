import OMAStatements.S_oeis_a069803
import Mathlib

-- Reduction oeis-a069803.R1 of A069803: the palindromic primes whose next prime is also a
-- palindrome are exactly 2, 3, 5, 7, 181, 787, 919.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A069803 to palindromes with at least five digits
Credit: @loopstudioapp

Proved here: the seven listed primes qualify, and no other prime below 1000 does (finite check
of the 20 palindromic primes below 1000 and their next primes). For p >= 1000: a palindrome with
an even number of digits is divisible by 11, so p has an odd number of digits, hence p >= 10^4.
By Bertrand the next prime q satisfies q <= 2p, and q also has an odd number of digits.
Left: no such pair with 10^4 <= p < 10^5 (H1, a finite check) and none with p >= 10^5 (H2).
-/

namespace OMA.R_oeis_a069803_R1

open OMA.S_oeis_a069803

def H1 : Prop := ∀ p q : ℕ, 10 ^ 4 ≤ p → p < 10 ^ 5 → p.Prime → IsPalindrome p →
    IsNextPrime p q → IsPalindrome q → False

def H2 : Prop := ∀ p q : ℕ, 10 ^ 5 ≤ p → p.Prime → IsPalindrome p →
    IsNextPrime p q → IsPalindrome q → q ≤ 2 * p →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 q).length → False

lemma next_unique {p q q' : ℕ} (h : IsNextPrime p q) (h' : IsNextPrime p q') : q = q' := by
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exact absurd h.1 (h'.2.2 q h.2.1 hlt)
  · exact heq
  · exact absurd h'.1 (h.2.2 q' h'.2.1 hgt)

lemma pal_primes : ∀ p < 1000, p.Prime → (Nat.digits 10 p).reverse = Nat.digits 10 p →
    p ∈ ([2, 3, 5, 7, 11, 101, 131, 151, 181, 191, 313, 353, 373, 383, 727, 757, 787, 797,
      919, 929] : List ℕ) := by
  decide +kernel

lemma next_table : ∀ t ∈ ([(2, 3), (3, 5), (5, 7), (7, 11), (11, 13), (101, 103), (131, 137),
    (151, 157), (181, 191), (191, 193), (313, 317), (353, 359), (373, 379), (383, 389),
    (727, 733), (757, 761), (787, 797), (797, 809), (919, 929), (929, 937)] : List (ℕ × ℕ)),
    t.2.Prime ∧ t.1 < t.2 ∧ ∀ r < t.2, t.1 < r → ¬ r.Prime := by
  decide +kernel

lemma bad_table : ∀ q ∈ ([13, 103, 137, 157, 193, 317, 359, 379, 389, 733, 761, 809, 937] :
    List ℕ), (Nat.digits 10 q).reverse ≠ Nat.digits 10 q := by
  decide +kernel

lemma good_table : ∀ q ∈ ([2, 3, 5, 7, 11, 181, 191, 787, 797, 919, 929] : List ℕ),
    (Nat.digits 10 q).reverse = Nat.digits 10 q ∧ q.Prime := by
  decide +kernel

lemma next_of_table {p q : ℕ} (h : (p, q) ∈ ([(2, 3), (3, 5), (5, 7), (7, 11), (11, 13),
    (101, 103), (131, 137), (151, 157), (181, 191), (191, 193), (313, 317), (353, 359),
    (373, 379), (383, 389), (727, 733), (757, 761), (787, 797), (797, 809), (919, 929),
    (929, 937)] : List (ℕ × ℕ))) : IsNextPrime p q := by
  obtain ⟨h1, h2, h3⟩ := next_table (p, q) h
  exact ⟨h1, h2, fun r hr1 hr2 => h3 r hr2 hr1⟩

lemma bad_next : ∀ p ∈ ([11, 101, 131, 151, 191, 313, 353, 373, 383, 727, 757, 797, 929] :
    List ℕ), ∃ q ∈ ([13, 103, 137, 157, 193, 317, 359, 379, 389, 733, 761, 809, 937] : List ℕ),
      (p, q) ∈ ([(2, 3), (3, 5), (5, 7), (7, 11), (11, 13),
    (101, 103), (131, 137), (151, 157), (181, 191), (191, 193), (313, 317), (353, 359),
    (373, 379), (383, 389), (727, 733), (757, 761), (787, 797), (797, 809), (919, 929),
    (929, 937)] : List (ℕ × ℕ)) ∧ (Nat.digits 10 q).reverse ≠ Nat.digits 10 q := by
  decide +kernel

lemma no_pal_next {p q : ℕ} (hm : p ∈ ([11, 101, 131, 151, 191, 313, 353, 373, 383, 727, 757,
    797, 929] : List ℕ)) (hq : IsNextPrime p q) : ¬ IsPalindrome q := by
  obtain ⟨q0, _, hpair, hnp⟩ := bad_next p hm
  rw [next_unique hq (next_of_table hpair)]
  exact hnp

lemma odd_len {n : ℕ} (hn : n.Prime) (h11 : n ≠ 11) (hpal : IsPalindrome n) :
    Odd (Nat.digits 10 n).length := by
  by_contra he
  rw [Nat.not_odd_iff_even] at he
  have h := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal) he
  rcases hn.eq_one_or_self_of_dvd 11 h with h' | h'
  · omega
  · exact h11 h'.symm

lemma len_eq_four {n : ℕ} (h1 : 1000 ≤ n) (h2 : n < 10 ^ 4) : (Nat.digits 10 n).length = 4 := by
  rw [Nat.digits_len 10 n (by norm_num) (by omega)]
  have : Nat.log 10 n = 3 := by
    rw [Nat.log_eq_iff (by norm_num)]
    constructor <;> simp <;> omega
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069803.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hpal, q, hq, hqpal⟩
    by_cases hsmall : p < 1000
    · have hm := pal_primes p hsmall hp hpal
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (simp; done)
        | exact absurd hqpal (no_pal_next (by simp) hq)
    · push_neg at hsmall
      have hp11 : p ≠ 11 := by omega
      have hlp := odd_len hp hp11 hpal
      have hp4 : 10 ^ 4 ≤ p := by
        by_contra hc
        push_neg at hc
        rw [len_eq_four hsmall hc] at hlp
        exact absurd hlp (by decide)
      obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
      have hq2 : q ≤ 2 * p := by
        by_contra hc
        push_neg at hc
        exact hq.2.2 r hpr (by omega) hr
      have hlq := odd_len hq.1 (by have := hq.2.1; omega) hqpal
      by_cases h5 : p < 10 ^ 5
      · exact (h1 p q hp4 h5 hp hpal hq hqpal).elim
      · push_neg at h5
        exact (h2 p q h5 hp hpal hq hqpal hq2 hlp hlq).elim
  · intro h
    have hm : (p ∈ ([2, 3, 5, 7, 181, 787, 919] : List ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(good_table 2 (by simp)).2, (good_table 2 (by simp)).1, 3,
        next_of_table (by simp), (good_table 3 (by simp)).1⟩
    · exact ⟨(good_table 3 (by simp)).2, (good_table 3 (by simp)).1, 5,
        next_of_table (by simp), (good_table 5 (by simp)).1⟩
    · exact ⟨(good_table 5 (by simp)).2, (good_table 5 (by simp)).1, 7,
        next_of_table (by simp), (good_table 7 (by simp)).1⟩
    · exact ⟨(good_table 7 (by simp)).2, (good_table 7 (by simp)).1, 11,
        next_of_table (by simp), (good_table 11 (by simp)).1⟩
    · exact ⟨(good_table 181 (by simp)).2, (good_table 181 (by simp)).1, 191,
        next_of_table (by simp), (good_table 191 (by simp)).1⟩
    · exact ⟨(good_table 787 (by simp)).2, (good_table 787 (by simp)).1, 797,
        next_of_table (by simp), (good_table 797 (by simp)).1⟩
    · exact ⟨(good_table 919 (by simp)).2, (good_table 919 (by simp)).1, 929,
        next_of_table (by simp), (good_table 929 (by simp)).1⟩

end OMA.R_oeis_a069803_R1
