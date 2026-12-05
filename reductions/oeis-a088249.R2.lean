import OMAStatements.S_oeis_a088249
import Mathlib.Tactic

/-!
# Reduction R2 of A088249

A088249: smallest base-10 palindromic prime whose decimal expansion begins with the n-th prime,
or 0 if none.  Conjecture (OEIS comment): except for n = 1 and n = 3, a(n) = 0 iff the leading
decimal digit of prime(n) is in {2,4,5,6,8}.

The target is an iff for every n.  This file proves

* H1 -- the "easy" direction in full: a prime q that starts with 2, 4, 5, 6 or 8 has no
  palindromic prime extension at all (a palindrome beginning with such a q ends in 2, 4, 5, 6 or 8,
  so it is divisible by 2 or 5; the only such primes are 2 and 5, and they are shorter than q).
  Proved below from the digit lemmas (msd10 of a palindrome is its last digit, and the prefix
  condition forces the first digits to agree).

* H2 -- the hard existence direction for all primes q <= 300, proved below by computation:
  for each such prime that does not start with 2,4,5,6,8 an explicit palindromic prime
  beginning with it is exhibited (and checked by `decide`/`norm_num`).

* H3 -- the residual: the same existence statement for primes q > 300.  This is the open core.

`main` combines H1, H2 and H3 with the fact that `nthPrime n` is a prime different from 2 and 5
for n >= 1, n != 1, n != 3.
-/

namespace OMA.R_oeis_a088249_R2

open OMA.S_oeis_a088249

private lemma headD_eq_head! (l : List ℕ) : l.headD 0 = l.head! := by
  cases l with
  | nil => rfl
  | cons a as => rfl

private lemma msd10_rev_headD (m : ℕ) : msd10 m = (Nat.digits 10 m).reverse.headD 0 := by
  rw [msd10, List.getLastD_eq_getLast?, ← List.head?_reverse]
  cases h : (Nat.digits 10 m).reverse with
  | nil => rfl
  | cons a as => rfl

/-- For a palindrome, the most significant digit is the least significant one. -/
private lemma msd10_of_pal {p : ℕ} (hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p) :
    msd10 p = p % 10 := by
  rw [msd10_rev_headD, hpal, headD_eq_head!, Nat.head!_digits (b := 10) (by norm_num)]

/-- The prefix condition forces equal leading digits. -/
private lemma msd10_of_prefix {q p : ℕ} (hq : q ≠ 0)
    (h : (Nat.digits 10 q).reverse <+: (Nat.digits 10 p).reverse) : msd10 q = msd10 p := by
  rw [msd10_rev_headD, msd10_rev_headD]
  obtain ⟨t, ht⟩ := h
  have hq' : (Nat.digits 10 q).reverse ≠ [] := by
    simpa using Nat.digits_ne_nil_iff_ne_zero.mpr hq
  obtain ⟨a, as, ha⟩ : ∃ a as, (Nat.digits 10 q).reverse = a :: as := by
    cases hd : (Nat.digits 10 q).reverse with
    | nil => exact absurd hd hq'
    | cons a as => exact ⟨a, as, rfl⟩
  rw [ha] at ht ⊢
  rw [← ht]
  rfl

/-- The last digit of a prime in {2,4,5,6,8} makes the prime 2 or 5. -/
private lemma eq_two_or_five {p : ℕ} (hp : p.Prime)
    (hm : p % 10 ∈ ({2,4,5,6,8} : Finset ℕ)) : p = 2 ∨ p = 5 := by
  have hdiv : (p % 10 = 2 ∨ p % 10 = 4 ∨ p % 10 = 6 ∨ p % 10 = 8) → 2 ∣ p := by
    intro h; omega
  have hdiv5 : p % 10 = 5 → 5 ∣ p := by
    intro h; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h
  · left; exact (Nat.Prime.dvd_iff_eq (p := p) (a := 2) hp (by norm_num)).mp (hdiv (Or.inl h))
  · left; exact (Nat.Prime.dvd_iff_eq (p := p) (a := 2) hp (by norm_num)).mp (hdiv (Or.inr (Or.inl h)))
  · right; exact (Nat.Prime.dvd_iff_eq (p := p) (a := 5) hp (by norm_num)).mp (hdiv5 h)
  · left; exact (Nat.Prime.dvd_iff_eq (p := p) (a := 2) hp (by norm_num)).mp (hdiv (Or.inr (Or.inr (Or.inl h))))
  · left; exact (Nat.Prime.dvd_iff_eq (p := p) (a := 2) hp (by norm_num)).mp (hdiv (Or.inr (Or.inr (Or.inr h))))

private lemma not_exists_of_msd_mem {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5)
    (hm : msd10 q ∈ ({2,4,5,6,8} : Finset ℕ)) :
    ¬ ∃ p, IsPalindromicPrimeStartingWith q p := by
  rintro ⟨p, hpprime, hpal, hpre⟩
  have hq0 : q ≠ 0 := hq.ne_zero
  have e1 : msd10 q = msd10 p := msd10_of_prefix hq0 hpre
  have e2 : msd10 p = p % 10 := msd10_of_pal hpal
  have hmod : p % 10 ∈ ({2,4,5,6,8} : Finset ℕ) := by rw [← e2, ← e1]; exact hm
  have hp25 : p = 2 ∨ p = 5 := eq_two_or_five hpprime hmod
  have hlenp : (Nat.digits 10 p).length ≤ 1 := by
    rcases hp25 with rfl | rfl <;> decide
  have hpq : (Nat.digits 10 q).length ≤ (Nat.digits 10 p).length := by
    simpa using hpre.length_le
  have hq10 : q < 10 := by
    have h1 : (Nat.digits 10 q).length ≤ 1 := le_trans hpq hlenp
    have h2' := (Nat.digits_length_le_iff (b := 10) (k := 1) (by norm_num) q).mp h1
    simpa using h2'
  have hdigq : Nat.digits 10 q = [q] := Nat.digits_of_lt 10 q hq0 hq10
  have hmsdq : msd10 q = q := by simp [msd10, hdigq]
  rw [hmsdq] at hm
  have hq9 : q ≤ 9 := by omega
  interval_cases q <;> first | exact h2 rfl | exact h5 rfl | exact absurd hq (by decide) | exact absurd hm (by decide)


set_option maxRecDepth 50000 in
private lemma block_0_49 : ∀ q : ℕ, 0 ≤ q → q ≤ 49 → q.Prime →
    msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p := by
  intro q hqlo hqhi hq hm
  interval_cases q
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 2 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact ⟨3, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 5 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact ⟨7, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨11311, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨131, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨17471, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨191, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 23 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 29 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact ⟨313, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨373, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 41 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 43 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 47 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)

set_option maxRecDepth 50000 in
private lemma block_50_99 : ∀ q : ℕ, 50 ≤ q → q ≤ 99 → q.Prime →
    msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p := by
  intro q hqlo hqhi hq hm
  interval_cases q
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 53 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 59 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 61 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 67 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨71317, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨73037, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨797, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 83 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 89 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨97379, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)

set_option maxRecDepth 50000 in
private lemma block_100_149 : ∀ q : ℕ, 100 ≤ q → q ≤ 149 → q.Prime →
    msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p := by
  intro q hqlo hqhi hq hm
  interval_cases q
  · exact absurd hq (by decide)
  · exact ⟨101030101, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨10301, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1074701, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨1092901, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨11311, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨12721, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1311131, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1371731, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨13931, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1490941, by norm_num, by decide, by decide⟩

set_option maxRecDepth 50000 in
private lemma block_150_199 : ∀ q : ℕ, 150 ≤ q → q ≤ 199 → q.Prime →
    msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p := by
  intro q hqlo hqhi hq hm
  interval_cases q
  · exact absurd hq (by decide)
  · exact ⟨1513151, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1572751, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨16361, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1670761, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1730371, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨17971, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨18181, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1917191, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨19391, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact ⟨1970791, by norm_num, by decide, by decide⟩
  · exact absurd hq (by decide)
  · exact ⟨19991, by norm_num, by decide, by decide⟩

set_option maxRecDepth 50000 in
private lemma block_200_249 : ∀ q : ℕ, 200 ≤ q → q ≤ 249 → q.Prime →
    msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p := by
  intro q hqlo hqhi hq hm
  interval_cases q
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 211 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 223 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 227 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 229 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 233 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 239 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 241 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)

set_option maxRecDepth 50000 in
private lemma block_250_299 : ∀ q : ℕ, 250 ≤ q → q ≤ 299 → q.Prime →
    msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p := by
  intro q hqlo hqhi hq hm
  interval_cases q
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 251 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 257 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 263 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 269 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 271 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 277 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 281 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 283 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd (by decide : msd10 293 ∈ ({2,4,5,6,8} : Finset ℕ)) hm
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)

set_option maxRecDepth 50000 in
private lemma block_300_300 : ∀ q : ℕ, 300 ≤ q → q ≤ 300 → q.Prime →
    msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p := by
  intro q hqlo hqhi hq hm
  interval_cases q
  · exact absurd hq (by decide)

/-- The easy direction: no palindrome starting with a prime that starts with 2,4,5,6,8. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → msd10 q ∈ ({2,4,5,6,8} : Finset ℕ) → ¬ ∃ p, IsPalindromicPrimeStartingWith q p

/-- The existence direction for all primes q <= 300 (proved below by computation). -/
def H2 : Prop := ∀ q : ℕ, q ≤ 300 → q.Prime → msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p

/-- The residual existence direction for primes q > 300. -/
def H3 : Prop := ∀ q : ℕ, 300 < q → q.Prime → msd10 q ∉ ({2,4,5,6,8} : Finset ℕ) → ∃ p, IsPalindromicPrimeStartingWith q p

theorem easy_part : H1 := fun q hq h2 h5 hm => not_exists_of_msd_mem hq h2 h5 hm

theorem finite_part : H2 := by
  intro q hqB hq hm
  by_cases h49 : q ≤ 49
  · exact block_0_49 q (by omega) h49 hq hm
  by_cases h99 : q ≤ 99
  · exact block_50_99 q (by omega) h99 hq hm
  by_cases h149 : q ≤ 149
  · exact block_100_149 q (by omega) h149 hq hm
  by_cases h199 : q ≤ 199
  · exact block_150_199 q (by omega) h199 hq hm
  by_cases h249 : q ≤ 249
  · exact block_200_249 q (by omega) h249 hq hm
  by_cases h299 : q ≤ 299
  · exact block_250_299 q (by omega) h299 hq hm
  · exact block_300_300 q (by omega) (by omega) hq hm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a088249.main := by
  intro h1 h2 h3 n hn1 hn2 hn3
  have hq : (nthPrime n).Prime := by
    unfold nthPrime
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hq2 : nthPrime n ≠ 2 := by
    intro h
    have h' : Nat.nth Nat.Prime (n - 1) = Nat.nth Nat.Prime 0 := by
      rw [Nat.nth_prime_zero_eq_two]; exact h
    have hn : n - 1 = 0 := Nat.nth_injective Nat.infinite_setOfPred_prime h'
    omega
  have hq5 : nthPrime n ≠ 5 := by
    intro h
    have h' : Nat.nth Nat.Prime (n - 1) = Nat.nth Nat.Prime 2 := by
      rw [Nat.nth_prime_two_eq_five]; exact h
    have hn : n - 1 = 2 := Nat.nth_injective Nat.infinite_setOfPred_prime h'
    omega
  by_cases hm : msd10 (nthPrime n) ∈ ({2,4,5,6,8} : Finset ℕ)
  · exact ⟨fun _ => hm, fun _ => h1 (nthPrime n) hq hq2 hq5 hm⟩
  · refine ⟨?_, fun hmem => absurd hmem hm⟩
    intro hno
    by_cases hle : nthPrime n ≤ 300
    · exact absurd (h2 (nthPrime n) hle hq hm) hno
    · exact absurd (h3 (nthPrime n) (by omega) hq hm) hno

end OMA.R_oeis_a088249_R2
