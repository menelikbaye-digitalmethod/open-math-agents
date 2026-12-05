import OMAStatements.S_wp_is_509_203_the_lowest_riesel_number

/-!
# Is 509,203 the lowest Riesel number?  Reduction to the 41 remaining candidates

The target is `IsRieselNumber 509203 ∧ ∀ k < 509203, ¬ IsRieselNumber k`, where `IsRieselNumber k`
means: `k` is odd and `k * 2 ^ n - 1` is not prime for any `n ≥ 1`.

## Proved in this file (no hypothesis used)

* `isRieselNumber_509203`: `509203` is a Riesel number (Riesel, 1956), by the classical covering set
  `{3, 5, 7, 13, 17, 241}`.  The multiplicative order of `2` modulo each of these primes divides `24`
  (`2 ^ 24 - 1 = 3 ^ 2 * 5 * 7 * 13 * 17 * 241`), so the residues of `509203 * 2 ^ n` are periodic
  in `n` with period `24`, and for each residue `r` of `n` modulo `24` one prime of the set divides
  `509203 * 2 ^ r - 1` (`cover_table`, checked by `decide`):

      n even            : 3        n ≡ 1  (mod 4)  : 5        n ≡ 11 (mod 12) : 7
      n ≡ 7  (mod 12)   : 13       n ≡ 15 (mod 24) : 17       n ≡ 3  (mod 24) : 241

  Since `509203 * 2 ^ n - 1 ≥ 509202 > 241`, the divisor is proper and the number is not prime
  (`not_prime_509203`, for every `n`, including `n = 0`).
* `not_isRieselNumber_of_even`: an even `k` is not a Riesel number (the definition asks for odd `k`).
* `main`: the glue.  For odd `k < 509203`, a prime `k * 2 ^ n - 1` with `n ≥ 1` contradicts
  `IsRieselNumber k`; such a prime is supplied by `H2` if `k` is in the candidate list and by `H1`
  otherwise.  Conversely the second half of the target implies both `H1` and `H2`, so nothing is
  lost: the target is equivalent to `H1 ∧ H2`.

## Assumed

* `H1` (known, by published computations; NOT proved here): every odd `k < 509203` outside the
  candidate list has a prime `k * 2 ^ n - 1` with `n ≥ 1`.  This is the accumulated record of the
  searches for the Riesel problem, as PrimeGrid states it: `a prime of the form k*2^n-1 must be
  found for each of the positive integer k's less than 509203. As of August 4, 2024, there remain
  41 k's for which no primes have been found.`  According to Wikipedia, the Riesel Sieve project
  started with 101 candidates `k`; the 60 that are not among the 41 have been eliminated since by
  Riesel Sieve, PrimeGrid or outside persons.  The witnesses are huge (the latest one,
  `107347 * 2 ^ 23427517 - 1`, has 7,052,391 digits), far beyond anything that can be checked in
  Lean; this file takes the statement as a hypothesis and relies on the sources for it.
  (For odd `k`, a prime at `n = 0` would be `k - 1 = 2`, that is `k = 3`, and `3 * 2 ^ 1 - 1 = 5`;
  so the restriction `n ≥ 1` costs nothing.)
* `H2` (OPEN): each of the 41 candidates has a prime `k * 2 ^ n - 1` with `n ≥ 1`.  These are the
  `k` for which no such prime is known; PrimeGrid's Riesel Problem project is searching them (on
  its statistics page of 29 November 2026 the work in progress for each of the 41 lies between
  `n = 17.1` and `17.2` million).

## The candidate list: source and date

The 41 values of `k` are the remaining `k` of the Riesel problem, read on 29 November 2026 from

* PrimeGrid, The Riesel Problem statistics, https://www.primegrid.com/stats_trp_llr.php
  (page generated 29 November 2026): of the 64 sequences listed, 23 have a prime and these 41 have
  none.  This is the primary source.
* PrimeGrid, About the Riesel Problem, https://www.primegrid.com/forum_thread.php?id=1731
  (last modified 25 August 2024): `As of August 4, 2024, there remain 41 k's for which no primes
  have been found`, followed by the same 41 values.
* Wikipedia, Riesel number, https://en.wikipedia.org/wiki/Riesel_number (read 29 November 2026):
  section `Riesel problem` lists the same 41 values.  (A table further down the same article,
  about Riesel numbers to other bases, still lists `107347` among the remaining `k` for base 2;
  that entry is out of date: the prime `107347 * 2 ^ 23427517 - 1`, found by Ryan Propper on
  4 August 2024, is recorded by both PrimeGrid pages and by the article's own text.)

The three lists agree, so the list used here is exactly the current one.  If a prime is found for
one of the 41 after 29 November 2026, `H1` and `H2` stay correct as stated (that case of `H2` simply
becomes known).
-/

namespace OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

open OMA.S_wp_is_509_203_the_lowest_riesel_number

/-- Known by published computations (not proved here): every odd `k < 509203` outside the list of
41 remaining candidates has a prime `k * 2 ^ n - 1` with `n ≥ 1`. -/
def H1 : Prop := ∀ k : ℕ, Odd k → k < 509203 → k ∉ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ) → ∃ n : ℕ, 1 ≤ n ∧ (k * 2 ^ n - 1).Prime

/-- Open: each of the 41 remaining candidates of the Riesel problem has a prime `k * 2 ^ n - 1`
with `n ≥ 1`. -/
def H2 : Prop := ∀ k ∈ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ), ∃ n : ℕ, 1 ≤ n ∧ (k * 2 ^ n - 1).Prime

/-- If `2 ^ 24 ≡ 1 (mod p)`, the residue of `509203 * 2 ^ n` modulo `p` depends only on
`n mod 24`. -/
lemma mul_two_pow_periodic (p n : ℕ) (hp : 2 ^ 24 ≡ 1 [MOD p]) :
    509203 * 2 ^ n ≡ 509203 * 2 ^ (n % 24) [MOD p] := by
  have h1 : (2 ^ 24) ^ (n / 24) ≡ 1 [MOD p] := by
    have h := hp.pow (n / 24)
    rwa [one_pow] at h
  have h2 : 2 ^ n = (2 ^ 24) ^ (n / 24) * 2 ^ (n % 24) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h3 := (h1.mul_right (2 ^ (n % 24))).mul_left 509203
  rw [one_mul] at h3
  rw [h2]
  exact h3

/-- The covering table: for each residue `r` modulo `24` there is a prime `p` in
`{3, 5, 7, 13, 17, 241}` with `2 ^ 24 ≡ 1` and `509203 * 2 ^ r ≡ 1` modulo `p`. -/
lemma cover_table : ∀ r < 24, ∃ p ∈ [3, 5, 7, 13, 17, 241],
    2 ^ 24 % p = 1 ∧ 509203 * 2 ^ r % p = 1 := by
  decide

/-- For every `n`, one of `3, 5, 7, 13, 17, 241` divides `509203 * 2 ^ n - 1`. -/
lemma covering (n : ℕ) : ∃ p : ℕ, 1 < p ∧ p ≤ 241 ∧ p ∣ 509203 * 2 ^ n - 1 := by
  obtain ⟨p, hp, h24, hr⟩ := cover_table (n % 24) (Nat.mod_lt n (by norm_num))
  have hb : 1 < p ∧ p ≤ 241 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hb.1
  have hp24 : 2 ^ 24 ≡ 1 [MOD p] := by
    show 2 ^ 24 % p = 1 % p
    rw [h24, h1p]
  have hres : 509203 * 2 ^ (n % 24) ≡ 1 [MOD p] := by
    show 509203 * 2 ^ (n % 24) % p = 1 % p
    rw [hr, h1p]
  have hmod : 509203 * 2 ^ n ≡ 1 [MOD p] := (mul_two_pow_periodic p n hp24).trans hres
  have hpos : 1 ≤ 509203 * 2 ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact ⟨p, hb.1, hb.2, (Nat.modEq_iff_dvd' hpos).mp hmod.symm⟩

/-- `509203 * 2 ^ n - 1` is never prime: it has a divisor `p` with `1 < p ≤ 241`, and it is at
least `509202`. -/
lemma not_prime_509203 (n : ℕ) : ¬ (509203 * 2 ^ n - 1).Prime := by
  obtain ⟨p, hp1, hp2, hdvd⟩ := covering n
  intro hprime
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hbig : 509203 * 1 ≤ 509203 * 2 ^ n := Nat.mul_le_mul_left 509203 hpow
  rcases (Nat.dvd_prime hprime).mp hdvd with h | h
  · omega
  · omega

/-- `509203` is a Riesel number (Riesel, 1956). -/
lemma isRieselNumber_509203 : IsRieselNumber 509203 :=
  ⟨⟨254601, by norm_num⟩, fun n _ => not_prime_509203 n⟩

/-- An even number is not a Riesel number: the definition asks for an odd `k`. -/
lemma not_isRieselNumber_of_even {k : ℕ} (hk : Even k) : ¬ IsRieselNumber k :=
  fun h => Nat.not_odd_iff_even.mpr hk h.1

/-- `509203` is the lowest Riesel number, given a prime `k * 2 ^ n - 1` (`n ≥ 1`) for every odd
`k < 509203`: outside the candidate list by `H1` (known), inside it by `H2` (open). -/
theorem main : H1 → H2 → type_of% @OMA.S_wp_is_509_203_the_lowest_riesel_number.main := by
  intro h1 h2
  refine ⟨isRieselNumber_509203, fun k hk hR => ?_⟩
  have key : ∃ n : ℕ, 1 ≤ n ∧ (k * 2 ^ n - 1).Prime := by
    by_contra hne
    exact hne (h1 k hR.1 hk (fun hmem => hne (h2 k hmem)))
  obtain ⟨n, hn, hp⟩ := key
  exact hR.2 n hn hp

end OMA.R_wp_is_509_203_the_lowest_riesel_number_R1
