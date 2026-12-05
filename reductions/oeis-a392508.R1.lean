import OMAStatements.S_oeis_a392508

/-!
Reduction oeis-a392508.R1 of A392508 (iterating p -> gpf(2p + nextprime(p)) reaches 5).

Every iterate is a prime, and every prime is prime(n) for some n, so it suffices to show
that every prime p reaches 5. Let p' be the next prime after p and s = 2p + p'. By
Bertrand's postulate p' is at most 2p, so s is at most 4p, and s is odd since p' is an odd
prime. Write s = q * c with q = gpf(s). If c is at least 5 then 5q is at most 4p, so q < p
and strong induction over primes applies. Since c is odd, only two families of primes are
left: H1, where s is prime (c = 1), and H2, where s is three times a prime (c = 3).

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a392508_R1

open OMA.S_oeis_a392508

/-- Primes p for which 2p + nextprime(p) is prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (2 * p + nextPrime p).Prime → ∃ k : ℕ, f^[k] p = 5

/-- Primes p for which 2p + nextprime(p) is three times a prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (2 * p + nextPrime p) % 3 = 0 →
  ((2 * p + nextPrime p) / 3).Prime → ∃ k : ℕ, f^[k] p = 5

lemma gpf_spec (m : ℕ) (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image m.primeFactors id hne
  have hsup : gpf m = a := by
    unfold gpf
    exact le_antisymm (Finset.sup_le fun b hb => hmax b hb) (Finset.le_sup (f := id) ha)
  rw [hsup]
  have := Nat.mem_primeFactors.mp ha
  exact ⟨this.1, this.2.1⟩

lemma np_spec (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

lemma np_le (p : ℕ) (hp : p ≠ 0) : nextPrime p ≤ 2 * p := by
  obtain ⟨r, hr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp
  exact (Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨by omega, hr⟩).trans hle

lemma f_cases (p : ℕ) (hp : p.Prime) :
    (2 * p + nextPrime p).Prime ∨
      ((2 * p + nextPrime p) % 3 = 0 ∧ ((2 * p + nextPrime p) / 3).Prime) ∨
      ((f p).Prime ∧ f p < p) := by
  obtain ⟨h1, hpp⟩ := np_spec p
  have hle := np_le p hp.ne_zero
  have p2 := hp.two_le
  have hodd : (nextPrime p) % 2 = 1 := by
    by_contra hne
    rcases hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
  obtain ⟨hq, hdvd⟩ := gpf_spec (2 * p + nextPrime p) (by omega)
  have hf : f p = gpf (2 * p + nextPrime p) := rfl
  rw [hf]
  obtain ⟨c, hc⟩ := hdvd
  set q := gpf (2 * p + nextPrime p)
  have q2 := hq.two_le
  have hcodd : c % 2 = 1 := by
    rcases Nat.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      exfalso
      have : 2 * p + nextPrime p = 2 * (q * t) := by rw [hc]; ring
      omega
    · omega
  rcases (show c = 1 ∨ c = 3 ∨ 5 ≤ c by omega) with h | h | h
  · left
    subst h
    rw [hc, mul_one]
    exact hq
  · right; left
    subst h
    have hq' : (2 * p + nextPrime p) / 3 = q := by omega
    refine ⟨by omega, ?_⟩
    rw [hq']
    exact hq
  · right; right
    refine ⟨hq, ?_⟩
    have : q * 5 ≤ q * c := Nat.mul_le_mul_left q h
    omega

lemma key (h1 : H1) (h2 : H2) (p : ℕ) : p.Prime → ∃ k : ℕ, f^[k] p = 5 := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases f_cases p hp with hs | ⟨h3, hs⟩ | ⟨hq, hlt⟩
    · exact h1 p hp hs
    · exact h2 p hp h3 hs
    · obtain ⟨k, hk⟩ := ih (f p) hlt hq
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392508.main := by
  intro h1 h2 n _
  exact key h1 h2 _ (Nat.prime_nth_prime (n - 1))

end OMA.R_oeis_a392508_R1
