import FormalConjectures.Wikipedia.PerfectNumbers
-- Credit: @LordMike
-- H1, H2, the lemmas two_le_of_prime and strict, and the proof of even_infinite are copied word for
-- word from the merged reduction PerfectNumbers.infinitely_many_even_perfect.R1 by @marcusbuffett
-- (its H2 is H1 here, its H1 is H2 here, and its main is even_infinite); H1 has a merged proof
-- (PerfectNumbers.infinitely_many_even_perfect.R1.H2, by @596050 after @JamesSlash).

/-!
# Infinitely many perfect numbers from infinitely many Mersenne primes

`PerfectNumbers.infinitely_many_perfect` is weaker than its sibling
`PerfectNumbers.infinitely_many_even_perfect`, whose merged reduction R1 applies here:
* `H1` (Euclid, Elements IX.36; merged proof): if `2^(k+1) - 1` is prime then
  `2^k * (2^(k+1) - 1)` is perfect.
* `H2` (open): there are infinitely many Mersenne primes. This is the catalogue statement
  `Mersenne.infinitely_many_mersenne_primes`.

`main` takes the infinitely many even perfect numbers `2^(p-1) * (2^p - 1)` and forgets evenness.
An odd perfect number would not help, so `H2` is the natural open input (by Euclid–Euler it is
equivalent to infinitely many even perfect numbers).
-/

namespace OMA.R_PerfectNumbers_infinitely_many_perfect_R1

/-- Euclid: a Mersenne prime gives a perfect number. -/
def H1 : Prop :=
  ∀ k : ℕ, (mersenne (k + 1)).Prime → Nat.Perfect (2 ^ k * mersenne (k + 1))

/-- There are infinitely many Mersenne primes. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | (mersenne p).Prime}

lemma two_le_of_prime {p : ℕ} (h : (mersenne p).Prime) : 2 ≤ p := by
  rcases p with _ | _ | p
  · norm_num [mersenne] at h
  · norm_num [mersenne] at h
  · omega

lemma strict {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) :
    2 ^ (p - 1) * mersenne p < 2 ^ (q - 1) * mersenne q := by
  have h1 : 2 ^ (p - 1) ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ p < 2 ^ q := Nat.pow_lt_pow_right (by norm_num) hpq
  have h3 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h4 : mersenne p < mersenne q := by
    unfold mersenne
    omega
  exact Nat.mul_lt_mul_of_le_of_lt h1 h4 (by positivity)

lemma even_infinite (hE : H1) (hM : H2) : {n : ℕ | Nat.Perfect n ∧ Even n}.Infinite := by
  have hinj : Set.InjOn (fun p : ℕ => 2 ^ (p - 1) * mersenne p) {p : ℕ | (mersenne p).Prime} := by
    intro p hp q hq h
    have hp2 := two_le_of_prime hp
    have hq2 := two_le_of_prime hq
    simp only at h
    rcases lt_trichotomy p q with h1 | h1 | h1
    · have := strict (by omega) h1
      omega
    · exact h1
    · have := strict (by omega) h1
      omega
  refine (hM.image hinj).mono ?_
  rintro n ⟨p, hp, rfl⟩
  have hp2 := two_le_of_prime hp
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  refine ⟨hE k hp, ?_⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨2 ^ j * mersenne (j + 1 + 1), by rw [pow_succ]; ring⟩

theorem main : H1 → H2 → type_of% @PerfectNumbers.infinitely_many_perfect := by
  intro hE hM
  exact (even_infinite hE hM).mono fun n hn => hn.1

end OMA.R_PerfectNumbers_infinitely_many_perfect_R1
