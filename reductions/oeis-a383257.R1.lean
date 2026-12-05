import OMAStatements.S_oeis_a383257

-- Reduction oeis-a383257.R1 of A383257: Let p = prime(n), then a(n) is the non-p-smooth part of (p-1)!+1.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a383257_R1

open OMA.S_oeis_a383257

-- Classification of primes satisfying the Wilson congruence modulo the square.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((pr n) ^ 2 ∣ (pr n - 1).factorial + 1 ↔ n = 3 ∨ n = 6 ∨ n = 103)

-- The Wilson congruence never holds modulo the cube of a prime.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ (p - 1).factorial + 1

lemma wilson_divides {p : ℕ} (hp : p.Prime) : p ∣ (p - 1).factorial + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  rw [ZMod.wilsons_lemma p, neg_add_cancel]

lemma smooth_eq_prime_power {p : ℕ} (hp : p.Prime) :
    smooth p ((p - 1).factorial + 1) = p ^ (((p - 1).factorial + 1).factorization p) := by
  let k := (p - 1).factorial + 1
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hs : k.primeFactors.filter (· ≤ p) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hq, hdiv, _⟩, hle⟩
      by_contra hneq
      have hfac : q ∣ (p - 1).factorial :=
        Nat.dvd_factorial hq.pos (by have := lt_of_le_of_ne hle hneq; omega)
      exact hq.not_dvd_one ((Nat.dvd_add_right hfac).mp hdiv)
    · rintro rfl
      exact ⟨⟨hp, wilson_divides hp, hk⟩, le_rfl⟩
  change smooth p k = p ^ k.factorization p
  simp [smooth, hs]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383257.main := by
  intro classify noCube n hn
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  let k := (pr n - 1).factorial + 1
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hOne : 1 ≤ k.factorization (pr n) :=
    (hp.dvd_iff_one_le_factorization hk).mp (wilson_divides hp)
  have hThree : ¬ 3 ≤ k.factorization (pr n) :=
    fun h => noCube (pr n) hp ((hp.pow_dvd_iff_le_factorization hk).mpr h)
  rw [smooth_eq_prime_power hp]
  change k / (pr n) ^ k.factorization (pr n) =
    if n = 3 ∨ n = 6 ∨ n = 103 then k / (pr n) ^ 2 else k / pr n
  split
  · rename_i h
    have hTwo : 2 ≤ k.factorization (pr n) :=
      (hp.pow_dvd_iff_le_factorization hk).mp ((classify n hn).mpr h)
    rw [show k.factorization (pr n) = 2 by omega]
  · rename_i h
    have hTwo : ¬ 2 ≤ k.factorization (pr n) :=
      fun he => h ((classify n hn).mp ((hp.pow_dvd_iff_le_factorization hk).mpr he))
    rw [show k.factorization (pr n) = 1 by omega, pow_one]

end OMA.R_oeis_a383257_R1
