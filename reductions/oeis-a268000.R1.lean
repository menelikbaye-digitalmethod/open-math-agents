import OMAStatements.S_oeis_a268000
import Mathlib

-- Reduction oeis-a268000.R1 of oeis-a268000
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A268000: Agoh's congruence `k B_(k-1) ≡ -1 (mod k)` reduced to Giuga's conjecture

The target (the Agoh-Giuga conjecture in Agoh's form): for `k ≥ 2`, `k` is prime if and only if
`k` divides the numerator of `k B_(k-1) + 1` (Mathlib's `bernoulli`, `B_1 = -1/2`).

Proved here, with no hypothesis:
* Even `k`. For `k = 2`, `2 B_1 + 1 = 0`. For even `k ≥ 4`, `B_(k-1) = 0`, so the numerator is `1`
  and both sides are false.
* The bridge for odd `k ≥ 3` (`bridge`), after T. Agoh (1995): by the von
  Staudt-Clausen theorem (`Bernoulli.vonStaudt_clausen` in Mathlib),
  `B_(k-1) = z - Σ 1/p` over the primes `p` with `(p - 1) ∣ (k - 1)`, for an integer `z`.
  Let `D` be the product of those primes that do not divide `k`. Then `D (k B_(k-1) + 1)` is an
  integer, congruent to `D (1 - Σ k/p)` modulo `k`, where now the sum runs over the primes
  `p ∣ k` with `(p - 1) ∣ (k - 1)`. Since `D` is prime to `k`, and the reduced denominator of
  `k B_(k-1) + 1` divides `D` (`num_dvd_iff`), `k` divides the numerator exactly when
  `Σ_{p ∣ k, (p-1) ∣ (k-1)} k/p ≡ 1 (mod k)`.
* The prime direction: for a prime `k` that sum is `k/k = 1`.
* The composite direction, from `H1` and `H2`.

Left as hypotheses:
* `H1` (the elementary lemma behind Giuga's 1950 criterion): if
  `Σ_{p ∣ k, (p-1) ∣ (k-1)} k/p ≡ 1 (mod k)` (an integer congruence), then `k` is squarefree and
  every prime `p ∣ k` has `(p - 1) ∣ (k - 1)` and `p ∣ k/p - 1`. Reason: modulo a prime
  `q ∣ k`, every summand with `p ≠ q` vanishes, so `q` must occur in the sum and `k/q ≡ 1`
  (mod `q`); then `q^2 ∤ k`. It holds for every `k ≥ 2` (at a prime the sum is `1`). A
  kernel-checked proof is held, to be filed as its step.
* `H2` (the open part, Giuga's conjecture, G. Giuga (1950), Su una presumibile proprieta
  caratteristica dei numeri primi): an odd squarefree `k ≥ 2` with `(p - 1) ∣ (k - 1)` and
  `p ∣ k/p - 1` for every prime `p ∣ k` is prime. Equivalently, no odd number is at the same time
  a Carmichael number (Korselt's criterion) and a Giuga number. It is open; the reasons to
  believe it are the ones recorded with the conjecture: the known Giuga numbers
  (30, 858, 1722, 66198, ...) are all even, while a counterexample must be odd; Giuga showed that
  a counterexample has at least 9 prime factors and at least 1000 decimal digits, E. Bedocchi
  (Note on a conjecture about prime numbers) more than 1700 digits, and D. Borwein,
  J. M. Borwein, P. B. Borwein and R. Girgensohn (Giuga's conjecture on primality, 1996) at least
  13000 digits; V. Tipu (A note on Giuga's conjecture) showed that the counterexamples up to `X`
  number `O(X^(1/2) log X)`.

With `H1` proved, this file reduces A268000 to Giuga's conjecture; the tree closes only if that
conjecture is settled. Related work under other problem ids (this file uses none of it): the
formal-conjectures statement `AgohGiuga.agoh_giuga` of the same conjecture (with `bernoulli'`
and a different reading of the congruence) has the merged reduction `AgohGiuga.agoh_giuga.R1`,
which goes through Kellner's equivalence with Giuga's power-sum congruence (its `H1`, proved on
main, as is the equivalence `AgohGiuga.agoh_giuga.variants.equivalence`) to the non-existence of
strong Giuga numbers; and the merged reduction `AgohGiuga.agoh_giuga.variants.giuga.R1` has as
its step `H3` the same open core as `H2` here (no composite squarefree `n` with Korselt's and
Giuga's conditions; `H2` here only adds that `k` is odd, which is automatic). This file treats the
OEIS statement directly: it goes from von Staudt-Clausen to the prime-factor condition, without
Faulhaber's formula or power sums.
-/

namespace OMA.R_oeis_a268000_R1

open Finset

/-- Giuga's lemma: `Σ_{p ∣ k, (p-1) ∣ (k-1)} k/p ≡ 1 (mod k)` forces `k` squarefree with
`(p - 1) ∣ (k - 1)` and `p ∣ k/p - 1` for every prime `p ∣ k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (k : ℤ) ∣ (∑ p ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)), ((k / p : ℕ) : ℤ)) - 1 →
    Squarefree k ∧ ∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1) ∧ p ∣ k / p - 1

/-- Giuga's conjecture (open): no odd number is both a Carmichael number and a Giuga number. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Odd k → Squarefree k →
    (∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1) ∧ p ∣ k / p - 1) → k.Prime

-- Proved part.

/-- If `D q = N` with `D` prime to `k`, then `k` divides the numerator of `q` iff it divides `N`
(the reduced denominator of `q` divides `D`). -/
theorem num_dvd_iff (q : ℚ) (D : ℕ) (N k : ℤ) (hcop : IsCoprime k (D : ℤ))
    (hq : (D : ℚ) * q = N) : k ∣ q.num ↔ k ∣ N := by
  have h1 : q.num * D = N * q.den := by
    have hm := Rat.mul_den_eq_num q
    have e : ((q.num * D : ℤ) : ℚ) = ((N * q.den : ℤ) : ℚ) := by
      push_cast
      rw [← hm, ← hq]
      ring
    exact_mod_cast e
  have hred : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using q.reduced
  have hden : (q.den : ℤ) ∣ D := by
    have : (q.den : ℤ) ∣ q.num * D := ⟨N, by rw [h1]; ring⟩
    exact hred.symm.dvd_of_dvd_mul_left this
  have hcop2 : IsCoprime k (q.den : ℤ) := hcop.of_isCoprime_of_dvd_right hden
  constructor
  · intro h
    have : k ∣ N * q.den := h1 ▸ dvd_mul_of_dvd_left h _
    exact hcop2.dvd_of_dvd_mul_right this
  · intro h
    have : k ∣ q.num * D := h1.symm ▸ dvd_mul_of_dvd_left h _
    exact hcop.dvd_of_dvd_mul_right this

/-- Agoh's congruence at an odd `k ≥ 3`, made elementary by von Staudt-Clausen:
`k ∣ num (k B_(k-1) + 1)` iff `Σ_{p ∣ k, (p-1) ∣ (k-1)} k/p ≡ 1 (mod k)`. -/
theorem bridge (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    (k : ℤ) ∣ ((k : ℚ) * bernoulli (k - 1) + 1).num ↔
      (k : ℤ) ∣ (∑ p ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)),
        ((k / p : ℕ) : ℤ)) - 1 := by
  obtain ⟨m, hm⟩ := hodd
  have hk1 : k - 1 = 2 * m := by omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  set P := (range (2 * m + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * m) with hP
  set P1 := P.filter (fun p => p ∣ k) with hP1
  set P2 := P.filter (fun p => ¬ p ∣ k) with hP2
  set D : ℕ := ∏ p ∈ P2, p with hD
  have hP1eq : P1 = k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) := by
    ext p
    simp only [hP1, hP, mem_filter, mem_range, Nat.mem_primeFactors, hk1]
    constructor
    · rintro ⟨⟨_, hp, hd⟩, hpk⟩
      exact ⟨⟨hp, hpk, by omega⟩, hd⟩
    · rintro ⟨⟨hp, hpk, _⟩, hd⟩
      have := Nat.le_of_dvd (by omega) hpk
      exact ⟨⟨by omega, hp, hd⟩, hpk⟩
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2.1
  have hcopN : Nat.Coprime D k := by
    refine Nat.Coprime.prod_left (fun p hp => ?_)
    have hp2 := mem_filter.1 hp
    exact (Nat.Prime.coprime_iff_not_dvd (hprime p hp2.1)).2 hp2.2
  have hcop : IsCoprime (k : ℤ) (D : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hcopN.symm
  set I : ℤ := ∑ p ∈ P1, ((k / p : ℕ) : ℤ) with hI
  set J : ℤ := ∑ p ∈ P2, ((D / p : ℕ) : ℤ) with hJ
  have hsplit : (∑ p ∈ P, (1 : ℚ) / p) = (∑ p ∈ P1, (1 : ℚ) / p) + ∑ p ∈ P2, (1 : ℚ) / p :=
    (sum_filter_add_sum_filter_not P (fun p => p ∣ k) _).symm
  have hS1 : (k : ℚ) * (∑ p ∈ P1, (1 : ℚ) / p) = (I : ℚ) := by
    rw [hI, mul_sum, Int.cast_sum]
    refine sum_congr rfl (fun p hp => ?_)
    rw [Int.cast_natCast]
    have hp' := mem_filter.1 hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp'.1).ne_zero
    rw [Nat.cast_div hp'.2 hp0]
    field_simp
  have hS2 : (D : ℚ) * (∑ p ∈ P2, (1 : ℚ) / p) = (J : ℚ) := by
    rw [hJ, mul_sum, Int.cast_sum]
    refine sum_congr rfl (fun p hp => ?_)
    rw [Int.cast_natCast]
    have hp' := mem_filter.1 hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp'.1).ne_zero
    have hpD : p ∣ D := dvd_prod_of_mem (fun i => i) hp
    rw [Nat.cast_div hpD hp0]
    field_simp
  have key : (D : ℚ) * ((k : ℚ) * bernoulli (k - 1) + 1) =
      ((D * k * z + D - I * D - k * J : ℤ) : ℚ) := by
    have hB : bernoulli (k - 1) = (z : ℚ) - ∑ p ∈ P, (1 : ℚ) / p := by
      rw [hk1, hz]; ring
    rw [hB, hsplit]
    push_cast
    linear_combination (-(D : ℚ)) * hS1 - (k : ℚ) * hS2
  rw [num_dvd_iff _ D _ _ hcop key, ← hP1eq]
  have e : (D * k * z + D - I * D - k * J : ℤ) = k * (D * z - J) + D * (1 - I) := by ring
  rw [e, dvd_add_right (dvd_mul_right _ _)]
  constructor
  · intro h
    have := hcop.dvd_of_dvd_mul_left h
    have h' : (k : ℤ) ∣ -(1 - I) := (dvd_neg).2 this
    simpa [hI] using h'
  · intro h
    apply dvd_mul_of_dvd_right
    have h' : (k : ℤ) ∣ -(I - 1) := (dvd_neg).2 h
    simpa [hI] using h'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268000.main := by
  intro h1 h2 k hk
  rcases Nat.even_or_odd k with he | ho
  · by_cases hk2 : k = 2
    · subst hk2
      have h0 : ((2 : ℕ) : ℚ) * bernoulli (2 - 1) + 1 = 0 := by
        rw [show 2 - 1 = 1 from rfl, bernoulli_one]
        norm_num
      rw [h0, Rat.num_zero]
      exact iff_of_true Nat.prime_two (dvd_zero _)
    · have hk4 : 4 ≤ k := by
        obtain ⟨r, hr⟩ := he
        omega
      have hnp : ¬ k.Prime := fun hp =>
        hk2 ((hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.1 he)).resolve_left
          (by norm_num)).symm
      have hodd : Odd (k - 1) := by
        obtain ⟨r, hr⟩ := he
        exact ⟨r - 1, by omega⟩
      have hb : bernoulli (k - 1) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
      rw [hb, mul_zero, zero_add, Rat.num_one]
      refine iff_of_false hnp (fun hd => ?_)
      have := Int.le_of_dvd one_pos hd
      omega
  · have hk3 : 3 ≤ k := by
      obtain ⟨r, hr⟩ := ho
      omega
    rw [bridge k hk3 ho]
    constructor
    · intro hp
      have hS : k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) = {k} := by
        rw [Nat.Prime.primeFactors hp]
        simp
      rw [hS, sum_singleton, Nat.div_self hp.pos]
      simp
    · intro hd
      obtain ⟨hsq, hc⟩ := h1 k hk hd
      exact h2 k hk ho hsq hc

end OMA.R_oeis_a268000_R1
