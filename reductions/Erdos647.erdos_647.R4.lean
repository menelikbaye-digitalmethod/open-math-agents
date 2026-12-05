import FormalConjectures.ErdosProblems.«647»

/-!
An exact certificate search using partial prime factorization. The
sixth-power cutoff is the one from the merged R1. For a shift inside
the cutoff, exhibit some of the prime powers and leave a coprime
cofactor. A gcd with a factorial and a size bound control the number
of prime factors of that cofactor without factoring it. A full prime
factorization is still a certificate, so this does not discard any
solutions.
-/

namespace OMA.R_Erdos647_erdos_647_R4

open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m : ℕ, (σ 0 m) ^ 6 ≤ 139 ^ 6 * m

/-- Supply enough of each shifted factorization to certify the divisor
budget. The factorial test certifies that every prime of `u` is at
least `q`; its size then allows at most `a` such factors. -/
def H2 : Prop :=
  ∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
    (k + 3) ^ 6 ≤ 139 ^ 6 * (n - k) →
      ∃ (S : Finset ℕ) (e : ℕ → ℕ) (u q a : ℕ),
        (∀ p ∈ S, p.Prime) ∧
        (∏ p ∈ S, p ^ e p) * u = n - k ∧
        (∏ p ∈ S, p ^ e p).Coprime u ∧
        2 ≤ q ∧ u.Coprime (q - 1).factorial ∧ u < q ^ (a + 1) ∧
        (∏ p ∈ S, (e p + 1)) * 2 ^ a ≤ k + 2

/-- A rough cofactor can be bounded by its size and a gcd alone. -/
theorem cofactor_bound {u q a : ℕ} (hu : 0 < u) (hq : 2 ≤ q)
    (hc : u.Coprime (q - 1).factorial) (hs : u < q ^ (a + 1)) :
    u.divisors.card ≤ 2 ^ a := by
  have lower (p : ℕ) (hp : p ∈ u.primeFactors) : q ≤ p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    have pd : p ∣ (q - 1).factorial := Nat.dvd_factorial pp.pos (by omega)
    have hg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) pd
    rw [hc.gcd_eq_one] at hg
    exact pp.ne_one (Nat.dvd_one.mp hg)
  let s := u.primeFactors
  let e := u.factorization
  have hlow : q ^ (∑ p ∈ s, e p) ≤ u := calc
    _ = ∏ p ∈ s, q ^ e p := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ s, p ^ e p :=
      Finset.prod_le_prod' (fun p hp => Nat.pow_le_pow_left (lower p hp) _)
    _ = u := (Nat.prod_primeFactors_pow_factorization hu.ne').symm
  have hdeg : (∑ p ∈ s, e p) ≤ a := by
    by_contra! h
    exact (not_lt_of_ge <|
      (pow_le_pow_right₀ (show 1 ≤ q by omega) (show a + 1 ≤ _ by omega)).trans hlow) hs
  rw [Nat.card_divisors hu.ne']
  change (∏ p ∈ s, (e p + 1)) ≤ 2 ^ a
  calc
    _ ≤ ∏ p ∈ s, (2 : ℕ) ^ e p :=
      Finset.prod_le_prod' (fun p _ => (e p).lt_two_pow_self)
    _ = (2 : ℕ) ^ (∑ p ∈ s, e p) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := pow_le_pow_right₀ (by decide) hdeg

private theorem count_prime_powers (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) :
    σ 0 (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, (e p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ e p)]
  · exact Finset.prod_congr rfl (fun p hpS =>
      ArithmeticFunction.sigma_zero_apply_prime_pow (hp p hpS))
  · intro p hpS q hqS hne
    exact (((Nat.coprime_primes (hp p hpS) (hp q hqS)).2 hne).pow_left _).pow_right _

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647 := by
  rintro bound ⟨n, hn, check⟩
  let : NeZero n := ⟨by omega⟩
  refine ⟨n, hn, ciSup_le ?_⟩
  intro m
  change m.val + σ 0 m.val ≤ n + 2
  by_cases hm : m.val = 0
  · simp [hm]
  have hlt := m.isLt
  let k := n - m.val
  have hk : 0 < k := by omega
  have hkn : k < n := by omega
  have hback : n - k = m.val := by omega
  by_contra! fail
  have hbig : k + 3 ≤ σ 0 m.val := by omega
  have hcut : (k + 3) ^ 6 ≤ 139 ^ 6 * (n - k) := by
    rw [hback]
    exact (Nat.pow_le_pow_left hbig 6).trans (bound m.val)
  obtain ⟨S, e, u, q, a, hp, hmulk, hcop, hq, hrough, hsize, hbudget⟩ := check k hk hkn hcut
  have hmul : (∏ p ∈ S, p ^ e p) * u = m.val := hmulk.trans hback
  have hu : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hmul
    exact hm hmul.symm
  have hcof := cofactor_bound hu hq hrough hsize
  have hcount : σ 0 m.val ≤ k + 2 := by
    rw [← hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      count_prime_powers S e hp, ArithmeticFunction.sigma_zero_apply]
    exact (Nat.mul_le_mul_left _ hcof).trans hbudget
  omega

/-- A full prime factorization always suffices, with cofactor one. -/
theorem certificates_of_solution (sol : type_of% @Erdos647.erdos_647) : H2 := by
  obtain ⟨n, hn, hall⟩ := sol
  refine ⟨n, hn, fun k hk hkn _ => ?_⟩
  let m := n - k
  have hm : 0 < m := Nat.sub_pos_of_lt hkn
  have hmn : m < n := by omega
  refine ⟨m.primeFactors, m.factorization, 1, 2, 0,
    fun _ hp => Nat.prime_of_mem_primeFactors hp, ?_, by simp, by decide,
    by simp, by decide, ?_⟩
  · simpa [m] using (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  · rw [pow_zero, mul_one, ← Nat.card_divisors hm.ne']
    have h := (Finite.le_ciSup (fun i : Fin n => i.val + σ 0 i.val)
      (⟨m, hmn⟩ : Fin n)).trans hall
    change m + σ 0 m ≤ n + 2 at h
    rw [ArithmeticFunction.sigma_zero_apply] at h
    omega

end OMA.R_Erdos647_erdos_647_R4
