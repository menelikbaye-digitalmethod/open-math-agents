import OMAStatements.S_oeis_a249759
import Mathlib

/-!
Reduction oeis-a249759.R1 of A249759 (primes p with sigma(p - 1) prime).

Structure, proved below.  sigma is multiplicative and every prime-power factor of sigma(n) is
at least 3, so sigma(n) prime forces n to be a prime power.  For a prime p in S, p - 1 is even
(p = 2 gives sigma 1 = 1), so p - 1 = 2^e with e >= 1, p = 2^e + 1 is a Fermat prime (e = 2^k)
and sigma(p - 1) = 2^(e + 1) - 1 is a Mersenne prime, whose exponent e + 1 = tau(p - 1) is prime.
This proves conjectures 2 and 3, the claim about 3 (n and 2^e - 1 = n, 2^(e + 1) - 1 both prime
force e = 2), the two Krizek subsequence claims, and one inclusion of the last equality.
What is left: H1, finiteness (conjecture 1, open); H2, the indexing identity of conjecture 4;
H3, the other inclusion of the last equality (tau(p - 1) prime implies sigma(p - 1) prime, which
is the A278741 conjecture).
-/

namespace OMA.R_oeis_a249759_R1

open OMA.S_oeis_a249759

/-- Conjecture 1: S is finite. -/
def H1 : Prop := S.Finite

/-- Conjecture 4: A249761(n) = 2 a(n) - 3. -/
def H2 : Prop := ∀ n : ℕ, Nat.nth (· ∈ A249761) n = 2 * Nat.nth (· ∈ S) n - 3

/-- Primes p with tau(p - 1) prime have sigma(p - 1) prime (the A278741 conjecture). -/
def H3 : Prop := ∀ p : ℕ, p.Prime → (Nat.divisors (p - 1)).card.Prime →
  (ArithmeticFunction.sigma 1 (p - 1)).Prime

lemma geom_ge (x m : ℕ) (hm : 1 ≤ m) : 1 + x ≤ ∑ k ∈ Finset.range (m + 1), x ^ k := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk; simp at hk; simp; omega
  calc 1 + x = ∑ k ∈ ({0, 1} : Finset ℕ), x ^ k := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

lemma two_pow_of_sigma_prime (n : ℕ) (hn : n ≠ 0) (he : 2 ∣ n)
    (hs : (ArithmeticFunction.sigma 1 n).Prime) : ∃ e : ℕ, n = 2 ^ e := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hn⟩
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn,
    ← Finset.mul_prod_erase _ _ h2] at hs
  have hA : 3 ≤ ∑ k ∈ Finset.range (n.factorization 2 + 1), 2 ^ k :=
    geom_ge 2 _ (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn he)
  have hB : ∏ x ∈ n.primeFactors.erase 2,
      ∑ k ∈ Finset.range (n.factorization x + 1), x ^ k = 1 := by
    rcases Nat.prime_mul_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro d hd hdn
  by_contra hne
  have hmem : d ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hd, hdn, hn⟩⟩
  have hdv := Finset.dvd_prod_of_mem
    (fun x => ∑ k ∈ Finset.range (n.factorization x + 1), x ^ k) hmem
  rw [hB] at hdv
  have h1 := Nat.le_of_dvd one_pos hdv
  have h3 := geom_ge d (n.factorization d) (hd.factorization_pos_of_dvd hn hdn)
  have := hd.two_le
  try beta_reduce at h1
  omega

lemma sig2 (e : ℕ) : ArithmeticFunction.sigma 1 (2 ^ e) = 2 ^ (e + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (le_refl 2)]
  simp

lemma tau2 (e : ℕ) : (Nat.divisors (2 ^ e)).card = e + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]

lemma sigma_prime_self (q : ℕ) (hq : q.Prime) : ArithmeticFunction.sigma 1 q = q + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq
  rw [pow_one] at this
  rw [this]; simp [Finset.sum_range_succ]; ring

lemma S_struct (p : ℕ) (hp : p ∈ S) :
    ∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1 ∧ (2 ^ (e + 1) - 1).Prime := by
  obtain ⟨hpp, hs⟩ := hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    simp at hs
    exact absurd hs Nat.not_prime_one
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  obtain ⟨e, he⟩ := two_pow_of_sigma_prime (p - 1) (by omega) ⟨p / 2, by omega⟩ hs
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at he; omega
    · exact h
  refine ⟨e, he1, by omega, ?_⟩
  rw [he, sig2] at hs
  exact hs

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a249759.main := by
  intro h1 h2 h3
  have c3 : S = {p | IsFermatPrime p ∧ IsMersennePrime (ArithmeticFunction.sigma 1 (p - 1))} := by
    ext p
    constructor
    · intro hp
      obtain ⟨e, he1, rfl, hM⟩ := S_struct p hp
      obtain ⟨k, hk⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) hp.1
      refine ⟨⟨hp.1, k, by rw [Nat.fermatNumber, ← hk]⟩, hp.2, e + 1, ?_⟩
      rw [Nat.add_sub_cancel, sig2, mersenne]
    · intro ⟨hF, hM⟩
      exact ⟨hF.1, hM.1⟩
  have c7 : ∀ p ∈ S, Odd p ∧ (Nat.divisors (p - 1)).card.Prime := by
    intro p hp
    obtain ⟨e, he1, rfl, hM⟩ := S_struct p hp
    refine ⟨?_, ?_⟩
    · rw [Nat.odd_iff]
      have : 2 ^ e % 2 = 0 := by
        obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
        rw [pow_succ]; simp
      omega
    · rw [Nat.add_sub_cancel, tau2]
      exact (Nat.prime_of_pow_sub_one_prime (by omega) hM).2
  refine ⟨h1, fun p hp => ?_, c3, h2, ?_, ?_, c7, ?_⟩
  · rw [c3] at hp; exact hp.1
  · intro n
    constructor
    · rintro ⟨hn, hs⟩
      have hn2 : n ≠ 2 := by
        rintro rfl
        rw [ArithmeticFunction.sigma_one_apply] at hs
        have : ∑ d ∈ Nat.divisors 3, d = 4 := by decide
        rw [this] at hs; norm_num at hs
      have hodd : n % 2 = 1 := Nat.odd_iff.mp (hn.odd_of_ne_two hn2)
      have hn3 : 3 ≤ n := by have := hn.two_le; omega
      obtain ⟨e, he⟩ := two_pow_of_sigma_prime (n + 1) (by omega) ⟨n / 2 + 1, by omega⟩ hs
      rw [he, sig2] at hs
      have hne : n = 2 ^ e - 1 := by omega
      have he1 : e ≠ 1 := by rintro rfl; omega
      have he0 : e ≠ 0 := by rintro rfl; simp at hne; omega
      have hep := (Nat.prime_of_pow_sub_one_prime he1 (hne ▸ hn)).2
      have hep1 := (Nat.prime_of_pow_sub_one_prime (by omega) hs).2
      rcases hep.eq_two_or_odd' with h | h
      · rw [hne, h]; norm_num
      · exfalso
        have h2 : 2 ∣ e + 1 := by obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩
        rcases hep1.eq_one_or_self_of_dvd 2 h2 with h' | h'
        · omega
        · have := hep.two_le; omega
    · rintro rfl
      refine ⟨Nat.prime_three, ?_⟩
      rw [ArithmeticFunction.sigma_one_apply]
      have : ∑ d ∈ Nat.divisors (3 + 1), d = 7 := by decide
      rw [this]; norm_num
  · intro p hp
    obtain ⟨e, he1, rfl, hM⟩ := S_struct p hp
    rw [Nat.add_sub_cancel, sig2, sigma_prime_self _ hM]
    have : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega
  · ext p
    constructor
    · intro hp; exact ⟨hp.1, (c7 p hp).2⟩
    · intro ⟨hp, ht⟩; exact ⟨hp, h3 p hp ht⟩

end OMA.R_oeis_a249759_R1
