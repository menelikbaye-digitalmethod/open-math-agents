import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-!
Write a for the exponent of two in n and M for 2^a+1. The first estimate
concerns only the primes of M which occur once in n. The second concerns
the multiplicative orders of 2 at repeated primes larger than a/128.

For a repeated prime p with a period d, lifting the exponent bounds the
entire p-part of M by 2^d times 2a. There are at most 44 such primes.
Together the two estimates would make M at most 2^a for all sufficiently
large a. Either estimate can be investigated without assuming the other.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- The product of the simple prime divisors of the dyadic component is
eventually at most the square root of 2^a. -/
def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    A ≤ padicValNat 2 n →
    let a := padicValNat 2 n
    (∏ p ∈ (2 ^ a + 1).primeFactors.filter (fun p => p ∉ S), p) ≤ 2 ^ (a / 2)

/-- Each large repeated prime divisor of the dyadic component eventually
has a positive period for base two no greater than a/128. -/
def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    A ≤ padicValNat 2 n →
    let a := padicValNat 2 n
    ∀ p ∈ S, p ∣ 2 ^ a + 1 → a / 128 < p →
      ∃ d : ℕ, 0 < d ∧ d ≤ a / 128 ∧ p ∣ 2 ^ d - 1

lemma prime_power_le_of_period {p a d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hd : 0 < d) (period : p ∣ 2 ^ d - 1) :
    p ^ (2 ^ a + 1).factorization p ≤ 2 ^ d * (2 * a) := by
  have : Fact p.Prime := ⟨hp⟩
  have base : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd.ne'
  have hn : ¬p ∣ 2 := fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have hpow : ¬p ∣ 2 ^ d := fun h => hn (hp.dvd_of_dvd_pow h)
  have large : 1 < ((2 : ℕ) ^ d) ^ (2 * a) := one_lt_pow₀ base (by omega)
  have sq : (2 ^ a + 1) ∣ ((2 : ℕ) ^ a) ^ 2 - 1 := by
    have eqn := Nat.pow_two_sub_pow_two ((2 : ℕ) ^ a) 1
    simp only [one_pow] at eqn
    rw [eqn]
    exact dvd_mul_right _ _
  have lift : (2 ^ a + 1) ∣ ((2 : ℕ) ^ d) ^ (2 * a) - 1 := by
    have eqn : (((2 : ℕ) ^ a) ^ 2) ^ d = (2 ^ d) ^ (2 * a) := by
      simp only [← pow_mul]
      congr 1
      ring
    rw [← eqn]
    exact sq.trans (Nat.sub_one_dvd_pow_sub_one _ d)
  have le := (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr lift p
  have lte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) (y := 1) base
    period hpow (by omega : 2 * a ≠ 0)
  simp only [one_pow] at lte
  have ex : (2 ^ a + 1).factorization p ≤ (2 ^ d - 1).factorization p + (2*a).factorization p := by
    simpa only [Nat.factorization_def _ hp, lte] using le
  calc
    p ^ (2 ^ a + 1).factorization p ≤ p ^ ((2 ^ d - 1).factorization p + (2*a).factorization p) :=
      Nat.pow_le_pow_right hp.pos ex
    _ = _ := pow_add _ _ _
    _ ≤ 2 ^ d * (2*a) := Nat.mul_le_mul
      ((Nat.ordProj_le p (by omega : 2 ^ d - 1 ≠ 0)).trans (Nat.sub_le ..))
      (Nat.ordProj_le p (by omega))

lemma short_period_of_small_prime {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (small : p ≤ a / 128) : ∃ d : ℕ, 0 < d ∧ d ≤ a / 128 ∧ p ∣ 2 ^ d - 1 := by
  refine ⟨p - 1, by have := hp.two_le; omega, by omega, ?_⟩
  have cop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hp2 (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm))
  have eqn := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp] at eqn
  exact (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2 ^ (p-1))).mp eqn.symm

lemma linear_le_chunk_power {a : ℕ} (ha : 8192 ≤ a) : 2*a ≤ 2 ^ (a/512) := by
  have grow (u : ℕ) (hu : 16 ≤ u) : 1024*(u+1) ≤ 2^u := by
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ]; omega
  have := grow (a/512) (by omega)
  omega

lemma block_obstruction {a n : ℕ} {S : Finset ℕ} (ha : 8192 ≤ a)
    (component : 2 ^ a + 1 ∣ n) (card : S.card ≤ 44)
    (repeated : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (light : (∏ p ∈ (2 ^ a + 1).primeFactors.filter (fun p => p ∉ S), p) ≤ 2 ^ (a/2))
    (periods : ∀ p ∈ S, p ∣ 2 ^ a + 1 → a/128 < p →
      ∃ d : ℕ, 0 < d ∧ d ≤ a/128 ∧ p ∣ 2 ^ d - 1) : False := by
  let M := 2 ^ a + 1
  let R := M.primeFactors.filter fun p => p ∈ S
  let Q := M.primeFactors.filter fun p => p ∉ S
  have hm : M ≠ 0 := by dsimp [M]; positivity
  have htwo : ¬2 ∣ M := by
    have even := dvd_pow_self 2 (by omega : a ≠ 0)
    simp [M, Nat.dvd_add_right even]
  have simple : (∏ p ∈ Q, p ^ M.factorization p) = ∏ p ∈ Q, p := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hP, hS⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hP
    have hdvd := Nat.dvd_of_mem_primeFactors hP
    have hpos := hprime.factorization_pos_of_dvd hm hdvd
    have hlt : ¬ 2 ≤ M.factorization p := by
      intro h
      exact hS ((repeated p).mpr ⟨hprime, fun eqn => htwo (eqn ▸ hdvd),
        ((hprime.pow_dvd_iff_le_factorization hm).mpr h).trans component⟩)
    rw [show M.factorization p = 1 by omega, pow_one]
  have price (p : ℕ) (hp : p ∈ R) : p ^ M.factorization p ≤ 2 ^ (a/128 + a/512) := by
    obtain ⟨hP, hS⟩ := Finset.mem_filter.mp hp
    have hp' := (repeated p).mp hS
    obtain ⟨d, hd, hda, hper⟩ : ∃ d : ℕ, 0 < d ∧ d ≤ a/128 ∧ p ∣ 2^d-1 := by
      rcases le_or_gt p (a/128) with h | h
      · exact short_period_of_small_prime hp'.1 hp'.2.1 h
      · exact periods p hS (Nat.dvd_of_mem_primeFactors hP) h
    rw [pow_add]
    exact (prime_power_le_of_period hp'.1 hp'.2.1 (by omega) hd hper).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hda) (linear_le_chunk_power ha))
  have hR : R.card ≤ 44 := (Finset.card_le_card
    (show R ⊆ S from fun p h => (Finset.mem_filter.mp h).2)).trans card
  have budget : (∏ p ∈ R, p ^ M.factorization p) ≤ 2 ^ ((a/128+a/512)*44) := by
    calc
      _ ≤ ∏ _p ∈ R, 2 ^ (a/128+a/512) := Finset.prod_le_prod' price
      _ = 2 ^ ((a/128+a/512)*R.card) := by simp [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hR)
  have partition : (∏ p ∈ R, p ^ M.factorization p) * (∏ p ∈ Q, p ^ M.factorization p) = M :=
    (Finset.prod_filter_mul_prod_filter_not M.primeFactors (fun p => p ∈ S) _).trans
      (Nat.prod_primeFactors_pow_factorization hm).symm
  rw [simple] at partition
  have impossible : M ≤ 2^a := calc
    M = _ := partition.symm
    _ ≤ _ := Nat.mul_le_mul budget light
    _ = _ := (pow_add _ _ _).symm
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.not_succ_le_self _) impossible

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro simple short j
  obtain ⟨A, hA⟩ := simple j
  obtain ⟨B, hB⟩ := short j
  refine ⟨max 8192 (max A B), ?_⟩
  intro n perfect nonsq S repeated admissible weight four three five seven nineteen
    extensions sixteen mod64 thirtyOne smallPrimes p223 p607 lower product count
    mod32 fermatSquare jmin jcard jmem jne mult
  by_contra! large
  have h8192 : 8192 ≤ padicValNat 2 n := (le_max_left _ _).trans large.le
  have hmax : max A B ≤ padicValNat 2 n := (le_max_right _ _).trans large.le
  have light := hA n perfect nonsq S repeated admissible weight four three five seven nineteen
    extensions sixteen mod64 thirtyOne smallPrimes p223 p607 lower product count
    mod32 fermatSquare jmin jcard jmem jne mult ((le_max_left _ _).trans hmax)
  have periods := hB n perfect nonsq S repeated admissible weight four three five seven nineteen
    extensions sixteen mod64 thirtyOne smallPrimes p223 p607 lower product count
    mod32 fermatSquare jmin jcard jmem jne mult ((le_max_right _ _).trans hmax)
  have apos : 0 < padicValNat 2 n := (by decide : 0 < 8192).trans_le h8192
  have two : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    simpa only [Nat.factorization_def n Nat.prime_two] using apos.ne')
  have dyad := UnitaryForcedKernelPrime.component_dvd perfect Nat.prime_two two
  rw [Nat.factorization_def n Nat.prime_two] at dyad
  have even := dvd_pow_self 2 apos.ne'
  have cop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by simp [Nat.dvd_add_right even])).symm
  exact block_obstruction h8192 ((Nat.Coprime.dvd_mul_left cop).mp dyad)
    (jcard.trans_le (Nat.le_of_lt_succ j.1.isLt)) repeated light periods

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
