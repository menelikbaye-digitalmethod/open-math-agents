import OMAReductions.R_Erdos1052_erdos_1052_R9
import Mathlib

-- Reduction Erdos1052.erdos_1052.R9.H2.R3 of step Erdos1052.erdos_1052.R9.H2

/-!
# Odd-Core / Simple-Prime Routing and Core-Exponent Trichotomy for `Erdos1052.R9.H2`

Reduces `Erdos1052.erdos_1052.R9.H2` (bounding `padicValNat 2 n` for unitary perfect numbers with
`5 ≤ padicValNat 2 n`, Egyptian-fraction unitary representation, harmonic small cluster `≥ 5 / 4`,
and a forced simple odd prime `p ≤ 4 * padicValNat 2 n`) via an orthogonal decomposition into
simple odd primes `S₁` and repeated odd primes `S₂`:

1. **Canonical simple/core split and exact 2-adic / odd-part conservation**:
   Setting `S₁ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)` and
   `S₂ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)`, we prove
   unconditionally:
   - `n / 2 ^ a = (∏ p ∈ S₂, p ^ n.factorization p) * ∏ p ∈ S₁, p`;
   - `∑ p ∈ S₂, (1 + p ^ n.factorization p).factorization 2 + ∑ p ∈ S₁, (1 + p).factorization 2 = a + 1`;
   - `(1 + 2 ^ a) * ordCompl[2] (∏ p ∈ S₂, (1 + p ^ n.factorization p)) * ∏ p ∈ S₁, ordCompl[2] (1 + p) = (∏ p ∈ S₂, p ^ n.factorization p) * ∏ p ∈ S₁, p`.
2. **Descending-prime routing (`split_support`)**:
   Strong induction on `S₁.max'` decouples the odd-part balance into disjoint `T, U ⊆ S₁`
   (`T ∪ U = S₁`) and a core factorization `d * e = ∏ p ∈ S₂, p ^ n.factorization p` separating
   the Fermat seed `1 + 2 ^ a` from the odd powerful core shifts.
3. **Core-exponent arithmetic (odd-squarefree vs even-repeated vs odd-cube trichotomy)**:
   - `H1` (odd-squarefree `S₂ = ∅`, provable via Graham's theorem): forces `Squarefree (n / 2 ^ a)`,
     exact neutral simple-prime routing `(1 + 2 ^ a) * ∏ ordCompl[2](1 + p) = ∏ p`, and harmonic
     simple small cluster `(5 / 4 : ℝ) ≤ ∏_{p ≤ 4 a} (1 + 1 / p)`.
   - `H2` (even-exponent repeated prime `q ∈ S₂`): forces `(1 + q ^ e).factorization 2 = 1`,
     odd cofactor `(1 + q ^ e) / 2 ∣ n / 2 ^ a`, and a `1 mod 4` prime witness `r ≠ q` in
     `n.primeFactors.erase 2` alongside decoupled routing on `S₁`.
   - `H3` (all-odd-cube repeated primes `S₂.Nonempty`, `∀ q ∈ S₂, Odd (v_q(n))`): forces every
     `q ∈ S₂` to have `3 ≤ v_q(n)`, `1 + q ∣ 1 + q ^ e`, exact 2-adic invariance
     `(1 + q ^ e).factorization 2 = (1 + q).factorization 2`, and odd cyclotomic cofactor
     `C := (1 + q ^ e) / (1 + q)` with `q < C`, `C ∣ n / 2 ^ a`, and `Nat.Coprime C q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R3

open Finset
open scoped BigOperators

/-- Odd-squarefree regime (`S₂ = ∅`): every odd prime factor of `n` is simple, `Squarefree (n / 2 ^ a)`,
the simple odd primes satisfy exact neutral routing `(1 + 2 ^ a) * ∏ ordCompl[2](1 + p) = ∏ p`,
and the simple small cluster carries harmonic product `≥ 5 / 4`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n →
    Squarefree (n / 2 ^ padicValNat 2 n) →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 = padicValNat 2 n + 1) →
    ((1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p) =
      ∏ p ∈ n.primeFactors.erase 2, p) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => p ≤ 4 * padicValNat 2 n),
        (1 + (p : ℝ)⁻¹)) →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    padicValNat 2 n ≤ A₁

/-- Even-exponent repeated-prime regime: some repeated odd prime `q ∈ S₂` has even exponent,
yielding `(1 + q ^ e).factorization 2 = 1`, odd cofactor `(1 + q ^ e) / 2 ∣ n / 2 ^ a` with a
`1 mod 4` prime witness `r ≠ q`, and decoupled descending-prime routing `(T, U, d, e)` on `S₁`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n →
    (∃ p ∈ n.primeFactors.erase 2, n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    (∃ q ∈ n.primeFactors.erase 2,
      2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
      (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n ∧
      Odd ((1 + q ^ n.factorization q) / 2) ∧
      ∃ r ∈ n.primeFactors.erase 2,
        r ∣ (1 + q ^ n.factorization q) / 2 ∧ r % 4 = 1 ∧ r ≠ q) →
    (let S₁ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
     let S₂ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
     ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S₁ ∧
       d * e = ∏ p ∈ S₂, p ^ n.factorization p ∧
       (1 + 2 ^ padicValNat 2 n) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
       ordCompl[2] (∏ p ∈ S₂, (1 + p ^ n.factorization p)) * ∏ q ∈ U, ordCompl[2] (1 + q) =
         e * ∏ q ∈ U, q) →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    padicValNat 2 n ≤ A₂

/-- All-odd-cube repeated-prime regime: `S₂` is nonempty and every repeated odd prime `q ∈ S₂`
has odd exponent `3 ≤ v_q(n)`, forcing `1 + q ∣ 1 + q ^ e ∣ 2 * n`, exact 2-adic invariance
`v_2(1 + q ^ e) = v_2(1 + q)`, and odd cyclotomic cofactor `C = (1 + q ^ e) / (1 + q)` with
`q < C`, `C ∣ n / 2 ^ a`, and `Nat.Coprime C q`, alongside decoupled routing on `S₁`. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n →
    (∃ p ∈ n.primeFactors.erase 2, n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    ((n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)).Nonempty →
    (∀ q ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
      3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      1 + q ∣ 1 + q ^ n.factorization q ∧ 1 + q ∣ 2 * n ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
      q < (1 + q ^ n.factorization q) / (1 + q) ∧
      Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
      (1 + q ^ n.factorization q) / (1 + q) ∣ n / 2 ^ padicValNat 2 n ∧
      Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q) →
    (let S₁ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
     let S₂ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
     ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S₁ ∧
       d * e = ∏ p ∈ S₂, p ^ n.factorization p ∧
       (1 + 2 ^ padicValNat 2 n) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
       ordCompl[2] (∏ p ∈ S₂, (1 + p ^ n.factorization p)) * ∏ q ∈ U, ordCompl[2] (1 + q) =
         e * ∏ q ∈ U, q) →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    padicValNat 2 n ≤ A₃

/- ### Section 1: Canonical simple/core partition and exact 2-adic / odd-part balance -/

lemma simple_core_partition {n : ℕ} (hn : n ≠ 0) :
    Disjoint ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1))
      ((n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)) ∧
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) ∪
      ((n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)) =
      n.primeFactors.erase 2 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  · ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hpf := (Finset.mem_erase.mp hp).2
      have hpos : 1 ≤ n.factorization p :=
        (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors hpf)
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, by omega⟩

lemma odd_part_eq_core_mul_simple {n : ℕ} (hn : n ≠ 0) (ha1 : 1 ≤ padicValNat 2 n) :
    n / 2 ^ padicValNat 2 n =
      (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
        p ^ n.factorization p) *
      (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1), p) := by
  have hfact2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact2]
    omega
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfact2]
    exact Nat.ordProj_dvd n 2
  obtain ⟨hdis, hcov⟩ := simple_core_partition hn
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ padicValNat 2 n)
  calc
    2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n := Nat.mul_div_cancel' h2pow_dvd
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          (OMA.R_Erdos1052_erdos_1052_R9.prod_primeFactors_pow_self hn).symm
    _ = 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
          (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
    _ = 2 ^ padicValNat 2 n *
          ((∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
              p ^ n.factorization p) *
           (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
              p ^ n.factorization p)) := by
          have hprod_split : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
              (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
                  p ^ n.factorization p) *
                (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
                  p ^ n.factorization p) := by
            conv_lhs => rw [← hcov]
            exact Finset.prod_union hdis
          rw [hfact2, hprod_split]
    _ = 2 ^ padicValNat 2 n *
          ((∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
              p ^ n.factorization p) *
           (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1), p)) := by
          have hS1 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
              p ^ n.factorization p =
              ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1), p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2, pow_one]
          rw [hS1, mul_comm (∏ p ∈ (n.primeFactors.erase 2).filter
            (fun p => n.factorization p = 1), p)]

lemma two_adic_and_odd_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    let S₁ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
    let S₂ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
    (∑ p ∈ S₂, (1 + p ^ n.factorization p).factorization 2) +
        (∑ p ∈ S₁, (1 + p).factorization 2) = padicValNat 2 n + 1 ∧
      (1 + 2 ^ padicValNat 2 n) *
        ordCompl[2] (∏ p ∈ S₂, (1 + p ^ n.factorization p)) *
        (∏ p ∈ S₁, ordCompl[2] (1 + p)) =
        (∏ p ∈ S₂, p ^ n.factorization p) * (∏ p ∈ S₁, p) := by
  dsimp only
  set S₁ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
  set S₂ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
  set c := ∏ p ∈ S₂, p ^ n.factorization p
  set u_c := ∏ p ∈ S₂, (1 + p ^ n.factorization p)
  have hfact2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact2]
    omega
  obtain ⟨hdis, hcov⟩ := simple_core_partition hn.2.ne'
  have hS1_shift : ∏ p ∈ S₁, (1 + p ^ n.factorization p) = ∏ p ∈ S₁, (1 + p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfact2]
    exact Nat.ordProj_dvd n 2
  have hn_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (c * ∏ p ∈ S₁, p) := by
    have hK := odd_part_eq_core_mul_simple hn.2.ne' ha1
    have hn_split : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
      (Nat.mul_div_cancel' h2pow_dvd).symm
    calc
      2 * n = 2 * (2 ^ padicValNat 2 n * (c * ∏ p ∈ S₁, p)) := by rw [← hK, ← hn_split]
      _ = 2 ^ (padicValNat 2 n + 1) * (c * ∏ p ∈ S₁, p) := by rw [pow_succ']; ring
  have hbal : ((1 + 2 ^ padicValNat 2 n) * u_c) * (∏ p ∈ S₁, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (c * ∏ p ∈ S₁, p) := by
    have hprod := OMA.R_Erdos1052_erdos_1052_R9.prod_eq_two_mul hn
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem, hfact2, ← hcov,
      Finset.prod_union hdis, hS1_shift] at hprod
    rw [← hn_eq, ← hprod]
    ring
  have hnot2_1a : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    intro hd
    have h2e : Even (2 ^ padicValNat 2 n) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := h2e
    obtain ⟨s, hs⟩ := hd
    omega
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).ne_zero
  have huc0 : u_c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hS1_0 : (∏ p ∈ S₁, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).ne_zero
  have hS1s_0 : (∏ p ∈ S₁, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hc_not2 : ¬ 2 ∣ c := by
    intro hd
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
    have hp_er := (Finset.mem_filter.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp_er).2
    have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp (Nat.prime_two.dvd_of_dvd_pow h2p)
    exact (Finset.mem_erase.mp hp_er).1 h2eq.symm
  have hS1_not2 : ¬ 2 ∣ ∏ p ∈ S₁, p := by
    intro hd
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
    have hp_er := (Finset.mem_filter.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp_er).2
    have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2p
    exact (Finset.mem_erase.mp hp_er).1 h2eq.symm
  have huc_fac : u_c.factorization 2 = ∑ p ∈ S₂, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  have hS1_fac : (∏ p ∈ S₁, (1 + p)).factorization 2 = ∑ p ∈ S₁, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  have hv2_uc : u_c.factorization 2 + ∑ p ∈ S₁, (1 + p).factorization 2 = padicValNat 2 n + 1 := by
    have hfac := congrArg (fun m : ℕ => m.factorization 2) hbal
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by positivity) huc0) hS1s_0,
      Nat.factorization_mul (by positivity) huc0,
      Nat.factorization_mul (by positivity) (Nat.mul_ne_zero hc0 hS1_0),
      Nat.factorization_mul hc0 hS1_0] at hfac
    simp only [Finsupp.add_apply] at hfac
    rw [Nat.factorization_eq_zero_of_not_dvd hnot2_1a, zero_add, hS1_fac,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc_not2,
      Nat.factorization_eq_zero_of_not_dvd hS1_not2, add_zero, add_zero] at hfac
    exact hfac
  have hv2 : (∑ p ∈ S₂, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ S₁, (1 + p).factorization 2) = padicValNat 2 n + 1 := by
    rwa [← huc_fac]
  have hprod_S1 : (∏ p ∈ S₁, (1 + p)) =
      2 ^ (∑ p ∈ S₁, (1 + p).factorization 2) * (∏ p ∈ S₁, ordCompl[2] (1 + p)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
  have huc_split : u_c = 2 ^ u_c.factorization 2 * ordCompl[2] u_c :=
    (Nat.ordProj_mul_ordCompl_eq_self u_c 2).symm
  have hlhs : ((1 + 2 ^ padicValNat 2 n) * u_c) * (∏ p ∈ S₁, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) *
        ((1 + 2 ^ padicValNat 2 n) * ordCompl[2] u_c * ∏ p ∈ S₁, ordCompl[2] (1 + p)) := by
    calc
      ((1 + 2 ^ padicValNat 2 n) * u_c) * (∏ p ∈ S₁, (1 + p))
          = ((1 + 2 ^ padicValNat 2 n) * (2 ^ u_c.factorization 2 * ordCompl[2] u_c)) *
              (2 ^ (∑ p ∈ S₁, (1 + p).factorization 2) * ∏ p ∈ S₁, ordCompl[2] (1 + p)) := by
            rw [← huc_split, ← hprod_S1]
      _ = (2 ^ u_c.factorization 2 * 2 ^ (∑ p ∈ S₁, (1 + p).factorization 2)) *
            ((1 + 2 ^ padicValNat 2 n) * ordCompl[2] u_c * ∏ p ∈ S₁, ordCompl[2] (1 + p)) := by
            ring
      _ = 2 ^ (u_c.factorization 2 + ∑ p ∈ S₁, (1 + p).factorization 2) *
            ((1 + 2 ^ padicValNat 2 n) * ordCompl[2] u_c * ∏ p ∈ S₁, ordCompl[2] (1 + p)) := by
            rw [pow_add]
      _ = 2 ^ (padicValNat 2 n + 1) *
            ((1 + 2 ^ padicValNat 2 n) * ordCompl[2] u_c * ∏ p ∈ S₁, ordCompl[2] (1 + p)) := by
            rw [hv2_uc]
  have hodd : (1 + 2 ^ padicValNat 2 n) * ordCompl[2] u_c * (∏ p ∈ S₁, ordCompl[2] (1 + p)) =
      c * ∏ p ∈ S₁, p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (padicValNat 2 n + 1))
    rw [← hlhs, hbal]
  exact ⟨hv2, hodd⟩

/- ### Section 2: Descending-prime support decoupling -/

lemma max_not_dvd_prod_ordCompl {R : Finset ℕ} (hRne : R.Nonempty)
    (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2) :
    ¬ R.max' hRne ∣ ∏ q ∈ R, ordCompl[2] (1 + q) := by
  set p := R.max' hRne
  have hp : p ∈ R := Finset.max'_mem R hRne
  have hpp := (hR p hp).1
  have hp2 := (hR p hp).2
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    omega
  intro hd
  obtain ⟨q, hqR, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
  have hqp : p ∣ 1 + q := hpq.trans (Nat.ordCompl_dvd (1 + q) 2)
  have hqodd : Odd q := (hR q hqR).1.odd_of_ne_two (hR q hqR).2
  have h2q : 2 ∣ 1 + q := by
    obtain ⟨t, ht⟩ := hqodd
    exact ⟨t + 1, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).mpr hp2.symm
  have h2p : 2 * p ∣ 1 + q := hcop.mul_dvd_of_dvd_of_dvd h2q hqp
  have hle : 2 * p ≤ 1 + q := Nat.le_of_dvd (by positivity) h2p
  have hq_le_p : q ≤ p := Finset.le_max' R q hqR
  omega

lemma split_support (R : Finset ℕ) {A B D : ℕ} (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1 + q)) = D * (∏ q ∈ R, q)) :
    ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
      A * (∏ q ∈ T, ordCompl[2] (1 + q)) = d * (∏ q ∈ T, q) ∧
      B * (∏ q ∈ U, ordCompl[2] (1 + q)) = e * (∏ q ∈ U, q) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    set p := R.max' hne
    have hp : p ∈ R := Finset.max'_mem R hne
    have hpp := (hR p hp).1
    have hnot : ¬ p ∣ ∏ q ∈ R, ordCompl[2] (1 + q) := max_not_dvd_prod_ordCompl hne hR
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q) :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hpp.dvd_mul.mp h).resolve_right hnot
    have leftCase : ∀ (a b : ℕ),
        a * b * (∏ q ∈ R, ordCompl[2] (1 + q)) = D * (∏ q ∈ R, q) → p ∣ a →
        ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
          a * (∏ q ∈ T, ordCompl[2] (1 + q)) = d * (∏ q ∈ T, q) ∧
          b * (∏ q ∈ U, ordCompl[2] (1 + q)) = e * (∏ q ∈ U, q) := by
      intro a b hb hpa
      obtain ⟨w, rfl⟩ := hpa
      have hrem : (w * ordCompl[2] (1 + p)) * b * (∏ q ∈ R.erase p, ordCompl[2] (1 + q)) =
          D * (∏ q ∈ R.erase p, q) := by
        apply Nat.eq_of_mul_eq_mul_left hpp.pos
        calc
          p * ((w * ordCompl[2] (1 + p)) * b * (∏ q ∈ R.erase p, ordCompl[2] (1 + q)))
              = (p * w) * b * (ordCompl[2] (1 + p) * ∏ q ∈ R.erase p, ordCompl[2] (1 + q)) := by
                ring
          _ = (p * w) * b * (∏ q ∈ R, ordCompl[2] (1 + q)) := by
                rw [Finset.mul_prod_erase R (fun q => ordCompl[2] (1 + q)) hp]
          _ = D * (∏ q ∈ R, q) := hb
          _ = D * (p * ∏ q ∈ R.erase p, q) := by
                rw [Finset.mul_prod_erase R (fun q => q) hp]
          _ = p * (D * ∏ q ∈ R.erase p, q) := by ring
      obtain ⟨T, U, d, e, hdis, hcov, hde, hT, hU⟩ :=
        ih (R.erase p) (Finset.erase_ssubset hp)
          (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [hcov]
      have hpT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hpU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T, U, d, e, Finset.disjoint_insert_left.mpr ⟨hpU, hdis⟩, ?_, hde, ?_, hU⟩
      · rw [Finset.insert_union, hcov, Finset.insert_erase hp]
      · rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
        calc
          p * w * (ordCompl[2] (1 + p) * ∏ q ∈ T, ordCompl[2] (1 + q))
              = p * (w * ordCompl[2] (1 + p) * ∏ q ∈ T, ordCompl[2] (1 + q)) := by ring
          _ = p * (d * ∏ q ∈ T, q) := by rw [hT]
          _ = d * (p * ∏ q ∈ T, q) := by ring
    rcases hpp.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T, U, d, e, hdis, hcov, hde, hT, hU⟩ :=
        leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U, T, e, d, hdis.symm, (Finset.union_comm U T).trans hcov,
        (Nat.mul_comm e d).trans hde, hU, hT⟩

/- ### Section 3: Core-exponent arithmetic (squarefree, even-repeated, odd-cube) -/

lemma squarefree_odd_part_of_all_simple {n : ℕ} (hn : n ≠ 0)
    (hall : ∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1) :
    Squarefree (n / 2 ^ padicValNat 2 n) := by
  have hfact2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfact2]
    exact Nat.ordProj_dvd n 2
  have hK0 : n / 2 ^ padicValNat 2 n ≠ 0 := by
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h2pow_dvd) (by positivity)
    omega
  rw [Nat.squarefree_iff_factorization_le_one hK0]
  intro p
  rw [Nat.factorization_div h2pow_dvd, Finsupp.tsub_apply]
  by_cases hp2 : p = 2
  · subst hp2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hfact2]
    omega
  · by_cases hpm : p ∈ n.primeFactors
    · have h1 := hall p (Finset.mem_erase.mpr ⟨hp2, hpm⟩)
      omega
    · have h0 : n.factorization p = 0 := by
        by_contra hne
        exact hpm (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
      omega

lemma one_add_even_pow_mod_eight {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma prime_mod_four_of_dvd_one_add_even_pow {q e p : ℕ}
    (he : Even e) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q ^ e) :
    p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := he
  set z : ZMod p := ((q ^ k : ℕ) : ZMod p)
  have hrew : 1 + q ^ (k + k) = 1 + (q ^ k) ^ 2 := by
    rw [show k + k = k * 2 by omega, pow_mul]
  rw [hrew] at hd
  have hzero : ((1 + (q ^ k) ^ 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hz2 : z ^ 2 = -1 := by
    have h1 : (1 : ZMod p) + z ^ 2 = 0 := by simpa [z] using hzero
    exact eq_neg_of_add_eq_zero_right h1
  have hz4 : z ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hz2]
    norm_num
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hz2
    have h10 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hz2.symm
    exact one_ne_zero h10
  have hz2_ne1 : z ^ 2 ≠ 1 := by
    intro h1
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have : (-1 : ZMod p) = 1 := hz2.symm.trans h1
      have hadd : (1 : ZMod p) + 1 = 0 := by
        calc
          (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [this]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using hadd
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd2
    have hge := hp.two_le
    omega
  have hdvd4 : orderOf z ∣ 4 := orderOf_dvd_of_pow_eq_one hz4
  have hnot2 : ¬ orderOf z ∣ 2 := fun h => hz2_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord : orderOf z = 4 := by
    have hle : orderOf z ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    have hcases : orderOf z = 0 ∨ orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 3 ∨ orderOf z = 4 := by
      omega
    rcases hcases with h | h | h | h | h
    · rw [h] at hdvd4; simp at hdvd4
    · exfalso; apply hnot2; rw [h]; exact one_dvd 2
    · exfalso; apply hnot2; rw [h]
    · rw [h] at hdvd4; norm_num at hdvd4
    · exact h
  have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
  have h4pm1 : 4 ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have hp2ge : 2 ≤ p := hp.two_le
  obtain ⟨m, hm⟩ := h4pm1
  omega

lemma even_repeated_prime_props {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) (hq2 : 2 ≤ n.factorization q)
    (hev : Even (n.factorization q)) :
    (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n ∧
      Odd ((1 + q ^ n.factorization q) / 2) ∧
      ∃ r ∈ n.primeFactors.erase 2,
        r ∣ (1 + q ^ n.factorization q) / 2 ∧ r % 4 = 1 ∧ r ≠ q := by
  obtain ⟨hqne2, hqpf⟩ := Finset.mem_erase.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqpf
  have hq3 : 3 ≤ q := by
    have := hqp.two_le
    omega
  have hmod8 : (1 + q ^ n.factorization q) % 8 = 2 :=
    one_add_even_pow_mod_eight (hqp.odd_of_ne_two hqne2) hev
  have htwo_mul : 2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q := by omega
  have hodd : Odd ((1 + q ^ n.factorization q) / 2) :=
    ⟨((1 + q ^ n.factorization q) / 2) / 2, by omega⟩
  have hm_ne : (1 + q ^ n.factorization q) / 2 ≠ 0 := by omega
  have hnot2m : ¬ 2 ∣ (1 + q ^ n.factorization q) / 2 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hv2 : (1 + q ^ n.factorization q).factorization 2 = 1 := by
    rw [← htwo_mul, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hm_ne,
      Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hnot2m, add_zero]
  have hdvd_2n : 2 * ((1 + q ^ n.factorization q) / 2) ∣ 2 * n := by
    rw [htwo_mul, ← OMA.R_Erdos1052_erdos_1052_R9.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hqpf
  have hdvd_n : (1 + q ^ n.factorization q) / 2 ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd_2n
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [← hf2]
    exact Nat.ordProj_dvd n 2
  have hn_split : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' h2pow_dvd).symm
  have hcop2 : Nat.Coprime ((1 + q ^ n.factorization q) / 2) (2 ^ padicValNat 2 n) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  have hdvd_K : (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n := by
    have hdvd_n' : (1 + q ^ n.factorization q) / 2 ∣
        2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
      rwa [← hn_split]
    exact hcop2.dvd_of_dvd_mul_left hdvd_n'
  have hcop_full : Nat.Coprime (1 + q ^ n.factorization q) q := by
    refine Nat.coprime_of_dvd fun r hr hr1 hrq => ?_
    have hr_pow : r ∣ q ^ n.factorization q := dvd_trans hrq (dvd_pow_self q (by omega))
    exact hr.not_dvd_one ((Nat.dvd_add_left hr_pow).mp hr1)
  have hcop_half : Nat.Coprime ((1 + q ^ n.factorization q) / 2) q :=
    hcop_full.coprime_dvd_left ⟨2, by omega⟩
  set m := (1 + q ^ n.factorization q) / 2
  have hm_ge : 5 ≤ m := by
    have h1 : 3 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
    have h2 : q ^ 2 ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hq2
    have : 9 ≤ q ^ n.factorization q := by omega
    omega
  set r := m.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ m := Nat.minFac_dvd m
  have hrn : r ∣ n := dvd_trans hrm hdvd_n
  have hr2 : r ≠ 2 := by
    intro h2
    rw [h2] at hrm
    exact hnot2m hrm
  have hrmem : r ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.2.ne'⟩⟩
  have hrq : r ≠ q := by
    intro hEq
    rw [hEq] at hrm
    have hg := Nat.dvd_gcd hrm (dvd_refl q)
    rw [hcop_half.gcd_eq_one] at hg
    exact hqp.not_dvd_one hg
  have hrfull : r ∣ 1 + q ^ n.factorization q := dvd_trans hrm ⟨2, by omega⟩
  have hr4 : r % 4 = 1 := prime_mod_four_of_dvd_one_add_even_pow hev hrp hr2 hrfull
  exact ⟨hv2, hdvd_K, hodd, r, hrmem, hrm, hr4, hrq⟩

lemma odd_pow_cyclotomic_cofactor {q k : ℕ} (hq : Odd q) :
    1 + q ∣ 1 + q ^ (2 * k + 1) ∧ Odd ((1 + q ^ (2 * k + 1)) / (1 + q)) := by
  have hq1 : 1 ≤ q := hq.pos
  induction k with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_one]
    exact ⟨dvd_rfl, by rw [Nat.div_self (by omega)]; exact odd_one⟩
  | succ j ih =>
    obtain ⟨hdvd, hodd⟩ := ih
    have hq_sub_even : Even (q - 1) := by
      obtain ⟨t, ht⟩ := hq
      exact ⟨t, by omega⟩
    have hstep : 1 + q ^ (2 * (j + 1) + 1) =
        (1 + q) * (q ^ (2 * j + 1) * (q - 1)) + (1 + q ^ (2 * j + 1)) := by
      have hpow_le : q ^ (2 * j + 1) ≤ q ^ (2 * j + 1) * q :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hq2 : (1 + q) * (q - 1) + 1 = q * q := by
        zify [hq1]
        ring
      have hexp : q ^ (2 * (j + 1) + 1) = q ^ (2 * j + 1) * (q * q) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, sq]
      calc
        1 + q ^ (2 * (j + 1) + 1) = 1 + q ^ (2 * j + 1) * (q * q) := by rw [hexp]
        _ = 1 + q ^ (2 * j + 1) * ((1 + q) * (q - 1) + 1) := by rw [← hq2]
        _ = (1 + q) * (q ^ (2 * j + 1) * (q - 1)) + (1 + q ^ (2 * j + 1)) := by ring
    refine ⟨?_, ?_⟩
    · rw [hstep]
      exact dvd_add (dvd_mul_right _ _) hdvd
    · rw [hstep, Nat.mul_add_div (by omega : 0 < 1 + q)]
      exact (hq_sub_even.mul_left _).add_odd hodd

lemma odd_cube_repeated_prime_props {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) (hq2 : 2 ≤ n.factorization q)
    (hodd : Odd (n.factorization q)) :
    3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      1 + q ∣ 1 + q ^ n.factorization q ∧ 1 + q ∣ 2 * n ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
      q < (1 + q ^ n.factorization q) / (1 + q) ∧
      Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
      (1 + q ^ n.factorization q) / (1 + q) ∣ n / 2 ^ padicValNat 2 n ∧
      Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q := by
  obtain ⟨hqne2, hqpf⟩ := Finset.mem_erase.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqpf
  have hq3 : 3 ≤ q := by
    have := hqp.two_le
    omega
  have hqodd : Odd q := hqp.odd_of_ne_two hqne2
  obtain ⟨k, hk⟩ := hodd
  have he3 : 3 ≤ n.factorization q := by omega
  obtain ⟨hdvd_shift, hCodd⟩ := odd_pow_cyclotomic_cofactor (k := k) hqodd
  rw [← hk] at hdvd_shift hCodd
  set C := (1 + q ^ n.factorization q) / (1 + q)
  have hmul : (1 + q) * C = 1 + q ^ n.factorization q := Nat.mul_div_cancel' hdvd_shift
  have hshift_2n : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R9.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hqpf
  have h1q_2n : 1 + q ∣ 2 * n := hdvd_shift.trans hshift_2n
  have hC0 : C ≠ 0 := by rintro h0; rw [h0] at hCodd; simp at hCodd
  have hv2_eq : (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 := by
    rw [← hmul, Nat.factorization_mul (by positivity) hC0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hCodd.not_two_dvd_nat, add_zero]
  have hq_lt_C : q < C := by
    have hpow3 : q ^ 3 ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos he3
    have hmul_le : (1 + q) * (q + 1) ≤ 1 + q ^ 3 := by
      have h1 : (1 + q) * (q + 1) = q * q + 2 * q + 1 := by ring
      have hq3_eq : q ^ 3 = q * (q * q) := by ring
      have hq2_ge : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
      have hq3_ge : 3 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right (q * q) hq3
      omega
    have hle : (1 + q) * (q + 1) ≤ (1 + q) * C := by
      rw [hmul]
      omega
    have hq1_le : q + 1 ≤ C := Nat.le_of_mul_le_mul_left hle (by positivity)
    omega
  have hC_2n : C ∣ 2 * n := (hmul ▸ dvd_mul_left C (1 + q)).trans hshift_2n
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [← hf2]
    exact Nat.ordProj_dvd n 2
  have hn_split : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    have h1 : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
      (Nat.mul_div_cancel' h2pow_dvd).symm
    calc
      2 * n = 2 * (2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n)) := by rw [← h1]
      _ = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by rw [pow_succ']; ring
  have hcop2 : Nat.Coprime C (2 ^ (padicValNat 2 n + 1)) :=
    (Nat.coprime_two_right.mpr hCodd).pow_right _
  have hC_K : C ∣ n / 2 ^ padicValNat 2 n := by
    have hC_2n' : C ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      rwa [← hn_split]
    exact hcop2.dvd_of_dvd_mul_left hC_2n'
  have hcop_full : Nat.Coprime (1 + q ^ n.factorization q) q := by
    refine Nat.coprime_of_dvd fun r hr hr1 hrq => ?_
    have hr_pow : r ∣ q ^ n.factorization q := dvd_trans hrq (dvd_pow_self q (by omega))
    exact hr.not_dvd_one ((Nat.dvd_add_left hr_pow).mp hr1)
  have hcop_C : Nat.Coprime C q := hcop_full.coprime_dvd_left (hmul ▸ dvd_mul_left C (1 + q))
  exact ⟨he3, ⟨k, hk⟩, hdvd_shift, h1q_2n, hv2_eq, hq_lt_C, hCodd, hC_K, hcop_C⟩

/- ### Section 4: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R9.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn ha5 hegypt hclust hsimp
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  set S₁ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
  set S₂ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
  obtain ⟨hv2, hodd_bal⟩ := two_adic_and_odd_balance hn ha1
  have hS1odd : ∀ q ∈ S₁, q.Prime ∧ q ≠ 2 := fun q hq =>
    let h := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    ⟨Nat.prime_of_mem_primeFactors h.2, h.1⟩
  have hrouting : ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S₁ ∧
      d * e = ∏ p ∈ S₂, p ^ n.factorization p ∧
      (1 + 2 ^ padicValNat 2 n) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
      ordCompl[2] (∏ p ∈ S₂, (1 + p ^ n.factorization p)) * ∏ q ∈ U, ordCompl[2] (1 + q) =
        e * ∏ q ∈ U, q :=
    split_support S₁ hS1odd hodd_bal
  have hsimp_er : ∃ p ∈ n.primeFactors.erase 2,
      n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n := by
    obtain ⟨p, hp, hp2, hp1, hple⟩ := hsimp
    exact ⟨p, Finset.mem_erase.mpr ⟨hp2, hp⟩, hp1, hple⟩
  by_cases hS2empty : S₂ = ∅
  · have hS1eq : S₁ = n.primeFactors.erase 2 := by
      obtain ⟨_, hcov⟩ := simple_core_partition hn.2.ne'
      change S₁ ∪ S₂ = n.primeFactors.erase 2 at hcov
      rw [hS2empty, Finset.union_empty] at hcov
      exact hcov
    have hall1 : ∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 := by
      intro p hp
      rw [← hS1eq] at hp
      exact (Finset.mem_filter.mp hp).2
    have hsq : Squarefree (n / 2 ^ padicValNat 2 n) :=
      squarefree_odd_part_of_all_simple hn.2.ne' hall1
    have hv2_simple :
        ∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 = padicValNat 2 n + 1 := by
      have h := hv2
      change (∑ p ∈ S₂, (1 + p ^ n.factorization p).factorization 2) +
          (∑ p ∈ S₁, (1 + p).factorization 2) = padicValNat 2 n + 1 at h
      rw [hS2empty, hS1eq] at h
      simpa using h
    have hbal_simple :
        (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p) =
          ∏ p ∈ n.primeFactors.erase 2, p := by
      have h := hodd_bal
      change (1 + 2 ^ padicValNat 2 n) *
          ordCompl[2] (∏ p ∈ S₂, (1 + p ^ n.factorization p)) *
          (∏ p ∈ S₁, ordCompl[2] (1 + p)) =
          (∏ p ∈ S₂, p ^ n.factorization p) * (∏ p ∈ S₁, p) at h
      rw [hS2empty, hS1eq] at h
      simpa using h
    have hclust_simple : (5 / 4 : ℝ) ≤
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => p ≤ 4 * padicValNat 2 n),
          (1 + (p : ℝ)⁻¹) := by
      have hset : n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n) =
          (n.primeFactors.erase 2).filter (fun p => p ≤ 4 * padicValNat 2 n) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hpm, hle⟩
          have hp2 : p ≠ 2 := by
            intro h2
            subst h2
            rw [Nat.factorization_def n Nat.prime_two] at hle
            exact absurd hle (not_le.mpr (OMA.R_Erdos1052_erdos_1052_R9.four_mul_lt_two_pow ha5))
          have h1 := hall1 p (Finset.mem_erase.mpr ⟨hp2, hpm⟩)
          rw [h1, pow_one] at hle
          exact ⟨⟨hp2, hpm⟩, hle⟩
        · rintro ⟨⟨hp2, hpm⟩, hle⟩
          have h1 := hall1 p (Finset.mem_erase.mpr ⟨hp2, hpm⟩)
          refine ⟨hpm, ?_⟩
          rw [h1, pow_one]
          exact hle
      have hcongr :
          ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => p ≤ 4 * padicValNat 2 n),
            (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) =
          ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => p ≤ 4 * padicValNat 2 n),
            (1 + (p : ℝ)⁻¹) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [hall1 p (Finset.mem_filter.mp hp).1, pow_one]
      rw [hset, hcongr] at hclust
      exact hclust
    exact (hA1 n hn ha5 hsq hall1 hv2_simple hbal_simple hclust_simple hegypt).trans
      (le_max_left A1 (max A2 A3))
  · have hS2ne : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS2empty
    by_cases hev_ex : ∃ q ∈ S₂, Even (n.factorization q)
    · obtain ⟨q, hqS2, hqev⟩ := hev_ex
      obtain ⟨hqer, hq2⟩ := Finset.mem_filter.mp hqS2
      obtain ⟨hqv2, hqhalf_K, hqodd, hr⟩ := even_repeated_prime_props hn hqer hq2 hqev
      have hwit : ∃ q ∈ n.primeFactors.erase 2,
          2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
          (1 + q ^ n.factorization q).factorization 2 = 1 ∧
          (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n ∧
          Odd ((1 + q ^ n.factorization q) / 2) ∧
          ∃ r ∈ n.primeFactors.erase 2,
            r ∣ (1 + q ^ n.factorization q) / 2 ∧ r % 4 = 1 ∧ r ≠ q :=
        ⟨q, hqer, hq2, hqev, hqv2, hqhalf_K, hqodd, hr⟩
      exact (hA2 n hn ha5 hsimp_er hwit hrouting hegypt hclust).trans
        ((le_max_left A2 A3).trans (le_max_right A1 (max A2 A3)))
    · push Not at hev_ex
      have hall_cube : ∀ q ∈ S₂,
          3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
          1 + q ∣ 1 + q ^ n.factorization q ∧ 1 + q ∣ 2 * n ∧
          (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
          q < (1 + q ^ n.factorization q) / (1 + q) ∧
          Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
          (1 + q ^ n.factorization q) / (1 + q) ∣ n / 2 ^ padicValNat 2 n ∧
          Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q := by
        intro q hqS2
        obtain ⟨hqer, hq2⟩ := Finset.mem_filter.mp hqS2
        have hqodd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp (hev_ex q hqS2)
        exact odd_cube_repeated_prime_props hn hqer hq2 hqodd
      exact (hA3 n hn ha5 hsimp_er hS2ne hall_cube hrouting hegypt hclust).trans
        ((le_max_right A2 A3).trans (le_max_right A1 (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R9_H2_R3
