import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

/-!
# Core-versus-support decomposition, pure power-of-three closure, and mod-3 core split

We reduce the odd-exponent prime-count step `H1` into three hypotheses while closing
unconditionally:
- the trivial core `c = 1` (contradicting `5 ≤ a` via `2 ^ a.primeFactors.card ≤ 1`),
- every core with `¬ 3 ∣ c` and `3 ∣ σ(c)` (eliminating the dead `Even a` disjunct), and
- every pure power-of-three exponent `a = 3 ^ k` (explicitly bounded by `3 ^ (Ω(c) + 4)`).

The remaining open cases isolate odd exponents `a ≥ 5` having a prime factor at least `5`,
reducing the `primeFactorsList.countP` multiplicity count to simple support cardinality:

1. `H1`: a self-contained arithmetic theorem decomposing `(2 ^ a + 1).primeFactorsList.countP`
   on primes congruent to `1 (mod 24)` into the fixed core contribution plus the cardinality
   of simple support primes in `S`.
2. `H2`: uniform support-cardinality bound for odd powerful cores divisible by `9`
   (upgraded from `3 ∣ c`) and odd exponents with a prime factor at least `5`.
3. `H3`: uniform support-cardinality bound for odd powerful cores with `¬ 3 ∣ c`,
   `¬ 3 ∣ σ(c)`, and `25 ≤ c`, where oddness of `a` forces `3 ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4

/-- Core-versus-support decomposition for prime factors congruent to `1 (mod 24)` dividing
`2 ^ a + 1`: under the unitary balance equation for an odd core `c` and positive exponent
`a`, prime multiplicity in `2 ^ a + 1` is bounded by the core multiplicity plus the number
of simple support primes in `S` dividing `2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 0 < a →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1)) ≤
        c.primeFactorsList.countP (fun q => decide (q % 24 = 1)) +
        (S.filter (fun q => q % 24 = 1 ∧ q ∣ 2 ^ a + 1)).card

/-- Simple support seed-prime bound for odd powerful cores divisible by `9` and odd
exponents `a ≥ 5` having a prime factor at least `5`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 9 ∣ c →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Odd a → (∃ r ∈ a.primeFactors, 5 ≤ r) →
      2 ^ a.primeFactors.card ≤ c.primeFactorsList.length + 1 →
      a.factorization 3 ≤ c.primeFactorsList.length + 4 →
      (S.filter (fun q => q % 24 = 1 ∧ q ∣ 2 ^ a + 1)).card ≤ K

/-- Simple support seed-prime bound for odd powerful cores coprime to `3` with `25 ≤ c`,
`¬ 3 ∣ σ(c)`, `3 ∈ S`, and odd exponents `a ≥ 5` having a prime factor at least `5`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ c → ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) → 25 ≤ c →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Odd a → (∃ r ∈ a.primeFactors, 5 ≤ r) → 3 ∈ S →
      2 ^ a.primeFactors.card ≤ c.primeFactorsList.length + 1 →
      a.factorization 3 ≤ c.primeFactorsList.length + 4 →
      (S.filter (fun q => q % 24 = 1 ∧ q ∣ 2 ^ a + 1)).card ≤ K

lemma two_pow_length_le_prod (L : List ℕ) (hL : ∀ p ∈ L, 2 ≤ p) : 2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hL x (by simp)) (ih (fun p hp => hL p (by simp [hp])))

lemma countP_le_exp_of_two_pow_add_one {a : ℕ} (ha : 1 ≤ a) :
    (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1)) ≤ a := by
  have h1 : (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1)) ≤
      (2 ^ a + 1).primeFactorsList.length := List.countP_le_length
  have h2 : 2 ^ (2 ^ a + 1).primeFactorsList.length ≤ (2 ^ a + 1).primeFactorsList.prod :=
    two_pow_length_le_prod _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList (by positivity)] at h2
  have h3 : 2 ^ a + 1 < 2 ^ (a + 1) := by
    have h2a : 2 ≤ 2 ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
    rw [pow_succ]
    omega
  have hlt : (2 ^ a + 1).primeFactorsList.length < a + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2 h3)
  omega

lemma pow_three_of_odd_no_ge_five {a : ℕ} (ha : 5 ≤ a) (hodd : Odd a)
    (hno : ¬ ∃ r ∈ a.primeFactors, 5 ≤ r) : a = 3 ^ a.factorization 3 := by
  have ha0 : a ≠ 0 := by omega
  have hsub : a.factorization.support ⊆ {3} := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hpd
      omega
    have hp5 : p < 5 := by
      by_contra hge
      exact hno ⟨p, hp, by omega⟩
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hpp (by decide)
    have hp3 : p = 3 := by
      have := hpp.two_le
      omega
    simp [hp3]
  have hprod := Nat.factorization_prod_pow_eq_self ha0
  rw [Finsupp.prod_of_support_subset a.factorization hsub _ (fun _ _ => pow_zero _)] at hprod
  simpa using hprod.symm

lemma c_ne_one_of_odd_a {a c : ℕ} (ha : 5 ≤ a)
    (hcard : 2 ^ a.primeFactors.card ≤ c.primeFactorsList.length + 1) : c ≠ 1 := by
  rintro rfl
  simp only [Nat.primeFactorsList_one, List.length_nil, zero_add] at hcard
  have h0 : a.primeFactors.card = 0 := by
    by_contra hne
    have hge : 2 ^ 1 ≤ 2 ^ a.primeFactors.card :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pos_of_ne_zero hne)
    omega
  have hempty : a.primeFactors = ∅ := Finset.card_eq_zero.mp h0
  have hmem : a.minFac ∈ a.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd a, by omega⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

lemma nine_dvd_of_three_dvd_powerful {c : ℕ} (hc : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) (h3c : 3 ∣ c) : 9 ∣ c := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h3p : Nat.Prime 3 := by decide
  have hmem : 3 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨h3p, h3c, hc0⟩
  have hsq : 3 ^ 2 ∣ c := (h3p.pow_dvd_iff_le_factorization hc0).mpr (hpow 3 hmem)
  simpa using hsq

lemma twenty_five_le_of_odd_powerful_not_dvd_three {c : ℕ} (hc : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) (hc1 : c ≠ 1) (h3c : ¬ 3 ∣ c) :
    25 ≤ c := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  set p := c.minFac
  have hp : p.Prime := Nat.minFac_prime hc1
  have hpd : p ∣ c := Nat.minFac_dvd c
  have hp2 : p ≠ 2 := by
    rintro h
    have h2c : 2 ∣ c := h ▸ hpd
    obtain ⟨k, hk⟩ := hc
    obtain ⟨m, hm⟩ := h2c
    omega
  have hp3 : p ≠ 3 := fun h => h3c (h ▸ hpd)
  have hp4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hmem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hc0⟩
  have hsq : p ^ 2 ∣ c := (hp.pow_dvd_iff_le_factorization hc0).mpr (hpow p hmem)
  have hle : p ^ 2 ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hsq
  have h25 : 25 ≤ p ^ 2 := by nlinarith
  omega

lemma three_mem_S_of_odd_not_dvd {a c : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hodd_a : Odd a) (hodd_c : Odd c) (h3c : ¬ 3 ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) : 3 ∈ S := by
  have h3p : Nat.Prime 3 := by decide
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using hodd_a.nat_add_dvd_pow_add_pow 2 1
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hodd_c
  rw [hu] at hbal
  have h3rhs : 3 ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3seed _) _
  have h3not2 : ¬ 3 ∣ 2 := by decide
  have h3not2a : ¬ 3 ∣ 2 ^ a := fun h => h3not2 (h3p.dvd_of_dvd_pow h)
  have h3notbase : ¬ 3 ∣ 2 * (2 ^ a * c) := by
    intro h
    rcases h3p.dvd_mul.mp h with h2 | h2ac
    · exact h3not2 h2
    · rcases h3p.dvd_mul.mp h2ac with h2a | hc
      · exact h3not2a h2a
      · exact h3c hc
  have h3prod : 3 ∣ ∏ p ∈ S, p := (h3p.dvd_mul.mp h3rhs).resolve_left h3notbase
  obtain ⟨q, hqS, h3q⟩ := (h3p.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h3prod
  have hq3 : q = 3 := ((hS q hqS).1.dvd_iff_eq h3p.ne_one).mp h3q
  exact hq3 ▸ hqS

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H1 := by
  intro h1 h2 h3 c hc hpow
  by_cases hc1 : c = 1
  · refine ⟨0, ?_⟩
    intro a S b u ha _ _ _ _ _ hcard _ _
    exact (c_ne_one_of_odd_a ha hcard hc1).elim
  · set base := c.primeFactorsList.countP (fun q => decide (q % 24 = 1))
    set pow3cap := 3 ^ (c.primeFactorsList.length + 4)
    by_cases h3c : 3 ∣ c
    · have hc9 : 9 ∣ c := nine_dvd_of_three_dvd_powerful hc hpow h3c
      obtain ⟨K2, hK2⟩ := h2 c hc hpow hc9
      refine ⟨max pow3cap (base + K2), ?_⟩
      intro a S b u ha hS4 hSsub hS hbal hodd hcard hv3 _
      by_cases hge5 : ∃ r ∈ a.primeFactors, 5 ≤ r
      · have hdecomp := h1 c a hc (by omega) S hS hbal
        have hsupp := hK2 a S ha hS4 hSsub hS hbal hodd hge5 hcard hv3
        exact (hdecomp.trans (Nat.add_le_add_left hsupp base)).trans (le_max_right _ _)
      · have ha3 : a = 3 ^ a.factorization 3 := pow_three_of_odd_no_ge_five ha hodd hge5
        have hale : a ≤ pow3cap := by
          rw [ha3]
          exact Nat.pow_le_pow_right (by decide : 0 < 3) hv3
        exact ((countP_le_exp_of_two_pow_add_one (by omega)).trans hale).trans (le_max_left _ _)
    · by_cases h3sig : 3 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      · refine ⟨0, ?_⟩
        intro a S b u _ _ _ _ _ hodd _ _ hsupp
        rcases hsupp with h3c' | hnot3sig | ⟨heven, _⟩
        · exact (h3c h3c').elim
        · exact (hnot3sig h3sig).elim
        · exact (Nat.not_even_iff_odd.mpr hodd heven).elim
      · have hc25 : 25 ≤ c := twenty_five_le_of_odd_powerful_not_dvd_three hc hpow hc1 h3c
        obtain ⟨K3, hK3⟩ := h3 c hc hpow h3c h3sig hc25
        refine ⟨max pow3cap (base + K3), ?_⟩
        intro a S b u ha hS4 hSsub hS hbal hodd hcard hv3 _
        by_cases hge5 : ∃ r ∈ a.primeFactors, 5 ≤ r
        · have h3S : 3 ∈ S := three_mem_S_of_odd_not_dvd (by omega) hodd hc h3c hS hbal
          have hdecomp := h1 c a hc (by omega) S hS hbal
          have hsupp := hK3 a S ha hS4 hSsub hS hbal hodd hge5 h3S hcard hv3
          exact (hdecomp.trans (Nat.add_le_add_left hsupp base)).trans (le_max_right _ _)
        · have ha3 : a = 3 ^ a.factorization 3 := pow_three_of_odd_no_ge_five ha hodd hge5
          have hale : a ≤ pow3cap := by
            rw [ha3]
            exact Nat.pow_le_pow_right (by decide : 0 < 3) hv3
          exact ((countP_le_exp_of_two_pow_add_one (by omega)).trans hale).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4
