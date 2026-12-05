import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

/-!
# Unique-source decomposition of complementary simple odd primes in H3.R2.H3

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H3` (bounding the count of primes
`q ∈ n.primeFactors \ S` with `¬ p ∣ 1 + q ^ n.factorization q`, for fixed `S.card ≤ K`,
least repeated odd prime `p = min S`, and `n.factorization p ≤ E`).

Every odd prime `q ∈ P = (n.primeFactors.erase 2) \ S` satisfies `n.factorization q = 1`, so
`¬ q^2 ∣ 2 * n`. By the unitary balance product `∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n`,
every simple odd prime `q ∈ P` with `¬ p ∣ 1 + q` falls into one of three disjoint source classes:
- `H1`: Seed-generated primes `q ∈ P` dividing `2 ^ padicValNat 2 n + 1` with `¬ p ∣ 1 + q`.
- `H2`: Core-generated primes `q ∈ P` dividing `1 + z ^ n.factorization z` for some `z ∈ S`
  with `¬ p ∣ 1 + q`.
- `H3`: Shift-generated primes `q ∈ P` dividing `1 + r` for a unique strictly larger `r ∈ P`
  (dividing neither `2^a + 1` nor any `1 + z^e` for `z ∈ S`), with `¬ p ∣ 1 + q`.

Adding `1` for the prime `2` bounds the complementary count by `1 + A₁ + A₂ + A₃`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R1

open scoped Classical

/-- Seed-generated complementary simple odd primes: `q ∈ P` dividing `2^a + 1` with `¬ p ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    (((n.primeFactors.erase 2) \ S).filter
      (fun q => ¬ p ∣ 1 + q ∧ q ∣ 2 ^ padicValNat 2 n + 1)).card ≤ A

/-- Core-generated complementary simple odd primes: `q ∈ P` dividing `1 + z ^ e_z` (`z ∈ S`) with
`¬ p ∣ 1 + q`. -/
def H2 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    (((n.primeFactors.erase 2) \ S).filter
      (fun q => ¬ p ∣ 1 + q ∧ ∃ z ∈ S, q ∣ 1 + z ^ n.factorization z)).card ≤ A

/-- Shift-generated complementary simple odd primes: `q ∈ P` with `¬ p ∣ 1 + q` supplied by a
unique strictly larger simple prime shift `1 + r` (`r ∈ P`). -/
def H3 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun q => ¬ p ∣ 1 + q ∧ ¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ q ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, q < r ∧ q ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ q ∣ 1 + r')).card ≤ A

lemma factorization_eq_one_of_mem_P {n q : ℕ} {S : Finset ℕ} (hpos : 0 < n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hq : q ∈ (n.primeFactors.erase 2) \ S) : n.factorization q = 1 := by
  obtain ⟨hq_er, hq_notS⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2, hq_mem⟩ := Finset.mem_erase.mp hq_er
  have hqp := Nat.prime_of_mem_primeFactors hq_mem
  have hge1 : 1 ≤ n.factorization q :=
    hqp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
  by_contra hne
  have hq2d : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
  exact hq_notS ((hS q).mpr ⟨hqp, hq2, hq2d⟩)

lemma simple_prime_source_split {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2) \ S) :
    let P := (n.primeFactors.erase 2) \ S
    q ∣ 2 ^ padicValNat 2 n + 1 ∨
    (∃ z ∈ S, q ∣ 1 + z ^ n.factorization z) ∨
    (¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧ (∀ z ∈ S, ¬ q ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, q < r ∧ q ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ q ∣ 1 + r') := by
  let P := (n.primeFactors.erase 2) \ S
  change q ∣ 2 ^ padicValNat 2 n + 1 ∨
    (∃ z ∈ S, q ∣ 1 + z ^ n.factorization z) ∨
    (¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧ (∀ z ∈ S, ¬ q ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, q < r ∧ q ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ q ∣ 1 + r')
  by_cases hseed : q ∣ 2 ^ padicValNat 2 n + 1
  · exact Or.inl hseed
  · by_cases hcore : ∃ z ∈ S, q ∣ 1 + z ^ n.factorization z
    · exact Or.inr (Or.inl hcore)
    · right; right
      push Not at hcore
      refine ⟨hseed, hcore, ?_⟩
      obtain ⟨hq_er, hq_notS⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hq2, hq_mem⟩ := Finset.mem_erase.mp hq_er
      have hqp := Nat.prime_of_mem_primeFactors hq_mem
      have hpos : 0 < n := hn.2
      have hqfac := factorization_eq_one_of_mem_P hpos hS hq
      have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
      have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
      have hqdvd : q ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
        rw [hbal]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq_mem) 2
      obtain ⟨r, hr_mem, hqr⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqdvd
      have hr2 : r ≠ 2 := by
        rintro rfl
        rw [h2fac, add_comm] at hqr
        exact hseed hqr
      have hr_notS : r ∉ S := fun hrS => hcore r hrS hqr
      have hrP : r ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr2, hr_mem⟩, hr_notS⟩
      have hrp := Nat.prime_of_mem_primeFactors hr_mem
      have hrfac := factorization_eq_one_of_mem_P hpos hS hrP
      rw [hrfac, pow_one] at hqr
      have hqr_lt : q < r := by
        have h2r : 2 ∣ 1 + r := by
          rw [add_comm, ← even_iff_two_dvd]
          exact (hrp.odd_of_ne_two hr2).add_one
        have hcop : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
          hq2 ((hqp.dvd_iff_eq (by decide)).mp h)
        have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) (hcop.mul_dvd_of_dvd_of_dvd h2r hqr)
        have hq3 : 3 ≤ q := by have := hqp.two_le; omega
        omega
      refine ⟨r, hrP, hqr_lt, hqr, fun r' hr' hqr' => ?_⟩
      obtain ⟨hr'ne, hr'P⟩ := Finset.mem_erase.mp hr'
      obtain ⟨hr'_er, _⟩ := Finset.mem_sdiff.mp hr'P
      obtain ⟨_, hr'_mem⟩ := Finset.mem_erase.mp hr'_er
      have hr'_fac := factorization_eq_one_of_mem_P hpos hS hr'P
      have hsub : ({r, r'} : Finset ℕ) ⊆ n.primeFactors := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hr_mem
        · exact hr'_mem
      have hpair : (1 + r) * (1 + r') ∣ 2 * n := by
        rw [← hbal]
        have hpr0 := Finset.prod_dvd_prod_of_subset ({r, r'} : Finset ℕ) n.primeFactors
          (fun t => 1 + t ^ n.factorization t) hsub
        rw [Finset.prod_pair hr'ne.symm, hrfac, hr'_fac, pow_one, pow_one] at hpr0
        exact hpr0
      have hq2_dvd : q ^ 2 ∣ 2 * n := by
        rw [pow_two]
        exact (mul_dvd_mul hqr hqr').trans hpair
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hqp.ne_zero)
        (Nat.mul_ne_zero (by decide) hpos.ne')).mpr hq2_dvd q
      rw [hqp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hqfac] at hle
      exact absurd hle (by decide)

lemma card_le_of_cover_three {V A B C : Finset ℕ} {a b c : ℕ}
    (hcov : V ⊆ insert 2 (A ∪ (B ∪ C))) (ha : A.card ≤ a) (hb : B.card ≤ b) (hc : C.card ≤ c) :
    V.card ≤ 1 + a + b + c := by
  have c1 := Finset.card_le_card hcov
  have c2 := Finset.card_insert_le 2 (A ∪ (B ∪ C))
  have c3 := Finset.card_union_le A (B ∪ C)
  have c4 := Finset.card_union_le B C
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H3 := by
  intro h1 h2 h3 K p E hp
  obtain ⟨A₁, hA₁⟩ := h1 K p E hp
  obtain ⟨A₂, hA₂⟩ := h2 K p E hp
  obtain ⟨A₃, hA₃⟩ := h3 K p E hp
  refine ⟨1 + A₁ + A₂ + A₃, ?_⟩
  intro n hn S hS hcard hbad hSK hpS hmin hpe
  let V := (n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)
  let P := (n.primeFactors.erase 2) \ S
  let Vseed := P.filter (fun q => ¬ p ∣ 1 + q ∧ q ∣ 2 ^ padicValNat 2 n + 1)
  let Vcore := P.filter (fun q => ¬ p ∣ 1 + q ∧ ∃ z ∈ S, q ∣ 1 + z ^ n.factorization z)
  let Vshift := P.filter (fun q => ¬ p ∣ 1 + q ∧ ¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧
    (∀ z ∈ S, ¬ q ∣ 1 + z ^ n.factorization z) ∧
    ∃ r ∈ P, q < r ∧ q ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ q ∣ 1 + r')
  have hcov : V ⊆ insert 2 (Vseed ∪ (Vcore ∪ Vshift)) := by
    intro q hqV
    by_cases hq2 : q = 2
    · subst hq2; exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      obtain ⟨hq_sdiff, hnotp⟩ := Finset.mem_filter.mp hqV
      obtain ⟨hq_mem, hq_notS⟩ := Finset.mem_sdiff.mp hq_sdiff
      have hqP : q ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hq2, hq_mem⟩, hq_notS⟩
      have hqfac := factorization_eq_one_of_mem_P hn.2 hS hqP
      rw [hqfac, pow_one] at hnotp
      rcases simple_prime_source_split hn hS hqP with hs | hc | hsh
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqP, hnotp, hs⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqP, hnotp, hc⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqP, hnotp, hsh⟩))
  have hb1 : Vseed.card ≤ A₁ := hA₁ n hn S hS hcard hbad hSK hpS hmin hpe
  have hb2 : Vcore.card ≤ A₂ := hA₂ n hn S hS hcard hbad hSK hpS hmin hpe
  have hb3 : Vshift.card ≤ A₃ := hA₃ n hn S hS hcard hbad hSK hpS hmin hpe
  exact card_le_of_cover_three hcov hb1 hb2 hb3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R1
