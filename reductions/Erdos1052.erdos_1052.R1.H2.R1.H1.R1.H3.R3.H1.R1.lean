import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

/-!
# 3-adic core dichotomy and mod-3 simple-prime rigidity in H3.R3.H1

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1` (the `Odd a` branch with `3 ∣ 2^a + 1`
and `3 ∣ n`) by combining the 3-multiplicity of `n` (`3 ∉ S` vs `3 ∈ S`) with `a mod 6`:
- Whenever `Odd a` and `3 ∣ a` (`a % 6 = 3`), `2^3 + 1 = 9 ∣ 2^a + 1 ∣ 2 * n`, forcing `9 ∣ n`
  and hence `3 ∈ S`.
- Contrapositively, when `3 ∉ S` (`n.factorization 3 = 1`), we must have `a % 6 = 1` or `a % 6 = 5`,
  and since `3 ∣ 2^a + 1` already supplies the unique factor of `3`, no `q ∈ n.primeFactors.erase 2`
  satisfies `3 ∣ 1 + q ^ n.factorization q`; in particular every simple odd prime `q ≠ 3` satisfies
  `q % 3 = 1`.

This yields a 4-way reduction (`H1..H4`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1

open scoped Classical

/-- Simple `3` (`3 ∉ S`, `n.factorization 3 = 1`) with `a % 6 = 1`, unique 3-supply from `2^a + 1`,
and every simple odd prime `q ≠ 3` congruent to `1 (mod 3)`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    padicValNat 2 n ≤ A

/-- Simple `3` (`3 ∉ S`, `n.factorization 3 = 1`) with `a % 6 = 5`, unique 3-supply from `2^a + 1`,
and every simple odd prime `q ≠ 3` congruent to `1 (mod 3)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 5 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    padicValNat 2 n ≤ A

/-- Repeated `3 ∈ S` with `¬ 3 ∣ a` (`a % 6 = 1 ∨ a % 6 = 5`). -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) → ¬ 3 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∈ S → 2 ≤ n.factorization 3 →
    padicValNat 2 n ≤ A

/-- Repeated `3 ∈ S` with `a % 6 = 3`, forcing `9 ∣ 2^a + 1` and `9 ∣ n`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 3 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    9 ∣ 2 ^ padicValNat 2 n + 1 → 9 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∈ S → 2 ≤ n.factorization 3 →
    padicValNat 2 n ≤ A

lemma factorization_eq_one_of_notMem {n p : ℕ} {S : Finset ℕ} (hpos : 0 < n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (hnot : p ∉ S) :
    n.factorization p = 1 := by
  have hge1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hpos.ne' hd
  by_contra hne
  have hp2d : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
  exact hnot ((hS p).mpr ⟨hp, hp2, hp2d⟩)

lemma nine_dvd_two_pow_add_one {a : ℕ} (ha : a % 6 = 3) : 9 ∣ 2 ^ a + 1 := by
  have hdiv : a = 3 * (2 * (a / 6) + 1) := by omega
  rw [hdiv, pow_mul, show (2 ^ 3 : ℕ) = 8 by decide]
  simpa using Odd.nat_add_dvd_pow_add_pow 8 1 ⟨a / 6, rfl⟩

lemma odd_mod6_cases {a : ℕ} (hodd : Odd a) :
    a % 6 = 1 ∨ a % 6 = 5 ∨ (a % 6 = 3 ∧ 3 ≤ a) := by
  have h2 : a % 2 = 1 := Nat.odd_iff.mp hodd
  omega

lemma not_three_dvd_of_mod6 {a : ℕ} (h : a % 6 = 1 ∨ a % 6 = 5) : ¬ 3 ∣ a := by
  intro hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

lemma simple_three_rigidity {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (ha1 : 1 ≤ padicValNat 2 n) (h3s : 3 ∣ 2 ^ padicValNat 2 n + 1)
    (hf3 : n.factorization 3 = 1) :
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) := by
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.prod_eq_two_mul_up hn
  have hno : ∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q := by
    intro q hq h3q
    obtain ⟨hq2, hqmem⟩ := Finset.mem_erase.mp hq
    have hsub : ({2, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h2mem
      · exact hqmem
    have hpair : (1 + 2 ^ n.factorization 2) * (1 + q ^ n.factorization q) ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({2, q} : Finset ℕ) n.primeFactors
        (fun t => 1 + t ^ n.factorization t) hsub
      rwa [Finset.prod_pair hq2.symm] at hpr
    have h3two : 3 ∣ 1 + 2 ^ n.factorization 2 := by rw [h2fac, add_comm]; exact h3s
    have h9 : 3 ^ 2 ∣ 2 * n := by
      rw [pow_two]; exact (mul_dvd_mul h3two h3q).trans hpair
    have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 2 ≠ 0)
      (Nat.mul_ne_zero (by decide) hpos.ne')).mpr h9 3
    rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
      zero_add, hf3] at hle
    exact absurd hle (by decide)
  refine ⟨hno, ?_⟩
  intro q hq hq2 hq3 hqnotS
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqfac := factorization_eq_one_of_notMem hpos hS hqp hq2 (Nat.dvd_of_mem_primeFactors hq) hqnotS
  have hnot3q : ¬ 3 ∣ 1 + q := by
    have h := hno q (Finset.mem_erase.mpr ⟨hq2, hq⟩)
    rwa [hqfac, pow_one] at h
  have hq0 : q % 3 ≠ 0 := fun h0 =>
    hq3 ((hqp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0))
  have hq2m : q % 3 ≠ 2 := fun h2 => hnot3q (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2]))
  have hlt : q % 3 < 3 := Nat.mod_lt q (by decide)
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn S hS hcard hbad ha1 hodd hbud h3s h3n hnot5
  have hseed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.seed_dvd_two_mul hn ha1
  by_cases h3S : 3 ∈ S
  · have hf3_ge2 : 2 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 3).mp h3S).2.2
    rcases odd_mod6_cases hodd with hm1 | hm5 | ⟨hm3, ha3⟩
    · exact (hA₃ n hn S hS hcard hbad ha1 hodd (not_three_dvd_of_mod6 (Or.inl hm1))
        hbud h3s hnot5 h3S hf3_ge2).trans (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
    · exact (hA₃ n hn S hS hcard hbad ha1 hodd (not_three_dvd_of_mod6 (Or.inr hm5))
        hbud h3s hnot5 h3S hf3_ge2).trans (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
    · have h9s := nine_dvd_two_pow_add_one hm3
      have h9n : 9 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 9 2) (h9s.trans hseed))
      exact (hA₄ n hn S hS hcard hbad ha3 hm3 hbud h9s h9n hnot5 h3S hf3_ge2).trans
        (((le_max_right A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
  · have hf3 := factorization_eq_one_of_notMem hn.2 hS Nat.prime_three (by decide) h3n h3S
    obtain ⟨hno3, hmod3⟩ := simple_three_rigidity hn hS ha1 h3s hf3
    rcases odd_mod6_cases hodd with hm1 | hm5 | ⟨hm3, _⟩
    · exact (hA₁ n hn S hS hcard hbad ha1 hm1 hbud h3s h3n hnot5 h3S hf3 hno3 hmod3).trans (le_max_left _ _)
    · exact (hA₂ n hn S hS hcard hbad ha1 hm5 hbud h3s h3n hnot5 h3S hf3 hno3 hmod3).trans
        ((le_max_left A₂ _).trans (le_max_right A₁ _))
    · have h9s := nine_dvd_two_pow_add_one hm3
      have h9n : 3 ^ 2 ∣ n := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 9 2) (h9s.trans hseed)
      exact absurd ((hS 3).mpr ⟨Nat.prime_three, by decide, h9n⟩) h3S

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1
