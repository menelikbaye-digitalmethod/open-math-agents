import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2

/-!
For the odd prime divisors outside the seed, split the primes congruent to
one modulo three according to which component supplies them. The first group
divides the shift of the repeated prime power. The second group divides
the successor of a simple odd prime and lies outside that shift.
Two distinct simple primes congruent to two modulo three would each supply
a factor of three to the unitary divisor sum, although nine does not divide it.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R2

/-- Count the nonseed primes congruent to one modulo three in the repeated component's shift. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd e → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a →
    ((z ^ e + 1).primeFactors.filter (fun q => q % 3 = 1 ∧ ¬ q ∣ 2 ^ a + 1)).card ≤ K

/-- Count the remaining primes of that residue supplied by successors of simple odd primes. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd e → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a →
    let simple := (n.primeFactors.erase 2).erase z
    let supplied := simple.biUnion (fun p => (p + 1).primeFactors)
    (supplied.filter (fun q => q % 3 = 1 ∧ ¬ q ∣ 2 ^ a + 1 ∧ ¬ q ∣ z ^ e + 1)).card ≤ K

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem unique_three_supplier {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h9 : ¬ 9 ∣ n) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hp1 : n.factorization p = 1) (hr1 : n.factorization r = 1)
    (hp3 : p % 3 = 2) (hr3 : r % 3 = 2) : p = r := by
  by_contra hne
  have hsub : {p, r} ⊆ n.primeFactors := insert_subset hp (singleton_subset_iff.mpr hr)
  have hpair := prod_dvd_prod_of_subset _ _ (fun s : ℕ => 1 + s ^ n.factorization s) hsub
  simp only [prod_pair hne, hp1, hr1, pow_one, prod_eq_two_mul hn] at hpair
  have hdiv : 9 ∣ 2 * n :=
    (mul_dvd_mul (by omega : 3 ∣ 1 + p) (by omega : 3 ∣ 1 + r)).trans hpair
  exact h9 ((show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left hdiv)

private theorem mem_simple_shifts {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1)
    (hq : q ∈ n.primeFactors) (hseed : ¬ q ∣ 2 ^ padicValNat 2 n + 1)
    (hcore : ¬ q ∣ z ^ n.factorization z + 1) :
    q ∈ ((n.primeFactors.erase 2).erase z).biUnion (fun p => (p + 1).primeFactors) := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
  obtain ⟨p, hp, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hseed (by simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hd)
  have hpz : p ≠ z := by
    rintro rfl
    exact hcore (by simpa only [Nat.add_comm 1] using hd)
  refine mem_biUnion.mpr ⟨p, mem_erase.mpr ⟨hpz, mem_erase.mpr ⟨hp2, hp⟩⟩,
    Nat.mem_primeFactors.mpr ⟨hprime, ?_, Nat.succ_ne_zero p⟩⟩
  simpa only [simple p hp hp2 hpz, pow_one, Nat.add_comm 1] using hd

/-- The residue classes left out of the two source counts cost at most three primes. -/
theorem source_count_bound {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz3 : z ≠ 3)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    let a := padicValNat 2 n
    let core := z ^ n.factorization z + 1
    let S := (n.primeFactors.erase 2).erase z
    let C := core.primeFactors.filter (fun q => q % 3 = 1 ∧ ¬ q ∣ 2 ^ a + 1)
    let T := (S.biUnion (fun p => (p + 1).primeFactors)).filter
      (fun q => q % 3 = 1 ∧ ¬ q ∣ 2 ^ a + 1 ∧ ¬ q ∣ core)
    ((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2 ^ a + 1)).card ≤ C.card + T.card + 3 := by
  classical
  intro a core S C T
  let Q := (n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2 ^ a + 1)
  let E := S.filter (fun p => p % 3 = 2)
  have h9 : ¬ 9 ∣ n := fun h => hz3 (((hs 3).mp ⟨Nat.prime_three, by decide, h⟩).symm)
  have hsimple := (simple_of_unique_repeated hn.2.ne' hs).2
  have hE : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp r hr
    obtain ⟨hpS, hp3⟩ := mem_filter.mp hp
    obtain ⟨hrS, hr3⟩ := mem_filter.mp hr
    obtain ⟨hpz, hp'⟩ := mem_erase.mp hpS
    obtain ⟨hrz, hr'⟩ := mem_erase.mp hrS
    obtain ⟨hp2, hpn⟩ := mem_erase.mp hp'
    obtain ⟨hr2, hrn⟩ := mem_erase.mp hr'
    exact unique_three_supplier hn h9 hpn hrn
      (hsimple p hpn hp2 hpz) (hsimple r hrn hr2 hrz) hp3 hr3
  have cover : Q ⊆ ((C ∪ T) ∪ E) ∪ {3, z} := by
    intro q hq
    obtain ⟨hodd, hseed⟩ := mem_filter.mp hq
    obtain ⟨_, hqn⟩ := mem_erase.mp hodd
    have hprime := Nat.prime_of_mem_primeFactors hqn
    by_cases h3 : q = 3
    · exact mem_union_right _ (by simp [h3])
    by_cases hqz : q = z
    · exact mem_union_right _ (by simp [hqz])
    apply mem_union_left
    by_cases hres : q % 3 = 1
    · apply mem_union_left
      by_cases hc : q ∣ core
      · exact mem_union_left _ (mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hprime, hc, Nat.succ_ne_zero _⟩, hres, hseed⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_simple_shifts hn hsimple hqn hseed hc, hres, hseed, hc⟩)
    · have hnd : ¬ 3 ∣ q := fun h =>
        h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp h).symm
      exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hqz, hodd⟩, by omega⟩)
  calc
    Q.card ≤ (((C ∪ T) ∪ E) ∪ {3, z}).card := card_le_card cover
    _ ≤ C.card + T.card + 3 := by
      have h₁ := card_union_le C T
      have h₂ := card_union_le (C ∪ T) E
      have h₃ := card_union_le ((C ∪ T) ∪ E) ({3, z} : Finset ℕ)
      have hpair : ({3, z} : Finset ℕ).card ≤ 2 := card_le_two
      omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + 3, ?_⟩
  intro n hn z hz
  dsimp only
  intro hs he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hpow heven
  have ha := hA n hn z hz hs he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hpow heven
  have hb := hB n hn z hz hs he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hpow heven
  have hz3 : z ≠ 3 := by
    rintro rfl
    norm_num at hz
  exact (source_count_bound hn hz3 hs).trans (Nat.add_le_add_right (Nat.add_le_add ha hb) 3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R2
