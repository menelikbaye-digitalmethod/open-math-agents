import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2

/-! Each odd prime occurring once in n divides a unique component sum
1+p^v_p(n). For an odd simple source p all its odd simple divisors r in
this sum are strictly smaller than p. Thus the number of terminal simple
primes equals the number of simple primes supplied by nonsimple sources
(including 2), plus the sum of the excess over one child at branching
simple sources. The balance identity below holds for every unitary
perfect number, independent of the extra hypotheses in this branch. -/
-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (two_src le_fact_of_sq)

/-- Bound the number of repeated odd prime factors. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card ≤ B

/-- Bound the number of distinct odd simple primes in any one component sum. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    let F := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    ∀ p ∈ n.primeFactors, (F.filter (fun r => r ∣ 1 + p ^ n.factorization p)).card ≤ B

/-- Bound the number of odd simple primes p whose successor has at least two distinct odd simple prime factors. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    let F := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    (F.filter (fun p => 2 ≤ (F.filter (fun r => r ∣ 1 + p)).card)).card ≤ B

/-- Count empty fibers among the simple sources using the partition of
all simple primes by the source of their unique component sum. -/
theorem terminal_balance (P F : Finset ℕ) (f : ℕ → Finset ℕ) (hF : F ⊆ P)
    (hcover : P.biUnion f = F) (hd : (P : Set ℕ).PairwiseDisjoint f) :
    (F.filter (fun p => (f p).card = 0)).card =
      (∑ p ∈ P \ F, (f p).card) + ∑ p ∈ F, ((f p).card - 1) := by
  have total : ∑ p ∈ P, (f p).card = F.card := by rw [← card_biUnion hd, hcover]
  have splitSum := sum_sdiff hF (f := fun p => (f p).card)
  have localSum : (∑ p ∈ F, (f p).card) + (F.filter (fun p => (f p).card = 0)).card =
      F.card + ∑ p ∈ F, ((f p).card - 1) := by
    calc
      _ = ∑ p ∈ F, ((f p).card + (if (f p).card = 0 then 1 else 0)) := by
        simp [sum_add_distrib]
      _ = ∑ p ∈ F, (1 + ((f p).card - 1)) := by
        apply sum_congr rfl
        intro p hp
        split <;> omega
      _ = _ := by simp [sum_add_distrib]
  omega

/-- Odd simple primes partition according to which component sum they divide. -/
theorem simple_fibers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors
    let F := P.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    let f := fun p => F.filter (fun r => r ∣ 1 + p ^ n.factorization p)
    P.biUnion f = F ∧ (P : Set ℕ).PairwiseDisjoint f := by
  dsimp only
  constructor
  · ext r
    constructor
    · intro hr
      obtain ⟨p, hp, h⟩ := mem_biUnion.mp hr
      exact (mem_filter.mp h).1
    · intro hr
      have hrP := (mem_filter.mp hr).1
      obtain ⟨hprime, hrn, _⟩ := Nat.mem_primeFactors.mp hrP
      have hd := dvd_mul_of_dvd_right hrn 2
      rw [← prod_eq_two_mul hn] at hd
      obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hd
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hr,hdiv⟩⟩
  · intro p hp t ht hne
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨hrF,hrp⟩ := mem_filter.mp hr
    obtain ⟨hrP, h2, h1⟩ := mem_filter.mp hrF
    have sq := two_src hn hp ht hne hrp (mem_filter.mp hs).2
    have := le_fact_of_sq hn.2.ne' (Nat.prime_of_mem_primeFactors hrP) h2 sq
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨(A+1) + (A+1)*B + C*B, ?_⟩
  intro n hn S hS hc hbad h3 ha hq hs
  let P := n.primeFactors
  let F := P.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
  let f := fun p : ℕ => F.filter (fun r => r ∣ 1 + p ^ n.factorization p)
  let Z := F.filter (fun p => (f p).card = 0)
  let Q := F.filter (fun p => 2 ≤ (f p).card)
  have hFP : F ⊆ P := filter_subset _ _
  have hsize := hA n hn S hS hc hbad h3 ha hq hs
  have hcap : ∀ p ∈ P, (f p).card ≤ B := hB n hn S hS hc hbad h3 ha hq hs
  have hfork : Q.card ≤ C := by
    apply le_trans (card_le_card ?_) (hC n hn S hS hc hbad h3 ha hq hs)
    intro p hp
    obtain ⟨hpF, hdeg⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hpF, ?_⟩
    have he := (mem_filter.mp hpF).2.2
    simpa [f, he] using hdeg
  have hD : (P \ F).card ≤ A+1 := by
    have sub : P \ F ⊆ insert 2 S := by
      intro p hp
      obtain ⟨hpP, hpF⟩ := mem_sdiff.mp hp
      by_cases h2 : p = 2
      · simp [h2]
      apply mem_insert_of_mem
      obtain ⟨hpr, hpn, hnz⟩ := Nat.mem_primeFactors.mp hpP
      have hpos := hpr.factorization_pos_of_dvd hnz hpn
      have hne : n.factorization p ≠ 1 := fun e => hpF (mem_filter.mpr ⟨hpP,h2,e⟩)
      exact (hS p).mpr ⟨hpr,h2,(hpr.pow_dvd_iff_le_factorization hnz).mpr (by omega)⟩
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  obtain ⟨hcover,hdis⟩ := simple_fibers hn
  have balance : Z.card = _ := terminal_balance P F f hFP hcover hdis
  have hfromD : (∑ p ∈ P \ F, (f p).card) ≤ (A+1)*B := by
    calc
      _ ≤ ∑ _p ∈ P \ F, B := sum_le_sum (fun p hp => hcap p (mem_sdiff.mp hp).1)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right B hD
  have hexcess : (∑ p ∈ F, ((f p).card - 1)) ≤ C*B := by
    calc
      _ = ∑ p ∈ Q, ((f p).card - 1) := by
        apply (sum_subset (filter_subset _ _) ?_).symm
        intro p hp hno
        have hlt : ¬ 2 ≤ (f p).card := fun h => hno (mem_filter.mpr ⟨hp,h⟩)
        omega
      _ ≤ ∑ _p ∈ Q, B := sum_le_sum (fun p hp =>
        (Nat.sub_le _ _).trans (hcap p (hFP (mem_filter.mp hp).1)))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right B hfork
  refine ⟨(P \ F) ∪ Z, (card_union_le _ _).trans (by omega), ?_⟩
  intro p hp hexc
  have hpF : p ∈ F := by
    by_contra h
    exact hexc (mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩))
  have hpos : 0 < (f p).card := by
    by_contra! h
    exact hexc (mem_union_right _ (mem_filter.mpr ⟨hpF,by omega⟩))
  obtain ⟨r,hr⟩ := card_pos.mp hpos
  obtain ⟨hrF, hd⟩ := mem_filter.mp hr
  obtain ⟨hrP, hr2, hre⟩ := mem_filter.mp hrF
  refine ⟨r,hrP,?_,hr2,hre,hd⟩
  obtain ⟨_,hp2,hpe⟩ := mem_filter.mp hpF
  rw [hpe, pow_one] at hd
  have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hd
  have hpo := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2)
  have hro := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hrP).odd_of_ne_two hr2)
  have hne : r ≠ p := by
    rintro rfl
    have h1 := (Nat.dvd_add_left (dvd_refl r)).mp hd
    exact (Nat.prime_of_mem_primeFactors hrP).not_dvd_one h1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1
