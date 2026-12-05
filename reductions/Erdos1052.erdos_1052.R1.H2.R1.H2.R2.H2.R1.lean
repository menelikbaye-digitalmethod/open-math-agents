import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1

open Finset

lemma count_branching {P : Finset ℕ} (children : ℕ → Finset ℕ)
    (within : ∀ p ∈ P, children p ⊆ P)
    (unique : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (children p) (children q)) :
    (P.filter (fun p => 2 ≤ (children p).card)).card ≤
      (P.filter (fun p => (children p).card = 0)).card := by
  classical
  have hs : ∑ p ∈ P, (children p).card ≤ P.card := by
    rw [← card_biUnion (fun p hp q hq hne => unique p hp q hq hne)]
    exact card_le_card (biUnion_subset.mpr within)
  rw [card_filter, card_filter]
  have ht : (∑ p ∈ P, (if 2 ≤ (children p).card then 1 else 0)) + P.card ≤
       (∑ p ∈ P, (children p).card) + ∑ p ∈ P, (if (children p).card = 0 then 1 else 0) := by
    have hone : P.card = ∑ _p ∈ P, (1 : ℕ) := by simp
    rw [hone, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    split_ifs <;> omega
  omega

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
  n.factorization p = 1 → n.factorization q = 1 →
  ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r ∣ 1+p → ¬r ∣ 1+q

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2))
    (P.filter (fun p => (P.filter (fun r => r ∣ 1+p)).card = 0)).card ≤ K

def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2))
    (P.filter (fun p => (P.filter (fun r => r ∣ 1+p)).card = 1)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H2 := by
  classical
  intro hu ⟨T,hT⟩ ⟨U,hU⟩
  refine ⟨2*T+U,?_⟩
  intro n hn hns S hS hadm hprod ha h3 hN
  let P := (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2))
  let kids (p : ℕ) := P.filter (fun r => r ∣ 1+p)
  have simple (p : ℕ) (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    obtain ⟨her,hnot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp her
    have prime := Nat.prime_of_mem_primeFactors hm
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have no : ¬ 2 ≤ n.factorization p := fun h => hnot ((hS p).mpr
      ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact ⟨hm,h2,by omega⟩
  have br := count_branching (P := P) kids (fun p _ => Finset.filter_subset _ _) (by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro r hr ht
    obtain ⟨hrs,hd⟩ := Finset.mem_filter.mp hr
    exact hu n hn p (simple p hp).1 q (simple q hq).1 hne (simple p hp).2.2
      (simple q hq).2.2 r (simple r hrs).1 (simple r hrs).2.1 (simple r hrs).2.2 hd (Finset.mem_filter.mp ht).2)
  have term : (P.filter (fun p => (kids p).card = 0)).card ≤ T := hT n hn hns S hS hadm hprod ha h3 hN
  have unary : (P.filter (fun p => (kids p).card = 1)).card ≤ U := hU n hn hns S hS hadm hprod ha h3 hN
  have cover : P ⊆ (P.filter (fun p => (kids p).card = 0) ∪ P.filter (fun p => (kids p).card = 1)) ∪ P.filter (fun p => 2 ≤ (kids p).card) := by
    intro p hp
    simp only [Finset.mem_union,Finset.mem_filter,hp,true_and]
    omega
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have pairs := Finset.card_union_le (P.filter (fun p => (kids p).card = 0)) (P.filter (fun p => (kids p).card = 1))
  change P.card ≤ 2*T+U
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1
