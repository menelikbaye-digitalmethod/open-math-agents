import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
For each odd root p let its relative defect be the gap to the next
power of two divided by p. The first obligation is independent of the
order index: it concerns the sum of defects over all simple quotient
primes. In a clean root tree the abundance telescopes to the next
power of two divided by its root. The aggregate abundance bounds the
sum of the clean defects, and the core valuation budget controls
the number of remaining trees. This motivates the first obligation.

The second obligation counts only roots lying sufficiently close to the
next power of two. The reciprocal width may be chosen for each core.
A threshold estimate controls the complementary roots by the total defect.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 3 ^ t) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let T := S.filter (fun p => p ∣ (2^a+1)/(2^(2^a.factorization 2)+1))
      (∑ p ∈ T, (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ))) ≤ (B : ℚ)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, 0 < M ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 3 ^ t) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ d : ℕ, 1 < d → d ∣ ordCompl[2] a →
        let F := S.filter (fun p => orderOf (((2^(2^a.factorization 2) : ℕ) : ZMod p)) = 2*d)
        (F.filter (fun p => (M : ℚ) * (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ)) < 1)).card ≤ K

theorem count_by_defect (F : Finset ℕ) (w : ℕ → ℚ) (M B : ℕ)
    (hw : ∀ p, 0 ≤ w p) (hB : ∑ p ∈ F, w p ≤ (B : ℚ)) :
    F.card ≤ M * B + (F.filter (fun p => (M : ℚ) * w p < 1)).card := by
  classical
  let C := F.filter (fun p => (M : ℚ) * w p < 1)
  let D := F \ C
  have hCF : C ⊆ F := Finset.filter_subset _ _
  have hDF : D ⊆ F := fun _ hp => (Finset.mem_sdiff.mp hp).1
  have hfar (p) (hp : p ∈ D) : 1 ≤ (M : ℚ) * w p := by
    obtain ⟨hpF, hn⟩ := Finset.mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hpF, h⟩))
  have hcount : (D.card : ℚ) ≤ (M : ℚ) * (B : ℚ) := calc
    (D.card : ℚ) = ∑ _p ∈ D, (1 : ℚ) := by simp
    _ ≤ ∑ p ∈ D, (M : ℚ) * w p := Finset.sum_le_sum hfar
    _ ≤ ∑ p ∈ F, (M : ℚ) * w p :=
      Finset.sum_le_sum_of_subset_of_nonneg hDF
        (fun p _ _ => mul_nonneg (by positivity) (hw p))
    _ = (M : ℚ) * ∑ p ∈ F, w p := (Finset.mul_sum ..).symm
    _ ≤ (M : ℚ) * (B : ℚ) := mul_le_mul_of_nonneg_left hB (by positivity)
  have hn : D.card ≤ M * B := by exact_mod_cast hcount
  have he : D.card + C.card = F.card := Finset.card_sdiff_add_card_eq_card hCF
  change F.card ≤ M * B + C.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro hsum hnear c hc hpow
  obtain ⟨B, hB⟩ := hsum c hc hpow
  obtain ⟨M, K, _, hK⟩ := hnear c hc hpow
  refine ⟨M * B + K, ?_⟩
  intro a S
  dsimp only
  intro ha hm h3 hcard hinc hpr hbal d hd hdm
  let T := S.filter (fun p => p ∣ (2^a+1)/(2^(2^a.factorization 2)+1))
  let F := S.filter (fun p => orderOf (((2^(2^a.factorization 2) : ℕ) : ZMod p)) = 2*d)
  let w := fun p : ℕ => (((2 ^ (p.log2 + 1) - p : ℕ) : ℚ) / (p : ℚ))
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have hFT : F ⊆ T := by
    intro p hp
    obtain ⟨hpS, ho⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1.SeedOrder.index_dvd_quotient (by omega : 0 < a)
        (hpr p hpS).1 hd hdm ho⟩
  have hT : ∑ p ∈ T, w p ≤ (B : ℚ) := hB a S ha hm h3 hcard hinc hpr hbal
  have hF : ∑ p ∈ F, w p ≤ (B : ℚ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hFT (fun p _ _ => hw p)).trans hT
  have hn : (F.filter (fun p => (M : ℚ) * w p < 1)).card ≤ K :=
    hK a S ha hm h3 hcard hinc hpr hbal d hd hdm
  exact (count_by_defect F w M B hw hF).trans (Nat.add_le_add_left hn _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1
