import OMAReductions.R_Erdos774_erdos_774_R1
import Mathlib

/-!
# Weighted Dissociated-Set Extraction (Bourgain 1985)

This file proves `OMA.R_Erdos774_erdos_774_R1.H1`: if every subset `B` of a finite
set `F ⊆ ℕ` contains a dissociated subset of size at least `c * |B|`, then for every
nonnegative weight function `w` on `F`, there is a dissociated subset `S ⊆ F` capturing
at least `δ(c)` of the total weight.

The proof follows Jean Bourgain's direct combinatorial and probabilistic argument
(Ann. Inst. Fourier 35(1), 1985, pp. 137-148; see also J.-P. Kahane's exposition):
1. Kraft / sign-conflict bound for signed sums in a dissociated set.
2. Finite-product probability space on subsets with `p = 1/4` and second-moment
   Chebyshev lower tail.
3. Stars-and-bars count for `L^1`-bounded integer functions and exponential estimates
   for geometrically growing dissociated blocks.
4. Maximal balanced-relation deletion yielding a dissociated union capturing at least
   `1/10` of each block.
5. Dyadic weight discretization and geometric bucketing reducing arbitrary weights to
   geometrically growing dissociated blocks.
-/

-- Credit: @carterleffen

open scoped BigOperators

namespace Erdos774H1

private abbrev RConst : ℕ := 4000000
private abbrev SBase : ℕ := 2000

/- ## Section 1: Disjoint signed pairs and the Kraft / sign-conflict lemma -/

private def signedPairs (B : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (B.powerset ×ˢ B.powerset).filter fun pm => Disjoint pm.1 pm.2

private def pairSum (pm : Finset ℕ × Finset ℕ) : ℤ :=
  (∑ x ∈ pm.1, (x : ℤ)) - ∑ x ∈ pm.2, (x : ℤ)

private def pairHeight (pm : Finset ℕ × Finset ℕ) : ℕ :=
  pm.1.card + pm.2.card

private def pairSupp (pm : Finset ℕ × Finset ℕ) : Finset ℕ :=
  pm.1 ∪ pm.2

private lemma mem_signedPairs {B : Finset ℕ} {pm : Finset ℕ × Finset ℕ} :
    pm ∈ signedPairs B ↔ pm.1 ⊆ B ∧ pm.2 ⊆ B ∧ Disjoint pm.1 pm.2 := by
  simp [signedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, and_assoc]

private lemma pairSupp_card {pm : Finset ℕ × Finset ℕ} (h : Disjoint pm.1 pm.2) :
    (pairSupp pm).card = pairHeight pm :=
  Finset.card_union_of_disjoint h

private lemma pairHeight_le_card {B : Finset ℕ} {pm : Finset ℕ × Finset ℕ}
    (h : pm ∈ signedPairs B) : pairHeight pm ≤ B.card := by
  rcases mem_signedPairs.mp h with ⟨h1, h2, hd⟩
  rw [← pairSupp_card hd]
  exact Finset.card_le_card (Finset.union_subset h1 h2)

private lemma dissociated_sign_conflict {B : Finset ℕ} (hB : Set.IsDissociated (↑B : Set ℕ))
    {pm1 pm2 : Finset ℕ × Finset ℕ}
    (h1 : pm1 ∈ signedPairs B) (h2 : pm2 ∈ signedPairs B)
    (hsum : pairSum pm1 = pairSum pm2)
    (hd12 : Disjoint pm1.1 pm2.2) (hd21 : Disjoint pm1.2 pm2.1) :
    pm1 = pm2 := by
  rcases mem_signedPairs.mp h1 with ⟨h1p, h1m, hd1⟩
  rcases mem_signedPairs.mp h2 with ⟨h2p, h2m, hd2⟩
  have hsum_z : (∑ x ∈ pm1.1, (x : ℤ)) + (∑ x ∈ pm2.2, (x : ℤ)) =
      (∑ x ∈ pm2.1, (x : ℤ)) + (∑ x ∈ pm1.2, (x : ℤ)) := by
    unfold pairSum at hsum
    omega
  have hsum_n : (∑ x ∈ pm1.1, x) + (∑ x ∈ pm2.2, x) =
      (∑ x ∈ pm2.1, x) + (∑ x ∈ pm1.2, x) :=
    Int.ofNat.inj (by simpa [Nat.cast_add, Nat.cast_sum] using hsum_z)
  have hunion_eq : ∑ x ∈ pm1.1 ∪ pm2.2, x = ∑ x ∈ pm2.1 ∪ pm1.2, x := by
    rw [Finset.sum_union hd12, Finset.sum_union hd21.symm]
    exact hsum_n
  have hsub1 : ((pm1.1 ∪ pm2.2 : Finset ℕ) : Set ℕ) ⊆ (B : Set ℕ) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.union_subset h1p h2m (Finset.mem_coe.mp hx))
  have hsub2 : ((pm2.1 ∪ pm1.2 : Finset ℕ) : Set ℕ) ⊆ (B : Set ℕ) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.union_subset h2p h1m (Finset.mem_coe.mp hx))
  have heq : pm1.1 ∪ pm2.2 = pm2.1 ∪ pm1.2 := hB hsub1 hsub2 hunion_eq
  ext x
  · constructor
    · intro hx
      have hmem : x ∈ pm2.1 ∪ pm1.2 := heq ▸ Finset.mem_union_left pm2.2 hx
      rcases Finset.mem_union.mp hmem with hx2 | hx1m
      · exact hx2
      · exact (Finset.disjoint_left.mp hd1 hx hx1m).elim
    · intro hx
      have hmem : x ∈ pm1.1 ∪ pm2.2 := heq.symm ▸ Finset.mem_union_left pm1.2 hx
      rcases Finset.mem_union.mp hmem with hx1 | hx2m
      · exact hx1
      · exact (Finset.disjoint_left.mp hd2 hx hx2m).elim
  · constructor
    · intro hx
      have hmem : x ∈ pm1.1 ∪ pm2.2 := heq.symm ▸ Finset.mem_union_right pm2.1 hx
      rcases Finset.mem_union.mp hmem with hx1p | hx2
      · exact (Finset.disjoint_left.mp hd1 hx1p hx).elim
      · exact hx2
    · intro hx
      have hmem : x ∈ pm2.1 ∪ pm1.2 := heq ▸ Finset.mem_union_right pm1.1 hx
      rcases Finset.mem_union.mp hmem with hx2p | hx1
      · exact (Finset.disjoint_left.mp hd2 hx2p hx).elim
      · exact hx1

private def cylinder (B : Finset ℕ) (pm : Finset ℕ × Finset ℕ) : Finset (Finset ℕ) :=
  B.powerset.filter fun S => pm.1 ⊆ S ∧ Disjoint pm.2 S

private lemma card_cylinder {B : Finset ℕ} {pm : Finset ℕ × Finset ℕ}
    (hpm : pm ∈ signedPairs B) :
    (cylinder B pm).card = 2 ^ (B.card - pairHeight pm) := by
  rcases mem_signedPairs.mp hpm with ⟨h1, h2, hd⟩
  have hbij : ((B \ pairSupp pm).powerset).card = (cylinder B pm).card := by
    refine Finset.card_bij (fun T _ => T ∪ pm.1) ?_ ?_ ?_
    · intro T hT
      have hTsub : T ⊆ B \ pairSupp pm := Finset.mem_powerset.mp hT
      have hTB : T ⊆ B := hTsub.trans Finset.sdiff_subset
      have hdisj_m_T : Disjoint pm.2 T := by
        rw [Finset.disjoint_left]
        intro x hxm hxT
        exact (Finset.mem_sdiff.mp (hTsub hxT)).2 (Finset.mem_union_right pm.1 hxm)
      simp only [cylinder, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hTB h1, Finset.subset_union_right,
        Finset.disjoint_union_right.mpr ⟨hdisj_m_T, hd.symm⟩⟩
    · intro T1 hT1 T2 hT2 heq
      have hdisj1 : Disjoint T1 pm.1 := by
        rw [Finset.disjoint_left]
        intro x hxT hxp
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT1 hxT)).2
          (Finset.mem_union_left pm.2 hxp)
      have hdisj2 : Disjoint T2 pm.1 := by
        rw [Finset.disjoint_left]
        intro x hxT hxp
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT2 hxT)).2
          (Finset.mem_union_left pm.2 hxp)
      have h1' : (T1 ∪ pm.1) \ pm.1 = T1 := Finset.union_sdiff_cancel_right hdisj1
      have h2' : (T2 ∪ pm.1) \ pm.1 = T2 := Finset.union_sdiff_cancel_right hdisj2
      rw [← h1', ← h2', heq]
    · intro S hS
      simp only [cylinder, Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hSB, h1S, h2S⟩
      refine ⟨S \ pm.1, ?_, Finset.sdiff_union_of_subset h1S⟩
      rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxp⟩
      refine Finset.mem_sdiff.mpr ⟨hSB hxS, ?_⟩
      intro hxu
      rcases Finset.mem_union.mp hxu with hx1 | hx2
      · exact hxp hx1
      · exact Finset.disjoint_left.mp h2S hx2 hxS
  have hsupp : pairSupp pm ⊆ B := Finset.union_subset h1 h2
  rw [← hbij, Finset.card_powerset, Finset.card_sdiff_of_subset hsupp,
    pairSupp_card hd]

private lemma kraft_dissociated {B : Finset ℕ} (hB : Set.IsDissociated (↑B : Set ℕ)) (z : ℤ) :
    ∑ pm ∈ (signedPairs B).filter (fun pm => pairSum pm = z),
      ((2 : ℝ)⁻¹) ^ pairHeight pm ≤ 1 := by
  set Φ := (signedPairs B).filter (fun pm => pairSum pm = z)
  have hpw : (Φ : Set (Finset ℕ × Finset ℕ)).PairwiseDisjoint (cylinder B) := by
    intro pm1 hpm1 pm2 hpm2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS1 hS2
    simp only [cylinder, Finset.mem_filter] at hS1 hS2
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hpm1)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hpm2)
    have hd12 : Disjoint pm1.1 pm2.2 :=
      Finset.disjoint_of_subset_left hS1.2.1 hS2.2.2.symm
    have hd21 : Disjoint pm1.2 pm2.1 :=
      Finset.disjoint_of_subset_right hS2.2.1 hS1.2.2
    exact hne (dissociated_sign_conflict hB h1.1 h2.1 (h1.2.trans h2.2.symm) hd12 hd21)
  have hcard_le : (∑ pm ∈ Φ, (cylinder B pm).card) ≤ 2 ^ B.card := by
    rw [← Finset.card_biUnion hpw]
    have hsub : Φ.biUnion (cylinder B) ⊆ B.powerset := by
      intro S hS
      rcases Finset.mem_biUnion.mp hS with ⟨pm, _, hSpm⟩
      exact (Finset.mem_filter.mp hSpm).1
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset])
  have hcast : (∑ pm ∈ Φ, ((2 : ℝ) ^ (B.card - pairHeight pm))) ≤ (2 : ℝ) ^ B.card := by
    have h1 : (∑ pm ∈ Φ, (cylinder B pm).card : ℝ) ≤ ((2 ^ B.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun pm hpm => ?_
    rw [card_cylinder (Finset.mem_filter.mp hpm).1, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
  rw [← mul_le_mul_iff_right₀ hpos, mul_one, Finset.mul_sum]
  refine le_trans (le_of_eq ?_) hcast
  refine Finset.sum_congr rfl fun pm hpm => ?_
  have hle : pairHeight pm ≤ B.card := pairHeight_le_card (Finset.mem_filter.mp hpm).1
  have hsplit : (2 : ℝ) ^ B.card = (2 : ℝ) ^ (B.card - pairHeight pm) * (2 : ℝ) ^ pairHeight pm := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit, mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]

/- ## Section 2: Finite probability space on `B.powerset` with `p = 1/4` -/

private noncomputable def prob (B A : Finset ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ A.card * (3 / 4 : ℝ) ^ (B.card - A.card)

private lemma prob_nonneg (B A : Finset ℕ) : 0 ≤ prob B A := by
  unfold prob
  positivity

private lemma sum_prob_powerset (B : Finset ℕ) :
    ∑ A ∈ B.powerset, prob B A = 1 := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [prob]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ s.powerset, prob (insert a s) A =
          (3 / 4 : ℝ) * ∑ A ∈ s.powerset, prob s A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        unfold prob
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ A ∈ s.powerset.image (insert a), prob (insert a s) A =
          (1 / 4 : ℝ) * ∑ A ∈ s.powerset, prob s A := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA => ?_
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          unfold prob
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haA,
            Nat.succ_sub_succ, pow_succ]
          ring
        · intro A1 hA1 A2 hA2 heq
          have ha1 : a ∉ A1 := fun h => ha (Finset.mem_powerset.mp hA1 h)
          have ha2 : a ∉ A2 := fun h => ha (Finset.mem_powerset.mp hA2 h)
          have := congrArg (fun S => S.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro A hAs hAim
      rcases Finset.mem_image.mp hAim with ⟨A', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hAs (Finset.mem_insert_self a A'))

private lemma sum_prob_supset {B T : Finset ℕ} (hTB : T ⊆ B) :
    ∑ A ∈ B.powerset.filter (fun A => T ⊆ A), prob B A = (1 / 4 : ℝ) ^ T.card := by
  classical
  have hsum : ∑ A ∈ B.powerset.filter (fun A => T ⊆ A), prob B A =
      ∑ U ∈ (B \ T).powerset, prob B (U ∪ T) := by
    symm
    refine Finset.sum_bij (fun U _ => U ∪ T) ?_ ?_ ?_ ?_
    · intro U hU
      have hUsub : U ⊆ B \ T := Finset.mem_powerset.mp hU
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hUsub.trans Finset.sdiff_subset) hTB, Finset.subset_union_right⟩
    · intro U1 hU1 U2 hU2 heq
      have hd1 : Disjoint U1 T := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hU1)
        Finset.sdiff_disjoint
      have hd2 : Disjoint U2 T := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hU2)
        Finset.sdiff_disjoint
      have h1 : (U1 ∪ T) \ T = U1 := Finset.union_sdiff_cancel_right hd1
      have h2 : (U2 ∪ T) \ T = U2 := Finset.union_sdiff_cancel_right hd2
      rw [← h1, ← h2, heq]
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      refine ⟨A \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hA.1 le_rfl),
        Finset.sdiff_union_of_subset hA.2⟩
    · intro _ _
      rfl
  rw [hsum]
  have hfac : ∑ U ∈ (B \ T).powerset, prob B (U ∪ T) =
      (1 / 4 : ℝ) ^ T.card * ∑ U ∈ (B \ T).powerset, prob (B \ T) U := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hd : Disjoint U T := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hU)
      Finset.sdiff_disjoint
    unfold prob
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hTB, pow_add]
    have hsub : B.card - (U.card + T.card) = B.card - T.card - U.card := by omega
    rw [hsub]
    ring
  rw [hfac, sum_prob_powerset, mul_one]

private lemma sum_prob_card (B : Finset ℕ) :
    ∑ A ∈ B.powerset, prob B A * (A.card : ℝ) = (1 / 4 : ℝ) * B.card := by
  classical
  have h1 : ∀ A ∈ B.powerset, (A.card : ℝ) = ∑ x ∈ B, if x ∈ A then (1 : ℝ) else 0 := by
    intro A hA
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x
    simp [Finset.mem_powerset.mp hA]
  calc
    ∑ A ∈ B.powerset, prob B A * (A.card : ℝ)
        = ∑ A ∈ B.powerset, ∑ x ∈ B, if x ∈ A then prob B A else 0 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [h1 A hA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    _ = ∑ x ∈ B, ∑ A ∈ B.powerset, if x ∈ A then prob B A else 0 := Finset.sum_comm
    _ = ∑ x ∈ B, (1 / 4 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter]
          have hfilt : B.powerset.filter (fun A => x ∈ A) =
              B.powerset.filter (fun A => ({x} : Finset ℕ) ⊆ A) := by
            ext A; simp
          rw [hfilt, sum_prob_supset (Finset.singleton_subset_iff.mpr hx)]
          simp
    _ = (1 / 4 : ℝ) * B.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_prob_card_sq (B : Finset ℕ) :
    ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) ^ 2) =
      (1 / 16 : ℝ) * (B.card : ℝ) ^ 2 + (3 / 16 : ℝ) * B.card := by
  classical
  have h1 : ∀ A ∈ B.powerset, ((A.card : ℝ) ^ 2) =
      ∑ x ∈ B, ∑ y ∈ B, if ({x, y} : Finset ℕ) ⊆ A then (1 : ℝ) else 0 := by
    intro A hA
    have hA' : (A.card : ℝ) = ∑ x ∈ B, if x ∈ A then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp [Finset.mem_powerset.mp hA]
    rw [sq, hA', Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [Finset.insert_subset_iff, hx, hy]
  calc
    ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) ^ 2)
        = ∑ A ∈ B.powerset, ∑ x ∈ B, ∑ y ∈ B,
            if ({x, y} : Finset ℕ) ⊆ A then prob B A else 0 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [h1 A hA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    _ = ∑ x ∈ B, ∑ y ∈ B, ∑ A ∈ B.powerset,
            if ({x, y} : Finset ℕ) ⊆ A then prob B A else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ B, ∑ y ∈ B, (if x = y then (1 / 4 : ℝ) else (1 / 16 : ℝ)) := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          rw [← Finset.sum_filter,
            sum_prob_supset (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)]
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [if_neg hxy, Finset.card_pair hxy]; norm_num
    _ = ∑ x ∈ B, ((1 / 16 : ℝ) * B.card + (3 / 16 : ℝ)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hsplit : ∑ y ∈ B, (if x = y then (1 / 4 : ℝ) else (1 / 16 : ℝ)) =
              ∑ y ∈ B, ((1 / 16 : ℝ) + if x = y then (3 / 16 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> norm_num
          rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_ite_eq, if_pos hx]
          ring
    _ = (1 / 16 : ℝ) * (B.card : ℝ) ^ 2 + (3 / 16 : ℝ) * B.card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

private lemma prob_small_card_le {B : Finset ℕ} (hB : 0 < B.card) :
    ∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card), prob B A ≤ 75 / (B.card : ℝ) := by
  have hvar : ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 =
      (3 / 16 : ℝ) * B.card := by
    have hexp : ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 =
        (∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) ^ 2)) -
        ((B.card : ℝ) / 2) * (∑ A ∈ B.powerset, prob B A * (A.card : ℝ)) +
        ((B.card : ℝ) ^ 2 / 16) * (∑ A ∈ B.powerset, prob B A) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => by ring
    rw [hexp, sum_prob_card_sq, sum_prob_card, sum_prob_powerset]
    ring
  have hlow : ((B.card : ℝ) ^ 2 / 400) *
      (∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card), prob B A) ≤
      ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card),
          ((B.card : ℝ) ^ 2 / 400) * prob B A
          ≤ ∑ A ∈ B.powerset.filter (fun A => 5 * A.card ≤ B.card),
              prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hle : (5 : ℝ) * A.card ≤ B.card := by
              exact_mod_cast (Finset.mem_filter.mp hA).2
            have hdiff : (B.card : ℝ) / 20 ≤ (B.card : ℝ) / 4 - A.card := by linarith
            have hsq : (B.card : ℝ) ^ 2 / 400 ≤ ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
              have h1 : ((B.card : ℝ) / 20) ^ 2 ≤ ((B.card : ℝ) / 4 - A.card) ^ 2 :=
                sq_le_sq' (by linarith) hdiff
              linarith [show ((B.card : ℝ) / 20) ^ 2 = (B.card : ℝ) ^ 2 / 400 by ring,
                show ((B.card : ℝ) / 4 - A.card) ^ 2 = ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 by ring]
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hsq (prob_nonneg B A)
      _ ≤ ∑ A ∈ B.powerset, prob B A * ((A.card : ℝ) - (B.card : ℝ) / 4) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro A _ _
            exact mul_nonneg (prob_nonneg B A) (sq_nonneg _)
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB
  rw [hvar] at hlow
  rw [le_div_iff₀ hBpos]
  nlinarith

/- ## Section 3: Stars-and-bars `L^1`-ball count and exponential bounds -/

private lemma strictMono_eq_of_image_eq {q : ℕ} {f g : Fin q → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have aux : ∀ n : ℕ, ∀ h : n < q, f ⟨n, h⟩ = g ⟨n, h⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hf_mem : f ⟨n, hn⟩ ∈ Finset.univ.image g :=
        himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
      rcases Finset.mem_image.mp hf_mem with ⟨j, _, hj⟩
      have hge1 : n ≤ j.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih j.val hlt j.isLt
        have hlt_f : f j < f ⟨n, hn⟩ := hf hlt
        rw [heq, hj] at hlt_f
        exact lt_irrefl _ hlt_f
      have hg_mem : g ⟨n, hn⟩ ∈ Finset.univ.image f :=
        himg.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
      rcases Finset.mem_image.mp hg_mem with ⟨k, _, hk⟩
      have hge2 : n ≤ k.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih k.val hlt k.isLt
        have hlt_g : g k < g ⟨n, hn⟩ := hg hlt
        rw [← heq, hk] at hlt_g
        exact lt_irrefl _ hlt_g
      have hle1 : g ⟨n, hn⟩ ≤ f ⟨n, hn⟩ := by
        rw [← hj]
        exact hg.monotone hge1
      have hle2 : f ⟨n, hn⟩ ≤ g ⟨n, hn⟩ := by
        rw [← hk]
        exact hf.monotone hge2
      exact le_antisymm hle2 hle1
  funext i
  exact aux i.val i.isLt

private def natBall (q d : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q => Finset.range (d + 1)).filter fun g => ∑ i, g i ≤ d

private lemma card_natBall_le (q d : ℕ) : (natBall q d).card ≤ Nat.choose (d + q) q := by
  classical
  let encode : (Fin q → ℕ) → Finset ℕ := fun g =>
    (Finset.univ : Finset (Fin q)).image fun i =>
      i.val + ∑ j ∈ Finset.univ.filter (· ≤ i), g j
  have hmono : ∀ g : Fin q → ℕ, StrictMono (fun i : Fin q =>
      i.val + ∑ j ∈ Finset.univ.filter (· ≤ i), g j) := by
    intro g i1 i2 hlt
    have hsub : Finset.univ.filter (· ≤ i1) ⊆ Finset.univ.filter (· ≤ i2) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (Finset.mem_filter.mp hj).2 (le_of_lt hlt)⟩
    have hsum : ∑ j ∈ Finset.univ.filter (· ≤ i1), g j ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i2), g j :=
      Finset.sum_le_sum_of_subset hsub
    exact Nat.add_lt_add_of_lt_of_le hlt hsum
  have hcard : (natBall q d).card ≤ ((Finset.range (d + q)).powersetCard q).card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro g hg
      have hgsum : ∑ j : Fin q, g j ≤ d := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        rw [Finset.mem_range]
        have hsum_le : ∑ j ∈ Finset.univ.filter (· ≤ i), g j ≤ d :=
          le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hgsum
        have hi : i.val < q := i.isLt
        omega
      · rw [Finset.card_image_of_injective _ (hmono g).injective, Finset.card_fin]
    · intro g1 _ g2 _ heq
      have hfun := strictMono_eq_of_image_eq (hmono g1) (hmono g2) heq
      have hprefix : ∀ i : Fin q, ∑ j ∈ Finset.univ.filter (· ≤ i), g1 j =
          ∑ j ∈ Finset.univ.filter (· ≤ i), g2 j := by
        intro i
        have := congrFun hfun i
        omega
      funext i
      rcases i with ⟨n, hn⟩
      cases n with
      | zero =>
        have h0 := hprefix ⟨0, hn⟩
        have hfilt : (Finset.univ.filter (· ≤ (⟨0, hn⟩ : Fin q))) = {⟨0, hn⟩} := by
          ext j
          simp [Fin.le_iff_val_le_val, Fin.ext_iff]
        simpa [hfilt] using h0
      | succ k =>
        have hk : k < q := Nat.lt_of_succ_lt hn
        have h1 := hprefix ⟨k + 1, hn⟩
        have h2 := hprefix ⟨k, hk⟩
        have hsplit : (Finset.univ.filter (· ≤ (⟨k + 1, hn⟩ : Fin q))) =
            insert ⟨k + 1, hn⟩ (Finset.univ.filter (· ≤ (⟨k, hk⟩ : Fin q))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_iff_val_le_val, Fin.ext_iff]
          omega
        have hnotmem : (⟨k + 1, hn⟩ : Fin q) ∉ Finset.univ.filter (· ≤ (⟨k, hk⟩ : Fin q)) := by
          simp [Fin.le_iff_val_le_val]
        rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, h2] at h1
        omega
  simpa [Finset.card_powersetCard, Finset.card_range] using hcard

private def intBall (B : Finset ℕ) (d : ℕ) : Finset (B → ℤ) :=
  (Fintype.piFinset fun _ : B => Finset.Icc (-(d : ℤ)) (d : ℤ)).filter
    fun f => ∑ x : B, (f x).natAbs ≤ d

private lemma mem_intBall {B : Finset ℕ} {d : ℕ} {f : B → ℤ} :
    f ∈ intBall B d ↔ ∑ x : B, (f x).natAbs ≤ d := by
  simp only [intBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h x
  have hx : (f x).natAbs ≤ d :=
    le_trans (Finset.single_le_sum (f := fun y : B => (f y).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)) h
  exact ⟨by omega, by omega⟩

private lemma card_intBall_zero (B : Finset ℕ) : (intBall B 0).card ≤ 1 := by
  have hsub : intBall B 0 ⊆ {fun _ => 0} := by
    intro f hf
    rw [Finset.mem_singleton]
    have hsum : ∑ x : B, (f x).natAbs = 0 := Nat.eq_zero_of_le_zero (mem_intBall.mp hf)
    funext x
    have hx : (f x).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) x (Finset.mem_univ x)
    exact Int.natAbs_eq_zero.mp hx
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_intBall_le (B : Finset ℕ) (d : ℕ) :
    (intBall B d).card ≤ 2 ^ (min d B.card) * Nat.choose (d + B.card) d := by
  classical
  let e : B ≃ Fin B.card := B.equivFin
  let toFin : (B → ℤ) → (Fin B.card → ℤ) := fun f i => f (e.symm i)
  let intBallFin : Finset (Fin B.card → ℤ) :=
    (Fintype.piFinset fun _ : Fin B.card => Finset.Icc (-(d : ℤ)) (d : ℤ)).filter
      fun f => ∑ i : Fin B.card, (f i).natAbs ≤ d
  have hcard_eq : (intBall B d).card = intBallFin.card := by
    refine Finset.card_bij (fun f _ => toFin f) ?_ ?_ ?_
    · intro f hf
      have hsum : ∑ x : B, (f x).natAbs ≤ d := mem_intBall.mp hf
      have hsum' : ∑ i : Fin B.card, (toFin f i).natAbs ≤ d := by
        simpa [toFin] using (Fintype.sum_equiv e.symm (fun i => (f (e.symm i)).natAbs)
          (fun x => (f x).natAbs) (fun _ => rfl)).trans_le hsum
      simp only [intBallFin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, hsum'⟩
      have hi : (toFin f i).natAbs ≤ d :=
        le_trans (Finset.single_le_sum (f := fun j : Fin B.card => (toFin f j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum'
      exact ⟨by omega, by omega⟩
    · intro f1 _ f2 _ heq
      funext x
      have := congrFun heq (e x)
      simpa [toFin] using this
    · intro g hg
      refine ⟨fun x => g (e x), ?_, ?_⟩
      · rw [mem_intBall]
        have hsum : ∑ i : Fin B.card, (g i).natAbs ≤ d := (Finset.mem_filter.mp hg).2
        simpa using (Fintype.sum_equiv e (fun x => (g (e x)).natAbs)
          (fun i => (g i).natAbs) (fun _ => rfl)).trans_le hsum
      · funext i
        simp [toFin]
  rw [hcard_eq]
  let absOf : (Fin B.card → ℤ) → (Fin B.card → ℕ) := fun f i => (f i).natAbs
  have hmaps : ∀ f ∈ intBallFin, absOf f ∈ natBall B.card d := by
    intro f hf
    have hsum : ∑ i : Fin B.card, (f i).natAbs ≤ d := (Finset.mem_filter.mp hf).2
    simp only [natBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, absOf]
    refine ⟨fun i => ?_, hsum⟩
    have hi : (f i).natAbs ≤ d :=
      le_trans (Finset.single_le_sum (f := fun j : Fin B.card => (f j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
    omega
  have hfiber : ∀ g ∈ natBall B.card d,
      (intBallFin.filter (fun f => absOf f = g)).card ≤ 2 ^ (min d B.card) := by
    intro g hg
    have hgsum : ∑ i : Fin B.card, g i ≤ d := (Finset.mem_filter.mp hg).2
    let supp := (Finset.univ : Finset (Fin B.card)).filter fun i => g i ≠ 0
    have hsupp_le_q : supp.card ≤ B.card := by
      simpa using Finset.card_le_univ supp
    have hsupp_le_d : supp.card ≤ d := by
      calc
        supp.card = ∑ _i ∈ supp, 1 := by simp
        _ ≤ ∑ i ∈ supp, g i := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin B.card, g i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ d := hgsum
    have hsupp_le : supp.card ≤ min d B.card := le_min hsupp_le_d hsupp_le_q
    let signs : (Fin B.card → ℤ) → (supp → Bool) := fun f i => decide (f i.1 < 0)
    have hinj : Set.InjOn signs (intBallFin.filter (fun f => absOf f = g)) := by
      intro f1 hf1 f2 hf2 heq
      have hg1 : absOf f1 = g := (Finset.mem_filter.mp hf1).2
      have hg2 : absOf f2 = g := (Finset.mem_filter.mp hf2).2
      funext i
      have hna : (f1 i).natAbs = (f2 i).natAbs := by
        change absOf f1 i = absOf f2 i; rw [hg1, hg2]
      by_cases h0 : g i = 0
      · have h1 : (f1 i).natAbs = 0 := by change absOf f1 i = 0; rw [hg1, h0]
        have h2 : (f2 i).natAbs = 0 := by change absOf f2 i = 0; rw [hg2, h0]
        rw [Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2]
      · have hi : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        have hs : decide (f1 i < 0) = decide (f2 i < 0) := congrFun heq ⟨i, hi⟩
        have hlt : f1 i < 0 ↔ f2 i < 0 := by simpa using hs
        rcases Int.natAbs_eq_natAbs_iff.mp hna with hpos | hneg
        · exact hpos
        · have hne : f1 i ≠ 0 := by
            intro hz
            have : g i = 0 := by rw [← hg1]; simp [absOf, hz]
            exact h0 this
          omega
    have hle1 : (intBallFin.filter (fun f => absOf f = g)).card ≤
        (Finset.univ : Finset (supp → Bool)).card :=
      Finset.card_le_card_of_injOn signs (fun _ _ => Finset.mem_univ _) hinj
    have hcard_bool : (Finset.univ : Finset (supp → Bool)).card = 2 ^ supp.card := by
      simp
    rw [hcard_bool] at hle1
    exact hle1.trans (Nat.pow_le_pow_right (by norm_num) hsupp_le)
  calc
    intBallFin.card
        = ∑ g ∈ natBall B.card d, (intBallFin.filter (fun f => absOf f = g)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext f
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hf => ⟨absOf f, hmaps f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
          · intro g1 _ g2 _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro f hf1 hf2
            exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
    _ ≤ ∑ _g ∈ natBall B.card d, 2 ^ (min d B.card) := Finset.sum_le_sum hfiber
    _ = (natBall B.card d).card * 2 ^ (min d B.card) := by simp
    _ ≤ Nat.choose (d + B.card) B.card * 2 ^ (min d B.card) :=
          Nat.mul_le_mul_right _ (card_natBall_le B.card d)
    _ = 2 ^ (min d B.card) * Nat.choose (d + B.card) d := by
          rw [mul_comm, Nat.choose_symm_add]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma two_pow_mul_choose_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((2 ^ a * Nat.choose (a + b) a : ℕ) : ℝ) ≤ (12 * (b : ℝ) / (a : ℝ)) ^ a := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (lt_of_lt_of_le ha hab)
  have hab_r : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  let x : ℝ := (a : ℝ) / b
  have hx_pos : 0 < x := div_pos ha_pos hb_pos
  have hx_le : x ≤ 1 := (div_le_one hb_pos).mpr hab_r
  have hbinom : (Nat.choose (a + b) a : ℝ) * x ^ a ≤ (1 + x) ^ (a + b) := by
    have hsum := add_pow x 1 (a + b)
    have hterm : x ^ a * 1 ^ (a + b - a) * (Nat.choose (a + b) a : ℝ) ≤
        ∑ m ∈ Finset.range (a + b + 1), x ^ m * 1 ^ (a + b - m) * (Nat.choose (a + b) m : ℝ) := by
      refine Finset.single_le_sum
        (f := fun m => x ^ m * 1 ^ (a + b - m) * (Nat.choose (a + b) m : ℝ))
        (fun m _ => by positivity) ?_
      rw [Finset.mem_range]; omega
    rw [one_pow, mul_one, mul_comm] at hterm
    simpa [add_comm, hsum] using hterm
  have h1 : (1 + x) ^ a ≤ 2 ^ a :=
    pow_le_pow_left₀ (by positivity) (by linarith) a
  have h2 : (1 + x) ^ b ≤ 3 ^ a := by
    calc
      (1 + x) ^ b ≤ (Real.exp x) ^ b := by
        refine pow_le_pow_left₀ (by positivity) ?_ b
        linarith [Real.add_one_le_exp x]
      _ = Real.exp ((b : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (a : ℝ) := by
        congr 1; simp [x, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
      _ = (Real.exp 1) ^ a := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ a := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three a
  have h3 : (1 + x) ^ (a + b) ≤ 6 ^ a := by
    rw [pow_add]
    calc
      (1 + x) ^ a * (1 + x) ^ b ≤ 2 ^ a * 3 ^ a :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 6 ^ a := by rw [← mul_pow]; norm_num
  have hchoose : (Nat.choose (a + b) a : ℝ) ≤ (6 * (b : ℝ) / (a : ℝ)) ^ a := by
    have hmul : (Nat.choose (a + b) a : ℝ) * x ^ a ≤ 6 ^ a := hbinom.trans h3
    have hx_inv : x⁻¹ = (b : ℝ) / (a : ℝ) := inv_div (a : ℝ) (b : ℝ)
    calc
      (Nat.choose (a + b) a : ℝ)
          = (Nat.choose (a + b) a : ℝ) * x ^ a * (x⁻¹) ^ a := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hx_pos), one_pow, mul_one]
      _ ≤ 6 ^ a * (x⁻¹) ^ a := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (6 * (b : ℝ) / (a : ℝ)) ^ a := by
            rw [hx_inv, ← mul_pow, mul_div_assoc]
  push_cast
  calc
    (2 : ℝ) ^ a * (Nat.choose (a + b) a : ℝ)
        ≤ (2 : ℝ) ^ a * (6 * (b : ℝ) / (a : ℝ)) ^ a :=
          mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ = (12 * (b : ℝ) / (a : ℝ)) ^ a := by
          rw [← mul_pow]; congr 1; ring

private lemma twenty_four_sq_le_exp {t : ℝ} (ht : 0 < t) :
    24 * t ^ 2 ≤ Real.exp (12 * Real.sqrt t) := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1 : 3 * Real.sqrt t ≤ Real.exp (3 * Real.sqrt t) := by
    linarith [Real.add_one_le_exp (3 * Real.sqrt t)]
  have h4 : (3 * Real.sqrt t) ^ 4 ≤ (Real.exp (3 * Real.sqrt t)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have hpow : (Real.exp (3 * Real.sqrt t)) ^ 4 = Real.exp (12 * Real.sqrt t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hval : (3 * Real.sqrt t) ^ 4 = 81 * t ^ 2 := by
    have : (Real.sqrt t) ^ 4 = t ^ 2 := by
      calc
        (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 := by ring
        _ = t ^ 2 := by rw [hsq]
    calc
      (3 * Real.sqrt t) ^ 4 = 81 * (Real.sqrt t) ^ 4 := by ring
      _ = 81 * t ^ 2 := by rw [this]
  rw [hval, hpow] at h4
  nlinarith [sq_nonneg t]

private lemma card_intBall_factor_gt {q_j q_k gap : ℕ}
    (hqj : RConst ≤ q_j) (hgap : 1 ≤ gap) (hratio : RConst ^ gap * q_j ≤ q_k)
    (N : ℕ)
    (hN : N ≤ 2 ^ (min (q_j ^ 2 / q_k) q_k) *
      Nat.choose (q_j ^ 2 / q_k + q_k) (q_j ^ 2 / q_k))
    (hN0 : q_j ^ 2 / q_k = 0 → N ≤ 1) :
    (N : ℝ) ≤ Real.exp (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
  set d := q_j ^ 2 / q_k
  have hqj_pos : (0 : ℝ) < q_j := by positivity
  have hS_pos : (0 : ℝ) < (SBase : ℝ) ^ gap := by positivity
  by_cases hd0 : d = 0
  · have h1 : (N : ℝ) ≤ 1 := by exact_mod_cast hN0 hd0
    exact h1.trans (Real.one_le_exp (by positivity))
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hR_le : RConst ≤ RConst ^ gap :=
      le_trans (by simp) (Nat.pow_le_pow_right (by norm_num) hgap)
    have hqk_gt_qj : q_j < q_k := by
      have : RConst * q_j ≤ q_k := le_trans (Nat.mul_le_mul_right q_j hR_le) hratio
      dsimp only [RConst] at this hqj
      omega
    have hqk_pos : (0 : ℝ) < q_k := Nat.cast_pos.mpr (by dsimp only [RConst] at hqj; omega)
    have hd_le_qk : d ≤ q_k := by
      have h1 : d ≤ q_j := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        nlinarith
      exact h1.trans (le_of_lt hqk_gt_qj)
    have hN_le : (N : ℝ) ≤ (12 * (q_k : ℝ) / (d : ℝ)) ^ d := by
      have h1 : N ≤ 2 ^ d * Nat.choose (d + q_k) d := by
        rwa [min_eq_left hd_le_qk] at hN
      have h1r : (N : ℝ) ≤ ((2 ^ d * Nat.choose (d + q_k) d : ℕ) : ℝ) := Nat.cast_le.mpr h1
      exact h1r.trans (two_pow_mul_choose_le hd_pos hd_le_qk)
    let t : ℝ := (q_k : ℝ) / (q_j : ℝ)
    have ht_pos : 0 < t := div_pos hqk_pos hqj_pos
    have h2d_gt : (q_j : ℝ) ^ 2 / (q_k : ℝ) ≤ 2 * (d : ℝ) := by
      have hlt : q_j ^ 2 < (d + 1) * q_k := by
        simpa [d, add_mul, one_mul] using Nat.lt_div_mul_add (a := q_j ^ 2) (b := q_k) (by omega)
      have hle2 : q_j ^ 2 ≤ 2 * d * q_k := by nlinarith
      rw [div_le_iff₀ hqk_pos]
      have hcast : ((q_j ^ 2 : ℕ) : ℝ) ≤ ((2 * d * q_k : ℕ) : ℝ) := Nat.cast_le.mpr hle2
      push_cast at hcast
      linarith
    have hbase : 12 * (q_k : ℝ) / (d : ℝ) ≤ 24 * t ^ 2 := by
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      rw [div_le_iff₀ hd_rpos]
      have hmul : (q_j : ℝ) ^ 2 / (q_k : ℝ) * (12 * t ^ 2) ≤ (2 * (d : ℝ)) * (12 * t ^ 2) :=
        mul_le_mul_of_nonneg_right h2d_gt (by positivity)
      have hsimp : (q_j : ℝ) ^ 2 / (q_k : ℝ) * (12 * t ^ 2) = 12 * (q_k : ℝ) := by
        dsimp [t]; field_simp
      linarith
    have hd_rle : (d : ℝ) ≤ (q_j : ℝ) / t := by
      have h1 : d * q_k ≤ q_j ^ 2 := Nat.div_mul_le_self (q_j ^ 2) q_k
      have h1r : (d : ℝ) * q_k ≤ (q_j : ℝ) ^ 2 := by exact_mod_cast h1
      dsimp [t]
      rw [div_div_eq_mul_div, le_div_iff₀ hqk_pos]
      nlinarith
    have ht_ge : ((SBase : ℝ) ^ gap) ^ 2 ≤ t := by
      have hRS : (RConst : ℝ) = (SBase : ℝ) ^ 2 := by norm_num
      have hrat_r : (RConst : ℝ) ^ gap * q_j ≤ q_k := by exact_mod_cast hratio
      rw [hRS, ← pow_mul, mul_comm 2 gap, pow_mul] at hrat_r
      dsimp [t]
      rwa [le_div_iff₀ hqj_pos]
    have hsqrt_ge : (SBase : ℝ) ^ gap ≤ Real.sqrt t := by
      have := Real.sqrt_le_sqrt ht_ge
      rwa [Real.sqrt_sq (by positivity)] at this
    calc
      (N : ℝ) ≤ (12 * (q_k : ℝ) / (d : ℝ)) ^ d := hN_le
      _ ≤ (24 * t ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ ≤ (Real.exp (12 * Real.sqrt t)) ^ d :=
            pow_le_pow_left₀ (by positivity) (twenty_four_sq_le_exp ht_pos) d
      _ = Real.exp ((d : ℝ) * (12 * Real.sqrt t)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
            apply Real.exp_le_exp.mpr
            have hstep1 : (d : ℝ) * (12 * Real.sqrt t) ≤ ((q_j : ℝ) / t) * (12 * Real.sqrt t) :=
              mul_le_mul_of_nonneg_right hd_rle (by positivity)
            have hstep2 : ((q_j : ℝ) / t) * (12 * Real.sqrt t) = 12 * (q_j : ℝ) / Real.sqrt t := by
              have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
              have hs_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
              field_simp
              nlinarith [hsq]
            have hstep3 : 12 * (q_j : ℝ) / Real.sqrt t ≤ 12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap) :=
              div_le_div_of_nonneg_left (by positivity) hS_pos hsqrt_ge
            linarith

private lemma card_intBall_factor_lt {q_j q_k gap : ℕ}
    (hqk : RConst ≤ q_k) (hgap : 1 ≤ gap) (hratio : RConst ^ gap * q_k ≤ q_j)
    (N : ℕ)
    (hN : N ≤ 2 ^ (min (q_j ^ 2 / q_k) q_k) *
      Nat.choose (q_j ^ 2 / q_k + q_k) (q_j ^ 2 / q_k)) :
    (N : ℝ) ≤ Real.exp (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
  set d := q_j ^ 2 / q_k
  have hqk_pos : (0 : ℝ) < q_k := by positivity
  have hS_pos : (0 : ℝ) < (SBase : ℝ) ^ gap := by positivity
  have hR_le : RConst ≤ RConst ^ gap :=
    le_trans (by simp) (Nat.pow_le_pow_right (by norm_num) hgap)
  have hqj_ge : RConst * q_k ≤ q_j := le_trans (Nat.mul_le_mul_right q_k hR_le) hratio
  have hqj_pos : (0 : ℝ) < q_j := by
    have : 0 < q_j := by dsimp only [RConst] at hqk hqj_ge; omega
    exact Nat.cast_pos.mpr this
  have hqk_le_d : q_k ≤ d := by
    rw [Nat.le_div_iff_mul_le (by dsimp only [RConst] at hqk; omega)]
    nlinarith
  have hN_le : (N : ℝ) ≤ (12 * (d : ℝ) / (q_k : ℝ)) ^ q_k := by
    have h1 : (N : ℝ) ≤ ((2 ^ q_k * Nat.choose (q_k + d) q_k : ℕ) : ℝ) := by
      have hmin : min d q_k = q_k := min_eq_right hqk_le_d
      rw [hmin, Nat.choose_symm_add, add_comm d q_k] at hN
      exact_mod_cast hN
    exact h1.trans (two_pow_mul_choose_le (by dsimp only [RConst] at hqk; omega) hqk_le_d)
  let t : ℝ := (q_j : ℝ) / (q_k : ℝ)
  have ht_pos : 0 < t := div_pos hqj_pos hqk_pos
  have hd_rle : (d : ℝ) ≤ (q_j : ℝ) ^ 2 / (q_k : ℝ) := by
    have h1 : d * q_k ≤ q_j ^ 2 := Nat.div_mul_le_self (q_j ^ 2) q_k
    have h1r : (d : ℝ) * q_k ≤ (q_j : ℝ) ^ 2 := by exact_mod_cast h1
    rwa [le_div_iff₀ hqk_pos]
  have hbase : 12 * (d : ℝ) / (q_k : ℝ) ≤ 24 * t ^ 2 := by
    have h1 : 12 * (d : ℝ) / (q_k : ℝ) ≤ 12 * ((q_j : ℝ) ^ 2 / (q_k : ℝ)) / (q_k : ℝ) := by
      gcongr
    have h2 : 12 * ((q_j : ℝ) ^ 2 / (q_k : ℝ)) / (q_k : ℝ) = 12 * t ^ 2 := by
      dsimp [t]; field_simp
    nlinarith [sq_nonneg t]
  have ht_ge : ((SBase : ℝ) ^ gap) ^ 2 ≤ t := by
    have hRS : (RConst : ℝ) = (SBase : ℝ) ^ 2 := by norm_num
    have hrat_r : (RConst : ℝ) ^ gap * q_k ≤ q_j := by exact_mod_cast hratio
    rw [hRS, ← pow_mul, mul_comm 2 gap, pow_mul] at hrat_r
    dsimp [t]
    rwa [le_div_iff₀ hqk_pos]
  have hsqrt_ge : (SBase : ℝ) ^ gap ≤ Real.sqrt t := by
    have := Real.sqrt_le_sqrt ht_ge
    rwa [Real.sqrt_sq (by positivity)] at this
  calc
    (N : ℝ) ≤ (12 * (d : ℝ) / (q_k : ℝ)) ^ q_k := hN_le
    _ ≤ (24 * t ^ 2) ^ q_k := pow_le_pow_left₀ (by positivity) hbase q_k
    _ ≤ (Real.exp (12 * Real.sqrt t)) ^ q_k :=
          pow_le_pow_left₀ (by positivity) (twenty_four_sq_le_exp ht_pos) q_k
    _ = Real.exp ((q_k : ℝ) * (12 * Real.sqrt t)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (12 * (q_j : ℝ) / ((SBase : ℝ) ^ gap)) := by
          apply Real.exp_le_exp.mpr
          have hstep1 : (q_k : ℝ) * (12 * Real.sqrt t) = 12 * (q_j : ℝ) / Real.sqrt t := by
            have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
            have hs_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
            dsimp [t] at hsq ⊢
            field_simp
            rw [hsq]
            field_simp
          rw [hstep1]
          exact div_le_div_of_nonneg_left (by positivity) hS_pos hsqrt_ge

private lemma geom_tail_le (n : ℕ) :
    ∑ r ∈ Finset.range n, ((SBase : ℝ) ^ (r + 1))⁻¹ ≤ (1 / 1000 : ℝ) := by
  have h1 : ∑ r ∈ Finset.range n, ((SBase : ℝ) ^ (r + 1))⁻¹ =
      (SBase : ℝ)⁻¹ * ∑ r ∈ Finset.range n, ((SBase : ℝ)⁻¹) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_succ', mul_inv, inv_pow]
  rw [h1, geom_sum_eq (by norm_num)]
  have hpow : (0 : ℝ) ≤ ((SBase : ℝ)⁻¹) ^ n := by positivity
  have hden : (SBase : ℝ)⁻¹ - 1 = -(1999 / 2000 : ℝ) := by norm_num
  have hbound : (((SBase : ℝ)⁻¹) ^ n - 1) / ((SBase : ℝ)⁻¹ - 1) ≤ (2000 / 1999 : ℝ) := by
    rw [hden, div_neg, neg_le_iff_add_nonneg]
    have : (((SBase : ℝ)⁻¹) ^ n - 1) / (1999 / 2000 : ℝ) + (2000 / 1999 : ℝ) =
        (((SBase : ℝ)⁻¹) ^ n) / (1999 / 2000 : ℝ) := by ring
    linarith [div_nonneg hpow (by norm_num : (0 : ℝ) ≤ 1999 / 2000)]
  calc
    (SBase : ℝ)⁻¹ * ((((SBase : ℝ)⁻¹) ^ n - 1) / ((SBase : ℝ)⁻¹ - 1))
        ≤ (SBase : ℝ)⁻¹ * (2000 / 1999 : ℝ) :=
          mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ (1 / 1000 : ℝ) := by norm_num

private lemma prod_card_intBall_le {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card)
    (j : Fin m) :
    (∏ k : {k : Fin m // k ≠ j},
        ((intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card : ℝ)) ≤
      Real.exp (((Λ j).card : ℝ) / 40) := by
  classical
  let f : {k : Fin m // k ≠ j} → ℝ := fun k =>
    if j < k.1 then 12 * ((Λ j).card : ℝ) / ((SBase : ℝ) ^ (k.1.val - j.val))
    else 12 * ((Λ j).card : ℝ) / ((SBase : ℝ) ^ (j.val - k.1.val))
  have hfac : ∀ k : {k : Fin m // k ≠ j},
      ((intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card : ℝ) ≤ Real.exp (f k) := by
    intro k
    by_cases hjk : j < k.1
    · simp only [f, if_pos hjk]
      exact card_intBall_factor_gt (hcard j) (Nat.sub_pos_of_lt hjk) (hratio j k.1 hjk)
        (intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card
        (card_intBall_le (Λ k.1) _)
        (fun hd0 => by rw [hd0]; exact card_intBall_zero (Λ k.1))
    · have hkj : k.1 < j := lt_of_le_of_ne (le_of_not_gt hjk) k.2
      simp only [f, if_neg hjk]
      exact card_intBall_factor_lt (hcard k.1) (Nat.sub_pos_of_lt hkj) (hratio k.1 j hkj)
        (intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card
        (card_intBall_le (Λ k.1) _)
  calc
    ∏ k : {k : Fin m // k ≠ j},
        ((intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)).card : ℝ)
        ≤ ∏ k : {k : Fin m // k ≠ j}, Real.exp (f k) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun k _ => hfac k)
    _ = Real.exp (∑ k : {k : Fin m // k ≠ j}, f k) := by rw [Real.exp_sum]
    _ ≤ Real.exp (((Λ j).card : ℝ) / 40) := by
          apply Real.exp_le_exp.mpr
          let hiSet := (Finset.univ : Finset {k : Fin m // k ≠ j}).filter fun k => j < k.1
          let loSet := (Finset.univ : Finset {k : Fin m // k ≠ j}).filter fun k => ¬ j < k.1
          have hsum_split : ∑ k : {k : Fin m // k ≠ j}, f k =
              (12 * ((Λ j).card : ℝ)) *
                ((∑ k ∈ hiSet, ((SBase : ℝ) ^ (k.1.val - j.val))⁻¹) +
                 (∑ k ∈ loSet, ((SBase : ℝ) ^ (j.val - k.1.val))⁻¹)) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun k : {k : Fin m // k ≠ j} => j < k.1), mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k hk => by
                simp only [f, if_pos (Finset.mem_filter.mp hk).2, div_eq_mul_inv]
            · refine Finset.sum_congr rfl fun k hk => by
                simp only [f, if_neg (Finset.mem_filter.mp hk).2, div_eq_mul_inv]
          have hhi : ∑ k ∈ hiSet, ((SBase : ℝ) ^ (k.1.val - j.val))⁻¹ ≤ (1 / 1000 : ℝ) := by
            let g : {k : Fin m // k ≠ j} → ℕ := fun k => k.1.val - j.val - 1
            have hinj : Set.InjOn g hiSet := by
              intro k1 hk1 k2 hk2 heq
              have h1 : j.val < k1.1.val := (Finset.mem_filter.mp hk1).2
              have h2 : j.val < k2.1.val := (Finset.mem_filter.mp hk2).2
              have hv : k1.1.val = k2.1.val := by dsimp [g] at heq; omega
              exact Subtype.ext (Fin.ext hv)
            have hsub : hiSet.image g ⊆ Finset.range m := by
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
              have hlt : k.1.val < m := k.1.isLt
              rw [Finset.mem_range]; dsimp [g]; omega
            calc
              ∑ k ∈ hiSet, ((SBase : ℝ) ^ (k.1.val - j.val))⁻¹
                  = ∑ k ∈ hiSet, ((SBase : ℝ) ^ (g k + 1))⁻¹ := by
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have hlt : j.val < k.1.val := (Finset.mem_filter.mp hk).2
                    have heq : g k + 1 = k.1.val - j.val := by dsimp [g]; omega
                    rw [heq]
              _ = ∑ r ∈ hiSet.image g, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    (Finset.sum_image (f := fun r => ((SBase : ℝ) ^ (r + 1))⁻¹) hinj).symm
              _ ≤ ∑ r ∈ Finset.range m, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ ≤ (1 / 1000 : ℝ) := geom_tail_le m
          have hlo : ∑ k ∈ loSet, ((SBase : ℝ) ^ (j.val - k.1.val))⁻¹ ≤ (1 / 1000 : ℝ) := by
            let g : {k : Fin m // k ≠ j} → ℕ := fun k => j.val - k.1.val - 1
            have hlt_lo : ∀ k ∈ loSet, k.1.val < j.val := by
              intro k hk
              have hnot : ¬ j < k.1 := (Finset.mem_filter.mp hk).2
              exact lt_of_le_of_ne (le_of_not_gt hnot) (Fin.val_ne_of_ne k.2)
            have hinj : Set.InjOn g loSet := by
              intro k1 hk1 k2 hk2 heq
              have h1 := hlt_lo k1 hk1
              have h2 := hlt_lo k2 hk2
              have hv : k1.1.val = k2.1.val := by dsimp [g] at heq; omega
              exact Subtype.ext (Fin.ext hv)
            have hsub : loSet.image g ⊆ Finset.range m := by
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
              have hlt : j.val < m := j.isLt
              rw [Finset.mem_range]; dsimp [g]; omega
            calc
              ∑ k ∈ loSet, ((SBase : ℝ) ^ (j.val - k.1.val))⁻¹
                  = ∑ k ∈ loSet, ((SBase : ℝ) ^ (g k + 1))⁻¹ := by
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have hlt := hlt_lo k hk
                    have heq : g k + 1 = j.val - k.1.val := by dsimp [g]; omega
                    rw [heq]
              _ = ∑ r ∈ loSet.image g, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    (Finset.sum_image (f := fun r => ((SBase : ℝ) ^ (r + 1))⁻¹) hinj).symm
              _ ≤ ∑ r ∈ Finset.range m, ((SBase : ℝ) ^ (r + 1))⁻¹ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ ≤ (1 / 1000 : ℝ) := geom_tail_le m
          rw [hsum_split]
          have hq_nonneg : (0 : ℝ) ≤ (Λ j).card := Nat.cast_nonneg _
          nlinarith

/- ## Section 4: Probabilistic existence of good subsets `A_j ⊆ Λ_j` -/

private def rhoSpace {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m) :
    Finset ((k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) :=
  Fintype.piFinset fun k => intBall (Λ k.1) ((Λ j).card ^ 2 / (Λ k.1).card)

private def rhoSum {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m)
    (ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) : ℤ :=
  ∑ k : {k : Fin m // k ≠ j}, ∑ x : Λ k.1, ρ k x * (x.1 : ℤ)

private def badPairs {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m) (A : Finset ℕ)
    (ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) : Finset (Finset ℕ × Finset ℕ) :=
  (signedPairs A).filter fun pm => (Λ j).card / 10 ≤ pairHeight pm ∧ pairSum pm + rhoSum Λ j ρ = 0

private def badCount {m : ℕ} (Λ : Fin m → Finset ℕ) (j : Fin m) (A : Finset ℕ) : ℕ :=
  ∑ ρ ∈ rhoSpace Λ j, (badPairs Λ j A ρ).card

private lemma inv_two_le_exp_neg_half : (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
    have he : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [he]
    linarith [exp_one_le_three]
  have hle : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hle

private lemma exp_neg_two_lt_quarter : Real.exp (-2 : ℝ) < (1 / 4 : ℝ) := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he]
    nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
  linarith

private lemma exp_badCount_lt_quarter {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hdiss : ∀ i, Set.IsDissociated (↑(Λ i) : Set ℕ))
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card)
    (j : Fin m) :
    ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ) < (1 / 4 : ℝ) := by
  classical
  have hterm : ∀ ρ ∈ rhoSpace Λ j,
      ∑ A ∈ (Λ j).powerset, prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ) ≤
        ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) := by
    intro ρ _
    set Φ := (signedPairs (Λ j)).filter fun pm =>
      (Λ j).card / 10 ≤ pairHeight pm ∧ pairSum pm + rhoSum Λ j ρ = 0
    have hcard_eq : ∀ A ∈ (Λ j).powerset,
        ((badPairs Λ j A ρ).card : ℝ) =
          ∑ pm ∈ Φ, if pairSupp pm ⊆ A then (1 : ℝ) else 0 := by
      intro A hA
      have hAsub : A ⊆ Λ j := Finset.mem_powerset.mp hA
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext pm
      simp only [badPairs, Φ, pairSupp, Finset.mem_filter, mem_signedPairs, Finset.union_subset_iff]
      constructor
      · rintro ⟨⟨h1, h2, hd⟩, hlen, hsum⟩
        exact ⟨⟨⟨h1.trans hAsub, h2.trans hAsub, hd⟩, hlen, hsum⟩, h1, h2⟩
      · rintro ⟨⟨⟨_, _, hd⟩, hlen, hsum⟩, h1, h2⟩
        exact ⟨⟨h1, h2, hd⟩, hlen, hsum⟩
    calc
      ∑ A ∈ (Λ j).powerset, prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ)
          = ∑ A ∈ (Λ j).powerset, ∑ pm ∈ Φ,
              if pairSupp pm ⊆ A then prob (Λ j) A else 0 := by
            refine Finset.sum_congr rfl fun A hA => ?_
            rw [hcard_eq A hA, Finset.mul_sum]
            refine Finset.sum_congr rfl fun pm _ => by split_ifs <;> simp
      _ = ∑ pm ∈ Φ, ∑ A ∈ (Λ j).powerset,
              if pairSupp pm ⊆ A then prob (Λ j) A else 0 := Finset.sum_comm
      _ = ∑ pm ∈ Φ, (1 / 4 : ℝ) ^ pairHeight pm := by
            refine Finset.sum_congr rfl fun pm hpm => ?_
            have hpm_mem := (Finset.mem_filter.mp hpm).1
            rcases mem_signedPairs.mp hpm_mem with ⟨h1, h2, hd⟩
            rw [← Finset.sum_filter, sum_prob_supset (T := pairSupp pm) (Finset.union_subset h1 h2),
              pairSupp_card hd]
      _ ≤ ∑ pm ∈ Φ, ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((2 : ℝ)⁻¹) ^ pairHeight pm := by
            refine Finset.sum_le_sum fun pm hpm => ?_
            have hlen : (Λ j).card / 10 ≤ pairHeight pm := (Finset.mem_filter.mp hpm).2.1
            have h4 : (1 / 4 : ℝ) ^ pairHeight pm =
                ((2 : ℝ)⁻¹) ^ pairHeight pm * ((2 : ℝ)⁻¹) ^ pairHeight pm := by
              rw [← mul_pow]; norm_num
            rw [h4]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
      _ = ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ∑ pm ∈ Φ, ((2 : ℝ)⁻¹) ^ pairHeight pm := by
            rw [Finset.mul_sum]
      _ ≤ ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) *
            ∑ pm ∈ (signedPairs (Λ j)).filter (fun pm => pairSum pm = -rhoSum Λ j ρ),
              ((2 : ℝ)⁻¹) ^ pairHeight pm := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro pm hpm
            rcases Finset.mem_filter.mp hpm with ⟨h1, _, hsum⟩
            exact Finset.mem_filter.mpr ⟨h1, by omega⟩
      _ ≤ ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * 1 :=
            mul_le_mul_of_nonneg_left (kraft_dissociated (hdiss j) (-rhoSum Λ j ρ)) (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) := mul_one _
  have hsum_rho : ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ) ≤
      ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((rhoSpace Λ j).card : ℝ) := by
    calc
      ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)
          = ∑ A ∈ (Λ j).powerset, ∑ ρ ∈ rhoSpace Λ j,
              prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            simp only [badCount, Nat.cast_sum, Finset.mul_sum]
      _ = ∑ ρ ∈ rhoSpace Λ j, ∑ A ∈ (Λ j).powerset,
              prob (Λ j) A * ((badPairs Λ j A ρ).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _ρ ∈ rhoSpace Λ j, ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) := Finset.sum_le_sum hterm
      _ = ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((rhoSpace Λ j).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_rho : ((rhoSpace Λ j).card : ℝ) ≤ Real.exp (((Λ j).card : ℝ) / 40) := by
    rw [rhoSpace, Fintype.card_piFinset, Nat.cast_prod]
    exact prod_card_intBall_le Λ hcard hratio j
  have hpow_le : ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) ≤
      Real.exp (-(((Λ j).card / 10 : ℕ) : ℝ) / 2) := by
    calc
      ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10)
          ≤ (Real.exp (-(1 / 2 : ℝ))) ^ ((Λ j).card / 10) :=
            pow_le_pow_left₀ (by norm_num) inv_two_le_exp_neg_half _
      _ = Real.exp ((((Λ j).card / 10 : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (-(((Λ j).card / 10 : ℕ) : ℝ) / 2) := by congr 1; ring
  have hexp_le : -(((Λ j).card / 10 : ℕ) : ℝ) / 2 + ((Λ j).card : ℝ) / 40 ≤ -2 := by
    have hq : RConst ≤ (Λ j).card := hcard j
    have hdiv : (Λ j).card ≤ 10 * ((Λ j).card / 10) + 9 := by omega
    have hdiv_r : ((Λ j).card : ℝ) ≤ 10 * (((Λ j).card / 10 : ℕ) : ℝ) + 9 := by
      exact_mod_cast hdiv
    have hq_r : (4000000 : ℝ) ≤ ((Λ j).card : ℝ) := by exact_mod_cast hq
    linarith
  calc
    ∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)
        ≤ ((2 : ℝ)⁻¹) ^ ((Λ j).card / 10) * ((rhoSpace Λ j).card : ℝ) := hsum_rho
    _ ≤ Real.exp (-(((Λ j).card / 10 : ℕ) : ℝ) / 2) * Real.exp (((Λ j).card : ℝ) / 40) :=
          mul_le_mul hpow_le hcard_rho (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(((Λ j).card / 10 : ℕ) : ℝ) / 2 + ((Λ j).card : ℝ) / 40) := by
          rw [← Real.exp_add]
    _ ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr hexp_le
    _ < (1 / 4 : ℝ) := exp_neg_two_lt_quarter

private lemma exists_good_subset {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hdiss : ∀ i, Set.IsDissociated (↑(Λ i) : Set ℕ))
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card)
    (j : Fin m) :
    ∃ A ⊆ Λ j, (Λ j).card < 5 * A.card ∧ badCount Λ j A = 0 := by
  by_contra hnone
  push Not at hnone
  have hpoint : ∀ A ∈ (Λ j).powerset,
      prob (Λ j) A ≤
        (if 5 * A.card ≤ (Λ j).card then prob (Λ j) A else 0) +
        prob (Λ j) A * (badCount Λ j A : ℝ) := by
    intro A hA
    have hAsub : A ⊆ Λ j := Finset.mem_powerset.mp hA
    by_cases hsmall : 5 * A.card ≤ (Λ j).card
    · rw [if_pos hsmall]
      have hnn : 0 ≤ prob (Λ j) A * (badCount Λ j A : ℝ) :=
        mul_nonneg (prob_nonneg _ _) (Nat.cast_nonneg _)
      linarith
    · rw [if_neg hsmall, zero_add]
      have hlt : (Λ j).card < 5 * A.card := lt_of_not_ge hsmall
      have hbc : 1 ≤ badCount Λ j A := Nat.pos_of_ne_zero (hnone A hAsub hlt)
      have hbc_r : (1 : ℝ) ≤ (badCount Λ j A : ℝ) := by exact_mod_cast hbc
      nlinarith [prob_nonneg (Λ j) A]
  have hsum : (1 : ℝ) ≤
      (∑ A ∈ (Λ j).powerset.filter (fun A => 5 * A.card ≤ (Λ j).card), prob (Λ j) A) +
      (∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)) := by
    calc
      (1 : ℝ) = ∑ A ∈ (Λ j).powerset, prob (Λ j) A := (sum_prob_powerset (Λ j)).symm
      _ ≤ ∑ A ∈ (Λ j).powerset,
            ((if 5 * A.card ≤ (Λ j).card then prob (Λ j) A else 0) +
              prob (Λ j) A * (badCount Λ j A : ℝ)) := Finset.sum_le_sum hpoint
      _ = (∑ A ∈ (Λ j).powerset.filter (fun A => 5 * A.card ≤ (Λ j).card), prob (Λ j) A) +
            (∑ A ∈ (Λ j).powerset, prob (Λ j) A * (badCount Λ j A : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_filter]
  have hq : RConst ≤ (Λ j).card := hcard j
  have hsmall_lt : ∑ A ∈ (Λ j).powerset.filter (fun A => 5 * A.card ≤ (Λ j).card), prob (Λ j) A <
      (1 / 4 : ℝ) := by
    have h1 := prob_small_card_le (B := Λ j) (by dsimp only [RConst] at hq; omega)
    have h2 : (75 : ℝ) / ((Λ j).card : ℝ) < (1 / 4 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have hqr : (4000000 : ℝ) ≤ ((Λ j).card : ℝ) := by exact_mod_cast hq
      linarith
    exact lt_of_le_of_lt h1 h2
  have hbad_lt := exp_badCount_lt_quarter Λ hdiss hcard hratio j
  linarith

/- ## Section 5: Stage 3 (Maximal permitted systems and Bourgain's Lemma 2) -/

private def Permitted {m : ℕ} (Λ A : Fin m → Finset ℕ) (j : Fin m)
    (pm : Finset ℕ × Finset ℕ) (ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)) : Prop :=
  pm ∈ signedPairs (A j) ∧
  (∀ k : {k : Fin m // k ≠ j},
    (∑ x : Λ k.1, (ρ k x).natAbs) * (Λ k.1).card ≤ pairHeight pm * (Λ j).card) ∧
  pairSum pm + rhoSum Λ j ρ = 0

private lemma permitted_height_lt {m : ℕ} {Λ A : Fin m → Finset ℕ} {j : Fin m}
    (hAsub : A j ⊆ Λ j) (hcard : ∀ i, RConst ≤ (Λ i).card) (hbad : badCount Λ j (A j) = 0)
    {pm : Finset ℕ × Finset ℕ} {ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ)}
    (hperm : Permitted Λ A j pm ρ) :
    pairHeight pm < (Λ j).card / 10 := by
  rcases hperm with ⟨hpm, hbal, hsum⟩
  have hρ_mem : ρ ∈ rhoSpace Λ j := by
    rw [rhoSpace, Fintype.mem_piFinset]
    intro k
    rw [mem_intBall]
    have hqk_pos : 0 < (Λ k.1).card := lt_of_lt_of_le (by norm_num) (hcard k.1)
    rw [Nat.le_div_iff_mul_le hqk_pos]
    have hht : pairHeight pm ≤ (Λ j).card :=
      (pairHeight_le_card hpm).trans (Finset.card_le_card hAsub)
    calc
      (∑ x : Λ k.1, (ρ k x).natAbs) * (Λ k.1).card
          ≤ pairHeight pm * (Λ j).card := hbal k
      _ ≤ (Λ j).card * (Λ j).card := Nat.mul_le_mul_right _ hht
      _ = (Λ j).card ^ 2 := (sq _).symm
  have hzero : (badPairs Λ j (A j) ρ).card = 0 := by
    have hle := Finset.single_le_sum (f := fun r => (badPairs Λ j (A j) r).card)
      (fun _ _ => Nat.zero_le _) hρ_mem
    have : (badPairs Λ j (A j) ρ).card ≤ 0 := hbad ▸ hle
    exact Nat.eq_zero_of_le_zero this
  by_contra hge
  push Not at hge
  have hmem : pm ∈ badPairs Λ j (A j) ρ :=
    Finset.mem_filter.mpr ⟨hpm, hge, hsum⟩
  have hpos : 0 < (badPairs Λ j (A j) ρ).card := Finset.card_pos.mpr ⟨pm, hmem⟩
  omega

private theorem bourgain_lemma2 {m : ℕ} (Λ : Fin m → Finset ℕ)
    (hdisj : Pairwise fun i k => Disjoint (Λ i) (Λ k))
    (hdiss : ∀ i, Set.IsDissociated (↑(Λ i) : Set ℕ))
    (hcard : ∀ i, RConst ≤ (Λ i).card)
    (hratio : ∀ i k : Fin m, i < k → RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card) :
    ∃ Λ' : Fin m → Finset ℕ,
      (∀ i, Λ' i ⊆ Λ i) ∧
      (∀ i, (Λ i).card ≤ 10 * (Λ' i).card) ∧
      Set.IsDissociated (↑(Finset.univ.biUnion Λ') : Set ℕ) := by
  classical
  have hgood : ∀ j : Fin m, ∃ A ⊆ Λ j, (Λ j).card < 5 * A.card ∧ badCount Λ j A = 0 :=
    fun j => exists_good_subset Λ hdiss hcard hratio j
  choose A hAsub hAcard hAbad using hgood
  have hmax_ex : ∀ j : Fin m,
      ∃ pm : Finset ℕ × Finset ℕ, ∃ ρ : (k : {k : Fin m // k ≠ j}) → (Λ k.1 → ℤ),
        Permitted Λ A j pm ρ ∧
        ∀ pm' ρ', Permitted Λ A j pm' ρ' → pairHeight pm' ≤ pairHeight pm := by
    intro j
    let heights : Finset ℕ := (Finset.range ((Λ j).card / 10)).filter fun h =>
      ∃ pm ρ, Permitted Λ A j pm ρ ∧ pairHeight pm = h
    have h0_mem : 0 ∈ heights := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, (∅, ∅), fun _ _ => 0, ?_, by simp [pairHeight]⟩
      · have := hcard j; dsimp only [RConst] at this; omega
      · refine ⟨by simp [signedPairs], fun k => by simp [pairHeight], ?_⟩
        simp [pairSum, rhoSum]
    have hne : heights.Nonempty := ⟨0, h0_mem⟩
    let hmax := heights.max' hne
    have hmax_mem : hmax ∈ heights := Finset.max'_mem heights hne
    rcases (Finset.mem_filter.mp hmax_mem).2 with ⟨pm, ρ, hperm, hht⟩
    refine ⟨pm, ρ, hperm, fun pm' ρ' hperm' => ?_⟩
    have hlt := permitted_height_lt (hAsub j) hcard (hAbad j) hperm'
    have hmem' : pairHeight pm' ∈ heights :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, pm', ρ', hperm', rfl⟩
    rw [hht]
    exact Finset.le_max' heights _ hmem'
  choose pmMax ρMax hMaxPerm hMaxLe using hmax_ex
  let Λ' : Fin m → Finset ℕ := fun j => A j \ pairSupp (pmMax j)
  refine ⟨Λ', ?_, ?_, ?_⟩
  · intro i
    exact Finset.sdiff_subset.trans (hAsub i)
  · intro i
    have hpm_mem := (hMaxPerm i).1
    rcases mem_signedPairs.mp hpm_mem with ⟨h1, h2, hd⟩
    have hsupp_sub : pairSupp (pmMax i) ⊆ A i := Finset.union_subset h1 h2
    have hlt := permitted_height_lt (hAsub i) hcard (hAbad i) (hMaxPerm i)
    have hcard_sdiff : (Λ' i).card = (A i).card - pairHeight (pmMax i) := by
      dsimp [Λ']
      rw [Finset.card_sdiff_of_subset hsupp_sub, pairSupp_card hd]
    have hAc := hAcard i
    omega
  · intro X hX Y hY hsumXY
    by_contra hne
    let S := Finset.univ.biUnion Λ'
    have hXS : X ⊆ S := fun x hx => Finset.mem_coe.mp (hX hx)
    have hYS : Y ⊆ S := fun y hy => Finset.mem_coe.mp (hY hy)
    let Pall := X \ Y
    let Mall := Y \ X
    have hPM_disj : Disjoint Pall Mall :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hPsub : Pall ⊆ S := Finset.sdiff_subset.trans hXS
    have hMsub : Mall ⊆ S := Finset.sdiff_subset.trans hYS
    have hPM_sum : pairSum (Pall, Mall) = 0 := by
      have hXY_z : (∑ x ∈ X, (x : ℤ)) = ∑ y ∈ Y, (y : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum]
        exact congrArg Nat.cast hsumXY
      have hX_split : (∑ x ∈ X, (x : ℤ)) =
          (∑ x ∈ X \ Y, (x : ℤ)) + (∑ x ∈ X ∩ Y, (x : ℤ)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
      have hY_split : (∑ y ∈ Y, (y : ℤ)) =
          (∑ y ∈ Y \ X, (y : ℤ)) + (∑ y ∈ X ∩ Y, (y : ℤ)) := by
        rw [Finset.inter_comm X Y, ← Finset.sum_union (Finset.disjoint_sdiff_inter Y X),
          Finset.sdiff_union_inter]
      unfold pairSum
      dsimp [Pall, Mall]
      omega
    have hPM_ne : (Pall ∪ Mall).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hempty
      have h1 : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.mp hempty.1
      have h2 : Y ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp hempty.2
      exact hne (Finset.Subset.antisymm h1 h2)
    let Pi : Fin m → Finset ℕ := fun i => Pall ∩ Λ' i
    let Mi : Fin m → Finset ℕ := fun i => Mall ∩ Λ' i
    have hΛ'_disj : Pairwise fun i k => Disjoint (Λ' i) (Λ' k) := by
      intro i k hik
      exact Disjoint.mono (Finset.sdiff_subset.trans (hAsub i))
        (Finset.sdiff_subset.trans (hAsub k)) (hdisj hik)
    have hPall_eq : Pall = Finset.univ.biUnion Pi := by
      ext x
      simp only [Pi, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp (hPsub hx) with ⟨i, _, hi⟩
        exact ⟨i, hx, hi⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hMall_eq : Mall = Finset.univ.biUnion Mi := by
      ext x
      simp only [Mi, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp (hMsub hx) with ⟨i, _, hi⟩
        exact ⟨i, hx, hi⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hPi_pw : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Pi := by
      intro i _ k _ hik
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hΛ'_disj hik)
    have hMi_pw : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Mi := by
      intro i _ k _ hik
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hΛ'_disj hik)
    have hsum_all : ∑ i : Fin m, pairSum (Pi i, Mi i) = 0 := by
      have h1 : ∑ x ∈ Pall, (x : ℤ) = ∑ i : Fin m, ∑ x ∈ Pi i, (x : ℤ) := by
        conv_lhs => rw [hPall_eq]
        exact Finset.sum_biUnion hPi_pw
      have h2 : ∑ x ∈ Mall, (x : ℤ) = ∑ i : Fin m, ∑ x ∈ Mi i, (x : ℤ) := by
        conv_lhs => rw [hMall_eq]
        exact Finset.sum_biUnion hMi_pw
      simp only [pairSum, Finset.sum_sub_distrib]
      rw [← h1, ← h2]
      exact hPM_sum
    have hex_pos : ∃ i0 : Fin m, 0 < pairHeight (Pi i0, Mi i0) := by
      rcases hPM_ne with ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with hxp | hxm
      · rcases Finset.mem_biUnion.mp (hPsub hxp) with ⟨i0, _, hi0⟩
        refine ⟨i0, ?_⟩
        have : 0 < (Pi i0).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxp, hi0⟩⟩
        dsimp [pairHeight]; omega
      · rcases Finset.mem_biUnion.mp (hMsub hxm) with ⟨i0, _, hi0⟩
        refine ⟨i0, ?_⟩
        have : 0 < (Mi i0).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxm, hi0⟩⟩
        dsimp [pairHeight]; omega
    rcases hex_pos with ⟨i0, hi0_pos⟩
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin m => pairHeight (Pi i, Mi i) * (Λ i).card) huniv_ne
    have hj_pos : 0 < pairHeight (Pi j, Mi j) := by
      have hle := hj_max i0 (Finset.mem_univ i0)
      have hqi0 : 0 < (Λ i0).card := lt_of_lt_of_le (by norm_num) (hcard i0)
      have hprod_pos : 0 < pairHeight (Pi j, Mi j) * (Λ j).card :=
        lt_of_lt_of_le (Nat.mul_pos hi0_pos hqi0) hle
      exact Nat.pos_of_mul_pos_right hprod_pos
    let pm' : Finset ℕ × Finset ℕ := ((pmMax j).1 ∪ Pi j, (pmMax j).2 ∪ Mi j)
    let δk : ∀ k : {k : Fin m // k ≠ j}, (Λ k.1 → ℤ) := fun k x =>
      (if x.1 ∈ Pi k.1 then (1 : ℤ) else 0) - (if x.1 ∈ Mi k.1 then (1 : ℤ) else 0)
    let ρ' : ∀ k : {k : Fin m // k ≠ j}, (Λ k.1 → ℤ) := fun k x => ρMax j k x + δk k x
    have hdisj_pm_Pi : Disjoint (pairSupp (pmMax j)) (Pi j) :=
      Disjoint.mono_right (Finset.inter_subset_right) Finset.disjoint_sdiff
    have hdisj_pm_Mi : Disjoint (pairSupp (pmMax j)) (Mi j) :=
      Disjoint.mono_right (Finset.inter_subset_right) Finset.disjoint_sdiff
    have hdisj_p1_Pi : Disjoint (pmMax j).1 (Pi j) :=
      Disjoint.mono_left Finset.subset_union_left hdisj_pm_Pi
    have hdisj_p2_Pi : Disjoint (pmMax j).2 (Pi j) :=
      Disjoint.mono_left Finset.subset_union_right hdisj_pm_Pi
    have hdisj_p1_Mi : Disjoint (pmMax j).1 (Mi j) :=
      Disjoint.mono_left Finset.subset_union_left hdisj_pm_Mi
    have hdisj_p2_Mi : Disjoint (pmMax j).2 (Mi j) :=
      Disjoint.mono_left Finset.subset_union_right hdisj_pm_Mi
    have hdisj_Pi_Mi : ∀ i : Fin m, Disjoint (Pi i) (Mi i) := fun i =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hPM_disj
    have hpm'_mem : pm' ∈ signedPairs (A j) := by
      rcases mem_signedPairs.mp (hMaxPerm j).1 with ⟨h1, h2, hd⟩
      rw [mem_signedPairs]
      refine ⟨Finset.union_subset h1 (Finset.inter_subset_right.trans Finset.sdiff_subset),
        Finset.union_subset h2 (Finset.inter_subset_right.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hd, hdisj_p1_Mi⟩, ⟨hdisj_p2_Pi.symm, hdisj_Pi_Mi j⟩⟩
    have hpm'_ht : pairHeight pm' = pairHeight (pmMax j) + pairHeight (Pi j, Mi j) := by
      dsimp [pm', pairHeight]
      rw [Finset.card_union_of_disjoint hdisj_p1_Pi, Finset.card_union_of_disjoint hdisj_p2_Mi]
      omega
    have hδ_natAbs : ∀ k : {k : Fin m // k ≠ j},
        ∑ x : Λ k.1, (δk k x).natAbs = pairHeight (Pi k.1, Mi k.1) := by
      intro k
      have hPi_sub : Pi k.1 ⊆ Λ k.1 :=
        Finset.inter_subset_right.trans (Finset.sdiff_subset.trans (hAsub k.1))
      have hMi_sub : Mi k.1 ⊆ Λ k.1 :=
        Finset.inter_subset_right.trans (Finset.sdiff_subset.trans (hAsub k.1))
      have hterm : ∀ x : Λ k.1, (δk k x).natAbs =
          (if x.1 ∈ Pi k.1 then 1 else 0) + (if x.1 ∈ Mi k.1 then 1 else 0) := by
        intro x
        by_cases hp : x.1 ∈ Pi k.1
        · have hm : x.1 ∉ Mi k.1 := Finset.disjoint_left.mp (hdisj_Pi_Mi k.1) hp
          simp [δk, hp, hm]
        · by_cases hm : x.1 ∈ Mi k.1
          · simp [δk, hp, hm]
          · simp [δk, hp, hm]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hPcard : ∑ x : Λ k.1, (if x.1 ∈ Pi k.1 then 1 else 0) = (Pi k.1).card := by
        rw [Finset.sum_coe_sort (Λ k.1) (fun x => if x ∈ Pi k.1 then 1 else 0),
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [hPi_sub]
      have hMcard : ∑ x : Λ k.1, (if x.1 ∈ Mi k.1 then 1 else 0) = (Mi k.1).card := by
        rw [Finset.sum_coe_sort (Λ k.1) (fun x => if x ∈ Mi k.1 then 1 else 0),
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [hMi_sub]
      rw [hPcard, hMcard]
      rfl
    have hδ_sum : ∀ k : {k : Fin m // k ≠ j},
        ∑ x : Λ k.1, δk k x * (x.1 : ℤ) = pairSum (Pi k.1, Mi k.1) := by
      intro k
      have hPi_sub : Pi k.1 ⊆ Λ k.1 :=
        Finset.inter_subset_right.trans (Finset.sdiff_subset.trans (hAsub k.1))
      have hMi_sub : Mi k.1 ⊆ Λ k.1 :=
        Finset.inter_subset_right.trans (Finset.sdiff_subset.trans (hAsub k.1))
      have hrew : ∑ x : Λ k.1, δk k x * (x.1 : ℤ) =
          (∑ x : Λ k.1, if x.1 ∈ Pi k.1 then (x.1 : ℤ) else 0) -
          (∑ x : Λ k.1, if x.1 ∈ Mi k.1 then (x.1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by dsimp [δk]; split_ifs <;> ring
      rw [hrew]
      have hP : ∑ x : Λ k.1, (if x.1 ∈ Pi k.1 then (x.1 : ℤ) else 0) = ∑ x ∈ Pi k.1, (x : ℤ) := by
        rw [Finset.sum_coe_sort (Λ k.1) (fun x => if x ∈ Pi k.1 then (x : ℤ) else 0),
          ← Finset.sum_filter]
        congr 1; ext x; simp [hPi_sub]
      have hM : ∑ x : Λ k.1, (if x.1 ∈ Mi k.1 then (x.1 : ℤ) else 0) = ∑ x ∈ Mi k.1, (x : ℤ) := by
        rw [Finset.sum_coe_sort (Λ k.1) (fun x => if x ∈ Mi k.1 then (x : ℤ) else 0),
          ← Finset.sum_filter]
        congr 1; ext x; simp [hMi_sub]
      rw [hP, hM]
      rfl
    have hperm' : Permitted Λ A j pm' ρ' := by
      refine ⟨hpm'_mem, ?_, ?_⟩
      · intro k
        have htri : ∑ x : Λ k.1, (ρ' k x).natAbs ≤
            (∑ x : Λ k.1, (ρMax j k x).natAbs) + (∑ x : Λ k.1, (δk k x).natAbs) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun x _ => Int.natAbs_add_le _ _
        rw [hδ_natAbs k] at htri
        have h1 := (hMaxPerm j).2.1 k
        have h2 := hj_max k.1 (Finset.mem_univ k.1)
        calc
          (∑ x : Λ k.1, (ρ' k x).natAbs) * (Λ k.1).card
              ≤ ((∑ x : Λ k.1, (ρMax j k x).natAbs) + pairHeight (Pi k.1, Mi k.1)) * (Λ k.1).card :=
                Nat.mul_le_mul_right _ htri
          _ = (∑ x : Λ k.1, (ρMax j k x).natAbs) * (Λ k.1).card +
                pairHeight (Pi k.1, Mi k.1) * (Λ k.1).card := Nat.add_mul _ _ _
          _ ≤ pairHeight (pmMax j) * (Λ j).card + pairHeight (Pi j, Mi j) * (Λ j).card :=
                Nat.add_le_add h1 h2
          _ = (pairHeight (pmMax j) + pairHeight (Pi j, Mi j)) * (Λ j).card := (Nat.add_mul _ _ _).symm
          _ = pairHeight pm' * (Λ j).card := by rw [hpm'_ht]
      · have hpm'_sum : pairSum pm' = pairSum (pmMax j) + pairSum (Pi j, Mi j) := by
          dsimp [pm', pairSum]
          rw [Finset.sum_union hdisj_p1_Pi, Finset.sum_union hdisj_p2_Mi]
          ring
        have hρ'_sum : rhoSum Λ j ρ' =
            rhoSum Λ j (ρMax j) + ∑ k : {k : Fin m // k ≠ j}, pairSum (Pi k.1, Mi k.1) := by
          unfold rhoSum
          have h1 : ∀ k : {k : Fin m // k ≠ j},
              ∑ x : Λ k.1, ρ' k x * (x.1 : ℤ) =
                (∑ x : Λ k.1, ρMax j k x * (x.1 : ℤ)) + pairSum (Pi k.1, Mi k.1) := by
            intro k
            rw [← hδ_sum k, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by dsimp [ρ']; ring
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => h1 k
        have hsum_split : pairSum (Pi j, Mi j) +
            ∑ k : {k : Fin m // k ≠ j}, pairSum (Pi k.1, Mi k.1) =
            ∑ i : Fin m, pairSum (Pi i, Mi i) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => pairSum (Pi i, Mi i)) (Finset.mem_univ j)]
          congr 1
          refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩
          · intro k1 _ k2 _ heq; exact Subtype.ext heq
          · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hpm'_sum, hρ'_sum]
        have hbase := (hMaxPerm j).2.2
        linarith
    have hle := hMaxLe j pm' ρ' hperm'
    omega

/- ## Section 6: Stage 1 (Dyadic discretization, geometric bucketing, and main theorem) -/

private lemma exists_dyadic_level {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ≤ x ∧ x < 2 * ((2 : ℝ)⁻¹) ^ k := by
  have hex : ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ≤ x := by
    have htend : Filter.Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases (htend.eventually (gt_mem_nhds hx0)).exists with ⟨k, hk⟩
    exact ⟨k, le_of_lt hk⟩
  classical
  let k := Nat.find hex
  have hk : ((2 : ℝ)⁻¹) ^ k ≤ x := Nat.find_spec hex
  refine ⟨k, hk, ?_⟩
  cases hk_eq : k with
  | zero => simp; linarith
  | succ m =>
    have hmin : ¬ ((2 : ℝ)⁻¹) ^ m ≤ x :=
      Nat.find_min hex (show m < k by rw [hk_eq]; exact Nat.lt_succ_self m)
    push Not at hmin
    have hpow : 2 * ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ m := by
      rw [pow_succ]; ring
    linarith

private lemma sum_inv_two_pow_lt_two (n : ℕ) :
    ∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ m ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have hpow : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
  have hrew : (((2 : ℝ)⁻¹) ^ n - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * ((2 : ℝ)⁻¹) ^ n := by ring
  linarith

private lemma exists_bucket {n : ℕ} (hn : 1 ≤ n) :
    ∃ j : ℕ, RConst ^ j ≤ n ∧ n < RConst ^ (j + 1) := by
  have hex : ∃ j : ℕ, n < RConst ^ (j + 1) := by
    refine ⟨n, ?_⟩
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ RConst ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ ≤ RConst ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
  classical
  let j := Nat.find hex
  have hj : n < RConst ^ (j + 1) := Nat.find_spec hex
  refine ⟨j, ?_, hj⟩
  cases hj_eq : j with
  | zero => simpa using hn
  | succ m =>
    have hmin : ¬ n < RConst ^ (m + 1) :=
      Nat.find_min hex (show m < j by rw [hj_eq]; exact Nat.lt_succ_self m)
    exact le_of_not_gt hmin

private theorem weighted_extraction_of_prop : OMA.R_Erdos774_erdos_774_R1.H1 := by
  classical
  intro c hc
  refine ⟨c / (160 * (RConst : ℝ)), by positivity, ?_⟩
  intro F hCP w hw
  by_cases hsum0 : ∑ n ∈ F, w n = 0
  · refine ⟨∅, Finset.empty_subset F, ?_, ?_⟩
    · intro X hX Y hY _
      have hXe : X = ∅ :=
        Finset.subset_empty.mp fun x hx => Finset.mem_coe.mp (hX hx)
      have hYe : Y = ∅ :=
        Finset.subset_empty.mp fun y hy => Finset.mem_coe.mp (hY hy)
      rw [hXe, hYe]
    · simp [hsum0]
  · have hsum_nonneg : 0 ≤ ∑ n ∈ F, w n := Finset.sum_nonneg hw
    have hsum_pos : 0 < ∑ n ∈ F, w n := lt_of_le_of_ne hsum_nonneg (Ne.symm hsum0)
    let Fp := F.filter fun n => 0 < w n
    have hFp_sub : Fp ⊆ F := Finset.filter_subset _ _
    have hFp_sum : ∑ n ∈ Fp, w n = ∑ n ∈ F, w n := by
      refine Finset.sum_subset hFp_sub ?_
      intro n hn hnot
      have hle : w n ≤ 0 := le_of_not_gt fun hpos => hnot (Finset.mem_filter.mpr ⟨hn, hpos⟩)
      exact le_antisymm hle (hw n hn)
    have hFp_ne : Fp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hFp_sum
      linarith
    obtain ⟨nmax, hnmax, hmax⟩ := Finset.exists_max_image Fp w hFp_ne
    let M : ℝ := w nmax
    have hM_pos : 0 < M := (Finset.mem_filter.mp hnmax).2
    let w' : ℕ → ℝ := fun n => w n / M
    have hw'_bounds : ∀ n ∈ Fp, 0 < w' n ∧ w' n ≤ 1 := by
      intro n hn
      exact ⟨div_pos (Finset.mem_filter.mp hn).2 hM_pos,
        (div_le_one hM_pos).mpr (hmax n hn)⟩
    have hW'_eq : ∑ n ∈ Fp, w' n = (∑ n ∈ F, w n) / M := by
      simp only [w', ← Finset.sum_div, hFp_sum]
    have hW'_pos : 0 < ∑ n ∈ Fp, w' n := by
      rw [hW'_eq]; exact div_pos hsum_pos hM_pos
    -- Step 1.1: Dyadic discretization of w' on Fp
    let lvl : ℕ → ℕ := fun n =>
      if hn : n ∈ Fp then (exists_dyadic_level (hw'_bounds n hn).1 (hw'_bounds n hn).2).choose
      else 0
    have hlvl : ∀ n ∈ Fp, ((2 : ℝ)⁻¹) ^ (lvl n) ≤ w' n ∧ w' n < 2 * ((2 : ℝ)⁻¹) ^ (lvl n) := by
      intro n hn
      simp only [lvl, dif_pos hn]
      exact (exists_dyadic_level (hw'_bounds n hn).1 (hw'_bounds n hn).2).choose_spec
    let Kmax : ℕ := (Fp.image lvl).max' (hFp_ne.image lvl)
    let A : ℕ → Finset ℕ := fun k => Fp.filter fun n => lvl n = k
    have hA_sub : ∀ k, A k ⊆ Fp := fun k => Finset.filter_subset _ _
    have hA_disj : Pairwise fun k1 k2 => Disjoint (A k1) (A k2) := by
      intro k1 k2 hne
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hFp_eq_biUnion : Fp = (Finset.range (Kmax + 1)).biUnion A := by
      ext n
      simp only [A, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hn
        have hle : lvl n ≤ Kmax := Finset.le_max' _ _ (Finset.mem_image_of_mem lvl hn)
        exact ⟨lvl n, Nat.lt_succ_of_le hle, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hstep1 : (1 / 2 : ℝ) * (∑ n ∈ Fp, w' n) ≤
        ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ) := by
      have hpw : (Finset.range (Kmax + 1) : Set ℕ).PairwiseDisjoint A :=
        fun k1 _ k2 _ hne => hA_disj hne
      have hsum_split : ∑ n ∈ Fp, w' n =
          ∑ k ∈ Finset.range (Kmax + 1), ∑ n ∈ A k, w' n := by
        conv_lhs => rw [hFp_eq_biUnion]
        exact Finset.sum_biUnion hpw
      have hupper : ∑ n ∈ Fp, w' n ≤
          2 * ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ) := by
        rw [hsum_split, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        calc
          ∑ n ∈ A k, w' n ≤ ∑ _n ∈ A k, (2 * ((2 : ℝ)⁻¹) ^ k) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rcases Finset.mem_filter.mp hn with ⟨hnFp, hlk⟩
            rw [← hlk]
            exact le_of_lt (hlvl n hnFp).2
          _ = 2 * (((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    -- Step 1.2: Apply (CP) to each A k
    have hB_ex : ∀ k : ℕ, ∃ B ⊆ A k, ((B.card : ℝ) ≥ c * (A k).card) ∧
        Set.IsDissociated (↑B : Set ℕ) :=
      fun k => hCP (A k) ((hA_sub k).trans hFp_sub)
    choose B hB_sub hB_card hB_diss using hB_ex
    have hB_disj : Pairwise fun k1 k2 => Disjoint (B k1) (B k2) :=
      fun k1 k2 hne => Disjoint.mono (hB_sub k1) (hB_sub k2) (hA_disj hne)
    have hB_w' : ∀ k, ∀ n ∈ B k, ((2 : ℝ)⁻¹) ^ k ≤ w' n := by
      intro k n hn
      have hnA := Finset.mem_filter.mp (hB_sub k hn)
      rw [← hnA.2]
      exact (hlvl n hnA.1).1
    have hstep2 : (c / 2) * (∑ n ∈ Fp, w' n) ≤
        ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) := by
      calc
        (c / 2) * (∑ n ∈ Fp, w' n) = c * ((1 / 2 : ℝ) * (∑ n ∈ Fp, w' n)) := by ring
        _ ≤ c * ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((A k).card : ℝ) :=
              mul_le_mul_of_nonneg_left hstep1 hc.le
        _ = ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * (c * ((A k).card : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) := by
              refine Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hB_card k) (by positivity)
    -- Step 1.3: Bucket nonempty B k by RConst^j ≤ (B k).card < RConst^(j + 1)
    let Kpos := (Finset.range (Kmax + 1)).filter fun k => 1 ≤ (B k).card
    have hKpos_sum : ∑ k ∈ Kpos, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) =
        ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hnot
      have h0 : (B k).card = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hne⟩)
      simp [h0]
    have hKpos_ne : Kpos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hKpos_sum
      have hpos : 0 < (c / 2) * (∑ n ∈ Fp, w' n) := mul_pos (by positivity) hW'_pos
      linarith
    let buck : ℕ → ℕ := fun k =>
      if hk : k ∈ Kpos then (exists_bucket (Finset.mem_filter.mp hk).2).choose else 0
    have hbuck : ∀ k ∈ Kpos, RConst ^ (buck k) ≤ (B k).card ∧ (B k).card < RConst ^ (buck k + 1) := by
      intro k hk
      simp only [buck, dif_pos hk]
      exact (exists_bucket (Finset.mem_filter.mp hk).2).choose_spec
    let Jact : Finset ℕ := Kpos.image buck
    let K_buck : ℕ → Finset ℕ := fun j => Kpos.filter fun k => buck k = j
    have hK_buck_ne : ∀ j ∈ Jact, (K_buck j).Nonempty := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    let kmin : ℕ → ℕ := fun j =>
      if hj : j ∈ Jact then (K_buck j).min' (hK_buck_ne j hj) else 0
    have hkmin_mem : ∀ j ∈ Jact, kmin j ∈ K_buck j := by
      intro j hj
      simp only [kmin, dif_pos hj]
      exact Finset.min'_mem _ _
    have hkmin_le : ∀ j ∈ Jact, ∀ k ∈ K_buck j, kmin j ≤ k := by
      intro j hj k hk
      simp only [kmin, dif_pos hj]
      exact Finset.min'_le _ k hk
    have hkmin_inj : Set.InjOn kmin Jact := by
      intro j1 hj1 j2 hj2 heq
      have h1 := (Finset.mem_filter.mp (hkmin_mem j1 hj1)).2
      have h2 := (Finset.mem_filter.mp (hkmin_mem j2 hj2)).2
      rw [← h1, ← h2, heq]
    have hKpos_part : Kpos = Jact.biUnion K_buck := by
      ext k
      simp only [K_buck, Jact, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hk; exact ⟨buck k, ⟨k, hk, rfl⟩, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩; exact hk
    have hstep3 : (c / (4 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤
        ∑ j ∈ Jact, ((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ) := by
      have hpw : (Jact : Set ℕ).PairwiseDisjoint K_buck := by
        intro j1 _ j2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro k h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbuck_bound : ∀ j ∈ Jact,
          ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) ≤
            (2 * (RConst : ℝ)) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ)) := by
        intro j hj
        have hkm_Kpos : kmin j ∈ Kpos := (Finset.mem_filter.mp (hkmin_mem j hj)).1
        have hkm_buck : buck (kmin j) = j := (Finset.mem_filter.mp (hkmin_mem j hj)).2
        have hkm_low : RConst ^ j ≤ (B (kmin j)).card := by
          simpa [hkm_buck] using (hbuck (kmin j) hkm_Kpos).1
        have hterm_le : ∀ k ∈ K_buck j,
            ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) ≤
              ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) *
                ((2 : ℝ)⁻¹) ^ (k - kmin j) := by
          intro k hk
          have hk_Kpos : k ∈ Kpos := (Finset.mem_filter.mp hk).1
          have hk_buck : buck k = j := (Finset.mem_filter.mp hk).2
          have hk_hi : (B k).card < RConst ^ (j + 1) := by
            simpa [hk_buck] using (hbuck k hk_Kpos).2
          have hcard_le : ((B k).card : ℝ) ≤ (RConst : ℝ) * ((B (kmin j)).card : ℝ) := by
            have : (B k).card ≤ RConst * (B (kmin j)).card := by
              have h1 : (B k).card ≤ RConst ^ (j + 1) := le_of_lt hk_hi
              rw [pow_succ'] at h1
              exact h1.trans (Nat.mul_le_mul_left RConst hkm_low)
            exact_mod_cast this
          have hkle : kmin j ≤ k := hkmin_le j hj k hk
          have hpow_split : ((2 : ℝ)⁻¹) ^ k = ((2 : ℝ)⁻¹) ^ (kmin j) * ((2 : ℝ)⁻¹) ^ (k - kmin j) := by
            rw [← pow_add, Nat.add_sub_of_le hkle]
          rw [hpow_split]
          have hmul := mul_le_mul_of_nonneg_left hcard_le
            (show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (kmin j) * ((2 : ℝ)⁻¹) ^ (k - kmin j) by positivity)
          linarith
        have hsum_geo : ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ (k - kmin j) ≤ 2 := by
          let shift : ℕ → ℕ := fun k => k - kmin j
          have hinj : Set.InjOn shift (K_buck j) := by
            intro k1 hk1 k2 hk2 heq
            have h1 := hkmin_le j hj k1 hk1
            have h2 := hkmin_le j hj k2 hk2
            dsimp [shift] at heq; omega
          have hsub : (K_buck j).image shift ⊆ Finset.range (Kmax + 1) := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
            have hk_lt : k < Kmax + 1 :=
              Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
            rw [Finset.mem_range]; dsimp [shift]; omega
          calc
            ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ (k - kmin j)
                = ∑ r ∈ (K_buck j).image shift, ((2 : ℝ)⁻¹) ^ r := (Finset.sum_image hinj).symm
            _ ≤ ∑ r ∈ Finset.range (Kmax + 1), ((2 : ℝ)⁻¹) ^ r :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ ≤ 2 := sum_inv_two_pow_lt_two (Kmax + 1)
        calc
          ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ)
              ≤ ∑ k ∈ K_buck j,
                  ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) *
                    ((2 : ℝ)⁻¹) ^ (k - kmin j) := Finset.sum_le_sum hterm_le
          _ = ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) *
                ∑ k ∈ K_buck j, ((2 : ℝ)⁻¹) ^ (k - kmin j) := by rw [← Finset.mul_sum]
          _ ≤ ((RConst : ℝ) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ))) * 2 :=
                mul_le_mul_of_nonneg_left hsum_geo
                  (mul_nonneg (Nat.cast_nonneg _)
                    (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)))
          _ = (2 * (RConst : ℝ)) * (((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ)) := by ring
      have htot : ∑ k ∈ Kpos, ((2 : ℝ)⁻¹) ^ k * ((B k).card : ℝ) ≤
          (2 * (RConst : ℝ)) *
            ∑ j ∈ Jact, ((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ) := by
        conv_lhs => rw [hKpos_part]
        rw [Finset.sum_biUnion hpw, Finset.mul_sum]
        exact Finset.sum_le_sum hbuck_bound
      rw [hKpos_sum] at htot
      have hRpos : (0 : ℝ) < 2 * (RConst : ℝ) := by positivity
      have hcomb := hstep2.trans htot
      have : (c / (4 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) =
          ((c / 2) * (∑ n ∈ Fp, w' n)) / (2 * (RConst : ℝ)) := by ring
      rw [this, div_le_iff₀ hRpos]
      linarith
    -- Step 1.4: Keep heavier parity (even or odd j)
    let term : ℕ → ℝ := fun j => ((2 : ℝ)⁻¹) ^ (kmin j) * ((B (kmin j)).card : ℝ)
    have hstep3' : (c / (4 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ j ∈ Jact, term j := hstep3
    let Jeven := Jact.filter Even
    let Jodd := Jact.filter (fun j => ¬ Even j)
    have hpar_split : ∑ j ∈ Jact, term j = (∑ j ∈ Jeven, term j) + (∑ j ∈ Jodd, term j) :=
      (Finset.sum_filter_add_sum_filter_not Jact Even term).symm
    have hhalf_ex : ∃ Jhalf ⊆ Jact,
        (∀ j1 ∈ Jhalf, ∀ j2 ∈ Jhalf, j1 < j2 → j1 + 2 ≤ j2) ∧
        (c / (8 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ j ∈ Jhalf, term j := by
      by_cases hcmp : ∑ j ∈ Jodd, term j ≤ ∑ j ∈ Jeven, term j
      · refine ⟨Jeven, Finset.filter_subset _ _, ?_, ?_⟩
        · intro j1 h1 j2 h2 hlt
          rcases (Finset.mem_filter.mp h1).2 with ⟨a, ha⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨b, hb⟩
          omega
        · linarith
      · refine ⟨Jodd, Finset.filter_subset _ _, ?_, ?_⟩
        · intro j1 h1 j2 h2 hlt
          have h1o : j1 % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp h1).2)
          have h2o : j2 % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp h2).2)
          omega
        · linarith
    rcases hhalf_ex with ⟨Jhalf, hJhalf_sub, hJhalf_gap, hstep4⟩
    -- Step 1.5: Handle j = 0 separately so all remaining blocks have card ≥ RConst
    let Jbig := Jhalf.erase 0
    have hsplit0 : ∑ j ∈ Jhalf, term j =
        (if 0 ∈ Jhalf then term 0 else 0) + ∑ j ∈ Jbig, term j := by
      by_cases h0 : 0 ∈ Jhalf
      · rw [if_pos h0, ← Finset.add_sum_erase Jhalf term h0]
      · dsimp only [Jbig]
        rw [if_neg h0, zero_add, Finset.erase_eq_of_notMem h0]
    by_cases h0heavy : 0 ∈ Jhalf ∧ (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ term 0
    · -- Single dissociated block B (kmin 0) already suffices!
      refine ⟨B (kmin 0), (hB_sub _).trans ((hA_sub _).trans hFp_sub), hB_diss _, ?_⟩
      have hsum_w' : term 0 ≤ ∑ n ∈ B (kmin 0), w' n := by
        dsimp [term]
        calc
          ((2 : ℝ)⁻¹) ^ (kmin 0) * ((B (kmin 0)).card : ℝ)
              = ∑ _n ∈ B (kmin 0), ((2 : ℝ)⁻¹) ^ (kmin 0) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ B (kmin 0), w' n := Finset.sum_le_sum (hB_w' (kmin 0))
      have hscale : ∑ n ∈ B (kmin 0), w n = M * ∑ n ∈ B (kmin 0), w' n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by dsimp [w']; field_simp
      have h1 : (c / (160 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ n ∈ B (kmin 0), w' n := by
        have hpos1 : 0 ≤ c / (RConst : ℝ) * (∑ n ∈ Fp, w' n) := by positivity
        nlinarith [h0heavy.2, hsum_w']
      rw [hscale, ← hFp_sum]
      have hW_eq : ∑ n ∈ Fp, w n = M * ∑ n ∈ Fp, w' n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by dsimp [w']; field_simp
      rw [hW_eq]
      nlinarith
    · -- Remaining blocks Jbig carry ≥ (c / (16 * RConst)) * ∑ w' and all have j ≥ 1
      have hJbig_sum : (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) ≤ ∑ j ∈ Jbig, term j := by
        by_cases h0 : 0 ∈ Jhalf
        · have hnot : term 0 < (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) := by
            by_contra hge
            exact h0heavy ⟨h0, le_of_not_gt hge⟩
          rw [hsplit0, if_pos h0] at hstep4
          linarith
        · rw [hsplit0, if_neg h0, zero_add] at hstep4
          have hnn : 0 ≤ (c / (16 * (RConst : ℝ))) * (∑ n ∈ Fp, w' n) := by positivity
          linarith
      -- Enumerate Jbig in strictly increasing order via orderEmbOfFin
      let m := Jbig.card
      let emb : Fin m ↪o ℕ := Jbig.orderEmbOfFin rfl
      let Λ : Fin m → Finset ℕ := fun i => B (kmin (emb i))
      have hemb_mem_Jbig : ∀ i : Fin m, emb i ∈ Jbig := fun i =>
        Finset.orderEmbOfFin_mem Jbig rfl i
      have hemb_mem_Jact : ∀ i : Fin m, emb i ∈ Jact := fun i =>
        hJhalf_sub (Finset.mem_of_mem_erase (hemb_mem_Jbig i))
      have hemb_pos : ∀ i : Fin m, 1 ≤ emb i := fun i =>
        Nat.pos_of_ne_zero (Finset.ne_of_mem_erase (hemb_mem_Jbig i))
      have hΛ_disj : Pairwise fun i k => Disjoint (Λ i) (Λ k) := by
        intro i k hik
        refine hB_disj fun heq => hik ?_
        exact emb.injective (hkmin_inj (hemb_mem_Jact i) (hemb_mem_Jact k) heq)
      have hΛ_diss : ∀ i : Fin m, Set.IsDissociated (↑(Λ i) : Set ℕ) :=
        fun i => hB_diss (kmin (emb i))
      have hΛ_card : ∀ i : Fin m, RConst ≤ (Λ i).card := by
        intro i
        have hmem := hkmin_mem (emb i) (hemb_mem_Jact i)
        have hlow : RConst ^ (emb i) ≤ (Λ i).card := by
          have := (hbuck (kmin (emb i)) (Finset.mem_filter.mp hmem).1).1
          rwa [(Finset.mem_filter.mp hmem).2] at this
        exact le_trans (by simpa using Nat.pow_le_pow_right (show 1 ≤ RConst by norm_num) (hemb_pos i)) hlow
      have hΛ_step : ∀ i : Fin m, ∀ hi : i.val + 1 < m,
          RConst * (Λ i).card ≤ (Λ ⟨i.val + 1, hi⟩).card := by
        intro i hi
        let i' : Fin m := ⟨i.val + 1, hi⟩
        have hlt : emb i < emb i' := emb.strictMono (show i < i' from Nat.lt_succ_self i.val)
        have hgap : emb i + 2 ≤ emb i' :=
          hJhalf_gap (emb i) (Finset.mem_of_mem_erase (hemb_mem_Jbig i))
            (emb i') (Finset.mem_of_mem_erase (hemb_mem_Jbig i')) hlt
        have hmem1 := hkmin_mem (emb i) (hemb_mem_Jact i)
        have hmem2 := hkmin_mem (emb i') (hemb_mem_Jact i')
        have hhi1 : (Λ i).card < RConst ^ (emb i + 1) := by
          have := (hbuck (kmin (emb i)) (Finset.mem_filter.mp hmem1).1).2
          rwa [(Finset.mem_filter.mp hmem1).2] at this
        have hlow2 : RConst ^ (emb i') ≤ (Λ i').card := by
          have := (hbuck (kmin (emb i')) (Finset.mem_filter.mp hmem2).1).1
          rwa [(Finset.mem_filter.mp hmem2).2] at this
        calc
          RConst * (Λ i).card ≤ RConst * RConst ^ (emb i + 1) :=
            Nat.mul_le_mul_left RConst (le_of_lt hhi1)
          _ = RConst ^ (emb i + 2) := by rw [← pow_succ']
          _ ≤ RConst ^ (emb i') := Nat.pow_le_pow_right (by norm_num) hgap
          _ ≤ (Λ i').card := hlow2
      have hΛ_ratio : ∀ i k : Fin m, i < k →
          RConst ^ (k.val - i.val) * (Λ i).card ≤ (Λ k).card := by
        intro i k hik
        have aux : ∀ d : ℕ, ∀ h : i.val + d < m,
            RConst ^ d * (Λ i).card ≤ (Λ ⟨i.val + d, h⟩).card := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro h
            have hd : i.val + d < m := by omega
            calc
              RConst ^ (d + 1) * (Λ i).card
                  = RConst * (RConst ^ d * (Λ i).card) := by rw [pow_succ', mul_assoc]
              _ ≤ RConst * (Λ ⟨i.val + d, hd⟩).card := Nat.mul_le_mul_left RConst (ih hd)
              _ ≤ (Λ ⟨i.val + d + 1, h⟩).card := hΛ_step ⟨i.val + d, hd⟩ h
        have hidx : i.val + (k.val - i.val) = k.val := Nat.add_sub_of_le (le_of_lt hik)
        have h := aux (k.val - i.val) (by omega)
        have hfin : (⟨i.val + (k.val - i.val), by omega⟩ : Fin m) = k := Fin.ext hidx
        rwa [hfin] at h
      -- Apply Bourgain's Lemma 2!
      obtain ⟨Λ', hΛ'_sub, hΛ'_card, hΛ'_diss⟩ :=
        bourgain_lemma2 Λ hΛ_disj hΛ_diss hΛ_card hΛ_ratio
      let S := Finset.univ.biUnion Λ'
      refine ⟨S, ?_, hΛ'_diss, ?_⟩
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        exact hFp_sub (hA_sub _ (hB_sub _ (hΛ'_sub i hxi)))
      · have hpw' : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Λ' := by
          intro i _ k _ hik
          exact Disjoint.mono (hΛ'_sub i) (hΛ'_sub k) (hΛ_disj hik)
        have hS_w' : ∑ n ∈ S, w' n = ∑ i : Fin m, ∑ n ∈ Λ' i, w' n :=
          Finset.sum_biUnion hpw'
        have hS_lower : (1 / 10 : ℝ) * ∑ j ∈ Jbig, term j ≤ ∑ n ∈ S, w' n := by
          have hsum_emb : ∑ j ∈ Jbig, term j = ∑ i : Fin m, term (emb i) := by
            symm
            refine Finset.sum_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
            · intro i _; exact hemb_mem_Jbig i
            · intro i1 _ i2 _ heq; exact emb.injective heq
            · intro j hj
              have hrange : Set.range emb = (Jbig : Set ℕ) :=
                Finset.range_orderEmbOfFin Jbig rfl
              have hj' : j ∈ Set.range emb := hrange.symm ▸ Finset.mem_coe.mpr hj
              rcases hj' with ⟨i, rfl⟩
              exact ⟨i, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hsum_emb, hS_w', Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hcard_r : (1 / 10 : ℝ) * ((Λ i).card : ℝ) ≤ ((Λ' i).card : ℝ) := by
            have h := hΛ'_card i
            have hr : ((Λ i).card : ℝ) ≤ 10 * ((Λ' i).card : ℝ) := by exact_mod_cast h
            linarith
          calc
            (1 / 10 : ℝ) * term (emb i)
                = ((2 : ℝ)⁻¹) ^ (kmin (emb i)) * ((1 / 10 : ℝ) * ((Λ i).card : ℝ)) := by
                  dsimp [term, Λ]; ring
            _ ≤ ((2 : ℝ)⁻¹) ^ (kmin (emb i)) * ((Λ' i).card : ℝ) :=
                  mul_le_mul_of_nonneg_left hcard_r (by positivity)
            _ = ∑ _n ∈ Λ' i, ((2 : ℝ)⁻¹) ^ (kmin (emb i)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ n ∈ Λ' i, w' n := by
                  refine Finset.sum_le_sum fun n hn => hB_w' (kmin (emb i)) n (hΛ'_sub i hn)
        have hS_w : ∑ n ∈ S, w n = M * ∑ n ∈ S, w' n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by dsimp [w']; field_simp
        have hF_w : ∑ n ∈ F, w n = M * ∑ n ∈ Fp, w' n := by
          rw [← hFp_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by dsimp [w']; field_simp
        rw [hS_w, hF_w]
        nlinarith

end Erdos774H1

theorem OMA.solution : OMA.R_Erdos774_erdos_774_R1.H1 :=
  Erdos774H1.weighted_extraction_of_prop
