import OMAReductions.R_Erdos101_erdos_101_R27

namespace OMA.P_Erdos101_erdos_101_R27_H1


open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- For any 4-element subset `A ⊆ S`, `16 * |{SL ⊆ S | |SL ∩ A| = 2}| = 6 * 2^|S|`. -/
private lemma card_powerset_inter_eq_two {α : Type*} [DecidableEq α] (S A : Finset α)
    (hAS : A ⊆ S) (hA4 : A.card = 4) :
    16 * (S.powerset.filter (fun SL => (SL ∩ A).card = 2)).card = 6 * S.powerset.card := by
  let F := S.powerset.filter (fun SL => (SL ∩ A).card = 2)
  let G := (A.powersetCard 2) ×ˢ (S \ A).powerset
  have hcard_eq : F.card = G.card := by
    refine Finset.card_bij (fun SL _ => (SL ∩ A, SL \ A)) ?_ ?_ ?_
    · intro SL hSL
      obtain ⟨hSLsub, hcard2⟩ := Finset.mem_filter.mp hSL
      have hSLsub' : SL ⊆ S := Finset.mem_powerset.mp hSLsub
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard2⟩,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSLsub' (Finset.Subset.refl A))⟩
    · intro SL1 _ SL2 _ heq
      have h1 : SL1 ∩ A = SL2 ∩ A := congrArg Prod.fst heq
      have h2 : SL1 \ A = SL2 \ A := congrArg Prod.snd heq
      ext x
      by_cases hxA : x ∈ A
      · have : x ∈ SL1 ∩ A ↔ x ∈ SL2 ∩ A := by rw [h1]
        simpa [hxA] using this
      · have : x ∈ SL1 \ A ↔ x ∈ SL2 \ A := by rw [h2]
        simpa [hxA] using this
    · intro ⟨X, Y⟩ hXY
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hXY
      obtain ⟨hXA, hX2⟩ := Finset.mem_powersetCard.mp hX
      have hYSA : Y ⊆ S \ A := Finset.mem_powerset.mp hY
      have hdisjYA : ∀ x, x ∈ Y → x ∉ A := fun x hxY hxA => (Finset.mem_sdiff.mp (hYSA hxY)).2 hxA
      refine ⟨X ∪ Y, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hXA.trans hAS) (hYSA.trans Finset.sdiff_subset)), ?_⟩
        have hinter : (X ∪ Y) ∩ A = X := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact hxX; exact absurd hxA (hdisjYA x hxY),
            fun hxX => ⟨Or.inl hxX, hXA hxX⟩⟩
        rw [hinter, hX2]
      · ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact hxX; exact absurd hxA (hdisjYA x hxY),
            fun hxX => ⟨Or.inl hxX, hXA hxX⟩⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact absurd (hXA hxX) hxA; exact hxY,
            fun hxY => ⟨Or.inr hxY, hdisjYA x hxY⟩⟩
  have hsdiff : (S \ A).card = S.card - 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hA4]
  rw [hcard_eq, Finset.card_product, Finset.card_powersetCard, hA4, Finset.card_powerset,
      Finset.card_powerset, hsdiff]
  have hS4 : 4 ≤ S.card := by rw [← hA4]; exact Finset.card_le_card hAS
  have hpow : 16 * 2 ^ (S.card - 4) = 2 ^ S.card := by
    calc 16 * 2 ^ (S.card - 4) = 2 ^ 4 * 2 ^ (S.card - 4) := by norm_num
      _ = 2 ^ (4 + (S.card - 4)) := (pow_add 2 4 (S.card - 4)).symm
      _ = 2 ^ S.card := by rw [Nat.add_sub_of_le hS4]
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [hchoose]
  calc 16 * (6 * 2 ^ (S.card - 4)) = 6 * (16 * 2 ^ (S.card - 4)) := by ring
    _ = 6 * 2 ^ S.card := by rw [hpow]

/-- For any 2-element subset `A ⊆ S`, `2 * |{PL ⊆ S | |PL ∩ A| = 1}| = 2^|S|`. -/
private lemma card_powerset_inter_eq_one_of_two {α : Type*} [DecidableEq α] (S A : Finset α)
    (hAS : A ⊆ S) (hA2 : A.card = 2) :
    2 * (S.powerset.filter (fun PL => (PL ∩ A).card = 1)).card = S.powerset.card := by
  let F := S.powerset.filter (fun PL => (PL ∩ A).card = 1)
  let G := (A.powersetCard 1) ×ˢ (S \ A).powerset
  have hcard_eq : F.card = G.card := by
    refine Finset.card_bij (fun PL _ => (PL ∩ A, PL \ A)) ?_ ?_ ?_
    · intro PL hPL
      obtain ⟨hPLsub, hcard1⟩ := Finset.mem_filter.mp hPL
      have hPLsub' : PL ⊆ S := Finset.mem_powerset.mp hPLsub
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard1⟩,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hPLsub' (Finset.Subset.refl A))⟩
    · intro PL1 _ PL2 _ heq
      have h1 : PL1 ∩ A = PL2 ∩ A := congrArg Prod.fst heq
      have h2 : PL1 \ A = PL2 \ A := congrArg Prod.snd heq
      ext x
      by_cases hxA : x ∈ A
      · have : x ∈ PL1 ∩ A ↔ x ∈ PL2 ∩ A := by rw [h1]
        simpa [hxA] using this
      · have : x ∈ PL1 \ A ↔ x ∈ PL2 \ A := by rw [h2]
        simpa [hxA] using this
    · intro ⟨X, Y⟩ hXY
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hXY
      obtain ⟨hXA, hX1⟩ := Finset.mem_powersetCard.mp hX
      have hYSA : Y ⊆ S \ A := Finset.mem_powerset.mp hY
      have hdisjYA : ∀ x, x ∈ Y → x ∉ A := fun x hxY hxA => (Finset.mem_sdiff.mp (hYSA hxY)).2 hxA
      refine ⟨X ∪ Y, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hXA.trans hAS) (hYSA.trans Finset.sdiff_subset)), ?_⟩
        have hinter : (X ∪ Y) ∩ A = X := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact hxX; exact absurd hxA (hdisjYA x hxY),
            fun hxX => ⟨Or.inl hxX, hXA hxX⟩⟩
        rw [hinter, hX1]
      · ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact hxX; exact absurd hxA (hdisjYA x hxY),
            fun hxX => ⟨Or.inl hxX, hXA hxX⟩⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨by rintro ⟨hxX | hxY, hxA⟩; exact absurd (hXA hxX) hxA; exact hxY,
            fun hxY => ⟨Or.inr hxY, hdisjYA x hxY⟩⟩
  have hsdiff : (S \ A).card = S.card - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hA2]
  rw [hcard_eq, Finset.card_product, Finset.card_powersetCard, hA2, Finset.card_powerset,
      Finset.card_powerset, hsdiff]
  have hS2 : 2 ≤ S.card := by rw [← hA2]; exact Finset.card_le_card hAS
  have hchoose : Nat.choose 2 1 = 2 := by decide
  rw [hchoose]
  calc 2 * (2 * 2 ^ (S.card - 2)) = 2 ^ 2 * 2 ^ (S.card - 2) := by ring
    _ = 2 ^ (2 + (S.card - 2)) := (pow_add 2 2 (S.card - 2)).symm
    _ = 2 ^ S.card := by rw [Nat.add_sub_of_le hS2]

/-- Greedy degree-pruning induction on any `(1, 1, 2)` 3-partite incidence system. -/
private lemma prune_tripartite {α β : Type*} [DecidableEq α] [DecidableEq β]
    (inc : α → β → Prop) [∀ a b, Decidable (inc a b)] (t : ℝ) :
    ∀ k : ℕ, ∀ (PL PR C : Finset α) (B0 : Finset β),
      PL.card + PR.card + C.card = k →
      Disjoint PL PR → Disjoint PL C → Disjoint PR C →
      (∀ L ∈ B0,
        (PL.filter (fun p => inc p L)).card = 1 ∧
        (PR.filter (fun p => inc p L)).card = 1 ∧
        (C.filter (fun p => inc p L)).card = 2) →
      ∃ (PL' PR' C' : Finset α) (B' : Finset β),
        PL' ⊆ PL ∧ PR' ⊆ PR ∧ C' ⊆ C ∧ B' ⊆ B0 ∧
        (B0.card : ℝ) ≤ (B'.card : ℝ) +
          ((PL.card + PR.card + C.card - (PL'.card + PR'.card + C'.card) : ℕ) : ℝ) * t ∧
        (∀ L ∈ B',
          (PL'.filter (fun p => inc p L)).card = 1 ∧
          (PR'.filter (fun p => inc p L)).card = 1 ∧
          (C'.filter (fun p => inc p L)).card = 2) ∧
        (∀ p ∈ PL' ∪ PR' ∪ C', t ≤ ((B'.filter (fun L => inc p L)).card : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro PL PR C B0 hk hLR hLC hRC h112
    by_cases hall : ∀ p ∈ PL ∪ PR ∪ C, t ≤ ((B0.filter (fun L => inc p L)).card : ℝ)
    · refine ⟨PL, PR, C, B0, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
        Finset.Subset.refl _, ?_, h112, hall⟩
      simp
    · have hex : ∃ p ∈ PL ∪ PR ∪ C, ((B0.filter (fun L => inc p L)).card : ℝ) < t := by
        by_contra hno
        exact hall fun p hp => not_lt.mp fun hlt => hno ⟨p, hp, hlt⟩
      obtain ⟨p, hpU, hpdeg⟩ := hex
      let PL1 := PL.erase p
      let PR1 := PR.erase p
      let C1 := C.erase p
      let B1 := B0.filter (fun L => ¬ inc p L)
      have hLR1 : Disjoint PL1 PR1 := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hLR (Finset.erase_subset p PL h1) (Finset.erase_subset p PR h2)
      have hLC1 : Disjoint PL1 C1 := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hLC (Finset.erase_subset p PL h1) (Finset.erase_subset p C h2)
      have hRC1 : Disjoint PR1 C1 := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hRC (Finset.erase_subset p PR h1) (Finset.erase_subset p C h2)
      have hcard1 : PL1.card + PR1.card + C1.card + 1 = PL.card + PR.card + C.card := by
        dsimp only [PL1, PR1, C1]
        rcases Finset.mem_union.mp hpU with hpLR | hpC
        · rcases Finset.mem_union.mp hpLR with hpL | hpR
          · have h1 : p ∉ PR := Finset.disjoint_left.mp hLR hpL
            have h2 : p ∉ C := Finset.disjoint_left.mp hLC hpL
            rw [Finset.card_erase_of_mem hpL, Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2]
            have : 1 ≤ PL.card := Finset.one_le_card.mpr ⟨p, hpL⟩
            omega
          · have h1 : p ∉ PL := Finset.disjoint_right.mp hLR hpR
            have h2 : p ∉ C := Finset.disjoint_left.mp hRC hpR
            rw [Finset.erase_eq_of_notMem h1, Finset.card_erase_of_mem hpR, Finset.erase_eq_of_notMem h2]
            have : 1 ≤ PR.card := Finset.one_le_card.mpr ⟨p, hpR⟩
            omega
        · have h1 : p ∉ PL := Finset.disjoint_right.mp hLC hpC
          have h2 : p ∉ PR := Finset.disjoint_right.mp hRC hpC
          rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2, Finset.card_erase_of_mem hpC]
          have : 1 ≤ C.card := Finset.one_le_card.mpr ⟨p, hpC⟩
          omega
      have h112_1 : ∀ L ∈ B1,
          (PL1.filter (fun q => inc q L)).card = 1 ∧
          (PR1.filter (fun q => inc q L)).card = 1 ∧
          (C1.filter (fun q => inc q L)).card = 2 := by
        intro L hL
        obtain ⟨hLB0, hpnotL⟩ := Finset.mem_filter.mp hL
        have hfeq : ∀ X : Finset α, (X.erase p).filter (fun q => inc q L) = X.filter (fun q => inc q L) := by
          intro X; ext q; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hq⟩, hqL⟩ => ⟨hq, hqL⟩, fun ⟨hq, hqL⟩ => ⟨⟨fun h => hpnotL (h ▸ hqL), hq⟩, hqL⟩⟩
        dsimp only [PL1, PR1, C1]
        rw [hfeq PL, hfeq PR, hfeq C]
        exact h112 L hLB0
      obtain ⟨PL', PR', C', B', hPL', hPR', hC', hB', hBcard, h112', hdeg'⟩ :=
        ih (PL1.card + PR1.card + C1.card) (by omega) PL1 PR1 C1 B1 rfl hLR1 hLC1 hRC1 h112_1
      refine ⟨PL', PR', C', B', hPL'.trans (Finset.erase_subset p PL),
        hPR'.trans (Finset.erase_subset p PR), hC'.trans (Finset.erase_subset p C),
        hB'.trans (Finset.filter_subset _ _), ?_, h112', hdeg'⟩
      have hsplitB : (B0.filter (fun L => inc p L)).card + B1.card = B0.card :=
        Finset.card_filter_add_card_filter_not (s := B0) (p := fun L => inc p L)
      have hB0_le : (B0.card : ℝ) ≤ (B1.card : ℝ) + t := by
        have hR : ((B0.filter (fun L => inc p L)).card : ℝ) + (B1.card : ℝ) = (B0.card : ℝ) := by
          exact_mod_cast hsplitB
        linarith
      have hle_sum : PL'.card + PR'.card + C'.card ≤ PL1.card + PR1.card + C1.card := by
        have := Finset.card_le_card hPL'; have := Finset.card_le_card hPR'; have := Finset.card_le_card hC'
        omega
      have hdiff_nat : PL.card + PR.card + C.card - (PL'.card + PR'.card + C'.card) =
          (PL1.card + PR1.card + C1.card - (PL'.card + PR'.card + C'.card)) + 1 := by omega
      have hdiff_R : ((PL.card + PR.card + C.card - (PL'.card + PR'.card + C'.card) : ℕ) : ℝ) =
          ((PL1.card + PR1.card + C1.card - (PL'.card + PR'.card + C'.card) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdiff_nat
      rw [hdiff_R]; linarith

theorem h1_93884 :
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
      0 < η →
      (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
      η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      ∃ (PL PR C : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
        PL ⊆ S ∧ PR ⊆ S ∧ C ⊆ S ∧
        Disjoint PL PR ∧ Disjoint PL C ∧ Disjoint PR C ∧ B' ⊆ B ∧
        (3 * η / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
        (∀ L ∈ B',
          (PL.filter (fun p => p ∈ L)).card = 1 ∧
          (PR.filter (fun p => p ∈ L)).card = 1 ∧
          (C.filter (fun p => p ∈ L)).card = 2) ∧
        (∀ p ∈ PL ∪ PR ∪ C,
          (3 * η / 32) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) := by
  intro S B η hη hB4 hBcard
  -- Step 1: (2, 2) split S = SL0 ⊔ C0 with 6 * |B| ≤ 16 * |B0|
  let good1 : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun SL => B.filter (fun L => (SL.filter (fun p => p ∈ L)).card = 2)
  have hsum1 : 16 * ∑ SL ∈ S.powerset, (good1 SL).card = 6 * S.powerset.card * B.card := by
    have hswap : ∑ SL ∈ S.powerset, (good1 SL).card =
        ∑ L ∈ B, (S.powerset.filter (fun SL => (SL ∩ S.filter (fun p => p ∈ L)).card = 2)).card := by
      have hL : ∀ SL ∈ S.powerset, (good1 SL).card =
          ∑ L ∈ B, if (SL ∩ S.filter (fun p => p ∈ L)).card = 2 then 1 else 0 := by
        intro SL hSL
        have hSLsub : SL ⊆ S := Finset.mem_powerset.mp hSL
        rw [← Finset.card_filter]; congr 1; ext L; simp only [good1, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have heq : SL.filter (fun p => p ∈ L) = SL ∩ S.filter (fun p => p ∈ L) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨hp, hpL⟩ => ⟨hp, hSLsub hp, hpL⟩, fun ⟨hp, _, hpL⟩ => ⟨hp, hpL⟩⟩
        rw [heq]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    have heach : ∀ L ∈ B,
        16 * (S.powerset.filter (fun SL => (SL ∩ S.filter (fun p => p ∈ L)).card = 2)).card =
        6 * S.powerset.card := fun L hL =>
      card_powerset_inter_eq_two S (S.filter (fun p => p ∈ L)) (Finset.filter_subset _ _) (hB4 L hL)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]; ring
  obtain ⟨SL0, hSL0_mem, hSL0_ge⟩ : ∃ SL0 ∈ S.powerset, 6 * B.card ≤ 16 * (good1 SL0).card := by
    by_contra hall
    have hlt : ∀ SL ∈ S.powerset, 16 * (good1 SL).card < 6 * B.card := fun SL hSL =>
      lt_of_not_ge fun hge => hall ⟨SL, hSL, hge⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset S⟩ hlt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hsum1] at hsum_lt
    have : S.powerset.card * (6 * B.card) = 6 * S.powerset.card * B.card := by ring
    omega
  have hSL0_sub : SL0 ⊆ S := Finset.mem_powerset.mp hSL0_mem
  let C0 := S \ SL0
  let B0 := good1 SL0
  have hdisj_SC : Disjoint SL0 C0 := Finset.disjoint_sdiff
  have h22_0 : ∀ L ∈ B0, (SL0.filter (fun p => p ∈ L)).card = 2 ∧ (C0.filter (fun p => p ∈ L)).card = 2 := by
    intro L hL
    obtain ⟨hLB, hL2⟩ := Finset.mem_filter.mp hL
    refine ⟨hL2, ?_⟩
    have hunion : SL0.filter (fun p => p ∈ L) ∪ C0.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
      ext p; simp only [C0, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hp, hpL⟩ | ⟨⟨hp, _⟩, hpL⟩); exact ⟨hSL0_sub hp, hpL⟩; exact ⟨hp, hpL⟩
      · rintro ⟨hp, hpL⟩; by_cases h : p ∈ SL0; exact Or.inl ⟨h, hpL⟩; exact Or.inr ⟨⟨hp, h⟩, hpL⟩
    have hdisjF : Disjoint (SL0.filter (fun p => p ∈ L)) (C0.filter (fun p => p ∈ L)) :=
      Finset.disjoint_left.mpr fun x hxL hxR =>
        Finset.disjoint_left.mp hdisj_SC (Finset.mem_filter.mp hxL).1 (Finset.mem_filter.mp hxR).1
    have hsum4 : (SL0.filter (fun p => p ∈ L)).card + (C0.filter (fun p => p ∈ L)).card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisjF, hunion, hB4 L hLB]
    omega
  -- Step 2: (1, 1) split SL0 = PL0 ⊔ PR0 with |B0| ≤ 2 * |B1|
  let good2 : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun PL => B0.filter (fun L => (PL.filter (fun p => p ∈ L)).card = 1)
  have hsum2 : 2 * ∑ PL ∈ SL0.powerset, (good2 PL).card = SL0.powerset.card * B0.card := by
    have hswap : ∑ PL ∈ SL0.powerset, (good2 PL).card =
        ∑ L ∈ B0, (SL0.powerset.filter (fun PL => (PL ∩ SL0.filter (fun p => p ∈ L)).card = 1)).card := by
      have hL : ∀ PL ∈ SL0.powerset, (good2 PL).card =
          ∑ L ∈ B0, if (PL ∩ SL0.filter (fun p => p ∈ L)).card = 1 then 1 else 0 := by
        intro PL hPL
        have hPLsub : PL ⊆ SL0 := Finset.mem_powerset.mp hPL
        rw [← Finset.card_filter]; congr 1; ext L; simp only [good2, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have heq : PL.filter (fun p => p ∈ L) = PL ∩ SL0.filter (fun p => p ∈ L) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨hp, hpL⟩ => ⟨hp, hPLsub hp, hpL⟩, fun ⟨hp, _, hpL⟩ => ⟨hp, hpL⟩⟩
        rw [heq]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    have heach : ∀ L ∈ B0,
        2 * (SL0.powerset.filter (fun PL => (PL ∩ SL0.filter (fun p => p ∈ L)).card = 1)).card =
        SL0.powerset.card := fun L hL =>
      card_powerset_inter_eq_one_of_two SL0 (SL0.filter (fun p => p ∈ L)) (Finset.filter_subset _ _) (h22_0 L hL).1
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]; ring
  obtain ⟨PL0, hPL0_mem, hPL0_ge⟩ : ∃ PL0 ∈ SL0.powerset, B0.card ≤ 2 * (good2 PL0).card := by
    by_contra hall
    have hlt : ∀ PL ∈ SL0.powerset, 2 * (good2 PL).card < B0.card := fun PL hPL =>
      lt_of_not_ge fun hge => hall ⟨PL, hPL, hge⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset SL0⟩ hlt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hsum2] at hsum_lt
    omega
  have hPL0_sub : PL0 ⊆ SL0 := Finset.mem_powerset.mp hPL0_mem
  let PR0 := SL0 \ PL0
  let B1 := good2 PL0
  have hLR0 : Disjoint PL0 PR0 := Finset.disjoint_sdiff
  have hLC0 : Disjoint PL0 C0 := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp hdisj_SC (hPL0_sub h1) h2
  have hRC0 : Disjoint PR0 C0 := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp hdisj_SC (Finset.sdiff_subset h1) h2
  have h112_0 : ∀ L ∈ B1,
      (PL0.filter (fun p => p ∈ L)).card = 1 ∧
      (PR0.filter (fun p => p ∈ L)).card = 1 ∧
      (C0.filter (fun p => p ∈ L)).card = 2 := by
    intro L hL
    obtain ⟨hLB0, hL1⟩ := Finset.mem_filter.mp hL
    refine ⟨hL1, ?_, (h22_0 L hLB0).2⟩
    have hunion : PL0.filter (fun p => p ∈ L) ∪ PR0.filter (fun p => p ∈ L) = SL0.filter (fun p => p ∈ L) := by
      ext p; simp only [PR0, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hp, hpL⟩ | ⟨⟨hp, _⟩, hpL⟩); exact ⟨hPL0_sub hp, hpL⟩; exact ⟨hp, hpL⟩
      · rintro ⟨hp, hpL⟩; by_cases h : p ∈ PL0; exact Or.inl ⟨h, hpL⟩; exact Or.inr ⟨⟨hp, h⟩, hpL⟩
    have hdisjF : Disjoint (PL0.filter (fun p => p ∈ L)) (PR0.filter (fun p => p ∈ L)) :=
      Finset.disjoint_left.mpr fun x hxL hxR =>
        Finset.disjoint_left.mp hLR0 (Finset.mem_filter.mp hxL).1 (Finset.mem_filter.mp hxR).1
    have hsum2' : (PL0.filter (fun p => p ∈ L)).card + (PR0.filter (fun p => p ∈ L)).card = 2 := by
      rw [← Finset.card_union_of_disjoint hdisjF, hunion, (h22_0 L hLB0).1]
    omega
  -- Step 3: Greedy min-degree pruning at threshold t = (3 * η / 32) * |S|
  set t : ℝ := (3 * η / 32) * (S.card : ℝ)
  have ht : 0 ≤ t := by positivity
  obtain ⟨PL', PR', C', B', hPL', hPR', hC', hB', hBprune, h112', hdeg'⟩ :=
    prune_tripartite (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L) t
      (PL0.card + PR0.card + C0.card) PL0 PR0 C0 B1 rfl hLR0 hLC0 hRC0 h112_0
  have hsum_SL : PL0.card + PR0.card = SL0.card := by
    rw [← Finset.card_union_of_disjoint hLR0, Finset.union_sdiff_of_subset hPL0_sub]
  have hsum_S : PL0.card + PR0.card + C0.card = S.card := by
    rw [hsum_SL, ← Finset.card_union_of_disjoint hdisj_SC, Finset.union_sdiff_of_subset hSL0_sub]
  have hB1_ge : (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B1.card : ℝ) := by
    have h1 : 6 * (B.card : ℝ) ≤ 16 * (B0.card : ℝ) := by exact_mod_cast hSL0_ge
    have h2 : (B0.card : ℝ) ≤ 2 * (B1.card : ℝ) := by exact_mod_cast hPL0_ge
    linarith
  have hdiff_le : ((PL0.card + PR0.card + C0.card - (PL'.card + PR'.card + C'.card) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (show PL0.card + PR0.card + C0.card - (PL'.card + PR'.card + C'.card) ≤ S.card by omega)
  have hB'_ge : (3 * η / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by
    have hmul : ((PL0.card + PR0.card + C0.card - (PL'.card + PR'.card + C'.card) : ℕ) : ℝ) * t ≤ (S.card : ℝ) * t :=
      mul_le_mul_of_nonneg_right hdiff_le ht
    have hSt : (S.card : ℝ) * t = (3 * η / 32) * (S.card : ℝ) ^ 2 := by dsimp [t]; ring
    linarith
  have hLR' : Disjoint PL' PR' := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp hLR0 (hPL' h1) (hPR' h2)
  have hLC' : Disjoint PL' C' := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp hLC0 (hPL' h1) (hC' h2)
  have hRC' : Disjoint PR' C' := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp hRC0 (hPR' h1) (hC' h2)
  exact ⟨PL', PR', C', B',
    hPL'.trans (hPL0_sub.trans hSL0_sub),
    hPR'.trans (Finset.sdiff_subset.trans hSL0_sub),
    hC'.trans Finset.sdiff_subset,
    hLR', hLC', hRC',
    hB'.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
    hB'_ge, h112', hdeg'⟩


end OMA.P_Erdos101_erdos_101_R27_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R27.H1 :=
  OMA.P_Erdos101_erdos_101_R27_H1.h1_93884
