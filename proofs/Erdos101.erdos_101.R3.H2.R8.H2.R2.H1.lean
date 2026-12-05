import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R2
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2.H1 := by
  intro T B L p w hN hBT hL hBL hinj hp hw hsep
  have hpB : ∀ i, p i ∉ B := fun i => (mem_sdiff.mp (hp i).1).2
  have hpT : ∀ i, p i ∈ T := fun i => (mem_sdiff.mp (hp i).1).1
  have hwT : ∀ i j, w i j ∈ T := fun i j => hBT ((hw i).1 j)
  have hpw : ∀ i k j, p i ≠ w k j := fun i k j h => hpB i (h ▸ (hw k).1 j)
  obtain ⟨K, hK⟩ : ∃ K : Finset ℝ²,
      K = univ.image p ∪ univ.image (fun q : Fin 4 × Fin 4 => w q.1 q.2) := ⟨_, rfl⟩
  have hpK : ∀ i, p i ∈ K := fun i => by
    rw [hK]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hwK : ∀ i j, w i j ∈ K := fun i j => by
    rw [hK]
    exact mem_union_right _ (mem_image_of_mem (fun q : Fin 4 × Fin 4 => w q.1 q.2) (mem_univ (i, j)))
  -- A point of `K` on a secant of `i` is one of the three prescribed points.
  have key : ∀ i (a b c d : Fin 4), w i a ≠ w i b →
      line[ℝ, w i a, w i b] ≠ line[ℝ, w i c, w i d] →
      p i ∈ line[ℝ, w i a, w i b] → p i ∈ line[ℝ, w i c, w i d] →
      (∀ j : Fin 4, j = a ∨ j = b ∨ j = c ∨ j = d) →
      ∀ x ∈ K, x ∈ line[ℝ, w i a, w i b] → x = p i ∨ x = w i a ∨ x = w i b := by
    intro i a b c d hab hne hpa hpc hall x hxK hx
    have hsame : ∀ y, y ∈ line[ℝ, w i c, w i d] → y ∈ line[ℝ, w i a, w i b] →
        y ≠ p i → False := by
      intro y hyc hya hyp
      apply hne
      rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hpa hya hyp.symm,
        affineSpan_pair_eq_of_mem_of_mem_of_ne hpc hyc hyp.symm]
    rw [hK] at hxK
    rcases mem_union.mp hxK with h | h
    · obtain ⟨k, -, rfl⟩ := mem_image.mp h
      by_cases hk : k = i
      · subst hk; exact Or.inl rfl
      · exfalso
        have e1 : line[ℝ, p i, p k] = line[ℝ, w i a, w i b] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne hpa hx (hinj.ne (Ne.symm hk))
        have e2 : line[ℝ, p i, p k] = L :=
          OMA.R_Erdos101_erdos_101_R3_H2_R8.line_through hL (hp i).2 (hp k).2
            (hinj.ne (Ne.symm hk))
        have hwL : w i a ∈ L := by
          rw [← e2, e1]; exact left_mem_affineSpan_pair ℝ _ _
        exact hBL _ ((hw i).1 a) hwL
    · obtain ⟨⟨k, j⟩, -, rfl⟩ := mem_image.mp h
      by_cases hk : k = i
      · subst hk
        rcases hall j with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hsame _ (left_mem_affineSpan_pair ℝ _ _) hx (hpw k k j).symm).elim
        · exact (hsame _ (right_mem_affineSpan_pair ℝ _ _) hx (hpw k k j).symm).elim
      · exact (hsep i k (Ne.symm hk) a b j hab hx).elim
  have key01 : ∀ i, ∀ x ∈ K, x ∈ line[ℝ, w i 0, w i 1] →
      x = p i ∨ x = w i 0 ∨ x = w i 1 := fun i =>
    key i 0 1 2 3 (hw i).2.1 (hw i).2.2.2.1 (hw i).2.2.2.2.1 (hw i).2.2.2.2.2
      (by decide)
  have key23 : ∀ i, ∀ x ∈ K, x ∈ line[ℝ, w i 2, w i 3] →
      x = p i ∨ x = w i 2 ∨ x = w i 3 := fun i =>
    key i 2 3 0 1 (hw i).2.2.1 (Ne.symm (hw i).2.2.2.1) (hw i).2.2.2.2.2
      (hw i).2.2.2.2.1 (by decide)
  -- Each secant meets `T` in at most one point beyond its three prescribed points.
  have hpiece : ∀ i (a b : Fin 4), w i a ≠ w i b → p i ∈ line[ℝ, w i a, w i b] →
      (T.filter (fun x => x ∈ line[ℝ, w i a, w i b]) \ {p i, w i a, w i b}).card ≤ 1 := by
    intro i a b hab hpi
    have hsub : ({p i, w i a, w i b} : Finset ℝ²) ⊆
        T.filter (fun x => x ∈ line[ℝ, w i a, w i b]) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hpT i, hpi⟩
      · exact mem_filter.mpr ⟨hwT i a, left_mem_affineSpan_pair ℝ _ _⟩
      · exact mem_filter.mpr ⟨hwT i b, right_mem_affineSpan_pair ℝ _ _⟩
    have h3 : ({p i, w i a, w i b} : Finset ℝ²).card = 3 :=
      card_eq_three.mpr ⟨p i, w i a, w i b, hpw i i a, hpw i i b, hab, rfl⟩
    have h4 := OMA.R_Erdos101_erdos_101_R3_H2_R8.line_cap_four hN (w i a) (w i b)
    have := card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨D, hD⟩ : ∃ D : Finset ℝ², D = univ.biUnion (fun i : Fin 4 =>
      (T.filter (fun x => x ∈ line[ℝ, w i 0, w i 1]) \ {p i, w i 0, w i 1}) ∪
      (T.filter (fun x => x ∈ line[ℝ, w i 2, w i 3]) \ {p i, w i 2, w i 3})) := ⟨_, rfl⟩
  refine ⟨K, ?_, D, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hK] at hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨k, -, rfl⟩ := mem_image.mp h; exact hpT k
    · obtain ⟨⟨k, j⟩, -, rfl⟩ := mem_image.mp h; exact hwT k j
  · intro x hx
    rw [hD] at hx
    obtain ⟨i, -, h⟩ := mem_biUnion.mp hx
    rcases mem_union.mp h with h | h
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1
  · rw [disjoint_left]
    intro x hxK hxD
    rw [hD] at hxD
    obtain ⟨i, -, h⟩ := mem_biUnion.mp hxD
    rcases mem_union.mp h with h | h
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp h
      apply h2
      rcases key01 i x hxK (mem_filter.mp h1).2 with rfl | rfl | rfl <;> simp
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp h
      apply h2
      rcases key23 i x hxK (mem_filter.mp h1).2 with rfl | rfl | rfl <;> simp
  · rw [hK]
    calc (univ.image p ∪ univ.image (fun q : Fin 4 × Fin 4 => w q.1 q.2)).card
        ≤ (univ.image p).card + (univ.image (fun q : Fin 4 × Fin 4 => w q.1 q.2)).card :=
          card_union_le _ _
      _ ≤ (univ : Finset (Fin 4)).card + (univ : Finset (Fin 4 × Fin 4)).card :=
          Nat.add_le_add card_image_le card_image_le
      _ = 20 := by simp
  · rw [hD]
    calc _ ≤ ∑ i : Fin 4,
          ((T.filter (fun x => x ∈ line[ℝ, w i 0, w i 1]) \ {p i, w i 0, w i 1}) ∪
          (T.filter (fun x => x ∈ line[ℝ, w i 2, w i 3]) \ {p i, w i 2, w i 3})).card :=
          card_biUnion_le
      _ ≤ ∑ _i : Fin 4, 2 := by
          apply sum_le_sum
          intro i _
          have e1 := hpiece i 0 1 (hw i).2.1 (hw i).2.2.2.2.1
          have e2 := hpiece i 2 3 (hw i).2.2.1 (hw i).2.2.2.2.2
          exact (card_union_le _ _).trans (by omega)
      _ = 8 := by simp
  · intro X hKX hXD i
    have hout : ∀ x ∈ X, x ∉ D := fun x hx => (mem_sdiff.mp (hXD hx)).2
    have hinT : ∀ x ∈ X, x ∈ T := fun x hx => (mem_sdiff.mp (hXD hx)).1
    refine ⟨hKX (hpK i), fun j => hKX (hwK i j), ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hxX, hxl⟩ := mem_filter.mp hx
        by_contra hS
        apply hout x hxX
        rw [hD]
        exact mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _
          (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hinT x hxX, hxl⟩, hS⟩)⟩
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hKX (hpK i), (hw i).2.2.2.2.1⟩
        · exact mem_filter.mpr ⟨hKX (hwK i 0), left_mem_affineSpan_pair ℝ _ _⟩
        · exact mem_filter.mpr ⟨hKX (hwK i 1), right_mem_affineSpan_pair ℝ _ _⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hxX, hxl⟩ := mem_filter.mp hx
        by_contra hS
        apply hout x hxX
        rw [hD]
        exact mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _
          (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hinT x hxX, hxl⟩, hS⟩)⟩
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hKX (hpK i), (hw i).2.2.2.2.2⟩
        · exact mem_filter.mpr ⟨hKX (hwK i 2), left_mem_affineSpan_pair ℝ _ _⟩
        · exact mem_filter.mpr ⟨hKX (hwK i 3), right_mem_affineSpan_pair ℝ _ _⟩
