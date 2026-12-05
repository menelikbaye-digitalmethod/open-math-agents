import OMAStatements.S_mo_350107
import Mathlib

namespace OMA.Helpers

open Finset OMA.S_mo_350107

/-- Coordinates where the two reference words differ and the word `w` moved away from `x0`. -/
def mo350107S1 {k : ℕ} (x0 y0 w : Fin k → Bool) : ℕ :=
  (univ.filter fun j => x0 j ≠ y0 j ∧ w j ≠ x0 j).card

/-- Coordinates where the two reference words agree and the word `w` moved away from `x0`. -/
def mo350107S2 {k : ℕ} (x0 y0 w : Fin k → Bool) : ℕ :=
  (univ.filter fun j => x0 j = y0 j ∧ w j ≠ x0 j).card

lemma mo350107S1_lt {k : ℕ} (x0 y0 w : Fin k → Bool) : mo350107S1 x0 y0 w < k + 1 := by
  have := card_le_univ (univ.filter fun j => x0 j ≠ y0 j ∧ w j ≠ x0 j)
  simp only [Fintype.card_fin] at this
  unfold mo350107S1; omega

lemma mo350107S2_lt {k : ℕ} (x0 y0 w : Fin k → Bool) : mo350107S2 x0 y0 w < k + 1 := by
  have := card_le_univ (univ.filter fun j => x0 j = y0 j ∧ w j ≠ x0 j)
  simp only [Fintype.card_fin] at this
  unfold mo350107S2; omega

lemma mo350107_ham_x {k : ℕ} (x0 y0 w : Fin k → Bool) :
    hamming x0 w = mo350107S1 x0 y0 w + mo350107S2 x0 y0 w := by
  unfold hamming mo350107S1 mo350107S2
  rw [← card_union_of_disjoint]
  · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      by_cases hxy : x0 j = y0 j
      · exact Or.inr ⟨hxy, fun e => h e.symm⟩
      · exact Or.inl ⟨hxy, fun e => h e.symm⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact fun e => h e.symm
  · rw [disjoint_filter]; intro j _ h1 h2; exact h1.1 h2.1

lemma mo350107_ham_y {k : ℕ} (x0 y0 w : Fin k → Bool) :
    hamming y0 w = hamming x0 y0 - mo350107S1 x0 y0 w + mo350107S2 x0 y0 w := by
  have h1 : hamming y0 w = (univ.filter fun j => x0 j ≠ y0 j ∧ ¬ w j ≠ x0 j).card +
      mo350107S2 x0 y0 w := by
    unfold hamming mo350107S2
    rw [← card_union_of_disjoint]
    · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
      cases x0 j <;> cases y0 j <;> cases w j <;> simp
    · rw [disjoint_filter]; intro j _ h1 h2; exact h1.1 h2.1
  have h2 : (univ.filter fun j => x0 j ≠ y0 j ∧ ¬ w j ≠ x0 j).card + mo350107S1 x0 y0 w =
      hamming x0 y0 := by
    unfold hamming mo350107S1
    rw [← card_union_of_disjoint]
    · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
      tauto
    · rw [disjoint_filter]; intro j _ h1 h2; exact h1.2 h2.2
  omega

lemma mo350107_blk {k : ℕ} (x0 y0 : Fin k → Bool) (s1 s2 : ℕ) :
    (univ.filter fun w : Fin k → Bool => mo350107S1 x0 y0 w = s1 ∧ mo350107S2 x0 y0 w = s2).card
      = (hamming x0 y0).choose s1 * (k - hamming x0 y0).choose s2 := by
  classical
  set D : Finset (Fin k) := univ.filter fun j => x0 j ≠ y0 j with hDdef
  have hD : hamming x0 y0 = D.card := rfl
  have hDc : k - D.card = Dᶜ.card := by rw [card_compl, Fintype.card_fin]
  have e1 : ∀ w : Fin k → Bool, mo350107S1 x0 y0 w = (D.filter fun j => w j ≠ x0 j).card := by
    intro w; unfold mo350107S1; rw [hDdef, filter_filter]
  have e2 : ∀ w : Fin k → Bool, mo350107S2 x0 y0 w = (Dᶜ.filter fun j => w j ≠ x0 j).card := by
    intro w; unfold mo350107S2; congr 1; ext j
    simp [hDdef]
  rw [hD, hDc, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_nbij' (fun w => (D.filter fun j => w j ≠ x0 j, Dᶜ.filter fun j => w j ≠ x0 j))
    (fun p j => if j ∈ p.1 ∪ p.2 then !x0 j else x0 j)
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨filter_subset _ _, ?_⟩, ⟨filter_subset _ _, ?_⟩⟩
    · rw [← e1]; exact hw.1
    · rw [← e2]; exact hw.2
  · rintro ⟨A, B⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨hA, hA1⟩, ⟨hB, hB2⟩⟩ := hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have fA : (D.filter fun j => (if j ∈ A ∪ B then !x0 j else x0 j) ≠ x0 j) = A := by
      ext j; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hj, h⟩
        by_cases hjA : j ∈ A
        · exact hjA
        · by_cases hjB : j ∈ B
          · exact absurd hj (mem_compl.mp (hB hjB))
          · simp [hjA, hjB] at h
      · intro hjA; refine ⟨hA hjA, ?_⟩; simp [hjA]
    have fB : (Dᶜ.filter fun j => (if j ∈ A ∪ B then !x0 j else x0 j) ≠ x0 j) = B := by
      ext j; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hj, h⟩
        by_cases hjB : j ∈ B
        · exact hjB
        · by_cases hjA : j ∈ A
          · exact absurd (hA hjA) (mem_compl.mp hj)
          · simp [hjA, hjB] at h
      · intro hjB; refine ⟨hB hjB, ?_⟩; simp [hjB]
    exact ⟨by rw [e1, fA, hA1], by rw [e2, fB, hB2]⟩
  · intro w _
    funext j
    simp only [mem_union, mem_filter, mem_compl]
    by_cases hj : j ∈ D
    · by_cases h : w j = x0 j
      · simp [hj, h]
      · simp [hj, h]; cases hw : w j <;> cases hx : x0 j <;> simp_all
    · by_cases h : w j = x0 j
      · simp [hj, h]
      · simp [hj, h]; cases hw : w j <;> cases hx : x0 j <;> simp_all
  · rintro ⟨A, B⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨hA, -⟩, ⟨hB, -⟩⟩ := hp
    simp only [Prod.mk.injEq]
    constructor
    · ext j; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hj, h⟩
        by_cases hjA : j ∈ A
        · exact hjA
        · by_cases hjB : j ∈ B
          · exact absurd hj (mem_compl.mp (hB hjB))
          · simp [hjA, hjB] at h
      · intro hjA; refine ⟨hA hjA, ?_⟩; simp [hjA]
    · ext j; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hj, h⟩
        by_cases hjB : j ∈ B
        · exact hjB
        · by_cases hjA : j ∈ A
          · exact absurd (hA hjA) (mem_compl.mp hj)
          · simp [hjA, hjB] at h
      · intro hjB; refine ⟨hB hjB, ?_⟩; simp [hjB]

end OMA.Helpers

open Finset OMA.S_mo_350107 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_350107.main := by
  intro m k x y a b c
  classical
  let sig : Blocks m k → Signature m k := fun z i =>
    (⟨mo350107S1 (x i) (y i) (z i), mo350107S1_lt _ _ _⟩,
      ⟨mo350107S2 (x i) (y i) (z i), mo350107S2_lt _ _ _⟩)
  have hfit : ∀ z : Blocks m k,
      Fits (fun i => hamming (x i) (z i)) (fun i => hamming (y i) (z i)) a b c ↔
      Fits (fun i => ((sig z) i).1.val + ((sig z) i).2.val)
        (fun i => hamming (x i) (y i) - ((sig z) i).1.val + ((sig z) i).2.val) a b c := by
    intro z
    have h1 : (fun i => hamming (x i) (z i)) =
        (fun i => ((sig z) i).1.val + ((sig z) i).2.val) := by
      funext i; exact mo350107_ham_x _ _ _
    have h2 : (fun i => hamming (y i) (z i)) =
        (fun i => hamming (x i) (y i) - ((sig z) i).1.val + ((sig z) i).2.val) := by
      funext i; exact mo350107_ham_y _ _ _
    rw [h1, h2]
  have hfib : ∀ s : Signature m k, (univ.filter fun z : Blocks m k => sig z = s).card =
      ∏ i, (hamming (x i) (y i)).choose (s i).1.val *
        (k - hamming (x i) (y i)).choose (s i).2.val := by
    intro s
    have : (univ.filter fun z : Blocks m k => sig z = s) =
        Fintype.piFinset (fun i => univ.filter fun w : Fin k → Bool =>
          mo350107S1 (x i) (y i) w = (s i).1.val ∧ mo350107S2 (x i) (y i) w = (s i).2.val) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i; rw [← h]; exact ⟨rfl, rfl⟩
      · intro h; funext i
        exact Prod.ext (Fin.ext (h i).1) (Fin.ext (h i).2)
    rw [this, Fintype.card_piFinset]
    exact prod_congr rfl (fun i _ => mo350107_blk _ _ _ _)
  unfold answerCount countFromDistances
  rw [card_eq_sum_card_fiberwise (f := sig) (t := univ.filter fun s : Signature m k =>
      Fits (fun i => (s i).1.val + (s i).2.val)
        (fun i => hamming (x i) (y i) - (s i).1.val + (s i).2.val) a b c)]
  · apply sum_congr rfl
    intro s hs
    rw [mem_filter] at hs
    rw [← hfib s]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [hfit, h]; exact hs.2
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    exact (hfit z).mp hz
-- Re-run after the statement or reduction merged upstream.
