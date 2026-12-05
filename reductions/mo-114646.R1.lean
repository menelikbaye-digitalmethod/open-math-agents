import OMAStatements.S_mo_114646

-- Credit: @Venkat-RJ
-- Adjacent rotation is the disjointness observation in David Ellis's
-- survey of intersection problems (section 5, Kalai's conjecture).
-- https://davidellis2.wordpress.com/wp-content/uploads/2021/07/bcc-ellis-survey-shorter.pdf
-- Four consecutive rotations give a quantitative constraint on the second-
-- and third-rotation overlaps of every counterexample.
namespace OMA.R_mo_114646_R1
open OMA.S_mo_114646

/-- The upper bound from the classical Catalan enumeration of the triangulations. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ A : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ A, IsTriangulation n T) → A.card ≤ catalan (n - 2)

/-- Only families with sufficiently large second- and third-rotation overlaps
can violate the Catalan bound. The threshold is positive for every n ≥ 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) →
    (∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) →
    (let r := fun d : ℕ × ℕ =>
       if d.1 < d.2 ∧ d.2 < n then
         if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1)
       else d
     let R := Finset.image r
     let S₂ := (S.image R).image R
     6 * catalan (n - 3) + 4 * (n - 1) ≤
       (n - 1) * (2 * (S ∩ S₂).card + (S ∩ S₂.image R).card)) →
    S.card ≤ catalan (n - 3)

/-- The cyclic shift is injective, preserves triangulations and carries
every triangulation to one with no shared diagonal. -/
lemma rotate_tri (n : ℕ) (r : ℕ × ℕ → ℕ × ℕ)
    (hr : ∀ d, r d = if d.1 < d.2 ∧ d.2 < n then
        if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1)
      else d) :
    Function.Injective r ∧ ∀ (T : Finset (ℕ × ℕ)), IsTriangulation n T →
      IsTriangulation n (T.image r) ∧ Disjoint T (T.image r) := by
  have hinj : Function.Injective r := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    rw [hr, hr] at he
    dsimp only at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega
  refine ⟨hinj, ?_⟩
  intro T ht
  have hrot (d : ℕ × ℕ) (hd : d ∈ T) : r d =
      if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1) := by
    rw [hr, if_pos ⟨(ht.2.1 _ hd).1, (ht.2.1 _ hd).2.1⟩]
  constructor
  · refine ⟨(Finset.card_image_of_injective T hinj).trans ht.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      have hg := ht.2.1 d hd
      rw [hrot d hd]
      unfold IsDiagonal at *
      split_ifs <;> dsimp only <;> simp only [false_and, not_false_eq_true, and_true] <;> omega
    · intro a ha b hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      have hg := ht.2.2 d hd e he
      have hdg := ht.2.1 d hd
      have heg := ht.2.1 e he
      rw [hrot d hd, hrot e he]
      unfold IsDiagonal at hdg heg
      unfold Cross at hg ⊢
      split_ifs <;> dsimp only <;> omega
  · apply Finset.disjoint_left.mpr
    intro a ha hrange
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hrange
    have no := ht.2.2 d hd (r d) ha
    have hg := ht.2.1 d hd
    rw [hrot d hd] at no
    unfold Cross at no
    unfold IsDiagonal at hg
    split_ifs at no <;> dsimp only at no <;> omega

/-- Exact inclusion-exclusion for four consecutive images when consecutive
images are disjoint. Only the second and third shifts can meet S. -/
private lemma four_images {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hf : Function.Injective f) (h₁ : Disjoint S (S.image f)) :
    let A := S.image f
    let B := A.image f
    let C := B.image f
    (S ∪ A ∪ B ∪ C).card + 2 * (S ∩ B).card + (S ∩ C).card = 4 * S.card := by
  let A := S.image f
  let B := A.image f
  let C := B.image f
  change (S ∪ A ∪ B ∪ C).card + 2 * (S ∩ B).card + (S ∩ C).card = _
  have zero_image {U V : Finset α} (hz : U ∩ V = ∅) :
      U.image f ∩ V.image f = ∅ := by rw [← Finset.image_inter _ _ hf, hz]; simp
  have hSA : S ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h₁
  have hAB : A ∩ B = ∅ := zero_image hSA
  have hBC : B ∩ C = ∅ := zero_image hAB
  have hAC : (A ∩ C).card = (S ∩ B).card := by
    change (S.image f ∩ B.image f).card = _
    rw [← Finset.image_inter _ _ hf, Finset.card_image_of_injective _ hf]
  have d : Disjoint (S ∩ C) (A ∩ C) := h₁.mono Finset.inter_subset_left Finset.inter_subset_left
  have c₁ := Finset.card_union_add_card_inter S A
  have c₂ := Finset.card_union_add_card_inter (S ∪ A) B
  have c₃ := Finset.card_union_add_card_inter (S ∪ A ∪ B) C
  rw [hSA, Finset.card_empty] at c₁
  rw [Finset.union_inter_distrib_right, hAB, Finset.union_empty] at c₂
  rw [Finset.union_inter_distrib_right, hBC, Finset.union_empty,
    Finset.union_inter_distrib_right, Finset.card_union_of_disjoint d, hAC] at c₃
  have hA : A.card = S.card := Finset.card_image_of_injective _ hf
  have hB : B.card = A.card := Finset.card_image_of_injective _ hf
  have hC : C.card = B.card := Finset.card_image_of_injective _ hf
  omega

private lemma catalan_ratio (m : ℕ) :
    (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [← succ_mul_catalan_eq_centralBinom (m + 1), ← succ_mul_catalan_eq_centralBinom m] at h
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+1)
  calc
    (m + 1) * ((m + 2) * catalan (m + 1)) = 2 * (2 * m + 1) * ((m + 1) * catalan m) := h
    _ = (m + 1) * (2 * (2 * m + 1) * catalan m) := by ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_114646.main := by
  intro hcount hpair n hn S hT hmeet
  let r := fun d : ℕ × ℕ =>
    if d.1 < d.2 ∧ d.2 < n then
      if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1)
    else d
  let R := Finset.image r
  obtain ⟨hir, hrot⟩ := rotate_tri n r (fun _ => rfl)
  have hiR : Function.Injective R := Finset.image_injective hir
  have h₁ : Disjoint S (S.image R) := by
    apply Finset.disjoint_left.mpr
    intro U hU hmem
    obtain ⟨T, hT', rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨d, hd⟩ := hmeet T hT' _ hU
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_inter.mp hd
    exact Finset.disjoint_left.mp (hrot T (hT T hT')).2 hd₁ hd₂
  by_contra! hbad
  apply (not_le_of_gt hbad)
  apply hpair n hn S hT hmeet
  let overlap := 2 * (S ∩ (S.image R).image R).card + (S ∩ ((S.image R).image R).image R).card
  change 6 * catalan (n - 3) + 4 * (n - 1) ≤ (n - 1) * overlap
  have closed (A : Finset (Finset (ℕ × ℕ))) (hA : ∀ T ∈ A, IsTriangulation n T) :
      ∀ T ∈ A.image R, IsTriangulation n T := by
    intro T ht
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp ht
    exact (hrot U (hA U hU)).1
  let D := S ∪ S.image R ∪ (S.image R).image R ∪ ((S.image R).image R).image R
  have hD : ∀ T ∈ D, IsTriangulation n T := by
    intro T ht
    simp only [D, Finset.mem_union] at ht
    rcases ht with ((h | h) | h) | h
    · exact hT T h
    · exact closed _ hT _ h
    · exact closed _ (closed _ hT) _ h
    · exact closed _ (closed _ (closed _ hT)) _ h
  have hb := hcount n hn D hD
  have hc := four_images S R hiR h₁
  change D.card + 2 * (S ∩ (S.image R).image R).card +
    (S ∩ ((S.image R).image R).image R).card = 4 * S.card at hc
  have cover : 4 * (catalan (n - 3) + 1) ≤ catalan (n - 2) + overlap := by
    dsimp [overlap]
    omega
  have scaled := Nat.mul_le_mul_left (n - 1) cover
  have hr := catalan_ratio (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega, show n - 3 + 2 = n - 1 by omega] at hr
  rw [show n - 1 = (n - 3) + 2 by omega] at hr scaled ⊢
  nlinarith only [hr, scaled]

end OMA.R_mo_114646_R1
