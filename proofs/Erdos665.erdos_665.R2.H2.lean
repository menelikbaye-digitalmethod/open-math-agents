import OMAReductions.R_Erdos665_erdos_665_R2
import Mathlib

/-! Truncation of a projective plane of order q: delete a point p, r complete
lines through p, and s further points taken from the bounded-load set A first.
The traces of the lines on the n remaining points form the design. -/
namespace OMA.Aux_Erdos665_erdos_665_R2_H2
open Configuration Finset
open scoped Classical

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

lemma card_line (l : L) :
    (univ.filter (fun x : P => x ∈ l)).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma card_pencil (p : P) :
    (univ.filter (fun l : L => p ∈ l)).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.lineCount_eq L p, lineCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma card_line_erase (m : L) (p : P) (hp : p ∈ m) :
    (univ.filter (fun x : P => x ∈ m ∧ x ≠ p)).card = ProjectivePlane.order P L := by
  have h : univ.filter (fun x : P => x ∈ m ∧ x ≠ p)
      = (univ.filter (fun x : P => x ∈ m)).erase p := by
    ext x; simp [and_comm]
  rw [h, card_erase_of_mem (by simp [hp]), card_line]; simp

lemma card_meet (l m : L) (h : l ≠ m) :
    (univ.filter (fun x : P => x ∈ l ∧ x ∈ m)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact (Nondegenerate.eq_or_eq ha.1 hb.1 ha.2 hb.2).resolve_right h

end OMA.Aux_Erdos665_erdos_665_R2_H2

open OMA.Aux_Erdos665_erdos_665_R2_H2 Configuration Finset in
theorem OMA.solution : OMA.R_Erdos665_erdos_665_R2.H2 := by
  classical
  intro P L _ _ _ _ q n K r s hq A hA hK hn hsize hr hs
  have hcardP : Fintype.card P = q ^ 2 + q + 1 := by
    rw [← hq]; exact ProjectivePlane.card_points P L
  obtain ⟨p⟩ : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq
    (s := univ.filter (fun l : L => p ∈ l)) (n := r) (by rw [card_pencil, hq]; exact hr)
  have hRp : ∀ m ∈ R, p ∈ m := fun m hm => by simpa using hRsub hm
  -- the deleted pencil
  set D : Finset P := insert p (R.biUnion (fun m => univ.filter (fun x : P => x ∈ m ∧ x ≠ p)))
    with hDdef
  have hDmem : ∀ x, x ∈ D ↔ x = p ∨ ∃ m ∈ R, x ∈ m := by
    intro x
    simp only [hDdef, mem_insert, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | ⟨m, hm, hxm, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m, hm, hxm⟩
    · rintro (h | ⟨m, hm, hxm⟩)
      · exact Or.inl h
      · by_cases hxp : x = p
        · exact Or.inl hxp
        · exact Or.inr ⟨m, hm, hxm, hxp⟩
  have hDcard : D.card = r * q + 1 := by
    rw [hDdef, card_insert_of_notMem (by simp), card_biUnion]
    · rw [Finset.sum_congr rfl (fun m hm => card_line_erase m p (hRp m hm)), Finset.sum_const,
        hRcard, hq, smul_eq_mul]
    · intro m1 h1 m2 h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter, mem_univ, true_and] at hx1 hx2
      rcases Nondegenerate.eq_or_eq hx1.1 (hRp m1 h1) hx2.1 (hRp m2 h2) with h | h
      · exact hx1.2 h
      · exact hne h
  have hDc : Dᶜ.card = n + s := by
    rw [card_compl, hcardP, hDcard]
    have : r * q + 1 ≤ q ^ 2 + q + 1 := by omega
    omega
  -- A meets the deleted pencil in few points
  have hAD : (A ∩ D).card ≤ r * K + 1 := by
    have hsub : A ∩ D ⊆ insert p (R.biUnion (fun m => A.filter (fun x => x ∈ m))) := by
      intro x hx
      rw [mem_inter, hDmem] at hx
      rcases hx.2 with h | ⟨m, hm, hxm⟩
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨hx.1, hxm⟩⟩)
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    refine Nat.add_le_add_right (card_biUnion_le.trans ?_) 1
    calc ∑ m ∈ R, (A.filter (fun x => x ∈ m)).card ≤ ∑ _m ∈ R, K :=
          Finset.sum_le_sum (fun m _ => hK m)
      _ = r * K := by rw [Finset.sum_const, hRcard, smul_eq_mul]
  have hAsplit : (A \ D).card + (A ∩ D).card = q := by
    rw [card_sdiff_add_card_inter, hA]
  have hA'sub : A \ D ⊆ Dᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  -- the further deletions
  obtain ⟨T, hTD, hTcard, hTload⟩ : ∃ T : Finset P, T ⊆ Dᶜ ∧ T.card = s ∧
      ∀ l : L, (T.filter (fun x => x ∈ l)).card ≤ K + (r * K + 1) := by
    by_cases hcase : s ≤ (A \ D).card
    · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcase
      refine ⟨T, hT.trans hA'sub, hTc, fun l => ?_⟩
      refine (card_le_card ?_).trans ((hK l).trans (Nat.le_add_right _ _))
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨(mem_sdiff.mp (hT hx.1)).1, hx.2⟩
    · obtain ⟨T, hT1, hT2, hTc⟩ := Finset.exists_subsuperset_card_eq hA'sub
        (by omega : (A \ D).card ≤ s) (by omega : s ≤ Dᶜ.card)
      refine ⟨T, hT2, hTc, fun l => ?_⟩
      have hsub : T.filter (fun x => x ∈ l) ⊆ A.filter (fun x => x ∈ l) ∪ (T \ (A \ D)) := by
        intro x hx
        rw [mem_filter] at hx
        rw [mem_union]
        by_cases hxA : x ∈ A
        · exact Or.inl (mem_filter.mpr ⟨hxA, hx.2⟩)
        · exact Or.inr (mem_sdiff.mpr ⟨hx.1, fun h => hxA (mem_sdiff.mp h).1⟩)
      have h2 : (T \ (A \ D)).card = s - (A \ D).card := by
        rw [card_sdiff_of_subset hT1, hTc]
      have h3 := (card_le_card hsub).trans (card_union_le _ _)
      have h4 := hK l
      omega
  -- the surviving points
  set X : Finset P := Dᶜ \ T with hXdef
  have hXcard : X.card = n := by
    rw [hXdef, card_sdiff_of_subset hTD, hDc, hTcard]; omega
  have hXmem : ∀ x, x ∈ X ↔ x ∉ D ∧ x ∉ T := by
    intro x; rw [hXdef, mem_sdiff, mem_compl]
  let e : X ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hXcard)
  let f : Fin n → P := fun i => ((e.symm i : X) : P)
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hf_mem : ∀ i, f i ∈ X := fun i => (e.symm i).2
  have hf_surj : ∀ x ∈ X, ∃ i, f i = x := fun x hx => ⟨e ⟨x, hx⟩, by simp [f]⟩
  let B : L → Finset (Fin n) := fun l => univ.filter (fun i => f i ∈ l)
  have hBmem : ∀ l i, i ∈ B l ↔ f i ∈ l := fun l i => by simp [B]
  have hBcard : ∀ l, (B l).card ≤ q + 1 := by
    intro l
    rw [← card_image_of_injective (B l) hf_inj, ← hq, ← card_line (P := P) l]
    refine card_le_card ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    simpa using (hBmem l i).mp hi
  have hBlow : ∀ l, 2 ≤ (B l).card → q ≤ (B l).card + (r + 1) * (K + 1) := by
    intro l h2
    obtain ⟨i, hi⟩ : (B l).Nonempty := card_pos.mp (by omega)
    have hil : f i ∈ l := (hBmem l i).mp hi
    have hlR : l ∉ R := fun hl =>
      ((hXmem (f i)).mp (hf_mem i)).1 ((hDmem (f i)).mpr (Or.inr ⟨l, hl, hil⟩))
    have hcover : univ.filter (fun x : P => x ∈ l) ⊆
        ((B l).image f ∪ D.filter (fun x => x ∈ l)) ∪ T.filter (fun x => x ∈ l) := by
      intro x hx
      have hxl : x ∈ l := by simpa using hx
      by_cases hxD : x ∈ D
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxD, hxl⟩))
      · by_cases hxT : x ∈ T
        · exact mem_union_right _ (mem_filter.mpr ⟨hxT, hxl⟩)
        · obtain ⟨j, rfl⟩ := hf_surj x ((hXmem x).mpr ⟨hxD, hxT⟩)
          exact mem_union_left _ (mem_union_left _
            (mem_image_of_mem f ((hBmem l j).mpr hxl)))
    have hDl : (D.filter (fun x => x ∈ l)).card ≤ r + 1 := by
      have hsub : D.filter (fun x => x ∈ l) ⊆
          insert p (R.biUnion (fun m => univ.filter (fun x : P => x ∈ l ∧ x ∈ m))) := by
        intro x hx
        rw [mem_filter, hDmem] at hx
        rcases hx.1 with h | ⟨m, hm, hxm⟩
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert_of_mem (mem_biUnion.mpr ⟨m, hm, by simp [hx.2, hxm]⟩)
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
      refine Nat.add_le_add_right (card_biUnion_le.trans ?_) 1
      calc ∑ m ∈ R, (univ.filter (fun x : P => x ∈ l ∧ x ∈ m)).card ≤ ∑ _m ∈ R, 1 :=
            Finset.sum_le_sum (fun m hm => card_meet l m (fun h => hlR (h ▸ hm)))
        _ = r := by rw [Finset.sum_const, hRcard, smul_eq_mul, mul_one]
    have h5 := (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_line (P := P) l, hq, card_image_of_injective _ hf_inj] at h5
    have h6 := hTload l
    have h7 : (r + 1) * (K + 1) = r * K + r + K + 1 := by ring
    omega
  refine ⟨(univ.image B).filter (fun b => 2 ≤ b.card),
    ⟨fun b hb => (mem_filter.mp hb).2, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS
    have hne : f i ≠ f j := fun h => hij (hf_inj h)
    obtain ⟨l, ⟨hil, hjl⟩, huniq⟩ := HasLines.existsUnique_line P L (f i) (f j) hne
    have hsub : ({i, j} : Finset (Fin n)) ⊆ B l := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hBmem l _).mpr hil
      · exact (hBmem l _).mpr hjl
    refine ⟨B l, ⟨mem_filter.mpr ⟨mem_image_of_mem B (mem_univ l), ?_⟩, hsub⟩, ?_⟩
    · have := card_le_card hsub
      rwa [card_pair hij] at this
    · rintro b ⟨hb, hbsub⟩
      obtain ⟨l', -, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
      have h1 : f i ∈ l' := (hBmem l' i).mp (hbsub (mem_insert_self i _))
      have h2 : f j ∈ l' := (hBmem l' j).mp (hbsub (mem_insert_of_mem (mem_singleton_self j)))
      rw [huniq l' ⟨h1, h2⟩]
  · intro b hb
    obtain ⟨l, -, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    have h2 := (mem_filter.mp hb).2
    have h3 := hBcard l
    exact ⟨by omega, hBlow l h2⟩
