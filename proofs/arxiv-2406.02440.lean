import OMAStatements.S_arxiv_2406_02440
import Mathlib

universe u

open Matroid

namespace OMA

theorem icard {n : ℕ} (M : Matroid (Fin n)) (B0 : Finset (Fin n))
    (hB : M.IsBase (B0 : Set (Fin n)))
    (I : Finset (Fin n)) (hI : M.Indep (I : Set (Fin n))) : I.card ≤ B0.card := by
  obtain ⟨B, hB', hIB⟩ := hI.exists_isBase_superset
  have h1 := hB'.ncard_eq_ncard_of_isBase hB
  have h2 : (I : Set (Fin n)).ncard ≤ B.ncard := Set.ncard_le_ncard hIB (Set.toFinite _)
  rw [h1, Set.ncard_coe_finset, Set.ncard_coe_finset] at h2
  exact h2

theorem hA2of {n : ℕ} (M : Matroid (Fin n)) (B0 : Finset (Fin n))
    (hB : M.IsBase (B0 : Set (Fin n))) (A : Finset (Fin n)) (hcard : A.card + 1 = B0.card) :
    ∀ F : Finset (Fin n), Disjoint F A →
      M.Indep ((F ∪ A : Finset (Fin n)) : Set (Fin n)) → F.card ≤ 1 := by
  intro F hd hi
  have := icard M B0 hB _ hi
  rw [Finset.card_union_of_disjoint hd] at this
  omega

theorem span {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (B0 : Finset (Fin n))
    (hB : M.IsBase (B0 : Set (Fin n)))
    (T : Finset (Fin n)) (hT : T ⊆ B0) (x : Fin n) (hx : x ∉ B0)
    (hN : ∀ b ∈ B0, M.Indep ((insert x (B0.erase b) : Finset (Fin n)) : Set (Fin n)) → b ∈ T) :
    x ∈ M.closure (T : Set (Fin n)) := by
  classical
  by_contra hc
  have hTi : M.Indep (T : Set (Fin n)) := hB.indep.subset (by exact_mod_cast hT)
  have hxT : x ∉ T := fun h => hx (hT h)
  have hins : M.Indep (insert x (T : Set (Fin n))) := by
    rw [hTi.insert_indep_iff_of_notMem (by exact_mod_cast hxT)]
    exact ⟨by rw [hE]; trivial, hc⟩
  obtain ⟨B', hB', hsub, hsub2⟩ := hins.exists_isBase_subset_union_isBase hB
  have hnot : ¬ ((B0 : Set (Fin n)) ⊆ B') := by
    intro h
    have := hB.eq_of_subset_indep hB'.indep h
    have hxB' : x ∈ B' := hsub (Set.mem_insert _ _)
    rw [← this] at hxB'
    exact hx hxB'
  obtain ⟨b, hbB0, hbB'⟩ := Set.not_subset.mp hnot
  have hbB0' : b ∈ B0 := hbB0
  have hbT : b ∉ T := fun h => hbB' (hsub (Set.mem_insert_of_mem _ (by exact_mod_cast h)))
  apply hbT
  apply hN b hbB0'
  have hsub3 : B' ⊆ ((insert x (B0.erase b) : Finset (Fin n)) : Set (Fin n)) := by
    intro y hy
    have := hsub2 hy
    simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe] at this
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase]
    rcases this with (h|h)|h
    · left; exact h
    · right; refine ⟨?_, hT h⟩; rintro rfl; exact hbB' hy
    · right; refine ⟨?_, h⟩; rintro rfl; exact hbB' hy
  have hc1 : ((insert x (B0.erase b) : Finset (Fin n)) : Set (Fin n)).ncard ≤ B'.ncard := by
    rw [Set.ncard_coe_finset, hB'.ncard_eq_ncard_of_isBase hB, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem (by simp [hx]), Finset.card_erase_of_mem hbB0']
    have : 0 < B0.card := Finset.card_pos.mpr ⟨b, hbB0'⟩
    omega
  have heq := Set.eq_of_subset_of_ncard_le hsub3 hc1 (Set.toFinite _)
  rw [← heq]; exact hB'.indep

end OMA

namespace OMA

theorem lemX {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (B0 : Finset (Fin n))
    (b b' x1 x2 : Fin n) (hb : b ∈ B0) (hb' : b' ∈ B0) (hbb : b ≠ b') (hx1 : x1 ∉ B0)
    (hx2 : x2 ∉ B0) (h12 : x1 ≠ x2)
    (i1 : M.Indep ((insert x1 (B0.erase b) : Finset (Fin n)) : Set (Fin n)))
    (i2 : M.Indep ((insert x2 (B0.erase b') : Finset (Fin n)) : Set (Fin n)))
    (n1 : ¬ M.Indep ((insert x1 (B0.erase b') : Finset (Fin n)) : Set (Fin n))) :
    M.Indep ((insert x1 (insert x2 ((B0.erase b).erase b')) : Finset (Fin n)) : Set (Fin n)) := by
  classical
  set A0 : Finset (Fin n) := (B0.erase b).erase b' with hA0
  have e1 : B0.erase b = insert b' A0 := by
    rw [hA0, Finset.insert_erase (Finset.mem_erase.mpr ⟨hbb.symm, hb'⟩)]
  have e2 : B0.erase b' = insert b A0 := by
    rw [hA0, Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hbb, hb⟩)]
  rw [e1] at i1
  rw [e2] at i2 n1
  push_cast at i1 i2 n1 ⊢
  have hbA0 : b ∉ (A0 : Set (Fin n)) := by
    simp [hA0]
  have hx1A0 : x1 ∉ (A0 : Set (Fin n)) := by
    simp only [hA0, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, not_and]
    intro h; exact absurd h.1 hx1
  have hx2A0 : x2 ∉ (A0 : Set (Fin n)) := by
    simp only [hA0, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, not_and]
    intro h; exact absurd h.1 hx2
  have hbx2 : b ≠ x2 := fun h => hx2 (h ▸ hb)
  have hbx1 : b ≠ x1 := fun h => hx1 (h ▸ hb)
  have hb'x1 : b' ≠ x1 := fun h => hx1 (h ▸ hb')
  have hA0x2 : M.Indep (insert x2 (A0 : Set (Fin n))) :=
    i2.subset (Set.insert_subset_insert (Set.subset_insert _ _))
  have hA0b : M.Indep (insert b (A0 : Set (Fin n))) :=
    i2.subset (Set.subset_insert _ _)
  have hx1n : x1 ∉ insert x2 (A0 : Set (Fin n)) := by
    rintro (h | h)
    · exact h12 h
    · exact hx1A0 h
  rw [hA0x2.insert_indep_iff_of_notMem hx1n]
  refine ⟨by rw [hE]; trivial, fun hcl => ?_⟩
  have hx1nb : x1 ∉ insert b (A0 : Set (Fin n)) := by
    rintro (h | h)
    · exact hbx1 h.symm
    · exact hx1A0 h
  have hx1b : x1 ∈ M.closure (insert b (A0 : Set (Fin n))) := by
    by_contra hh
    apply n1
    rw [hA0b.insert_indep_iff_of_notMem hx1nb]
    exact ⟨by rw [hE]; trivial, hh⟩
  have hx1nb' : x1 ∉ insert b' (A0 : Set (Fin n)) := by
    rintro (h | h)
    · exact hb'x1 h.symm
    · exact hx1A0 h
  have hA0b' : M.Indep (insert b' (A0 : Set (Fin n))) := i1.subset (Set.subset_insert _ _)
  have hx1nA0 : x1 ∉ M.closure (A0 : Set (Fin n)) := by
    intro h
    have h1 := (hA0b'.insert_indep_iff_of_notMem hx1nb').mp i1
    exact h1.2 (M.closure_mono (Set.subset_insert _ _) h)
  have hex := M.closure_exchange ⟨hx1b, hx1nA0⟩
  have hsub : M.closure (insert x1 (A0 : Set (Fin n))) ⊆ M.closure (insert x2 (A0 : Set (Fin n))) := by
    apply M.closure_subset_closure_of_subset_closure
    apply Set.insert_subset hcl
    exact (Set.subset_insert _ _).trans (M.subset_closure _ (by rw [hE]; exact Set.subset_univ _))
  have hbcl := hsub hex.1
  have hbn : b ∉ insert x2 (A0 : Set (Fin n)) := by
    rintro (h | h)
    · exact hbx2 h
    · exact hbA0 h
  have hi3 : M.Indep (insert b (insert x2 (A0 : Set (Fin n)))) := by
    rw [Set.insert_comm]; exact i2
  exact ((hA0x2.insert_indep_iff_of_notMem hbn).mp hi3).2 hbcl

end OMA

namespace OMA

theorem finrk {n : ℕ} (M : Matroid (Fin n)) (X : Set (Fin n)) : ∃ k : ℕ, M.eRk X = k := by
  have h : M.eRk X ≠ ⊤ := ((M.eRk_le_encard X).trans_lt (Set.toFinite X).encard_lt_top).ne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
  exact ⟨k, hk.symm⟩

theorem sep {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (B0 : Finset (Fin n))
    (hB : M.IsBase (B0 : Set (Fin n))) (S : Finset (Fin n))
    (hS : ∀ x b, x ∉ B0 → b ∈ B0 →
      M.Indep ((insert x (B0.erase b) : Finset (Fin n)) : Set (Fin n)) → (x ∈ S ↔ b ∈ S))
    (F : Finset (Fin n)) (h1 : M.Indep ((F ∩ S : Finset (Fin n)) : Set (Fin n)))
    (h2 : M.Indep ((F \ S : Finset (Fin n)) : Set (Fin n))) :
    M.Indep (F : Set (Fin n)) := by
  classical
  have hc1 : (S : Set (Fin n)) ⊆ M.closure ((B0 ∩ S : Finset (Fin n)) : Set (Fin n)) := by
    intro y hy
    have hy' : y ∈ S := hy
    by_cases hyB : y ∈ B0
    · exact M.subset_closure _ (by rw [hE]; exact Set.subset_univ _)
        (by simp [hyB, hy'])
    · apply span M hE B0 hB (B0 ∩ S) Finset.inter_subset_left y hyB
      intro b hb hi
      exact Finset.mem_inter.mpr ⟨hb, (hS y b hyB hb hi).mp hy'⟩
  have hc2 : (S : Set (Fin n))ᶜ ⊆ M.closure ((B0 \ S : Finset (Fin n)) : Set (Fin n)) := by
    intro y hy
    have hy' : y ∉ S := hy
    by_cases hyB : y ∈ B0
    · exact M.subset_closure _ (by rw [hE]; exact Set.subset_univ _)
        (by simp [hyB, hy'])
    · apply span M hE B0 hB (B0 \ S) Finset.sdiff_subset y hyB
      intro b hb hi
      exact Finset.mem_sdiff.mpr ⟨hb, fun hbS => hy' ((hS y b hyB hb hi).mpr hbS)⟩
  have hT1 : M.Indep ((B0 ∩ S : Finset (Fin n)) : Set (Fin n)) :=
    hB.indep.subset (by exact_mod_cast Finset.inter_subset_left)
  have hT2 : M.Indep ((B0 \ S : Finset (Fin n)) : Set (Fin n)) :=
    hB.indep.subset (by exact_mod_cast Finset.sdiff_subset)
  have rS : M.eRk (S : Set (Fin n)) ≤ ((B0 ∩ S).card : ℕ∞) := by
    calc M.eRk (S : Set (Fin n)) ≤ M.eRk (M.closure ((B0 ∩ S : Finset (Fin n)) : Set (Fin n))) :=
          M.eRk_mono hc1
      _ = ((B0 ∩ S).card : ℕ∞) := by
          rw [M.eRk_closure_eq, hT1.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
  have rSc : M.eRk ((S : Set (Fin n))ᶜ) ≤ ((B0 \ S).card : ℕ∞) := by
    calc M.eRk ((S : Set (Fin n))ᶜ) ≤ M.eRk (M.closure ((B0 \ S : Finset (Fin n)) : Set (Fin n))) :=
          M.eRk_mono hc2
      _ = ((B0 \ S).card : ℕ∞) := by
          rw [M.eRk_closure_eq, hT2.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
  have rU : M.eRk Set.univ = (B0.card : ℕ∞) := by
    rw [← hE, M.eRk_ground, ← hB.eRk_eq_eRank, hB.indep.eRk_eq_encard,
      Set.encard_coe_eq_coe_finsetCard]
  have rI1 : M.eRk ((F ∩ S : Finset (Fin n)) : Set (Fin n)) = ((F ∩ S).card : ℕ∞) := by
    rw [h1.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
  have rI2 : M.eRk ((F \ S : Finset (Fin n)) : Set (Fin n)) = ((F \ S).card : ℕ∞) := by
    rw [h2.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
  have sub1 := M.eRk_inter_add_eRk_union_le
    (((F ∩ S : Finset (Fin n)) : Set (Fin n)) ∪ (S : Set (Fin n))ᶜ) (S : Set (Fin n))
  have q1 : (((F ∩ S : Finset (Fin n)) : Set (Fin n)) ∪ (S : Set (Fin n))ᶜ) ∩ (S : Set (Fin n))
      = ((F ∩ S : Finset (Fin n)) : Set (Fin n)) := by
    ext y; simp only [Finset.coe_inter, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Finset.mem_coe]; tauto
  have q2 : (((F ∩ S : Finset (Fin n)) : Set (Fin n)) ∪ (S : Set (Fin n))ᶜ) ∪ (S : Set (Fin n))
      = Set.univ := by
    ext y; simp only [Finset.coe_inter, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Finset.mem_coe, Set.mem_univ, iff_true]; tauto
  rw [q1, q2] at sub1
  have sub2 := M.eRk_inter_add_eRk_union_le (F : Set (Fin n)) (S : Set (Fin n))ᶜ
  have q3 : (F : Set (Fin n)) ∩ (S : Set (Fin n))ᶜ = ((F \ S : Finset (Fin n)) : Set (Fin n)) := by
    ext y; simp only [Finset.coe_sdiff, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
      Finset.mem_coe]
  have q4 : (F : Set (Fin n)) ∪ (S : Set (Fin n))ᶜ =
      ((F ∩ S : Finset (Fin n)) : Set (Fin n)) ∪ (S : Set (Fin n))ᶜ := by
    ext y; simp only [Finset.coe_inter, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Finset.mem_coe]; tauto
  rw [q3, q4] at sub2
  obtain ⟨a, ha⟩ := finrk M (((F ∩ S : Finset (Fin n)) : Set (Fin n)) ∪ (S : Set (Fin n))ᶜ)
  obtain ⟨s1, hs1⟩ := finrk M (S : Set (Fin n))
  obtain ⟨s2, hs2⟩ := finrk M ((S : Set (Fin n))ᶜ)
  obtain ⟨f, hf⟩ := finrk M (F : Set (Fin n))
  have rF : M.eRk (F : Set (Fin n)) ≤ (F.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; exact M.eRk_le_encard _
  rw [ha, hs1, rI1, rU] at sub1
  rw [ha, hf, hs2, rI2] at sub2
  rw [hs1] at rS
  rw [hs2] at rSc
  rw [hf] at rF
  norm_cast at sub1 sub2 rS rSc rF
  have c1 := Finset.card_inter_add_card_sdiff B0 S
  have c2 := Finset.card_inter_add_card_sdiff F S
  have hfeq : f = F.card := by omega
  rw [indep_iff_eRk_eq_encard, hf, Set.encard_coe_eq_coe_finsetCard, hfeq]

end OMA

namespace OMA

theorem card2 {n : ℕ} (d1 d2 : Fin n) (h12 : d1 ≠ d2) (X : Finset (Fin n))
    (h1 : d1 ∈ X) (h2 : d2 ∈ X) : 2 ≤ X.card := by
  have : ({d1, d2} : Finset (Fin n)) ⊆ X := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have h := Finset.card_le_card this
  rw [Finset.card_pair h12] at h
  exact h

theorem t2w {n : ℕ} (K : Type u) [Field K] (M : Matroid (Fin n)) (A : Finset (Fin n))
    (hA : M.Indep (A : Set (Fin n)))
    (hA2 : ∀ F : Finset (Fin n), Disjoint F A →
      M.Indep ((F ∪ A : Finset (Fin n)) : Set (Fin n)) → F.card ≤ 1)
    (d1 d2 d3 d4 : Fin n) (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
    (h14 : d1 ≠ d4) (h24 : d2 ≠ d4) (h34 : d3 ≠ d4)
    (n1 : d1 ∉ A) (n2 : d2 ∉ A) (n3 : d3 ∉ A) (n4 : d4 ∉ A)
    (i1 : M.Indep ((insert d1 A : Finset (Fin n)) : Set (Fin n)))
    (i2 : M.Indep ((insert d2 A : Finset (Fin n)) : Set (Fin n)))
    (i3 : M.Indep ((insert d3 A : Finset (Fin n)) : Set (Fin n)))
    (i4 : M.Indep ((insert d4 A : Finset (Fin n)) : Set (Fin n))) :
    ¬ S_arxiv_2406_02440.T2Vanishes K
      ({F | M.Indep (F : Set (Fin n))} : S_arxiv_2406_02440.Faces n) := by
  classical
  intro h
  have hBne : ({d1, d2} : Finset (Fin n)).Nonempty := ⟨d1, by simp⟩
  have hv : ∀ b ∈ ({d1, d2} : Finset (Fin n)),
      {b} ∈ S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨Finset.disjoint_singleton_left.mpr n1, ?_⟩
      show M.Indep (({b} ∪ A : Finset (Fin n)) : Set (Fin n))
      rw [← Finset.insert_eq]; exact i1
    · refine ⟨Finset.disjoint_singleton_left.mpr n2, ?_⟩
      show M.Indep (({b} ∪ A : Finset (Fin n)) : Set (Fin n))
      rw [← Finset.insert_eq]; exact i2
  have H := h A hA {d1, d2} hBne hv
  -- non-membership in the link for sets containing two of the d's
  have notL : ∀ X : Finset (Fin n), ∀ a b : Fin n, a ≠ b → a ∈ X → b ∈ X →
      X ∉ S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A := by
    intro X a b hab ha hb hX
    have := hA2 X hX.1 hX.2
    have := card2 a b hab X ha hb
    omega
  have memL1 : ∀ d : Fin n, d ∉ A → M.Indep ((insert d A : Finset (Fin n)) : Set (Fin n)) →
      {d} ∈ S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A := by
    intro d hd hi
    refine ⟨Finset.disjoint_singleton_left.mpr hd, ?_⟩
    show M.Indep (({d} ∪ A : Finset (Fin n)) : Set (Fin n))
    rw [← Finset.insert_eq]; exact hi
  have hP0 : (∅ : Finset (Fin n)) ∈ S_arxiv_2406_02440.nFamily
      (S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A) {d1, d2} := by
    refine ⟨⟨Finset.disjoint_empty_left _, ?_⟩, Finset.disjoint_empty_left _, ?_⟩
    · show M.Indep ((∅ ∪ A : Finset (Fin n)) : Set (Fin n))
      rw [Finset.empty_union]; exact hA
    · exact notL _ d1 d2 h12 (by simp) (by simp)
  have hPd : ∀ d : Fin n, d ≠ d1 → d ≠ d2 → d ∉ A →
      M.Indep ((insert d A : Finset (Fin n)) : Set (Fin n)) →
      {d} ∈ S_arxiv_2406_02440.smallerFamily
      (S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A) {d1, d2} := by
    intro d hd1 hd2 hdA hi
    refine ⟨⟨memL1 d hdA hi, ?_, ?_⟩, {d1}, ?_, ?_⟩
    · rw [Finset.disjoint_singleton_left]; simp [hd1, hd2]
    · exact notL _ d1 d2 h12 (by simp) (by simp)
    · refine ⟨by simp, ?_⟩
      intro hs
      have : d2 ∈ ({d1} : Finset (Fin n)) := hs (by simp)
      simp at this; exact h12 this.symm
    · exact notL _ d d1 hd1 (by simp) (by simp)
  have hQ3 := hPd d3 (Ne.symm h13) (Ne.symm h23) n3 i3
  have hQ4 := hPd d4 (Ne.symm h14) (Ne.symm h24) n4 i4
  let c : Finset (Fin n) → Finset (Fin n) → K := fun X Y => if X = ∅ ∧ Y = {d3} then 1 else 0
  have hcQ : ∀ X ∈ S_arxiv_2406_02440.smallerFamily
      (S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A) {d1, d2},
      ∀ Y ∈ S_arxiv_2406_02440.smallerFamily
      (S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A) {d1, d2}, X ⊂ Y → c X Y = 0 := by
    intro X hX Y _ _
    have hXne : X ≠ ∅ := by
      rintro rfl
      obtain ⟨_, B', hB', hnot⟩ := hX
      apply hnot
      rw [Finset.empty_union]
      have hsub := hB'.1
      have hns := hB'.2
      by_cases e1 : d1 ∈ B'
      · by_cases e2 : d2 ∈ B'
        · exfalso; apply hns
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        · have : B' ⊆ {d1} := by
            intro y hy
            have := hsub hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl
            · rfl
            · exact absurd hy e2
          refine ⟨Finset.disjoint_of_subset_left this (Finset.disjoint_singleton_left.mpr n1), ?_⟩
          show M.Indep ((B' ∪ A : Finset (Fin n)) : Set (Fin n))
          apply i1.subset
          intro y hy
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
          rcases hy with hy | hy
          · left; simpa using this hy
          · right; exact hy
      · have : B' ⊆ {d2} := by
          intro y hy
          have := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · exact absurd hy e1
          · rfl
        refine ⟨Finset.disjoint_of_subset_left this (Finset.disjoint_singleton_left.mpr n2), ?_⟩
        show M.Indep ((B' ∪ A : Finset (Fin n)) : Set (Fin n))
        apply i2.subset
        intro y hy
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        rcases hy with hy | hy
        · left; simpa using this hy
        · right; exact hy
    simp [c, hXne]
  have hcoc : ∀ X ∈ S_arxiv_2406_02440.nFamily
      (S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A) {d1, d2},
      ∀ Y ∈ S_arxiv_2406_02440.nFamily
      (S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A) {d1, d2},
      ∀ Z ∈ S_arxiv_2406_02440.nFamily
      (S_arxiv_2406_02440.link ({F | M.Indep (F : Set (Fin n))} :
        S_arxiv_2406_02440.Faces n) A) {d1, d2},
      X ⊂ Y → Y ⊂ Z → c Y Z - c X Z + c X Y = 0 := by
    intro X _ Y _ Z hZ hXY hYZ
    exfalso
    have h1 := Finset.card_lt_card hXY
    have h2 := Finset.card_lt_card hYZ
    have h3 := hA2 Z hZ.1.1 hZ.1.2
    omega
  obtain ⟨f, hf0, hf⟩ := H c hcQ hcoc
  have e3 := hf ∅ hP0 {d3} hQ3.1 (Finset.empty_ssubset.mpr (Finset.singleton_nonempty _))
  have e4 := hf ∅ hP0 {d4} hQ4.1 (Finset.empty_ssubset.mpr (Finset.singleton_nonempty _))
  have f3 := hf0 {d3} hQ3
  have f4 := hf0 {d4} hQ4
  have hne : ({d4} : Finset (Fin n)) ≠ {d3} := by
    intro hh; rw [Finset.singleton_inj] at hh; exact h34 hh.symm
  simp only [c, true_and, if_true, hne, if_false] at e3 e4
  rw [f3] at e3
  rw [f4] at e4
  have : (1 : K) = 0 := by linear_combination e3 - e4
  exact one_ne_zero this

end OMA

namespace OMA

def adjR {n : ℕ} (M : Matroid (Fin n)) (B0 : Finset (Fin n)) (b x : Fin n) : Prop :=
  b ∈ B0 ∧ x ∉ B0 ∧ M.Indep ((insert x (B0.erase b) : Finset (Fin n)) : Set (Fin n))

theorem lemG {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (B0 : Finset (Fin n))
    (hB : M.IsBase (B0 : Set (Fin n)))
    (hcs : S_arxiv_2406_02440.CannotSplit
      ({F | M.Indep (F : Set (Fin n))} : S_arxiv_2406_02440.Faces n))
    (hx0 : ∃ x, x ∉ B0) (h3 : ∀ x y : Fin n, ∃ z, z ∉ B0 ∧ z ≠ x ∧ z ≠ y) :
    ∃ x1 x2 x3 b b', x1 ≠ x2 ∧ x2 ≠ x3 ∧ x1 ≠ x3 ∧ adjR M B0 b x1 ∧ adjR M B0 b x2 ∧
      adjR M B0 b' x2 ∧ adjR M B0 b' x3 := by
  classical
  by_contra hG
  have hG' : ∀ x1 x2 x3 b b', x1 ≠ x2 → x2 ≠ x3 → x1 ≠ x3 → adjR M B0 b x1 →
      adjR M B0 b x2 → adjR M B0 b' x2 → adjR M B0 b' x3 → False :=
    fun x1 x2 x3 b b' a1 a2 a3 a4 a5 a6 a7 => hG ⟨x1, x2, x3, b, b', a1, a2, a3, a4, a5, a6, a7⟩
  have split : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      (∀ x b, x ∉ B0 → b ∈ B0 →
        M.Indep ((insert x (B0.erase b) : Finset (Fin n)) : Set (Fin n)) → (x ∈ S ↔ b ∈ S)) →
      False := by
    intro S hne hnu hS
    apply hcs S hne hnu
    intro F
    show M.Indep (F : Set (Fin n)) ↔ M.Indep ((F ∩ S : Finset (Fin n)) : Set (Fin n)) ∧
      M.Indep ((F \ S : Finset (Fin n)) : Set (Fin n))
    constructor
    · intro hi
      exact ⟨hi.subset (by exact_mod_cast Finset.inter_subset_left),
        hi.subset (by exact_mod_cast Finset.sdiff_subset)⟩
    · rintro ⟨h1, h2⟩
      exact sep M hE B0 hB S hS F h1 h2
  obtain ⟨x, hx⟩ := hx0
  by_cases hy : ∃ y b, y ≠ x ∧ adjR M B0 b x ∧ adjR M B0 b y
  · obtain ⟨y, b0, hyx, hbx, hby⟩ := hy
    apply split (Finset.univ.filter
      (fun e => e = x ∨ e = y ∨ adjR M B0 e x ∨ adjR M B0 e y))
    · exact ⟨x, by simp⟩
    · intro hu
      obtain ⟨z, hz, hzx, hzy⟩ := h3 x y
      have : z ∈ Finset.univ.filter
          (fun e => e = x ∨ e = y ∨ adjR M B0 e x ∨ adjR M B0 e y) := by rw [hu]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      rcases this with h | h | h | h
      · exact hzx h
      · exact hzy h
      · exact hz h.1
      · exact hz h.1
    · intro z b hz hb hi
      have hbz : adjR M B0 b z := ⟨hb, hz, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h | h | h)
        · right; right; left; rw [← h]; exact hbz
        · right; right; right; rw [← h]; exact hbz
        · exact absurd h.1 hz
        · exact absurd h.1 hz
      · rintro (h | h | h | h)
        · exact absurd (h ▸ hb) hbx.2.1
        · exact absurd (h ▸ hb) hby.2.1
        · by_contra hc
          have c1 : z ≠ x := fun e => hc (Or.inl e)
          have c2 : z ≠ y := fun e => hc (Or.inr (Or.inl e))
          exact hG' z x y b b0 c1 (Ne.symm hyx) c2 hbz h hbx hby
        · by_contra hc
          have c1 : z ≠ x := fun e => hc (Or.inl e)
          have c2 : z ≠ y := fun e => hc (Or.inr (Or.inl e))
          exact hG' x y z b0 b (Ne.symm hyx) (Ne.symm c2) (Ne.symm c1) hbx hby h hbz
  · apply split (Finset.univ.filter (fun e => e = x ∨ adjR M B0 e x))
    · exact ⟨x, by simp⟩
    · intro hu
      obtain ⟨z, hz, hzx, -⟩ := h3 x x
      have : z ∈ Finset.univ.filter (fun e => e = x ∨ adjR M B0 e x) := by rw [hu]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      rcases this with h | h
      · exact hzx h
      · exact hz h.1
    · intro z b hz hb hi
      have hbz : adjR M B0 b z := ⟨hb, hz, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · right; rw [← h]; exact hbz
        · exact absurd h.1 hz
      · rintro (h | h)
        · exact absurd (h ▸ hb) hx
        · left
          by_contra hc
          exact hy ⟨z, b, hc, h, hbz⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_02440.main := by
  intro K _ n M hE Δ hcs ht2
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨B0s, hB0s⟩ := M.exists_isBase
  obtain ⟨B0, hB⟩ : ∃ B0 : Finset (Fin n), M.IsBase (B0 : Set (Fin n)) :=
    ⟨(Set.toFinite B0s).toFinset, by simpa using hB0s⟩
  have hc := hcon B0 hB
  have h3 : ∀ x y : Fin n, ∃ z, z ∉ B0 ∧ z ≠ x ∧ z ≠ y := by
    intro x y
    by_contra hh
    push_neg at hh
    have hsub : B0ᶜ ⊆ {x, y} := by
      intro z hz
      rw [Finset.mem_compl] at hz
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hh z hz hzx]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_two (a := x) (b := y)
    rw [Finset.card_compl, Fintype.card_fin] at h1
    omega
  have hx0 : ∃ x, x ∉ B0 := by
    obtain ⟨z, hz, -⟩ := h3 ⟨0, by omega⟩ ⟨0, by omega⟩
    exact ⟨z, hz⟩
  obtain ⟨x1, x2, x3, b, b', h12, h23, h13, a1, a2, a3, a4⟩ :=
    OMA.lemG M hE B0 hB hcs hx0 h3
  have nb : ∀ y, y ∉ B0 → b ≠ y := fun y hy h => hy (h ▸ a1.1)
  have nb' : ∀ y, y ∉ B0 → b' ≠ y := fun y hy h => hy (h ▸ a3.1)
  by_cases hb3 : OMA.adjR M B0 b x3
  · exact OMA.t2w K M (B0.erase b) (hB.indep.subset (by exact_mod_cast Finset.erase_subset b B0))
      (OMA.hA2of M B0 hB _ (Finset.card_erase_add_one a1.1)) b x1 x2 x3
      (nb x1 a1.2.1) (nb x2 a2.2.1) h12 (nb x3 a4.2.1) h13 h23
      (by simp) (fun h => a1.2.1 (Finset.mem_of_mem_erase h))
      (fun h => a2.2.1 (Finset.mem_of_mem_erase h)) (fun h => a4.2.1 (Finset.mem_of_mem_erase h))
      (by rw [Finset.insert_erase a1.1]; exact hB.indep) a1.2.2 a2.2.2 hb3.2.2 ht2
  by_cases hb1 : OMA.adjR M B0 b' x1
  · exact OMA.t2w K M (B0.erase b') (hB.indep.subset (by exact_mod_cast Finset.erase_subset b' B0))
      (OMA.hA2of M B0 hB _ (Finset.card_erase_add_one a3.1)) b' x1 x2 x3
      (nb' x1 a1.2.1) (nb' x2 a2.2.1) h12 (nb' x3 a4.2.1) h13 h23
      (by simp) (fun h => a1.2.1 (Finset.mem_of_mem_erase h))
      (fun h => a2.2.1 (Finset.mem_of_mem_erase h)) (fun h => a4.2.1 (Finset.mem_of_mem_erase h))
      (by rw [Finset.insert_erase a3.1]; exact hB.indep) hb1.2.2 a3.2.2 a4.2.2 ht2
  have hbb : b ≠ b' := by
    rintro rfl; exact hb3 a4
  have hb'e : b' ∈ B0.erase b := Finset.mem_erase.mpr ⟨hbb.symm, a3.1⟩
  have hbe : b ∈ B0.erase b' := Finset.mem_erase.mpr ⟨hbb, a1.1⟩
  have eA1 : insert b (insert x2 ((B0.erase b).erase b')) = insert x2 (B0.erase b') := by
    rw [Finset.insert_comm, Finset.erase_right_comm, Finset.insert_erase hbe]
  have eA2 : insert b' (insert x2 ((B0.erase b).erase b')) = insert x2 (B0.erase b) := by
    rw [Finset.insert_comm, Finset.insert_erase hb'e]
  have hAi : M.Indep (((insert x2 ((B0.erase b).erase b')) : Finset (Fin n)) : Set (Fin n)) := by
    apply a3.2.2.subset
    rw [← eA1]
    exact_mod_cast Finset.subset_insert _ _
  have hcardA : (insert x2 ((B0.erase b).erase b')).card + 1 = B0.card := by
    have e1 := Finset.card_erase_add_one a1.1
    have e2 := Finset.card_erase_add_one hb'e
    have hx2n : x2 ∉ (B0.erase b).erase b' :=
      fun h => a2.2.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [Finset.card_insert_of_notMem hx2n]
    omega
  have i3 := OMA.lemX M hE B0 b b' x1 x2 a1.1 a3.1 hbb a1.2.1 a2.2.1 h12 a1.2.2 a3.2.2
    (fun hi => hb1 ⟨a3.1, a1.2.1, hi⟩)
  have i4 := OMA.lemX M hE B0 b' b x3 x2 a3.1 a1.1 hbb.symm a4.2.1 a2.2.1 (Ne.symm h23)
    a4.2.2 a2.2.2 (fun hi => hb3 ⟨a1.1, a4.2.1, hi⟩)
  rw [Finset.erase_right_comm] at i4
  have hb'x1 := nb' x1 a1.2.1
  have hbx1 := nb x1 a1.2.1
  have hbx3 := nb x3 a4.2.1
  have hb'x3 := nb' x3 a4.2.1
  have hbx2 := nb x2 a2.2.1
  have hb'x2 := nb' x2 a2.2.1
  exact OMA.t2w K M (insert x2 ((B0.erase b).erase b')) hAi
    (OMA.hA2of M B0 hB _ hcardA) b b' x1 x3 hbb hbx1 hb'x1 hbx3 hb'x3 h13
    (by simp [hbx2])
    (by simp [hb'x2])
    (by simp [h12, a1.2.1])
    (by simp [Ne.symm h23, a4.2.1])
    (by rw [eA1]; exact a3.2.2) (by rw [eA2]; exact a2.2.2) i3 i4 ht2
