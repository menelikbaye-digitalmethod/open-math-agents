import OMAReductions.R_Erdos835_erdos_835_R1
import Mathlib.Data.Fintype.Card

/-! Complementing blocks reduces the prescribed 32-point colouring to 15-subsets of 31 points. -/

open Finset

namespace OMA.R_Erdos835_erdos_835_R1_H2_R1

private theorem liftColour {v : Fin 32} {c : Finset (Fin 32) → Fin 17}
    (hproper : let U := Finset.univ.erase v
      ∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,
        A ≠ B → (A ∩ B).card = 14 → c A ≠ c B)
    (hdisjoint : ∀ A ∈ (Finset.univ.erase v).powersetCard 15,
      ∀ B ∈ (Finset.univ.erase v).powersetCard 15, Disjoint A B → c A ≠ c B)
    {A B : Finset (Fin 32)} (hA : A.card = 16) (hB : B.card = 16)
    (hne : A ≠ B) (hAB : (A ∩ B).card = 15) :
    c (if v ∈ A then A.erase v else Finset.univ.erase v \ A) ≠
      c (if v ∈ B then B.erase v else Finset.univ.erase v \ B) := by
  let U : Finset (Fin 32) := Finset.univ.erase v
  have hUcard : U.card = 31 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have absent_subset {P : Finset (Fin 32)} (hP : v ∉ P) : P ⊆ U := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => hP (he ▸ hx), Finset.mem_univ _⟩
  have erased_mem {P : Finset (Fin 32)} (hp : P.card = 16) (hP : v ∈ P) :
      P.erase v ∈ U.powersetCard 15 :=
    Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.subset_univ _), by
      rw [Finset.card_erase_of_mem hP, hp]⟩
  have complement_mem {P : Finset (Fin 32)} (hp : P.card = 16) (hP : v ∉ P) :
      U \ P ∈ U.powersetCard 15 :=
    Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset (absent_subset hP), hUcard, hp]⟩
  have cross {P Q : Finset (Fin 32)} (hp : P.card = 16) (hq : Q.card = 16)
      (hvP : v ∈ P) (hvQ : v ∉ Q) (hcap : (P ∩ Q).card = 15) :
      c (P.erase v) ≠ c (U \ Q) := by
    have hsub : P ∩ Q ⊆ P.erase v := by
      intro x hx
      have hxP := (Finset.mem_inter.mp hx).1
      have hxQ := (Finset.mem_inter.mp hx).2
      exact Finset.mem_erase.mpr ⟨fun he => hvQ (he ▸ hxQ), hxP⟩
    have heq : P ∩ Q = P.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hvP, hp, hcap])
    have hcover : P.erase v ⊆ Q := heq ▸ Finset.inter_subset_right
    apply hdisjoint _ (erased_mem hp hvP) _ (complement_mem hq hvQ)
    exact Finset.disjoint_of_subset_left hcover Finset.disjoint_sdiff
  by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B
  · simp only [if_pos hvA, if_pos hvB]
    have hn : A.erase v ≠ B.erase v := by
      intro he
      apply hne
      simpa only [Finset.insert_erase hvA, Finset.insert_erase hvB] using congrArg (insert v) he
    have hi : (A.erase v ∩ B.erase v).card = 14 := by
      have hrev : A ∩ B.erase v = (A ∩ B).erase v := by
        rw [Finset.inter_comm A, Finset.erase_inter, Finset.inter_comm B A]
      rw [Finset.erase_inter, hrev, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hvA,hvB⟩), hAB]
    exact hproper _ (erased_mem hA hvA) _ (erased_mem hB hvB) hn hi
  · simp only [if_pos hvA, if_neg hvB]
    exact cross hA hB hvA hvB hAB
  · simp only [if_neg hvA, if_pos hvB]
    rw [Finset.inter_comm] at hAB
    exact (cross hB hA hvB hvA hAB).symm
  · simp only [if_neg hvA, if_neg hvB]
    have hAU := absent_subset hvA
    have hBU := absent_subset hvB
    have hn : U \ A ≠ U \ B := by
      intro heq
      exact hne (by
        simpa only [Finset.sdiff_sdiff_eq_self hAU, Finset.sdiff_sdiff_eq_self hBU]
          using congrArg (U \ ·) heq)
    have hUnionCard : (A ∪ B).card = 17 := by
      have hbalance := Finset.card_union_add_card_inter A B
      omega
    have hi : ((U \ A) ∩ (U \ B)).card = 14 := by
      rw [← Finset.sdiff_union_distrib, Finset.card_sdiff_of_subset (Finset.union_subset hAU hBU), hUcard, hUnionCard]
    exact hproper _ (complement_mem hA hvA) _ (complement_mem hB hvB) hn hi

def H1 : Prop :=
  let U := (Finset.univ : Finset (Fin 32)).erase 31
  ∀ c : Finset (Fin 32) → Fin 17,
    (∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,
      A ≠ B → (A ∩ B).card = 14 → c A ≠ c B) →
    ∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15, Disjoint A B → c A ≠ c B

def H2 : Prop :=
  let M : List (List Nat) := [[33,49,65,81,97,113,129,145],
    [19,56,77,114,133,152,183,202],
    [26,40,61,75,96,149,218,271],
    [20,39,80,115,127,168,184,203],
    [23,42,58,79,98,163,219,254],
    [21,47,59,100,116,128,181,220],
    [22,46,62,83,109,146,167,237],
    [27,50,66,82,91,132,148,164],
    [32,48,64,78,94,110,135,199],
    [25,41,55,101,117,166,182,201],
    [29,45,57,76,92,169,185,235],
    [24,37,84,99,112,151,165,200],
    [30,43,63,74,93,130,186,253],
    [28,38,67,95,111,134,150,217],
    [31,44,60,73,118,131,147,236]]
  let X := (Finset.univ : Finset (Fin 32)).filter (fun x => 17 ≤ x.val)
  let L := (insert 0 X) :: (M.zipIdx.flatMap (fun (r,j) =>
    r.map fun t => insert (Fin.ofNat 32 (t/17))
      (insert (Fin.ofNat 32 (t%17)) (X.erase (Fin.ofNat 32 (17+j))))))
  let D := L ++ L.map (fun B => Finset.univ \ B)
  let shift := fun (d : Fin 17) (x : Fin 32) =>
    if x.val < 17 then Fin.ofNat 32 ((x.val+d.val)%17) else x
  let U := (Finset.univ : Finset (Fin 32)).erase 31
  let block := fun A : Finset (Fin 32) => if (31 : Fin 32) ∈ A then A.erase 31 else U \ A
  ∃ c : Finset (Fin 32) → Fin 17,
    (∀ d : Fin 17, ∀ A ∈ D, c (block (A.image (shift d))) = d) ∧
    (∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,
      A ≠ B → (A ∩ B).card = 14 → c A ≠ c B)


theorem main : H1 → H2 → OMA.R_Erdos835_erdos_835_R1.H2 := by
  intro hdisjoint hhalf
  unfold H1 at hdisjoint
  unfold H2 at hhalf
  unfold OMA.R_Erdos835_erdos_835_R1.H2
  dsimp only at hdisjoint hhalf ⊢
  obtain ⟨c, hboundary, hproper⟩ := hhalf
  refine ⟨fun A => c (if (31 : Fin 32) ∈ A then A.erase 31 else Finset.univ.erase 31 \ A),
    hboundary, ?_⟩
  intro A B hA hB hne hAB hc
  exact False.elim (liftColour hproper (hdisjoint c hproper) hA hB hne hAB hc)

end OMA.R_Erdos835_erdos_835_R1_H2_R1
