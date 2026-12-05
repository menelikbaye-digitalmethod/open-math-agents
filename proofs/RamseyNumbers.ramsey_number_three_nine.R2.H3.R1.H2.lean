import OMAReductions.R_RamseyNumbers_ramsey_number_three_nine_R2_H3_R1

-- Credit: adapted from proofs/RamseyNumbers.ramsey_number_three_nine.R2.H3.lean
/-
A kernel check of independent attachment sets for a single extra vertex.

The adjacency masks are decoded from Brendan McKay's
[Ramsey catalogue](https://users.cecs.anu.edu.au/~bdm/data/r36_17.g6)
([CC BY 4.0](https://users.cecs.anu.edu.au/~bdm/data/)).
-/

open SimpleGraph
open scoped BigOperators

namespace OMA.Ramsey39SingleExtension

def catalogueRows : Fin 7 → Fin 17 → ℕ :=
  ![
    ![0x1c200, 0x12880, 0x9500, 0x1a140, 0x150a0, 0x2e10, 0x5c08, 0x8612, 0x4a0c, 0x11a1, 0x100e4, 0x8162, 0x2254, 0x502a, 0x2151, 0x88d, 0x41b],
    ![0x18600, 0x15080, 0xa900, 0x12890, 0xd108, 0x16240, 0x9c20, 0x830a, 0x10494, 0x18a1, 0x6141, 0x424c, 0x2252, 0x142c, 0xc32, 0xd5, 0x12b],
    ![0x10310, 0x8490, 0x14808, 0xb004, 0x63, 0xaa10, 0x15410, 0x17002, 0xe801, 0x5421, 0x2a42, 0x1524, 0xac8, 0x5a8, 0x3c4, 0x1012a, 0x80c5],
    ![0x780, 0x14804, 0xb002, 0x1c220, 0x1a140, 0x2d08, 0x5610, 0x7801, 0x5031, 0x2849, 0x18061, 0x82a2, 0x101c4, 0x2b4, 0x1ca, 0xc1c, 0x141a],
    ![0x1e000, 0x2224, 0x11102, 0x8890, 0x4448, 0x4582, 0x2390, 0x11068, 0x8864, 0x18842, 0x13030, 0x6308, 0xc484, 0xc43, 0x1831, 0x1309, 0x685],
    ![0x1e, 0x6061, 0x15801, 0x18601, 0xa181, 0x10a82, 0x11502, 0x5430, 0x4a50, 0x3128, 0x28c8, 0x8524, 0x82c4, 0x10612, 0x8186, 0x5818, 0x206c],
    ![0x1e, 0x6061, 0x14c01, 0x18281, 0xb101, 0x11902, 0x11602, 0x3c08, 0x4630, 0x2948, 0x81c4, 0x82a4, 0x40f0, 0x10292, 0x9106, 0x4c18, 0x206c]
  ]

def catalogueGraph (k : Fin 7) : SimpleGraph (Fin 17) where
  Adj i j := i≠j ∧ (catalogueRows k (min i j)).testBit (max i j).val=true
  symm := ⟨fun {i j} h => ⟨h.1.symm,by simpa only [min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k : Fin 7) : DecidableRel (catalogueGraph k).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def maskOf : List (Fin 17) → ℕ
  | [] => 0
  | i::is => 2^i.val ||| maskOf is

private theorem mask_bit_true (l : List (Fin 17)) (i : Fin 17) :
    (maskOf l).testBit i.val=true ↔ i∈l := by
  induction l with
  | nil => simp [maskOf]
  | cons j l ih =>
    rw [maskOf, Nat.testBit_lor, Bool.or_eq_true, ih]
    by_cases h : i=j
    · subst j
      simp
    · have hval : i.val≠j.val := fun h' => h (Fin.ext h')
      simp [List.mem_cons, h, Nat.testBit_two_pow_of_ne hval.symm]

private def emptyEdges (k : Fin 7) (l : List (Fin 17)) : Bool :=
  l.all fun i => l.all fun j => !(decide ((catalogueGraph k).Adj i j))

private theorem emptyEdges_iff (k : Fin 7) (l : List (Fin 17)) :
    emptyEdges k l=true ↔ (catalogueGraph k)ᶜ.IsClique (l.toFinset : Set (Fin 17)) := by
  constructor
  · intro h i hi j hj hne
    refine ⟨hne,?_⟩
    unfold emptyEdges at h
    have h₁ := List.all_eq_true.mp h i (by simpa using hi)
    have h₂ := List.all_eq_true.mp h₁ j (by simpa using hj)
    simpa using h₂
  · intro h
    unfold emptyEdges
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hne : i=j
    · subst j
      simp
    · have hp := h (by simpa using hi) (by simpa using hj) hne
      simpa using hp.2

private def independentLists (k : Fin 7) (n : ℕ) : List (List (Fin 17)) :=
  ((List.finRange 17).sublistsLen n).filter (emptyEdges k)

private def independentMasks (k : Fin 7) (n : ℕ) : List ℕ :=
  (independentLists k n).map maskOf

private theorem independent_list_complete (k : Fin 7) (S : Finset (Fin 17))
    (hS : (catalogueGraph k)ᶜ.IsClique (S : Set (Fin 17))) :
    ∃ l ∈ independentLists k S.card, l.toFinset=S := by
  let l := (List.finRange 17).filter (fun i => decide (i∈S))
  have hEq : l.toFinset=S := by
    ext i
    simp [l]
  have hNodup : l.Nodup := (List.nodup_finRange _).filter (fun i => decide (i∈S))
  have hLen : l.length=S.card := by
    rw [← hEq,List.toFinset_card_of_nodup hNodup]
  refine ⟨l, List.mem_filter.mpr ⟨?_, (emptyEdges_iff k l).mpr (hEq ▸ hS)⟩,hEq⟩
  apply List.mem_sublistsLen.mpr
  exact ⟨List.filter_sublist,hLen⟩

private theorem independent_list_sound (k : Fin 7) {n : ℕ} {l : List (Fin 17)}
    (h : l∈independentLists k n) : (catalogueGraph k)ᶜ.IsNClique n l.toFinset := by
  obtain ⟨hEnum,hAdj⟩ := List.mem_filter.mp h
  obtain ⟨hSub,hLen⟩ := List.mem_sublistsLen.mp hEnum
  exact ⟨(emptyEdges_iff k l).mp hAdj,
    (List.toFinset_card_of_nodup ((List.nodup_finRange _).sublist hSub)).trans hLen⟩

private def compatible (proofSets : List ℕ) (a b : ℕ) : Bool :=
  proofSets.all (fun s => ((a ||| b) &&& s) != 0)

private theorem compatible_of_pair (k : Fin 7) {a b : List (Fin 17)}
    (hPair : ∀ S : Finset (Fin 17), (catalogueGraph k)ᶜ.IsNClique 5 S →
      ¬ Disjoint S (a.toFinset ∪ b.toFinset)) :
    compatible (independentMasks k 5) (maskOf a) (maskOf b)=true := by
  unfold compatible
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
  obtain ⟨i,hi,hib⟩ := Finset.not_disjoint_iff.mp (hPair l.toFinset (independent_list_sound k hl))
  have hbit : ((maskOf a ||| maskOf b) &&& maskOf l).testBit i.val=true := by
    rw [Nat.testBit_land,Nat.testBit_lor,Bool.and_eq_true,(mask_bit_true l i).mpr]
    · simp only [Bool.or_eq_true, mask_bit_true]
      simpa using hib
    · simpa using hi
  have hz : (maskOf a ||| maskOf b) &&& maskOf l ≠ 0 := by
    intro he
    rw [he,Nat.zero_testBit] at hbit
    contradiction
  simpa using hz


private def singleScan (k : Fin 7) : Bool :=
  let qs := independentMasks k 5
  (List.range 6).any (fun n => (independentMasks k n).any (fun x => compatible qs x x))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem single_scan_verified (k : Fin 7) : singleScan k=false := by
  fin_cases k <;> decide +kernel

/-- No catalogue graph can acquire one new vertex while retaining the
(3,6)-Ramsey restrictions. -/
theorem catalogue_no_single_extension (k : Fin 7) (B : Finset (Fin 17))
    (hB : (catalogueGraph k)ᶜ.IsClique (B : Set (Fin 17))) (hSize : B.card ≤ 5)
    (hHit : ∀ T : Finset (Fin 17), (catalogueGraph k)ᶜ.IsNClique 5 T → ¬ Disjoint T B) :
    False := by
  obtain ⟨b,hb,hB'⟩ := independent_list_complete k B hB
  have hc : compatible (independentMasks k 5) (maskOf b) (maskOf b)=true :=
    compatible_of_pair k (by simpa only [hB',Finset.union_self] using hHit)
  have hTrue : singleScan k=true := by
    unfold singleScan
    exact List.any_eq_true.mpr
      ⟨B.card,List.mem_range.mpr (by omega),List.any_eq_true.mpr
        ⟨maskOf b,List.mem_map_of_mem hb,hc⟩⟩
  rw [single_scan_verified k] at hTrue
  contradiction

end OMA.Ramsey39SingleExtension

theorem OMA.Ramsey39Direct.noSingleAttachment : OMA.R_RamseyNumbers_ramsey_number_three_nine_R2_H3_R1.H2 := by
  intro k G hRows B hB hSize hHit
  have hEq : G = OMA.Ramsey39SingleExtension.catalogueGraph k := by
    ext i j
    exact hRows i j
  subst G
  exact OMA.Ramsey39SingleExtension.catalogue_no_single_extension k B hB hSize hHit


theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_nine_R2_H3_R1.H2 :=
  OMA.Ramsey39Direct.noSingleAttachment
