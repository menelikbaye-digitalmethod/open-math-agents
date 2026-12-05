import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1
import Mathlib
/-! # Eleven-vertex open-neighborhood quotients of order-22 extremizers

The raw graph6 records are entries 181, 235 and 297 (one-based) in Brendan
McKay's minbip22_17.g6. The four quotient representatives are classified
by one-vertex extensions of the order-ten spanning list from PR #40641.
Each valid extension identifies two rows, witnesses a missing edge with no
common neighbor, or supplies a relabeling to a representative. Weighted cuts
eliminate all but eleven labeled multiplicities on the Grötzsch graph.
The fiber counting and graph6 lookup follow PRs #32841 and #36975.
Source: https://users.cecs.anu.edu.au/~bdm/data/graphs.html -/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1_H2_R1
open Finset SimpleGraph
open scoped Classical

/-- The ten-class case of the parent reduction. -/
def H1 : Prop :=
  let E : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ G : SimpleGraph (Fin 22), Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  (univ.image (fun i => G.neighborFinset i)).card=10 →
  (¬ ∃ f : Fin 22 → Fin 9, Function.Surjective f ∧
      ∀ i j,G.Adj i j → (f i,f j)∈E ∨ (f j,f i)∈E) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

/-- The remaining upper bound for quotient orders at least twelve. -/
def H2 : Prop :=
  let E : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ G : SimpleGraph (Fin 22), Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  12 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (¬ ∃ f : Fin 22 → Fin 9, Function.Surjective f ∧
      ∀ i j,G.Adj i j → (f i,f j)∈E ∨ (f j,f i)∈E) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

private lemma pack_bits {n : ℕ} (f : Fin n → Bool) :
    ∃ k : Fin (2^n),∀ i,k.val.testBit i.val=f i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i => f i.succ)
    have bound : Nat.bit (f 0) k.val < 2^(n+1) := by
      have h := k.isLt
      cases val : f 0 <;> simp [Nat.bit,pow_succ] <;> omega
    refine ⟨⟨_,bound⟩,Fin.cases ?_ (fun i => ?_)⟩
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (hk i)

/-- Insert a new vertex after embedding the first n vertices in a representative.
Delete all old edges inside the new neighborhood, then use the certified
embedding of this extension. Triangle-freeness protects every original edge. -/
lemma grow_catalog {n a b : ℕ} (base : Fin a → ℕ → ℕ → Bool) (next : Fin b → ℕ → ℕ → Bool)
    (old : ∀ G : SimpleGraph (Fin n),G.CliqueFree 3 →
    ∃ k : Fin a,∃ f : Equiv.Perm (Fin n),∀ i j,G.Adj i j → base k (f i).val (f j).val=true) :
  let ext (k) (m : Fin (2^n)) (i j : ℕ) :=
    if i=n then decide (j<n) && m.val.testBit j else if j=n then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  (∀ k m,∃ t : Fin b,∃ h : Equiv.Perm (Fin (n+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true) →
  ∀ G : SimpleGraph (Fin (n+1)),G.CliqueFree 3 →
    ∃ k : Fin b,∃ f : Equiv.Perm (Fin (n+1)),∀ i j,G.Adj i j → next k (f i).val (f j).val=true := by
  intro ext certified G tri
  let R := G.comap (Fin.castSucc : Fin n → Fin (n+1))
  have clean : R.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj i.castSucc j.castSucc from ij,show G.Adj i.castSucc k.castSucc from ik,
       show G.Adj j.castSucc k.castSucc from jk⟩)
  obtain ⟨k,f,hf⟩ := old R clean
  let last := Fin.last n
  obtain ⟨m,hm⟩ := pack_bits (fun i : Fin n => decide (G.Adj (f.symm i).castSucc last))
  have bit (i : Fin n) : m.val.testBit (f i).val = decide (G.Adj i.castSucc last) := by
    simpa only [Equiv.symm_apply_apply] using hm (f i)
  obtain ⟨t,h,map⟩ := certified k m
  let up (e : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases last (fun i => (e i).castSucc)
  have cancel (e : Equiv.Perm (Fin n)) (i : Fin (n+1)) : up e.symm (up e i)=i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [up,last]
  let e : Equiv.Perm (Fin (n+1)) := ⟨up f,up f.symm,cancel f,fun i => by simpa only [Equiv.symm_symm] using cancel f.symm i⟩
  refine ⟨t,e.trans h,?_⟩
  intro i j edge
  apply map
  change ext k m (up f i).val (up f j).val=true
  revert edge
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      intro adj
      simpa [up,last,ext,bit,(f j).isLt] using (show G.Adj j.castSucc (Fin.last n) from adj.symm)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      intro adj
      simpa [up,last,ext,bit,ne_of_lt (f i).isLt] using adj
    | cast j =>
      intro adj
      have sep : ¬ (G.Adj i.castSucc last ∧ G.Adj j.castSucc last) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨adj,h.1,h.2⟩)
      have elem := hf i j (show R.Adj i j from adj)
      by_cases hi : G.Adj i.castSucc last
      · have hj : ¬G.Adj j.castSucc last := fun h => sep ⟨hi,h⟩
        simp [up,ext,ne_of_lt (f i).isLt,ne_of_lt (f j).isLt,bit,elem,hj]
      · simp [up,ext,ne_of_lt (f i).isLt,ne_of_lt (f j).isLt,bit,elem,hi]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_1 :
  let base (k : Fin 1) (i j : ℕ) := (0x0 : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 1) (i j : ℕ) := (0x402 : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^1)) (i j : ℕ) :=
    if i=1 then decide (j<1) && m.val.testBit j else if j=1 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 1,∃ h : Equiv.Perm (Fin (1+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 1 → Fin 1 → ℕ := ![
    ![
      0x400200]]
  let code (k : Fin 1) (m : Fin (2^1)) :=
    (blocks k (Fin.ofNat 1 (m.val/2))) >>> (13*(m.val%2))
  let choice (k m) := Fin.ofNat 1 ((code k m)%32)
  let lab (k m) (i : Fin 2) := Fin.ofNat 2 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 2,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 2) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_2 :
  let base (k : Fin 1) (i j : ℕ) := (0x402 : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 1) (i j : ℕ) := (0x100406 : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^2)) (i j : ℕ) :=
    if i=2 then decide (j<2) && m.val.testBit j else if j=2 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 1,∃ h : Equiv.Perm (Fin (2+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 1 → Fin 1 → ℕ := ![
    ![
      0x2101008084004200]]
  let code (k : Fin 1) (m : Fin (2^2)) :=
    (blocks k (Fin.ofNat 1 (m.val/4))) >>> (17*(m.val%4))
  let choice (k m) := Fin.ofNat 1 ((code k m)%32)
  let lab (k m) (i : Fin 3) := Fin.ofNat 3 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 3,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 3) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_3 :
  let base (k : Fin 1) (i j : ℕ) := (0x100406 : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 2) (i j : ℕ) := (0x180902406000000000000000004010040e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^3)) (i j : ℕ) :=
    if i=3 then decide (j<3) && m.val.testBit j else if j=3 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 2,∃ h : Equiv.Perm (Fin (3+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 1 → Fin 1 → ℕ := ![
    ![
      0x32101908048c4026420121300990804c840064200]]
  let code (k : Fin 1) (m : Fin (2^3)) :=
    (blocks k (Fin.ofNat 1 (m.val/8))) >>> (21*(m.val%8))
  let choice (k m) := Fin.ofNat 2 ((code k m)%32)
  let lab (k m) (i : Fin 4) := Fin.ofNat 4 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 4,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 4) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_4 :
  let base (k : Fin 2) (i j : ℕ) := (0x180902406000000000000000004010040e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 3) (i j : ℕ) := (0x3018090601400000000000000e044110440e000000000000001004010041e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^4)) (i j : ℕ) :=
    if i=4 then decide (j<4) && m.val.testBit j else if j=4 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 3,∃ h : Equiv.Perm (Fin (4+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 2 → Fin 1 → ℕ := ![
    ![
      0x4321021908050c8042864201430210a190804d08402864201403210a190804c90402864201321400a1908050c8400864200],
    ![
      0x4321021908050c804226840243021098a1008d0840268420140321099200850c48046480214321011920084d08402684201]]
  let code (k : Fin 2) (m : Fin (2^4)) :=
    (blocks k (Fin.ofNat 1 (m.val/16))) >>> (25*(m.val%16))
  let choice (k m) := Fin.ofNat 3 ((code k m)%32)
  let lab (k m) (i : Fin 5) := Fin.ofNat 5 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 5,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 5) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_5 :
  let base (k : Fin 3) (i j : ℕ) := (0x3018090601400000000000000e044110440e000000000000001004010041e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 4) (i j : ℕ) := (0xc0e044110c02c000000000001c0701c380e038000000000007821084210841e000000000000401004010043e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^5)) (i j : ℕ) :=
    if i=5 then decide (j<5) && m.val.testBit j else if j=5 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 4,∃ h : Equiv.Perm (Fin (5+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 3 → Fin 2 → ℕ := ![
    ![
      0x5043210aa1908055084c04a86420154231012a1908050d48402a86420154321012a1908050c94402a8642014321500aa19080550c8400a864200,
      0x5432102a19080550c8042a8642015430210aa1908054850c04a8642015403210aa1908054904c04a86420152431012a19080514c8402a864201],
    ![
      0x504321090aa180900c944642a8602403521190aa1809504c80642a8602405321190aa180950c480642a8602543210190aa180914c84028a64201,
      0x5432102a19080550c80428264a035430210a09a900d4850c0428a64035403210a0a9900d4904c04286a40352431010a19280d14c84028a64201],
    ![
      0x5043210a299080d14c80464a8620254231012a118808d5084066a8420354321011a92008d50c84046a480233215401990aa00cc855006642a803,
      0x5432102a19080550c80424a862025430210a18a900d4850c04680a4235403210928a18090d4408668a02434350121928a18094850c0468a0243]]
  let code (k : Fin 3) (m : Fin (2^5)) :=
    (blocks k (Fin.ofNat 2 (m.val/16))) >>> (29*(m.val%16))
  let choice (k m) := Fin.ofNat 4 ((code k m)%32)
  let lab (k m) (i : Fin 6) := Fin.ofNat 6 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 6,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 6) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_6 :
  let base (k : Fin 4) (i j : ℕ) := (0xc0e044110c02c000000000001c0701c380e038000000000007821084210841e000000000000401004010043e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 6) (i j : ℕ) := (0x901c07118380e0700000000007078210846018058000000000307821084211805c000000000701c0701c781e078000000003e10441104411043e000000000100401004010047e : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^6)) (i j : ℕ) :=
    if i=6 then decide (j<6) && m.val.testBit j else if j=6 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 6,∃ h : Equiv.Perm (Fin (6+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 4 → Fin 4 → ℕ := ![
    ![
      0x2106543132a19080595084c04ca8642016542310132a19080550d88402ca8642016543210132a19080550c98402ca86420154321600b2a190805950c8400ca864200,
      0x60543210b2a190804859500c4ca8642012165043132a19080594850c04ca8642012160543132a19080594904c04ca8642016524310132a190805518c8402ca864201,
      0x65043210b2a190804985500c4ca8642012615043132a19080589450c04ca8642012610543132a19080589504c04ca8642016254310132a190805590c8402ca864201,
      0x654321032a190805950c8042ca86420165430210b2a190804995040c4ca86420165403210b2a190804994500c4ca8642012651043132a19080588550c04ca864201],
    ![
      0x5064321190b2a180995084c0842ca86026542310210b2a18099504c80642ca86026543210210b2a1809950c480642ca86026543210190b2a1809590c8402ac864201,
      0x6054321090b2a1809410c984642ca86025043621190b2a180994850c0842ca86025046321190b2a180994904c0842ca86026524310210b2a18099450c80642ca8602,
      0x65043210a8b21900c985500c4c08426a426150431302118a9189450c042a8c640326105431302190a9189504c042a86c403625431010aa19300d590c8402ac864201,
      0x654321032a190805950c8042a2864c0365430210a8a1b100c995040c4c04286a465403210a8a31900c994500c4c04826a426510431301218a9188550c042ac86403],
    ![
      0x210654311aa310814d518804aca86042535460212b2a190095950c840ac420a8626543210132a190809950c8404ca8642026543210132a190809950c8404ca864202,
      0x60543210ab2190811590c80486042ca85564302121810ab214c085518ac420a862216054311ab210814d590804aca68042535640212b29a1009594d0840ac420a862,
      0x65043210aa3190811518c80486402ca85546302121900ab214c805518ac420a862261054311b2a10814d950804ac6a8042536540212b1aa100958d50840ac420a862,
      0x654321032a190805950c80424ca8620265430210932a09808995040c4c420a86265403210aa1b1081150d880486420ca855436021219082b214c841518ac420a862],
    ![
      0x21065431130aa1814841950c44c2a860554326102930aa181550c9840a4c2a860554362102930aa181550d8840a4c2a86054362105221b1082910d88414886c420a4,
      0x60543210ab219080d590c80464ca86202216504311a932081558850c0a4a68c205216054311a923081558904c0a4a6c820565243101329218809194c84068ca64203,
      0x65043210930aa1809518840c8460a8c2554620132130aa1808c819504a460a8c2554602132130aa1808c815904a460a8c2532054612930aa180988550c04460a8c25,
      0x654321032a190805950c80424ca8620265430210aa09b100c995040c44a68c20565403210aa0b1900c994500c44a6c820526510431310218a9188550c044ca86204]]
  let code (k : Fin 4) (m : Fin (2^6)) :=
    (blocks k (Fin.ofNat 4 (m.val/16))) >>> (33*(m.val%16))
  let choice (k m) := Fin.ofNat 6 ((code k m)%32)
  let lab (k m) (i : Fin 7) := Fin.ofNat 7 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 7,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 7) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_7 :
  let base (k : Fin 6) (i j : ℕ) := (0x901c07118380e0700000000007078210846018058000000000307821084211805c000000000701c0701c781e078000000003e10441104411043e000000000100401004010047e : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 10) (i j : ℕ) := (0xa8072502321468340580000006c0701c8421078380e0000000640701c86218781e0e0000000240701c07218781e0f00000001c3e10441104c0300b80000000c3e1044110441300bc0000003c0f03c0f3c0f03c0f00000001c0701c0701cf83e0f8000001f88120481204812047e00000004010040100401004fe : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^7)) (i j : ℕ) :=
    if i=7 then decide (j<7) && m.val.testBit j else if j=7 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 10,∃ h : Equiv.Perm (Fin (7+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 6 → Fin 8 → ℕ := ![
    ![
      0x765432101bb2a190805d95084c04eca8642017654231013b2a190805950dc8402eca8642017654321013b2a190805950c9c402eca864201654321700bb2a190805d950c8400eca864200,
      0x2107654313b2a190805d94c85006eca864201765324101bb2a190805d94850c04eca864201765342101bb2a190805d94904c04eca8642017652431013b2a190805951cc8402eca864201,
      0x2170654313b2a190805d8d485006eca864201763524101bb2a190805d89450c04eca864201763542101bb2a190805d89504c04eca8642017625431013b2a19080595d0c8402eca864201,
      0x706543210bb2a19080485d9500c4eca8642012176504313b2a190805d8c855006eca8642012176054313b2a190805d8c945006eca864201763254101bb2a190805d88550c04eca864201,
      0x2710654313b2a190805cd9485006eca864201736524101bb2a190805c99450c04eca864201736542101bb2a190805c99504c04eca8642017265431013b2a1908059d50c8402eca864201,
      0x760543210bb2a1908049c59500c4eca8642012716504313b2a190805cd8855006eca8642012716054313b2a190805cd8945006eca864201736254101bb2a190805c98550c04eca864201,
      0x765043210bb2a1908049d85500c4eca8642012761504313b2a190805cc9855006eca8642012761054313b2a190805cc9945006eca864201732654101bb2a190805c85950c04eca864201,
      0x765432103b2a190805d950c8042eca864201765430210bb2a1908049d95040c4eca864201765403210bb2a1908049d94500c4eca8642012765104313b2a190805cc8595006eca864201],
    ![
      0x6215437290bb2a1809d95084c0a42eca860276542310290bb2a1809d9504c80842eca860276543210290bb2a1809d950c480842eca860276543210210bb2a18099d50c8402cea864201,
      0x60754321210bb2a180818950c5ca42eca860206254137290bb2a1809d94850c0a42eca860206251437290bb2a1809d94904c0a42eca860276524310290bb2a1809d9450c80842eca8602,
      0x60574321210bb2a180819490c5ca42eca860206524137290bb2a1809d89450c0a42eca860206521437290bb2a1809d89504c0a42eca860276254310290bb2a1809d8550c80842eca8602,
      0x70654321090bb2a18098150c9c4842eca860260543721210bb2a18081950c85ca42eca860260547321210bb2a180819508c5ca42eca860206542137290bb2a1809d88550c0a42eca8602,
      0x2710654310390aa1b15cd9485006e0a8426c5736524101b82a118b15c99450c042ca8e6404736542101b82a190b15c99504c042ca86e4047265431010b2a1938119d50c8402cea864201,
      0x760543210b0baa190109c59500c40e4a862c52716504310392a09b15cd8855006e0a4286c527160543103928a1b15cd8945006e0a4826c5736254101b829218b15c98550c042cae86404,
      0x765043210b0aba190109d85500c40ea4862c527615043103a9209b15cc9855006e04a286c527610543103a90a1b15cc9945006e04a826c5732654101b812a18b15c85950c042cea86404,
      0x765432103b2a190805d950c8042c2a864e04765430210b0aa1b90109d95040c40ea8642c5765403210b0aa3990109d94500c40ea8462c527651043103aa109b15cc8595006e042a86c5],
    ![
      0x7654321019b2a390818d951c804ceca8604263654702133b2a190099d950c840c6eca842037654321013b2a190809d950c8404eca8642027654321013b2a190809d950c8404eca864202,
      0x2107654313b2a188121d950c4810eca8604277654321043b2a19009dd950c840e6eca842037653421019b2ba10818d95d0804ceca6804263657402133b29a10099d94d0840c6eca84203,
      0x2170654313b22988121d914c4810ec8a604277645321043b2299009dd914c840e6eca842037635421019b3aa10818d9d50804cec6a804263675402133b1aa10099d8d50840c6eca84203,
      0x706543210b3aa1908159d50c804a06ca8e42667543021281b2a138980d95085cc6eca842032176054313b21a88121d90d44810ec86a04277643521043b21a9009dd90d4840e6eca84203,
      0x2710654313a32988121d194c4810e8ca604277465321043a3299009dd194c840e6eca842037365421019bb2a10818dd950804ce6ca8042637654021339b2a10099cd950840c6eca84203,
      0x760543210b2ba19081595d0c804a0c6a8e426657430212831aa1389818d5085cc6eca842032716054313a31a88121d18d44810e8c6a04277463521043a31a9009dd18d4840e6eca84203,
      0x765043210b2a3990815951cc804a0ca68e4266547302128329a13898194d085cc6eca842032761054313a1b288121d0d944810e86ca04277436521043a1b29009dd0d94840e6eca84203,
      0x765432103b2a190805d950c80424eca8620276543021093b2a098089d95040c46eca84203765403210b2a1b90815950dc804a0ca86e426654370212832a1938981950c85cc6eca84203],
    ![
      0x210765433138b2a1818841d950cc4e2ca8606657413024138b2a181995d04c0904e2ca8606657431024138b2a181995d0c40904e2ca86062105437629082a1bb1484150dd8a420a86ec5,
      0x210765431138b2a1818841d950c44e2ca8606210657433138b2a181884195d0cc4e2ca8606210675433138b2a18188419d50cc4e2ca8606657143024138b2a181995c50c0904e2ca8606,
      0x2170654313b0aa181209d85500cc4c6ea82067635241019b12ba08199c9450c0c2ce8a60487635421019b12a388199c9504c0c2ce86a0487625431013b12a188095d90c8408aec864204,
      0x706543210b3aa1908119d50c80484eca862022176504313b0a1a81209d95040cc4c6a8e2062176054313b0a2981209d94500cc4c6ae82067632541019b13aa08199c8550c0c2cea86048,
      0x620754312938b2a1809c4990d410460ca8e26712645304138b2a1808c819d504c460ca8e26712654304138b2a1808c8195d04c460ca8e26320654713138b2a1809c85950c04460ca8e26,
      0x760543210938b2a180988150dc4a460ca8e26620547312938b2a1809c490d9410460ca8e26620574312938b2a1809c4918d410460ca8e26712465304138b2a1808c81d9504c460ca8e26,
      0x765043210b28ba190109d85500c44c6ea820627615043102b9209b15cc98550062ce8a604827610543102b90a1b15cc99450062ce86a048732654101b902a18b15c85950c044eca86205,
      0x765432103b2a190805d950c80424eca86202765430210b28a1b90109d95040c44c6a8e206765403210b28a3990109d94500c44c6ae820627651043102ba109b15cc85950062cea86048],
    ![
      0x210765433138b2a181c841d950cc4e2ca8607210765433138b2a181c841d950cc4e2ca860765743102432ba18812195d0c4090cae86204865743102432ba18812195d0c4090cae862048,
      0x210765431138b2a181c841d950c44e2ca8607210765431138b2a181c841d950c44e2ca8607210675433138b2a181c8419d50cc4e2ca8607210675433138b2a181c8419d50cc4e2ca8607,
      0x2170654310130baa1989d85500ceeca862409276150433bb2a1908259c9450c0ec40e2a866763542101bb1aa1080d8c1509c4cc60a84e266305472133182a390995d90c840aaec864205,
      0x706543210b3aa1908159d50c804a06ca8e42667543021281b2a138980d95085cc6eca8420321760543101338aa1989d94500ceace864209276510433ab3a1890259c8550c0ec402ea866,
      0x620754312938b2a1809c4990d410460ca8e2671264530411832ba098c819d504c2e4ca8608712654304138b2a1808c8195d04c460ca8e2632065471311832ba099c85950c042e4ca8608,
      0x760543210938b2a180988150dc4a460ca8e2662054731291832ba099c490d94102e4ca8608620574312938b2a1809c4918d410460ca8e2671246530411832ba098c81d9504c2e4ca8608,
      0x765043210b28ba190109d85500c44c6ea8206276150431131ba8a019cc9855006c40e2a86627610543102b90a1b15cc99450062ce86a0487326541018b3a182921c85950c04a0c4286e5,
      0x765432103b2a190805d950c80424eca8620276543021093b2a098089d95040c46eca84203765403210b28a3990109d94500c44c6ae8206276510431131ab8a019cc8595006c402ea866],
    ![
      0x765432101bb2a19080d0d95c804e86cae4027436570213a1b2b8109d0d95c409086cae204867543210333aa1908199d50c840ccea86420667543210333aa1908199d50c840ccea864206,
      0x210765431010bb2a19885d9500cee8c6a2409217650433ba31a9082595c850c0ece420a866271605433133a8a181d90c549c12468cea20964315720491a338a82595c850c0ece420a866,
      0x2170654310138b2a198859d500cea68ce4209216750433ba1b290825949c50c0ece420a866276105433132b8a181d904d49c1228c6ae4096413572048a31a93825949c50c0ece420a866,
      0x706543210b3aa09901085d9500c44eca6820621765043113b298a019d8c855006ce420a86667540321213b28a18080994dc50c48cae60270265317431232b8189dd8c855006ce420a866,
      0x2710654313a32988121d194c4810e8ca604277465321043a3299009dd194c840e6eca84203736542101a3b299081dcd95084068eca64207736542101a3b299081dcd95084068eca64207,
      0x760543210b2ba19081595d0c804a0c6a8e426657430212831aa1389818d5085cc6eca84203271605431133a8a181c189c54d0c468cea20906271354311a338a825d080594ce8e420ca67,
      0x765043210b2a3990815951cc804a0ca68e4266547302128329a13898194d085cc6eca84203276105431132b8a181c19c854d0c28c6ae4090672135430a31a93825d008594ce8e420ca67,
      0x765432103b2a190805d950c80424eca8620276543021093b2a098089d95040c46eca8420376540321093b28a18098951c40ca48cae60276254701329232b8189c1d94c850c8e420ca67]]
  let code (k : Fin 6) (m : Fin (2^7)) :=
    (blocks k (Fin.ofNat 8 (m.val/16))) >>> (37*(m.val%16))
  let choice (k m) := Fin.ofNat 10 ((code k m)%32)
  let lab (k m) (i : Fin 8) := Fin.ofNat 8 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 8,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 8) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_8 :
  let base (k : Fin 10) (i j : ℕ) := (0xa8072502321468340580000006c0701c8421078380e0000000640701c86218781e0e0000000240701c07218781e0f00000001c3e10441104c0300b80000000c3e1044110441300bc0000003c0f03c0f3c0f03c0f00000001c0701c0701cf83e0f8000001f88120481204812047e00000004010040100401004fe : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 16) (i j : ℕ) := (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^8)) (i j : ℕ) :=
    if i=8 then decide (j<8) && m.val.testBit j else if j=8 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 16,∃ h : Equiv.Perm (Fin (8+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 10 → Fin 16 → ℕ := ![
    ![
      0x8765432101c3b2a1908061d95084c050eca864201876542310143b2a190805d950e084030eca864201876543210143b2a190805d950ca04030eca8642017654321800c3b2a1908061d950c84010eca864200,
      0x3210876541c3b2a1908061d94c850070eca8642018765324101c3b2a1908061d94850c050eca8642018765342101c3b2a1908061d94904c050eca864201876524310143b2a190805d9520c84030eca864201,
      0x3218076541c3b2a1908061d8d4850070eca8642018763524101c3b2a1908061d89450c050eca8642018763542101c3b2a1908061d89504c050eca864201876254310143b2a190805d9610c84030eca864201,
      0x210876543143b2a190804c861d941070eca8642013218760541c3b2a1908061d8c8550070eca8642013218706541c3b2a1908061d8c9450070eca8642018763254101c3b2a1908061d88550c050eca864201,
      0x3281076541c3b2a1908061cd94850070eca8642018736524101c3b2a1908061c99450c050eca8642018736542101c3b2a1908061c99504c050eca864201872654310143b2a190805da150c84030eca864201,
      0x218076543143b2a190804ca05d941070eca8642013281760541c3b2a1908061cd88550070eca8642013281706541c3b2a1908061cd89450070eca8642018736254101c3b2a1908061c98550c050eca864201,
      0x218706543143b2a190804ca1c5941070eca8642013287160541c3b2a1908061cc98550070eca8642013287106541c3b2a1908061cc99450070eca8642018732654101c3b2a1908061c85950c050eca864201,
      0x8076543210c3b2a190804861d9500c50eca864201218765043143b2a190804ca1d9441070eca864201218760543143b2a190804ca1d8541070eca8642013287610541c3b2a1908061cc85950070eca864201,
      0x3821076541c3b2a1908060dd94850070eca8642018376524101c3b2a19080609d9450c050eca8642018376542101c3b2a19080609d9504c050eca864201827654310143b2a190805e1950c84030eca864201,
      0x281076543143b2a190804e085d941070eca8642013821760541c3b2a1908060dd88550070eca8642013821706541c3b2a1908060dd89450070eca8642018376254101c3b2a19080609d8550c050eca864201,
      0x281706543143b2a190804e09c5941070eca8642013827160541c3b2a1908060dc98550070eca8642013827106541c3b2a1908060dc99450070eca8642018372654101c3b2a19080609c5950c050eca864201,
      0x8706543210c3b2a190804a05d9500c50eca864201281765043143b2a190804e09d9441070eca864201281760543143b2a190804e09d8541070eca8642013827610541c3b2a1908060dc85950070eca864201,
      0x287106543143b2a190804e1c85941070eca8642013872160541c3b2a1908060c9d8550070eca8642013872106541c3b2a1908060c9d9450070eca8642018327654101c3b2a190806085d950c050eca864201,
      0x8760543210c3b2a190804a1c59500c50eca864201287165043143b2a190804e1c99441070eca864201287160543143b2a190804e1c98541070eca8642013872610541c3b2a1908060c9c5950070eca864201,
      0x8765043210c3b2a190804a1d85500c50eca864201287615043143b2a190804e1d89441070eca864201287610543143b2a190804e1d88541070eca8642013876210541c3b2a1908060c85d950070eca864201,
      0x87654321043b2a1908061d950c80430eca8642018765430210c3b2a190804a1d95040c50eca8642018765403210c3b2a190804a1d94500c50eca864201287651043143b2a190804e1d94841070eca864201],
    ![
      0x876543210310c3b2a180a1d95084c0a430eca8602876542310290c3b2a180a1d9504c808430eca8602876543210290c3b2a180a1d950c4808430eca8602876543210210c3b2a1809e1950c8402f0ca864201,
      0x72165438290c3b2a180a1d94c8500c430eca8602876532410310c3b2a180a1d94850c0a430eca8602876534210310c3b2a180a1d94904c0a430eca8602876524310290c3b2a180a1d9450c808430eca8602,
      0x72615438290c3b2a180a1d8d48500c430eca8602876352410310c3b2a180a1d89450c0a430eca8602876354210310c3b2a180a1d89504c0a430eca8602876254310290c3b2a180a1d8550c808430eca8602,
      0x708654321210c3b2a18081c9950c60a430eca8602072654138290c3b2a180a1d8c85500c430eca8602072651438290c3b2a180a1d8c94500c430eca8602876325410310c3b2a180a1d88550c0a430eca8602,
      0x76215438290c3b2a180a1cd948500c430eca8602873652410310c3b2a180a1c99450c0a430eca8602873654210310c3b2a180a1c99504c0a430eca8602872654310290c3b2a180a1c5950c808430eca8602,
      0x706854321210c3b2a18081d8950c60a430eca8602076254138290c3b2a180a1cd885500c430eca8602076251438290c3b2a180a1cd894500c430eca8602873625410310c3b2a180a1c98550c0a430eca8602,
      0x706584321210c3b2a18081d9490c60a430eca8602076524138290c3b2a180a1cc985500c430eca8602076521438290c3b2a180a1cc994500c430eca8602873265410310c3b2a180a1c85950c0a430eca8602,
      0x807654321090c3b2a1809c1950ca048430eca8602706543821210c3b2a18081d950c860a430eca8602706548321210c3b2a18081d9508c60a430eca8602076542138290c3b2a180a1cc859500c430eca8602,
      0x3821076541c032a190b9a0dd948500700ca8426e58376524101c032a118b9609d9450c042eca9064048376542101c032a190b9609d9504c042eca87040482765431010bb2a194011e1950c8402f0ca864201,
      0x28107654310410b2a1b94e085d9410700ca6428e63821760541c0329920b9a0dd885500700ca4286e53821706541c0329a10b9a0dd894500700ca4826e58376254101c0329218b9609d8550c042ecb086404,
      0x281706543104130aa1b94e09c59410700c6a428e63827160541c031a920b9a0dc985500700c4a286e53827106541c031aa10b9a0dc994500700c4a826e58372654101c0312a18b9609c5950c042ed0a86404,
      0x8706543210b8c32a19010a05d9500c4104ca862e5281765043104132a09b94e09d94410700c642a8e62817605431041328a1b94e09d85410700c64a28e63827610541c03192a0b9a0dc859500700c42a86e5,
      0x287106543104310aa1b94e1c8594107006ca428e63872160541c01b2920b9a0c9d855007004ca286e53872106541c01b2a10b9a0c9d945007004ca826e58327654101c0132a18b96085d950c042f0ca86404,
      0x8760543210b8b42a19010a1c59500c410c4a862e5287165043104312a09b94e1c9944107006c42a8e62871605431043128a1b94e1c9854107006c4a28e63872610541c01b12a0b9a0c9c595007004c2a86e5,
      0x8765043210b8b2c219010a1d85500c410ca4862e5287615043104329209b94e1d89441070064c2a8e62876105431043290a1b94e1d88541070064ca28e63876210541c01932a0b9a0c85d950070042ca86e5,
      0x87654321043b2a1908061d950c8042e2ca8650048765430210b8b2a1c1010a1d95040c410ca8642e58765403210b8b2a419010a1d94500c410ca8462e528765104310432a109b94e1d948410700642ca8e6],
    ![
      0x87654321019bb2a41081cdd9520804f0eca8604273765480213c3b2a19009e1d950c840e70eca84203876543210143b2a19080a1d950c84050eca864202876543210143b2a19080a1d950c84050eca864202,
      0x3210876541c3b2a1881261d950c48130eca8604288765432104c3b2a1900a21d950c841070eca8420387653421019bb2c21081cdd9610804f0eca6804273765840213c3b29a1009e1d94d0840e70eca84203,
      0x3218076541c3b229881261d914c48130ec8a604288764532104c3b229900a21d914c841070eca8420387635421019bb42a1081cdda150804f0ec6a804273768540213c3b1aa1009e1d8d50840e70eca84203,
      0x210876543143b2a18812a1d950c4814086ecb04288765432105021bb2940a010dd94861070eca842033218706541c3b21a881261d90d448130ec86a04288764352104c3b21a900a21d90d4841070eca84203,
      0x3281076541c3a329881261d194c48130e8ca604288746532104c3a329900a21d194c841070eca8420387365421019bc32a1081cde1950804f0e6ca804273786540213c39b2a1009e1cd950840e70eca84203,
      0x218076543143ab218812a1d590c481408e6cb042887564321050239b2940a011cd94861070eca842033281706541c3a31a881261d18d448130e8c6a04288746352104c3a31a900a21d18d4841070eca84203,
      0x218706543143aa318812a1d518c481408ec6b04288754632105023b1a940a011d8d4861070eca842033287106541c3a1b2881261d0d9448130e86ca04288743652104c3a1b2900a21d0d94841070eca84203,
      0x8076543210bc32a190815e1950c804a06eca90427786543021281bb2a1409c0dd950860e70eca84203218760543143aa1b0812a1d50d8481408eca704288754362105023b29940a011d94c861070eca84203,
      0x3821076541c23b298812611d94c481308eca604288476532104c23b29900a211d94c841070eca8420383765421019c3b2a1081ce1d950804f06eca804273876540213c1bb2a1009e0dd950840e70eca84203,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541c23b1a8812611d8d4481308ec6a04288476352104c23b1a900a211d8d4841070eca84203,
      0x281706543142ba318812a15d18c48140e8c6b0428857463210503a31a940a01d18d4861070eca842033827106541c239b28812611cd94481308e6ca04288473652104c239b2900a211cd94841070eca84203,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543142ba1b0812a15d0d848140e8ca70428857436210503a329940a01d194c861070eca84203,
      0x287106543142a3b18812a151d8c48140ec86b0428854763210503b21a940a01d90d4861070eca842033872106541c21bb28812610dd944813086eca04288437652104c21bb2900a210dd94841070eca84203,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543142a39b0812a151cd848140ec8a70428854736210503b229940a01d914c861070eca84203,
      0x8765043210bb2a4190815d9520c804a0eca690427765483021283b29a1409c1d94d0860e70eca84203287610543142a1bb0812a150dd848140eca870428854376210503b2a1940a01d950c861070eca84203,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210bb2a1c10815d950e0804a0eca870427765438021283b2a19409c1d950c860e70eca84203],
    ![
      0x8765432101c3b2a19080e1d950c84070eca8642038765432101c3b2a19080e1d950c84070eca8642038765432101c3b2a19080e1d950c84070eca8642038765432101c3b2a19080e1d950c84070eca864203,
      0x3210876541a3b2c19082d1d960c80570eca82064c4765830215c3b2a0981321d9504c8190eca80642b4765803215c3b2a1881321d950c48190eca86042b876543210643b2a1900ae1d950c841706420eca83,
      0x3218076541a3b4299082d1da14c80570ec8a2064c4768530215c3b228981321d9144c8190ec8a0642b4768503215c3b229881321d914c48190ec8a6042b876453210643b229900ae1d914c841706420eca83,
      0x210876543110821bb2c248410dda1530eca82064d2104378654c3b2a0981361d9504c81b064208ecac2104387654c3b2a1881361d950c481b06420e8cac8765432106c19083b22b20c841d951906420eca83,
      0x3281076541a3c3299082d1e194c80570e8ca2064c4786530215c3a328981321d1944c8190e8ca0642b4786503215c3a329881321d194c48190e8ca6042b874653210643a329900ae1d194c841706420eca83,
      0x218076543110a01bb2c248500dda1530eac82064d2140378654c3ab20981361d5904c81b062408ecac2140387654c3ab21881361d590c481b06240e8cac8756432106c18903b22b20c481d951906420eca83,
      0x218706543110a183b2c24850c1da1530ea8c2064d2143078654c3aa30981361d5184c81b062048ecac2143087654c3aa31881361d518c481b06204e8cac8754632106c18813b22b20c409d951906420eca83,
      0x8076543210bc32a190819e1950c804c50eca862097865430213143b2a09824a1d95040d2806430ecab7865403213143b28a1824a1d94500d280642f0cab2876510434a0190bb42ad00c85d961706420eca83,
      0x3821076541a43b299082d21d94c805708eca2064c4876530215c23b289813211d944c81908eca0642b4876503215c23b298813211d94c481908eca6042b8476532106423b29900ae11d94c841706420eca83,
      0x281076543112081bb2c249040dda1530aec82064d2410378654c2bb209813615d904c81b026408ecac2410387654c2bb218813615d90c481b02640e8cac8576432106c09903b22b204c81d951906420eca83,
      0x2817065431120983b2c24904c1da1530ae8c2064d2413078654c2ba309813615d184c81b026048ecac2413087654c2ba318813615d18c481b02604e8cac8574632106c09813b22b204c09d951906420eca83,
      0x8706543210bb42a190819da150c804c4f0ca86209768543021313c32a098249e195040d2860430ecab768540321313c328a18249e194500d286042f0cab2786510434a1810bb42ad0c085d961706420eca83,
      0x2871065431121883b2c2490c41da1530a8ec2064d2431078654c2a3b098136151d84c81b020648ecac2431087654c2a3b188136151d8c481b02064e8cac8547632106c08193b22b2040c9d951906420eca83,
      0x8760543210bb2c2190819d9610c804c4ed0a86209765843021313b42a098249da15040d2864030ecab765840321313b428a18249da14500d286402f0cab2768510434a1900bb42ad0c805d961706420eca83,
      0x8765043210bb2a4190819d9520c804c4ecb086209765483021313b2c2098249d961040d2864210ecab765480321313b2c0a18249d960500d286420f0cab2765810434a19083b42ad0c841d961706420eca83,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1808a1d94500c470eca4820328765104311c3b290a00ce1d948410706420eca83],
    ![
      0x1024376584940bb2a181c4090dd9612502eca86077685413025140bb2a181dda1504c094502eca86077685431025140bb2a181dda150c4094502eca8607210654387290832a1c394841950e1ca420ca870e5,
      0x2108765433940bb2a181c8421d950ce502eca86071024763584940bb2a181c4091d8d612502eca86071024736584940bb2a181c4091cd9612502eca86077685143025140bb2a181dda1450c094502eca8607,
      0x2107865433940bb2a181c841e1950ce502eca86071027463584940bb2a181c409d18d612502eca86071027436584940bb2a181c409d0d9612502eca86077681543025140bb2a181dda0550c094502eca8607,
      0x2108765431140bb2a181c8421d950c4502eca86072107658433940bb2a181c841d9610ce502eca86072107685433940bb2a181c841da150ce502eca86071027643584940bb2a181c409d90d612502eca8607,
      0x3281076541c38b2a18125e0d94850162f086ca04987365241019b932c2081de099450c0e2f0a8c604a87365421019b932a4081de099504c0e2f0a86c04a872654310143932a18809a1d50c8408d0ea864204,
      0x2180765431438b2a18128a1c59500ce4e70ca82073281760541c38b21a8125e0d88550162f08ca60493281706541c38b2298125e0d89450162f08c6a04987362541019b9342a081de098550c0e2f0ac8604a,
      0x2187065431438ab218128a1d85500ce4e6d0a82073287160541c38a31a8125e0c98550162f0c8a60493287106541c38a3298125e0c99450162f0c86a04987326541019b9432a081de085950c0e2f0ca8604a,
      0x8076543210bc32a190811e1950c804850eca862022187650431438aa1b0128a1d95040ce4e6ca902072187605431438aa318128a1d94500ce4e6cb082073287610541c38a1b28125e0c85950162f0ca86049,
      0x8127654305140bb2a180a049d90d412460eca90278127645304940bb2a1808c81da1504e460eca90278127654304940bb2a1808c81d96104e460eca90273207654813940bb2a180a085d950c04460eca9027,
      0x7208654312940bb2a180a049d50d814460eca90278127546305140bb2a180a049d0d9412460eca90278127564305140bb2a180a049d18d412460eca90278127465304940bb2a1808c81e19504e460eca9027,
      0x7206854312940bb2a180a0495d0d814460eca90278125746305140bb2a180a0491cd9412460eca90278125764305140bb2a180a0491d8d412460eca90278124765304940bb2a1808c821d9504e460eca9027,
      0x8706543210940bb2a1809c81950e04a460eca90277206548312940bb2a180a04950dd814460eca90277206584312940bb2a180a04951cd814460eca90278125476305140bb2a180a0490dd9412460eca9027,
      0x287106543103410aa1b94e1c85941062f086ca0493872160541c1832920b9a0c9d8550062f0a8c604a3872106541c1832a10b9a0c9d9450062f0a86c04a8327654101c1032a18b96085d950c0450eca86205,
      0x8760543210bb0c2a19010a1c59500c44e70ca8207287165043103412a09b94e1c99441062f08ca60492871605431034128a1b94e1c98541062f08c6a0493872610541c18312a0b9a0c9c5950062f0ac8604a,
      0x8765043210bb0ac219010a1d85500c44e6d0a8207287615043103429209b94e1d89441062f0c8a60492876105431034290a1b94e1d88541062f0c86a0493876210541c18132a0b9a0c85d950062f0ca8604a,
      0x87654321043b2a1908061d950c804250eca862028765430210bb0aa1c1010a1d95040c44e6ca902078765403210bb0aa419010a1d94500c44e6cb0820728765104310342a109b94e1d94841062f0ca86049],
    ![
      0x1024376584940bb2a18204090dd9612502eca86081024376584940bb2a18204090dd9612502eca860876854310253b42a188129da150c4094ed0a86204a76854310253b42a188129da150c4094ed0a86204a,
      0x2108765433940bb2a18208421d950ce502eca86082108765433940bb2a18208421d950ce502eca86081024736584940bb2a18204091cd9612502eca86081024736584940bb2a18204091cd9612502eca8608,
      0x2107865433940bb2a1820841e1950ce502eca86082107865433940bb2a1820841e1950ce502eca86081027436584940bb2a1820409d0d9612502eca86081027436584940bb2a1820409d0d9612502eca8608,
      0x2108765431140bb2a18208421d950c4502eca86082108765431140bb2a18208421d950c4502eca86082107685433940bb2a1820841da150ce502eca86082107685433940bb2a1820841da150ce502eca8608,
      0x3281076541a39b2c1082de0d94850190eca86240e783652410643b2a190839e099450c10e24860cb098736542101c39b2a1080dcc1950a04ee60ca850277306548213b9832a4109da1d50c840ad0ea864205,
      0x218076543110b821b2c24a1c59500d0cf06a8420e287165043433c1aa09038e1c99441186e90ca420b3281706541a39b429082de0d89450190eca68240e783625410643b29a10839e098550c10e24806cb09,
      0x218706543110ba01b2c24a1d85500d0cf0a68420e287615043433c29a09038e1d89441186e8d0a420b3287106541a39c329082de0c99450190ec6a8240e783265410643b1aa10839e085950c10e24086cb09,
      0x8076543210bc32a190815e1950c804a06eca90427786543021281bb2a1409c0dd950860e70eca84203218760543110ba1832c24a1d94500d0cf0a86420e287651043433c2a189038e1d94841186e8cb0420b,
      0x8127654305140bb2a180a049d90d412460eca902781276453049183b2c209cc81da1504e304eca86098127654304940bb2a1808c81d96104e460eca902732076548139183b2c209e085d950c04304eca8609,
      0x7208654312940bb2a180a049d50d814460eca902781275463051183b2c209e049d0d9412304eca86098127564305140bb2a180a049d18d412460eca902781274653049183b2c209cc81e19504e304eca8609,
      0x7206854312940bb2a180a0495d0d814460eca902781257463051183b2c209e0491cd9412304eca86098125764305140bb2a180a0491d8d412460eca902781247653049183b2c209cc821d9504e304eca8609,
      0x8706543210940bb2a1809c81950e04a460eca902772065483129183b2c209e04950dd814304eca86097206584312940bb2a180a04951cd814460eca902781254763051183b2c209e0490dd9412304eca8609,
      0x287106543103410aa1b94e1c85941062f086ca04938721605418bc21b029260c9d855006e24860cb093872106541c1832a10b9a0c9d9450062f0a86c04a83276541018bc2a18312a085d950c0470eca84206,
      0x8760543210bb0c2a19010a1c59500c44e70ca82072871650431139c328a01ce1c99441066e90ca420b2871605431034128a1b94e1c98541062f08c6a04938726105418bc231829260c9c595006e24806cb09,
      0x8765043210bb0ac219010a1d85500c44e6d0a82072876150431139b428a01ce1d89441066e8d0a420b2876105431034290a1b94e1d88541062f0c86a04938762105418bc321829260c85d95006e24086cb09,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210bb0aa419010a1d94500c44e6cb082072876510431139b2c0a01ce1d94841066e8cb0420b],
    ![
      0x8765432101c3b2a19080d0dd960805086ecb04028437658021421bb2c010a10dd960409286ecb020497865432103bc32a19081de1950c840ef0ca8642077865432103bc32a19081de1950c840ef0ca864207,
      0x3210876541a3b2c19082dd95040e09a50a8e6c02e76541083269baa41300b95040c9da1a70eca8420b7865342105b8aa0319435cd50a0581c46a8f0c20e735428610711aa3c0b0395040c9da1a70eca8420b,
      0x3218076541a3b4299082dd94500e09a50ae86c02e76514083269bac21300b9504c09da1a70eca8420b78635421059a8a013b435cd4920581c46ae90c20e735248610711aba40b039504c09da1a70eca8420b,
      0x210876543110821bb2c24861d9500d0c6ea90420e218765043431baa409038ca1d94411870eca8420b281760543393c328a182184d51c821cd0ea86402e6135470287343aa1810b8ca1d94411870eca8420b,
      0x3281076541a3c3299082dd85500e09a50ea86c02e76154083269bc2a1300b950c409da1a70eca8420b78365421059aa0813b435cc9520581c46ea90c20e732548610711baa40b03950c409da1a70eca8420b,
      0x218076543110a01bb2c2485e19500d0c6ae90420e217865043431aba409038c9e194411870eca8420b287160543393b428a1821854d1c821cd0ae86402e6153470287342ba1810b8c9e194411870eca8420b,
      0x218706543110a183b2c2485da1500d0c6a8f0420e217685043431aa3c09038c9da14411870eca8420b287610543393b2c0a18218550dc821cd0a8e6402e6154370287342a39810b8c9da14411870eca8420b,
      0x8076543210bc32a099010861d9500c450eca682072187650431143b298a01cca1d94410670eca8420b7865403212143b28a180809d94e050e48ecb060280276531843923b2c018a0ca1d94410670eca8420b,
      0x3821076541c23b298812611d94c481308eca604288476532104c23b29900a211d94c841070eca842038376542101a43b29908220dd950840690eca642088376542101a43b29908220dd950840690eca64208,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541b8aa03194350dda14805646a8f0c20e437685021591aa3c0b03a05d914c81830eca8640c,
      0x281706543142ba318812a15d18c48140e8c6b0428857463210503a31a940a01d18d4861070eca8420338271065419a8a013b4350de194805646ae90c20e437865021591aba40b03a05d194c81830eca8640c,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543113c328a18209c50c1a152d0ea86402e2714308654b43aa1810ba05d518c81a30eca8640c,
      0x287106543142a3b18812a151d8c48140ec86b0428854763210503b21a940a01d90d4861070eca8420338721065419aa0813b4350e1d94805646ea90c20e438765021591baa40b03a051d94c81830eca8640c,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543113b428a18209d04c1a152d0ae86402e2741308654b42ba1810ba055d18c81a30eca8640c,
      0x8765043210bb2a4190815d9520c804a0eca690427765483021283b29a1409c1d94d0860e70eca84203287610543113b2c0a18209d0c41a152d0a8e6402e2743108654b42a39810ba0551d8c81a30eca8640c,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1809c9952040ca48ecb060287265480132923b2c018a021d94c850e30eca8640c],
    ![
      0x78654132063c32a099031cd5208581ce6a9042c0e735482610739aa41308395040c9da1aa82064ed0d78654321043c32a190821e1950c8410f0ca86420878654321043c32a190821e1950c8410f0ca864208,
      0x3210876541990843b2a0dd95040e09aeca820704d7654108326bb2a08419355040c9da1aa82064ed0d78651432063c328a19031cd50a0581ce6a8502c0e735428610739aa14308395040c9da1aa82064ed0d,
      0x281704653409b3842a13984d5d0821d0eca86240f613574028743b2a19083cca1d944118f06420ca8c382710654639c13288230d9e150049d0ce6a8204e36785410274339aa00938ca1d944118f06420ca8c,
      0x2108765431010c3b2a19c861d9500d02c6ea9004e21876504340b1baa04138ca1d944118f06420ca8c281740653409b3c02a13984d51c821d0eca68240f613547028743b29a1083cca1d944118f06420ca8c,
      0x287104653409bb042a139854dd0821d0eac86240f615374028743ab219083cc9e1944118f06420ca8c387210654639943288230da1d50049d0c6ea8204e3687541027431baa00938c9e1944118f06420ca8c,
      0x21807654310140bb2a19c85e19500d02ce6a9004e21786504340b39aa04138c9e1944118f06420ca8c287140653409bb402a139854d1c821d0eac68240f615347028743ab1a1083cc9e1944118f06420ca8c,
      0x786502431281bb142a09c09d8d6050e26a850ec0e027635184389aa1433838ca1d944106f06420ca8c03762154839c3b10aa00c09d90e05506ea820d04d02764318541baa0843134ca1d944106f06420ca8c,
      0x8076543210bc3290a1814861d9500c450ec86a2082187650431143b218a820ca1d944106f06420ca8c786520431281bb412a09c09d94e050e26a904ec0e027653184389aa4133838ca1d944106f06420ca8c,
      0x3821076541b8aa30194350dd960805646a90ec20e437658021591aa438b03a05d950c81830ec8a640c8376542101b821b290c220dd9508406e086ca43088376542101b821b290c220dd9508406e086ca4308,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541b8aa03194350dda14805646a8f0c20e437685021591aa3c0b03a05d914c81830eca8640c,
      0x281706543113c30aa18209c500da152d0ea68402e2714038654b43a9a010ba05d590c81a30ec8a640c3827106541b9c132882310de19480570ce6a8204e4378650215c339aa0093a05d194c81830eca8640d,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543113c328a18209c50c1a152d0ea86402e2714308654b43aa1810ba05d518c81a30eca8640c,
      0x287106543113b40aa18209d040da152d0ae68402e2741038654b42b9a010ba055d90c81a30ec8a640c3872106541b99432882310e1d9480570c6ea8204e4387650215c31baa0093a051d94c81830eca8640d,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543113b428a18209d04c1a152d0ae86402e2741308654b42ba1810ba055d18c81a30eca8640c,
      0x8765043210943b0aa1809c9961040ca48ed0a60287265840132923b42818a021d8d4850e30ec8a640c28761054311c3b10aa00e0551d808d46ea820d04d81547620351baa084313421d90c855030eca8640d,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1809c9952040ca48ecb060287265480132923b2c018a021d94c850e30eca8640c],
    ![
      0x7465830215ba32c1810add1960c0856e8cb06042b7654108326bb2a0841935d950420c9aeca821064d7865432104bc32a190825e1950c8412f0ca8642097865432104bc32a190825e1950c8412f0ca864209,
      0x3210876541990843b2a0cc8421d950664210eca837654108326bb2a0841935d950420c9aeca821064d7465380215ba329c010add194e00856e8ca70042b7654108326bb2a0841935d950420c9aeca821064d,
      0x2014873654030992ba438184c95e11c62c0f04a8e21876504340b1baa0413858dd500a1c70eca8420d7863542106bb18aa01439d8c550209ce502ca086821876504340b1baa0413858dd500a1c70eca8420d,
      0x2108765431010c3b2a19c0861d94d0e0430eca86821876504340b1baa0413858dd500a1c70eca8420d20147836540309a93a438184d49e11c62c10e4a8e21876504340b1baa0413858dd500a1c70eca8420d,
      0x2041873654031892ba43818c495e11c42c10e6a8e21786504340b39aa0413859cd500a1c70eca8420d7836542106bb09aa01439d84d50209ce430ca086821786504340b39aa0413859cd500a1c70eca8420d,
      0x21807654310140bb2a19c0a05d94d0e0502eca86821786504340b39aa0413859cd500a1c70eca8420d20417836540318a93a43818c549e11c42c0f06a8e21786504340b39aa0413859cd500a1c70eca8420d,
      0x7865034213143b0a29824a1d85140d28064f02cab21876504311021bb0ac20810dd8615070eca8420d2876105434a0193b0c2ad00c9d856170642ec0a8321876504311021bb0ac20810dd8615070eca8420d,
      0x8076543210bc329920819e194c9004c50ec86a20921876504311021bb0ac20810dd8615070eca8420d7865304213143b20a9824a1d90540d280650e2cab21876504311021bb0ac20810dd8615070eca8420d,
      0x3821076541b8aa3019435c55180e09a2ea80d064d437658021591aa438b038c951e0581c68ed0a042b8376542101b821b290c21c10d94a050b0ec86420a8376542101b821b290c21c10d94a050b0ec86420a,
      0x281076543142bb218812a15d90c48140e86cb0428857643210503a1b2940a01d0d94861070eca842033821706541b8aa0319435c55018e09a2ea8c1064d437685021591aa3c0b038c9521c581c68ecb0042b,
      0x281706543113c30aa18209e185500d06f0c4a820c2714038654b43a9a010b9a1d4d0049c68ed0a042b3827106541b9c13288231ce09945018e502ca08684378650215c339aa0093a19cd50085ce420870ca9,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca84203281760543113c328a18209e194500d06f0ca4820c2714308654b43aa1810b9a1d50c049c68ecb0042b,
      0x287106543113b40aa18209da05500d06ed04a820c2741038654b42b9a010b9a15cd0049c68ed0a042b3872106541b9943288231cca1945018e430ca08684387650215c31baa0093a18dd50085ce420870ca9,
      0x8760543210bb2c2190815d9610c804a0ec6a90427765843021283b1aa1409c1d8d50860e70eca84203287160543113b428a18209da14500d06ed0a4820c2741308654b42ba1810b9a15d0c049c68ecb0042b,
      0x8765043210943b0aa1808a1d85500c470ec4a8203716584032211bb428209c8dda14050e68ed0a042b28761054311c3b10aa00ce1d88541070642ec0a8308652174328c3b219282461d90c8152e420870ca9,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210943b28a1808a1d94500c470eca48203716548032211bb2c0209c8dd960050e68ecb0042b],
    ![
      0x312807465621b42b8903cc4a01d195886d0ae240f76835241062a18bb40139da0d490418a862ed004e534278601729a13c300b94d09e1805ca684f0c02e534278601729a13c300b94d09e1805ca684f0c02e,
      0x28107463541438b2a183c4d81e1491ca2ec50086f63105278472b38c1201be19c94500dea624c0f08e38217064562431ba9083dce18945018a268ce104e38217064562431ba9083dce18945018a268ce104e,
      0x3218076541881b9432a30c8601d9506206e50ca8c76835241062a18bb40139da0d490418a862ed004e78615430263c30aa18131e18550c098f0c2a8604c58764321072c3b219083961d90c841cb0ec86420e,
      0x210876543110c3b2a1820085e194d0e2c6ae9040e21876504341943b28a03058d5d00a1cf06240c8ac2814706354309aa3940384da1c1491d0ec6a8204f61354708271943b28a031e18d14841ef06240c8ac,
      0x273168543b1a83c210ba1d4d85081a70e2c8a04c3287160541bb18c1282304e1c981158a624c0f08e13526078474229339883cdd86094118e26c500a8c31762805463b18c12823152099cc41ea624c0f08e,
      0x7860524132943832298a00dc9a1450e70e2c8a04c027386154398bc23029304d49e1811ca624c0f08e0372615843892b21c3838e1c9854106e26c500a8c835716240698bc23029305e0d890158a624c0f08e,
      0x218706543110ba4329820851c18e152c6a4f0802e3287160541bb18c1282304e1c981158aec062850e28741063540b42813a1b99d48c5021d08a2ce640f31762805463b18c12823152099cc41eaec062850e,
      0x807654321090c3b2a1809e1894500ca50e8c6a02821876504311943b28a00ca1d18c4150f06240c8ac7862504132813b29c209c0de189450e24ae870c0e02765314839943b28a00c4d610981dcf06240c8ac,
      0x24180736543298ba4103994c5d2009c6f04ca820c186307254739b42a0813dcda150481ee270048cac716845032638b4228193159e0d0481cacf068240e716845032638b4228193159e0d0481cacf068240e,
      0x281076543113c0b2a18209e059500d06f04ca820c07216835438a9b239403854d91c821ce270048cac38217065418b984132a31ce18945018a268ce104e38217065418b984132a31ce18945018a268ce104e,
      0x2817065431120b81b2c24905c0da1530ae2c8064d278615043432bc1a0903995e0d0409c2ed08a064c38271065419c138832a0c60dc819158306e40c8ac17380246560b9c01232b0dda150409e6ed0a8204f,
      0x8706543210bb42a190815da150c804a0e6ca904277685430212839b2a1409c1cd950860e70eca842032817605431138a1832c249e194500d0d0ea86420e2714308654c0baa318135a1d50c049c30eca8604c,
      0x726805143283b11aa409c1d88d5060e70e4ca820308732615438ba91a340385d48d1821ce270048cac24780136540ac310239b8dd86094118e26c500a8c625713048740aa3b1183d4a11d84c1ea0ce26490e,
      0x87605432109438b2a1808a1c59500c470e4ca82037268150432923c1b028a091e0d80550e270048cac28716054311238b41a820e1c9854106e26c500a8c2741608354b129c3820b85e0d890158a0ce26490e,
      0x8765043210bb294218815d94a10c04a0ed06a8427287615043113b242898209d921440d02ed08a064c287610543103c310aa19c9d920540d02af06c804e24761805340c3ab1821389591e040dec0430e8a6f,
      0x87654321043b2a1908061d950c804250eca862028765430210943b2a09808a1d95040c470eca842038765403210b932a409814a1d94500c448ecb062087265480312843b299209c91d96004d030eca8604c]]
  let code (k : Fin 10) (m : Fin (2^8)) :=
    (blocks k (Fin.ofNat 16 (m.val/16))) >>> (41*(m.val%16))
  let choice (k m) := Fin.ofNat 16 ((code k m)%32)
  let lab (k m) (i : Fin 9) := Fin.ofNat 9 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 9,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 9) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma extensions_9 :
  let base (k : Fin 16) (i j : ℕ) := (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i+j)
  let next (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  let ext (k) (m : Fin (2^9)) (i j : ℕ) :=
    if i=9 then decide (j<9) && m.val.testBit j else if j=9 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,∃ t : Fin 31,∃ h : Equiv.Perm (Fin (9+1)),∀ i j,
    ext k m i.val j.val=true → next t (h i).val (h j).val=true := by
  intro base next ext
  let blocks : Fin 16 → Fin 32 → ℕ := ![
    ![
      0x98765432101cc3b2a19080661d95084c0530eca864201987654231014c3b2a1908061d950e4840330eca864201987654321014c3b2a1908061d950ca440330eca86420187654321900cc3b2a19080661d950c840130eca864200,
      0x987654321024c3b2a19080661d94c8500730eca86420198765324101cc3b2a19080661d94850c0530eca86420198765342101cc3b2a19080661d94904c0530eca864201987652431014c3b2a1908061d9524c840330eca864201,
      0x987645321024c3b2a19080661d8d48500730eca86420198763524101cc3b2a19080661d89450c0530eca86420198763542101cc3b2a19080661d89504c0530eca864201987625431014c3b2a1908061d9650c840330eca864201,
      0x32109876541cc3b2a19080661d90c8540930eca864201987643251024c3b2a19080661d8c85500730eca864201987643521024c3b2a19080661d8c94500730eca86420198763254101cc3b2a19080661d88550c0530eca864201,
      0x987465321024c3b2a19080661cd948500730eca86420198736524101cc3b2a19080661c99450c0530eca86420198736542101cc3b2a19080661c99504c0530eca864201987265431014c3b2a1908061da550c840330eca864201,
      0x32190876541cc3b2a19080661d18c8540930eca864201987463251024c3b2a19080661cd885500730eca864201987463521024c3b2a19080661cd894500730eca86420198736254101cc3b2a19080661c98550c0530eca864201,
      0x32198076541cc3b2a19080661d0d88540930eca864201987436251024c3b2a19080661cc985500730eca864201987436521024c3b2a19080661cc994500730eca86420198732654101cc3b2a19080661c85950c0530eca864201,
      0x210987654314c3b2a190804c8661d9410730eca86420132198760541cc3b2a19080661d0c85940930eca86420132198706541cc3b2a19080661d0c98540930eca864201987432651024c3b2a19080661cc859500730eca864201,
      0x984765321024c3b2a19080660dd948500730eca86420198376524101cc3b2a190806609d9450c0530eca86420198376542101cc3b2a190806609d9504c0530eca864201982765431014c3b2a1908061e5950c840330eca864201,
      0x32910876541cc3b2a190806611d8c8540930eca864201984763251024c3b2a19080660dd885500730eca864201984763521024c3b2a19080660dd894500730eca86420198376254101cc3b2a190806609d8550c0530eca864201,
      0x32918076541cc3b2a190806611cd88540930eca864201984736251024c3b2a19080660dc985500730eca864201984736521024c3b2a19080660dc994500730eca86420198372654101cc3b2a190806609c5950c0530eca864201,
      0x219087654314c3b2a190804ca461d9410730eca86420132918760541cc3b2a190806611cc85940930eca86420132918706541cc3b2a190806611cc98540930eca864201984732651024c3b2a19080660dc859500730eca864201,
      0x32981076541cc3b2a190806610dd88540930eca864201984376251024c3b2a19080660c9d85500730eca864201984376521024c3b2a19080660c9d94500730eca86420198327654101cc3b2a1908066085d950c0530eca864201,
      0x219807654314c3b2a190804ca605d9410730eca86420132981760541cc3b2a190806610dc85940930eca86420132981706541cc3b2a190806610dc98540930eca864201984372651024c3b2a19080660c9c59500730eca864201,
      0x219870654314c3b2a190804ca61c59410730eca86420132987160541cc3b2a190806610c9c5940930eca86420132987106541cc3b2a190806610c9d8540930eca864201984327651024c3b2a19080660c85d9500730eca864201,
      0x90876543210cc3b2a1908048661d9500c530eca864201219876504314c3b2a190804ca61d94410730eca864201219876054314c3b2a190804ca61d85410730eca86420132987610541cc3b2a190806610c85d940930eca864201,
      0x948765321024c3b2a1908064e1d948500730eca86420193876524101cc3b2a1908064a1d9450c0530eca86420193876542101cc3b2a1908064a1d9504c0530eca864201928765431014c3b2a19080625d950c840330eca864201,
      0x39210876541cc3b2a190806521d8c8540930eca864201948763251024c3b2a1908064e1d885500730eca864201948763521024c3b2a1908064e1d894500730eca86420193876254101cc3b2a1908064a1d8550c0530eca864201,
      0x39218076541cc3b2a190806521cd88540930eca864201948736251024c3b2a1908064e1c985500730eca864201948736521024c3b2a1908064e1c994500730eca86420193872654101cc3b2a1908064a1c5950c0530eca864201,
      0x291087654314c3b2a190804e4861d9410730eca86420139218760541cc3b2a190806521cc85940930eca86420139218706541cc3b2a190806521cc98540930eca864201948732651024c3b2a1908064e1c859500730eca864201,
      0x39281076541cc3b2a190806520dd88540930eca864201948376251024c3b2a1908064e09d85500730eca864201948376521024c3b2a1908064e09d94500730eca86420193827654101cc3b2a1908064a05d950c0530eca864201,
      0x291807654314c3b2a190804e4a05d9410730eca86420139281760541cc3b2a190806520dc85940930eca86420139281706541cc3b2a190806520dc98540930eca864201948372651024c3b2a1908064e09c59500730eca864201,
      0x291870654314c3b2a190804e4a1c59410730eca86420139287160541cc3b2a190806520c9c5940930eca86420139287106541cc3b2a190806520c9d8540930eca864201948327651024c3b2a1908064e085d9500730eca864201,
      0x98076543210cc3b2a190804a461d9500c530eca864201291876504314c3b2a190804e4a1d94410730eca864201291876054314c3b2a190804e4a1d85410730eca86420139287610541cc3b2a190806520c85d940930eca864201,
      0x39821076541cc3b2a19080650e1d88540930eca864201943876251024c3b2a1908064ca1d85500730eca864201943876521024c3b2a1908064ca1d94500730eca86420193287654101cc3b2a1908064861d950c0530eca864201,
      0x298107654314c3b2a190804e6085d9410730eca86420139821760541cc3b2a19080650e1c85940930eca86420139821706541cc3b2a19080650e1c98540930eca864201943872651024c3b2a1908064ca1c59500730eca864201,
      0x298170654314c3b2a190804e609c59410730eca86420139827160541cc3b2a19080650e09c5940930eca86420139827106541cc3b2a19080650e09d8540930eca864201943827651024c3b2a1908064ca05d9500730eca864201,
      0x98706543210cc3b2a190804a605d9500c530eca864201298176504314c3b2a190804e609d94410730eca864201298176054314c3b2a190804e609d85410730eca86420139827610541cc3b2a19080650e085d940930eca864201,
      0x298710654314c3b2a190804e61c859410730eca86420139872160541cc3b2a19080650ca1c5940930eca86420139872106541cc3b2a19080650ca1d8540930eca864201943287651024c3b2a1908064c861d9500730eca864201,
      0x98760543210cc3b2a190804a61c59500c530eca864201298716504314c3b2a190804e61c994410730eca864201298716054314c3b2a190804e61c985410730eca86420139872610541cc3b2a19080650ca05d940930eca864201,
      0x98765043210cc3b2a190804a61d85500c530eca864201298761504314c3b2a190804e61d894410730eca864201298761054314c3b2a190804e61d885410730eca86420139876210541cc3b2a19080650c861d940930eca864201,
      0x98765432104c3b2a19080661d950c804330eca86420198765430210cc3b2a190804a61d95040c530eca86420198765403210cc3b2a190804a61d94500c530eca864201298765104314c3b2a190804e61d948410730eca864201],
    ![
      0x9876543210390cc3b2a180a61d95084c0c4330eca86029876542310310cc3b2a180a61d9504c80a4330eca86029876543210310cc3b2a180a61d950c480a4330eca86029876543210290cc3b2a180a25d950c840312eca864201,
      0x832176549390cc3b2a180a61d94c8500e4330eca86029876532410390cc3b2a180a61d94850c0c4330eca86029876534210390cc3b2a180a61d94904c0c4330eca86029876524310310cc3b2a180a61d9450c80a4330eca8602,
      0x832716549390cc3b2a180a61d8d48500e4330eca86029876352410390cc3b2a180a61d89450c0c4330eca86029876354210390cc3b2a180a61d89504c0c4330eca86029876254310310cc3b2a180a61d8550c80a4330eca8602,
      0x821765439310cc3b2a180820c9d95064e4330eca86020832765149390cc3b2a180a61d8c85500e4330eca86020832761549390cc3b2a180a61d8c94500e4330eca86029876325410390cc3b2a180a61d88550c0c4330eca8602,
      0x837216549390cc3b2a180a61cd948500e4330eca86029873652410390cc3b2a180a61c99450c0c4330eca86029873654210390cc3b2a180a61c99504c0c4330eca86029872654310310cc3b2a180a61c5950c80a4330eca8602,
      0x827165439310cc3b2a180820dc995064e4330eca86020837265149390cc3b2a180a61cd885500e4330eca86020837261549390cc3b2a180a61cd894500e4330eca86029873625410390cc3b2a180a61c98550c0c4330eca8602,
      0x827615439310cc3b2a180820dd895064e4330eca86020837625149390cc3b2a180a61cc985500e4330eca86020837621549390cc3b2a180a61cc994500e4330eca86029873265410390cc3b2a180a61c85950c0c4330eca8602,
      0x8097654321290cc3b2a1808209d950c64c4330eca86020827654139310cc3b2a180820dd950864e4330eca86020827651439310cc3b2a180820dd949064e4330eca86020837652149390cc3b2a180a61cc859500e4330eca8602,
      0x873216549390cc3b2a180a60dd948500e4330eca86029837652410390cc3b2a180a609d9450c0c4330eca86029837654210390cc3b2a180a609d9504c0c4330eca86029827654310310cc3b2a180a605d950c80a4330eca8602,
      0x872165439310cc3b2a180821cc995064e4330eca86020873265149390cc3b2a180a60dd885500e4330eca86020873261549390cc3b2a180a60dd894500e4330eca86029837625410390cc3b2a180a609d8550c0c4330eca8602,
      0x872615439310cc3b2a180821cd895064e4330eca86020873625149390cc3b2a180a60dc985500e4330eca86020873621549390cc3b2a180a60dc994500e4330eca86029837265410390cc3b2a180a609c5950c0c4330eca8602,
      0x8079654321290cc3b2a180821c9950c64c4330eca86020872654139310cc3b2a180821cd950864e4330eca86020872651439310cc3b2a180821cd949064e4330eca86020873652149390cc3b2a180a60dc859500e4330eca8602,
      0x876215439310cc3b2a180821d8c95064e4330eca86020876325149390cc3b2a180a60c9d85500e4330eca86020876321549390cc3b2a180a60c9d94500e4330eca86029832765410390cc3b2a180a6085d950c0c4330eca8602,
      0x8076954321290cc3b2a180821d8950c64c4330eca86020876254139310cc3b2a180821d8d50864e4330eca86020876251439310cc3b2a180821d8d49064e4330eca86020876352149390cc3b2a180a60c9c59500e4330eca8602,
      0x8076594321290cc3b2a180821d9490c64c4330eca86020876524139310cc3b2a180821d94d0864e4330eca86020876521439310cc3b2a180821d94c9064e4330eca86020876532149390cc3b2a180a60c85d9500e4330eca8602,
      0x9087654321090cc3b2a180a01d950ca44a4330eca86028076543921290cc3b2a180821d950c864c4330eca86028076549321290cc3b2a180821d9508c64c4330eca86020876542139310cc3b2a180821d950c864e4330eca8602,
      0x94876532102483b2a190c1e4e1d948500720eca84270693876524101c83b2a118c1a4a1d9450c0430eca92640593876542101c83b2a190c1a4a1d9504c0430eca872405928765431010c3b2a19481625d950c840312eca864201,
      0x3921087654184990bb2a41e521d8c8540920eca64290794876325102483b29920c1e4e1d885500720eca42870694876352102483b29a10c1e4e1d894500720eca48270693876254101c83b29218c1a4a1d8550c0430ecb286405,
      0x39218076541849938b2a41e521cd88540920ec6a4290794873625102483b1a920c1e4e1c985500720ec4a2870694873652102483b1aa10c1e4e1c994500720ec4a8270693872654101c83b12a18c1a4a1c5950c0430ed2a86405,
      0x291087654310490bb2a1c18e4861d941061264eca83073921876054184993b28a41e521cc85940920ec642a9073921870654184993b0aa41e521cc98540920ec64a290794873265102483b192a0c1e4e1c859500720ec42a8706,
      0x39281076541849b90b2a41e520dd88540920e6ca42907948376251024839b2920c1e4e09d85500720e4ca28706948376521024839b2a10c1e4e09d94500720e4ca8270693827654101c83932a18c1a4a05d950c0430f2ca86405,
      0x2918076543104938b2a1c18e4a05d94106126e4ca830739281760541849b9328a41e520dc85940920e6c42a90739281706541849b930aa41e520dc98540920e6c4a2907948372651024839b12a0c1e4e09c59500720e4c2a8706,
      0x291870654310493b0aa1c18e4a1c594106126ec4a830739287160541849bb128a41e520c9c5940920e64c2a90739287106541849bb10aa41e520c9d8540920e64ca2907948327651024839932a0c1e4e085d9500720e42ca8706,
      0x98076543210c0cbb2a19014a461d9500c4124eca86306291876504310493b2a09c18e4a1d944106126eca84307291876054310493b28a1c18e4a1d854106126eca4830739287610541849bb290a41e520c85d940920e642ca907,
      0x3982107654184b990b2a41e50e1d885409206eca4290794387625102481bb2920c1e4ca1d855007204eca2870694387652102481bb2a10c1e4ca1d945007204eca8270693287654101c813b2a18c1a4861d950c04312eca86405,
      0x2981076543104b90b2a1c18e6085d9410612e64ca83073982176054184b99328a41e50e1c859409206ec42a9073982170654184b9930aa41e50e1c985409206ec4a290794387265102481bb12a0c1e4ca1c595007204ec2a8706,
      0x2981706543104b930aa1c18e609c59410612e6c4a83073982716054184b9b128a41e50e09c59409206e4c2a9073982710654184b9b10aa41e50e09d85409206e4ca290794382765102481b932a0c1e4ca05d95007204e2ca8706,
      0x98706543210c0bcb2a19014a605d9500c412e4ca863062981765043104b932a09c18e609d94410612e6ca843072981760543104b9328a1c18e609d85410612e6ca483073982761054184b9b290a41e50e085d9409206e42ca907,
      0x2987106543104bb10aa1c18e61c859410612ec64a83073987216054184bb1928a41e50ca1c594092064ec2a9073987210654184bb190aa41e50ca1d854092064eca29079432876510248193b2a0c1e4c861d950072042eca8706,
      0x98760543210c0bb4aa19014a61c59500c412ec4a863062987165043104bb12a09c18e61c994410612ec6a843072987160543104bb128a1c18e61c985410612ec6a483073987261054184bb1a90a41e50ca05d94092064e2ca907,
      0x98765043210c0bb2ca19014a61d85500c412eca4863062987615043104bb29209c18e61d894410612eca6843072987610543104bb290a1c18e61d885410612eca6483073987621054184bb2990a41e50c861d940920642eca907,
      0x98765432104c3b2a19080661d950c804302eca86520598765430210c0bb2a1c9014a61d95040c412eca86430698765403210c0bb2a499014a61d94500c412eca8463062987651043104bb2a109c18e61d948410612eca864307],
    ![
      0x987654321019c3b2a490820e1d9524805130eca860428387654902144c3b2a1900a261d950c8410730eca84203987654321014c3b2a19080a61d950c840530eca864202987654321014c3b2a19080a61d950c840530eca864202,
      0x987654321024c3b2a18812a61d950c481530eca860429987654321054c3b2a1900a661d950c8412730eca84203987653421019c3b2ca10820e1d9650805130eca680428387659402144c3b29a100a261d94d08410730eca84203,
      0x987645321024c3b2298812a61d914c481530ec8a60429987645321054c3b229900a661d914c8412730eca84203987635421019c3b4aa10820e1da550805130ec6a80428387695402144c3b1aa100a261d8d508410730eca84203,
      0x32109876541cc3b2a18813261d950c481930eca86042b987654321064c3b2a1900ae61d950c8416730eca84203987643521024c3b21a8812a61d90d4481530ec86a0429987643521054c3b21a900a661d90d48412730eca84203,
      0x987465321024c3a3298812a61d194c481530e8ca60429987465321054c3a329900a661d194c8412730eca84203987365421019c3cb2a10820e1e5950805130e6ca80428387965402144c39b2a100a261cd9508410730eca84203,
      0x32190876541cc3ab218813261d590c481930eac86042b987564321064c3ab21900ae61d590c8416730eca84203987463521024c3a31a8812a61d18d4481530e8c6a0429987463521054c3a31a900a661d18d48412730eca84203,
      0x32198076541cc3aa318813261d518c481930ea8c6042b987546321064c3aa31900ae61d518c8416730eca84203987436521024c3a1b28812a61d0d94481530e86ca0429987436521054c3a1b2900a661d0d948412730eca84203,
      0x210987654314c3b2a18813661d950c481a0870ecb242998765432106821c3b2948a410e1d948652730eca8420332198706541cc3aa1b0813261d50d8481930ea86c042b987543621064c3aa1b100ae61d50d88416730eca84203,
      0x984765321024c23b298812a611d94c4815308eca60429984765321054c23b29900a6611d94c8412730eca84203983765421019c4bb2a10820e25d9508051306eca80428389765402144c1bb2a100a260dd9508410730eca84203,
      0x32910876541cc2bb2188132615d90c481930aec86042b985764321064c2bb21900ae615d90c8416730eca84203984763521024c23b1a8812a611d8d44815308ec6a0429984763521054c23b1a900a6611d8d48412730eca84203,
      0x32918076541cc2ba3188132615d18c481930ae8c6042b985746321064c2ba31900ae615d18c8416730eca84203984736521024c239b28812a611cd944815308e6ca0429984736521054c239b2900a6611cd948412730eca84203,
      0x219087654314c33aa188136619d50c481a0906ecb2429986754321068241bb2948a4120dd948652730eca8420332918706541cc2ba1b08132615d0d8481930ae86c042b985743621064c2ba1b100ae615d0d88416730eca84203,
      0x32981076541cc2a3b1881326151d8c481930a8ec6042b985476321064c2a3b1900ae6151d8c8416730eca84203984376521024c21bb28812a610dd9448153086eca0429984376521054c21bb2900a6610dd948412730eca84203,
      0x219807654314c32ba1881366195d0c481a090e6cb24299865743210682439b2948a4121cd948652730eca8420332981706541cc2a39b081326151cd8481930a8e6c042b985473621064c2a39b100ae6151cd88416730eca84203,
      0x219870654314c32a398813661951cc481a090ec6b2429986547321068243b1a948a4121d8d48652730eca8420332987106541cc2a1bb081326150dd8481930a86ec042b985437621064c2a1bb100ae6150dd88416730eca84203,
      0x90876543210c4bb2a19081a25d950c804c070eca924288976543021301c3b2a148a00e1d9508650730eca84203219876054314c32a1b8813661950dc481a090eca72429986543721068243b29948a4121d94c8652730eca84203,
      0x948765321024a43b298812a521d94c4815290eca60429948765321054a43b29900a6521d94c8412730eca84203938765421019cc3b2a10820e61d9508051270eca804283987654021449c3b2a100a24e1d9508410730eca84203,
      0x39210876541cac3b2188132561d90c48192b0ec86042b958764321064ac3b21900ae561d90c8416730eca84203948763521024a43b1a8812a521d8d44815290ec6a0429948763521054a43b1a900a6521d8d48412730eca84203,
      0x39218076541cac3a3188132561d18c48192b0e8c6042b958746321064ac3a31900ae561d18c8416730eca84203948736521024a439b28812a521cd944815290e6ca0429948736521054a439b2900a6521cd948412730eca84203,
      0x291087654314b43aa1881365a1d50c481a1086ecb2429968754321068421bb2948a4210dd948652730eca8420339218706541cac3a1b08132561d0d848192b0e86c042b958743621064ac3a1b100ae561d0d88416730eca84203,
      0x39281076541cac23b1881325611d8c48192b08ec6042b958476321064ac23b1900ae5611d8c8416730eca84203948376521024a41bb28812a520dd9448152906eca0429948376521054a41bb2900a6520dd948412730eca84203,
      0x291807654314b42ba1881365a15d0c481a108e6cb24299685743210684239b2948a4211cd948652730eca8420339281706541cac239b081325611cd848192b08e6c042b958473621064ac239b100ae5611cd88416730eca84203,
      0x291870654314b42a39881365a151cc481a108ec6b2429968547321068423b1a948a4211d8d48652730eca8420339287106541cac21bb081325610dd848192b086ec042b958437621064ac21bb100ae5610dd88416730eca84203,
      0x98076543210c3cb2a19081a1e5950c804c106eca9242887965430213041bb2a148a020dd9508650730eca84203291876054314b42a1b881365a150dc481a108eca72429968543721068423b29948a4211d94c8652730eca84203,
      0x39821076541caa43b1881325521d8c48192a90ec6042b954876321064aa43b1900ae5521d8c8416730eca84203943876521024a1c3b28812a50e1d9448152870eca0429943876521054a1c3b2900a650e1d948412730eca84203,
      0x298107654314b2c3a1881365961d0c481a10e86cb242996587432106843a1b2948a421d0d948652730eca8420339821706541caa439b081325521cd848192a90e6c042b954873621064aa439b100ae5521cd88416730eca84203,
      0x298170654314b2c2398813659611cc481a10e8c6b242996584732106843a31a948a421d18d48652730eca8420339827106541caa41bb081325520dd848192a906ec042b954837621064aa41bb100ae5520dd88416730eca84203,
      0x98706543210c3b4aa19081a1da550c804c10e6ca92428876954302130439b2a148a021cd9508650730eca84203298176054314b2c21b8813659610dc481a10e8ca7242996584372106843a329948a421d194c8652730eca84203,
      0x298710654314b2a4398813659521cc481a10ec86b242996548732106843b21a948a421d90d48652730eca8420339872106541caa1c3b08132550e1d848192a870ec042b954387621064aa1c3b100ae550e1d88416730eca84203,
      0x98760543210c3b2ca19081a1d9650c804c10ec6a9242887659430213043b1aa148a021d8d508650730eca84203298716054314b2a41b8813659520dc481a10ec8a7242996548372106843b229948a421d914c8652730eca84203,
      0x98765043210c3b2a499081a1d9524c804c10eca69242887654930213043b29a148a021d94d08650730eca84203298761054314b2a1c3881365950e1c481a10eca87242996543872106843b2a1948a421d950c8652730eca84203,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca8420398765403210c3b2a1c9081a1d950e4804c10eca87242887654390213043b2a1948a021d950c8650730eca84203],
    ![
      0x98765432101cc3b2a19080e61d950c840730eca86420398765432101cc3b2a19080e61d950c840730eca86420398765432101cc3b2a19080e61d950c840730eca86420398765432101cc3b2a19080e61d950c840730eca864203,
      0x98765432102243b2c99083921d964c805d30eca82064f487659302174c3b2a09813e61d9504c81f30eca80642e487659032174c3b2a18813e61d950c481f30eca86042e98765432107cc3b2a1900ba61d950c841c930eca64204,
      0x98764532102243b4a99083921da54c805d30ec8a2064f487695302174c3b2289813e61d9144c81f30ec8a0642e487695032174c3b2298813e61d914c481f30ec8a6042e98764532107cc3b229900ba61d914c841c930eca64204,
      0x32109876541cc3b2a1081ca61d95084c2530eca820651987654231094c3b2a09814661d9504c82330eca806430987654321094c3b2a18814661d950c482330eca86043098765432108cc3b2a1900c261d950c8420930eca64204,
      0x98746532102243cb299083921e594c805d30e8ca2064f487965302174c3a3289813e61d1944c81f30e8ca0642e487965032174c3a3298813e61d194c481f30e8ca6042e98746532107cc3a329900ba61d194c841c930eca64204,
      0x32190876541cc3ab21081ca61d59084c2530eac820651987564231094c3ab209814661d5904c82330eac806430987564321094c3ab218814661d590c482330eac86043098756432108cc3ab21900c261d590c8420930eca64204,
      0x32198076541cc3aa31081ca61d51884c2530ea8c20651987546231094c3aa309814661d5184c82330ea8c06430987546321094c3aa318814661d518c482330ea8c6043098754632108cc3aa31900c261d518c8420930eca64204,
      0x210987654311082a1c3b4b084150e1e59930eca820653210543897664c3b2a09814e61d9504c8260a90ed26430210543987664c3b2a18814e61d950c48260a90ec724309876543210982a43b1948c01521d8c8660930eca64204,
      0x98476532102244bb2990839225d94c805d308eca2064f489765302174c23b289813e611d944c81f308eca0642e489765032174c23b298813e611d94c481f308eca6042e98476532107cc23b29900ba611d94c841c930eca64204,
      0x32910876541cc2bb21081ca615d9084c2530aec820651985764231094c2bb2098146615d904c82330aec806430985764321094c2bb2188146615d90c482330aec86043098576432108cc2bb21900c2615d90c8420930eca64204,
      0x32918076541cc2ba31081ca615d1884c2530ae8c20651985746231094c2ba3098146615d184c82330ae8c06430985746321094c2ba3188146615d18c482330ae8c6043098574632108cc2ba31900c2615d18c8420930eca64204,
      0x2190876543110a821c3b4b085410e1e59930cea820653215043897664c33aa09814e619d504c8260b08ed26430215043987664c33aa18814e619d50c48260b08ec724309867543210982c23b1948c01611d8c8660930eca64204,
      0x32981076541cc2a3b1081ca6151d884c2530a8ec20651985476231094c2a3b0981466151d84c82330a8ec06430985476321094c2a3b1881466151d8c482330a8ec6043098547632108cc2a3b1900c26151d8c8420930eca64204,
      0x2198076543110aa01c3b4b085500e1e59930cae820653215403897664c32ba09814e6195d04c8260b0e8d26430215403987664c32ba18814e6195d0c48260b0e8c724309865743210982c3a31948c0161d18c8660930eca64204,
      0x2198706543110aa1843b4b08550c21e59930ca8e20653215430897664c32a389814e61951c4c8260b0ec926430215430987664c32a398814e61951cc48260b0ec8724309865473210982c3b21948c0161d90c8660930eca64204,
      0x90876543210c4bb2a19081e25d950c804e530eca8620a8976543021394c3b2a09828a61d95040d4090ecb2642e8976540321394c3b28a1828a61d94500d4090eca7242e298765104350243b29948b8121d94c865c930eca64204,
      0x9487653210224c3b2990839261d94c805d290eca2064f498765302174a43b289813e521d944c81f290eca0642e498765032174a43b298813e521d94c481f290eca6042e94876532107ca43b29900ba521d94c841c930eca64204,
      0x39210876541cac3b21081ca561d9084c252b0ec820651958764231094ac3b2098146561d904c8232b0ec806430958764321094ac3b2188146561d90c48232b0ec86043095876432108cac3b21900c2561d90c8420930eca64204,
      0x39218076541cac3a31081ca561d1884c252b0e8c20651958746231094ac3a3098146561d184c8232b0e8c06430958746321094ac3a3188146561d18c48232b0e8c6043095874632108cac3a31900c2561d18c8420930eca64204,
      0x29108765431128821c3b4b094410e1e5992d0ea820653251043897664b43aa09814e5a1d504c82610a8ed26430251043987664b43aa18814e5a1d50c482610a8ec7243096875432109842a3b1948c02151d8c8660930eca64204,
      0x39281076541cac23b1081ca5611d884c252b08ec20651958476231094ac23b0981465611d84c8232b08ec06430958476321094ac23b1881465611d8c48232b08ec6043095847632108cac23b1900c25611d8c8420930eca64204,
      0x29180765431128a01c3b4b094500e1e5992d0ae820653251403897664b42ba09814e5a15d04c82610ae8d26430251403987664b42ba18814e5a15d0c482610ae8c7243096857432109842ba31948c0215d18c8660930eca64204,
      0x29187065431128a1843b4b09450c21e5992d0a8e20653251430897664b42a389814e5a151c4c82610aec926430251430987664b42a398814e5a151cc482610aec87243096854732109842bb21948c0215d90c8660930eca64204,
      0x98076543210c3cb2a19081e1e5950c804e512eca8620a87965430213944bb2a09828a25d95040d4108ecb2642e87965403213944bb28a1828a25d94500d4108eca7242e289765104350423b29948b8211d94c865c930eca64204,
      0x39821076541caa43b1081ca5521d884c252a90ec20651954876231094aa43b0981465521d84c8232a90ec06430954876321094aa43b1881465521d8c48232a90ec6043095487632108caa43b1900c25521d8c8420930eca64204,
      0x2981076543112a081c3b4b095040e1e5992cb0e820653254103897664b2c3a09814e5961d04c82610ea8d26430254103987664b2c3a18814e5961d0c482610ea8c7243096587432109843aa31948c021d518c8660930eca64204,
      0x2981706543112a09843b4b09504c21e5992cb08e20653254130897664b2c2389814e59611c4c82610eac926430254130987664b2c2398814e59611cc482610eac87243096584732109843ab21948c021d590c8660930eca64204,
      0x98706543210c3b4aa19081e1da550c804e50f2ca8620a87695430213943cb2a09828a1e595040d410e8cb2642e87695403213943cb28a1828a1e594500d410e8ca7242e28796510435043a329948b821d194c865c930eca64204,
      0x2987106543112a18843b4b0950c421e5992ca90e20653254310897664b2a4389814e59521c4c82610eca926430254310987664b2a4398814e59521cc482610eca87243096548732109843b2a1948c021d950c8660930eca64204,
      0x98760543210c3b2ca19081e1d9650c804e50ed2a8620a87659430213943b4aa09828a1da55040d410ec8b2642e87659403213943b4a8a1828a1da54500d410ec8a7242e28769510435043b229948b821d914c865c930eca64204,
      0x98765043210c3b2a499081e1d9524c804e50ecb28620a87654930213943b2ca09828a1d965040d410eca92642e87654903213943b2c8a1828a1d964500d410eca87242e28765910435043b2a1948b821d950c865c930eca64204,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca48203298765104311cc3b290a00ce61d9484106930eca64204],
    ![
      0x10254387696148c3b2a182040950e1da585230eca860887965413026948c3b2a18221e59504c09a5230eca860887965431026948c3b2a18221e5950c409a5230eca8608210765439831083b2a1cc18841d950e60c420eca87306,
      0x10243876595148c3b2a18204090e1d96545230eca860810254873696148c3b2a1820409521cda585230eca860810254837696148c3b2a1820409520dda585230eca860887965143026948c3b2a18221e59450c09a5230eca8608,
      0x10248376595148c3b2a182040920dd96545230eca860810258473696148c3b2a1820409611cda585230eca860810258437696148c3b2a1820409610dda585230eca860887961543026948c3b2a18221e58550c09a5230eca8608,
      0x21098765434148c3b2a182084261d950d05230eca860810248763595148c3b2a182040921d8d6545230eca860810248736595148c3b2a182040921cd96545230eca860810258743696148c3b2a182040961d0da585230eca8608,
      0x10284376595148c3b2a182040a10dd96545230eca860810285473696148c3b2a182040a151cda585230eca860810285437696148c3b2a182040a150dda585230eca860887916543026948c3b2a18221e45950c09a5230eca8608,
      0x21089765434148c3b2a182084225d950d05230eca860810284763595148c3b2a182040a11d8d6545230eca860810284736595148c3b2a182040a11cd96545230eca860810285743696148c3b2a182040a15d0da585230eca8608,
      0x21087965434148c3b2a18208421e5950d05230eca860810287463595148c3b2a182040a1d18d6545230eca860810287436595148c3b2a182040a1d0d96545230eca860810287543696148c3b2a182040a1d50da585230eca8608,
      0x21098765431148c3b2a182084261d950c45230eca860821087659434148c3b2a18208421d9650d05230eca860821087695434148c3b2a18208421da550d05230eca860810287643595148c3b2a182040a1d90d6545230eca8608,
      0x984765321024c0bb2a1812a24dd948501c312a86ec04c983765241019c13b2ca0822249d9450c10312ca8e604d983765421019c13b2a48822249d9504c10312ca86e04d982765431014c13b2a18809e61950c840af30ca864205,
      0x32910876541cc0bb2a18130e6085d9411c31286eca04a984763251024c0bb21a812a24dd885501c312a8ec604c984763521024c0bb229812a24dd894501c312a8e6c04c983762541019c13b4aa0822249d8550c10312cae8604d,
      0x32918076541cc0bab218130e609c59411c3128e6ca04a984736251024c0ba31a812a24dc985501c312ae8c604c984736521024c0ba329812a24dc994501c312ae86c04c983726541019c13cb2a0822249c5950c10312cea8604d,
      0x219087654314c0bb2a18134a605d9500d05072eca820832918760541cc0baa1b0130e609d94411c3128eca604a32918706541cc0baa318130e609d85411c3128ec6a04a984732651024c0ba1b2812a24dc859501c312aec8604c,
      0x32981076541cc0abb218130e61c859411c312e86ca04a984376251024c0a3b1a812a24c9d85501c312ea8c604c984376521024c0a3b29812a24c9d94501c312ea86c04c983276541019c14bb2a08222485d950c10312eca8604d,
      0x219807654314c0b3aa18134a61c59500d0506f2ca820832981760541cc0aba1b0130e61c994411c312e8ca604a32981706541cc0aba318130e61c985411c312e8c6a04a984372651024c0a39b2812a24c9c59501c312eac8604c,
      0x219870654314c0b2ba18134a61d85500d0506ed2a820832987160541cc0aa39b0130e61d894411c312ec8a604a32987106541cc0aa3b18130e61d885411c312ec86a04a984327651024c0a1bb2812a24c85d9501c312eca8604c,
      0x90876543210c4bb2a19081625d950c804a530eca86202219876504314c0b2a1b8134a61d95040d0506eca92208219876054314c0b2a398134a61d94500d0506ecb2820832987610541cc0aa1bb0130e61d948411c312eca8604a,
      0x91287654306148c3b2a180a44a1d90d4144610eca922891287645305148c3b2a1808c821da550504610eca922891287654305148c3b2a1808c821d9650504610eca922832087654914148c3b2a180a4861d950c044610eca9228,
      0x91287654306948c3b2a180a44a1d50d8184610eca922891287546306148c3b2a180a44a1d0d94144610eca922891287564306148c3b2a180a44a1d18d4144610eca922891287465305148c3b2a1808c821e5950504610eca9228,
      0x91286754306948c3b2a180a44a15d0d8184610eca922891285746306148c3b2a180a44a11cd94144610eca922891285764306148c3b2a180a44a11d8d4144610eca922891284765305148c3b2a1808c8225d950504610eca9228,
      0x82097654313148c3b2a180a44a1950dc1a4610eca922891286547306948c3b2a180a44a150dd8184610eca922891286574306948c3b2a180a44a151cd8184610eca922891285476306148c3b2a180a44a10dd94144610eca9228,
      0x91268754306948c3b2a180a44961d0d8184610eca922891258746306148c3b2a180a44921cd94144610eca922891258764306148c3b2a180a44921d8d4144610eca922891248765305148c3b2a1808c8261d950504610eca9228,
      0x82079654313148c3b2a180a449a150dc1a4610eca922891268547306948c3b2a180a449610dd8184610eca922891268574306948c3b2a180a449611cd8184610eca922891258476306148c3b2a180a44920dd94144610eca9228,
      0x82076954313148c3b2a180a4499610dc1a4610eca922891265847306948c3b2a180a449520dd8184610eca922891265874306948c3b2a180a449521cd8184610eca922891254876306148c3b2a180a4490e1d94144610eca9228,
      0x98076543210948c3b2a180a081d950e44c4610eca922882076549313148c3b2a180a449950e1c1a4610eca922882076594313148c3b2a180a4499520dc1a4610eca922891265487306948c3b2a180a44950e1d8184610eca9228,
      0x3982107654183c990b2a41e50e1d885408312a86ec04c943876251024983b2920c1e4ca1d855006312ca8e604d943876521024983b2a10c1e4ca1d945006312ca86e04d93287654101c903b2a18c1a4861d950c04530eca86206,
      0x2981076543103c90b2a1c18e6085d9410631286eca04a3982176054183c99328a41e50e1c859408312a8ec604c3982170654183c9930aa41e50e1c985408312a8e6c04c943872651024983b12a0c1e4ca1c595006312cae8604d,
      0x2981706543103c930aa1c18e609c5941063128e6ca04a3982716054183c9b128a41e50e09c59408312ae8c604c3982710654183c9b10aa41e50e09d85408312ae86c04c943827651024983932a0c1e4ca05d95006312cea8604d,
      0x98706543210c38cb2a19014a605d9500c45072eca82082981765043103c932a09c18e609d9441063128eca604a2981760543103c9328a1c18e609d8541063128ec6a04a3982761054183c9b290a41e50e085d9408312aec8604c,
      0x2987106543103cb10aa1c18e61c8594106312e86ca04a3987216054183cb1928a41e50ca1c59408312ea8c604c3987210654183cb190aa41e50ca1d85408312ea86c04c9432876510249813b2a0c1e4c861d95006312eca8604d,
      0x98760543210c38b4aa19014a61c59500c4506f2ca82082987165043103cb12a09c18e61c9944106312e8ca604a2987160543103cb128a1c18e61c9854106312e8c6a04a3987261054183cb1a90a41e50ca05d9408312eac8604c,
      0x98765043210c38b2ca19014a61d85500c4506ed2a82082987615043103cb29209c18e61d8944106312ec8a604a2987610543103cb290a1c18e61d8854106312ec86a04a3987621054183cb2990a41e50c861d9408312eca8604c,
      0x98765432104c3b2a19080661d950c8042530eca8620298765430210c38b2a1c9014a61d95040c4506eca9220898765403210c38b2a499014a61d94500c4506ecb282082987651043103cb2a109c18e61d9484106312eca8604a],
    ![
      0x10254387696148c3b2a182440950e1da585230eca860910254387696148c3b2a182440950e1da585230eca860987965431026c3cb2a1881361e5950c409b0f2ca86204d87965431026c3cb2a1881361e5950c409b0f2ca86204d,
      0x10243876595148c3b2a18244090e1d96545230eca860910243876595148c3b2a18244090e1d96545230eca860910254837696148c3b2a1824409520dda585230eca860910254837696148c3b2a1824409520dda585230eca8609,
      0x10248376595148c3b2a182440920dd96545230eca860910248376595148c3b2a182440920dd96545230eca860910258437696148c3b2a1824409610dda585230eca860910258437696148c3b2a1824409610dda585230eca8609,
      0x21098765434148c3b2a182484261d950d05230eca860921098765434148c3b2a182484261d950d05230eca860910248736595148c3b2a182440921cd96545230eca860910248736595148c3b2a182440921cd96545230eca8609,
      0x10284376595148c3b2a182440a10dd96545230eca860910284376595148c3b2a182440a10dd96545230eca860910285437696148c3b2a182440a150dda585230eca860910285437696148c3b2a182440a150dda585230eca8609,
      0x21089765434148c3b2a182484225d950d05230eca860921089765434148c3b2a182484225d950d05230eca860910284736595148c3b2a182440a11cd96545230eca860910284736595148c3b2a182440a11cd96545230eca8609,
      0x21087965434148c3b2a18248421e5950d05230eca860921087965434148c3b2a18248421e5950d05230eca860910287436595148c3b2a182440a1d0d96545230eca860910287436595148c3b2a182440a1d0d96545230eca8609,
      0x21098765431148c3b2a182484261d950c45230eca860921098765431148c3b2a182484261d950c45230eca860921087695434148c3b2a18248421da550d05230eca860921087695434148c3b2a18248421da550d05230eca8609,
      0x98476532102241bb2c9083a24dd948501f30eca86241489376524107cc3b2a190852249d9450c13024a860ed2c98376542101cc1bb2a1080e0c1d950a451060eca85228830765492144183b2a490a1e61950c840cf30ca864206,
      0x32910876541cc13b2a081c8e6085d94120f1286ca4215398217605484c3b2a19085624dd8855020512a8ec207298476352102241bb4a9083a24dd894501f30eca68241489376254107cc3b29a10852249d8550c13024a806ed2c,
      0x32918076541cc13ab2081c8e609c594120f128c6a4215398271605484c3b2299085624dc9855020512ae8c207298473652102241bcb29083a24dc994501f30ec6a8241489372654107cc3b1aa10852249c5950c13024a086ed2c,
      0x2190876543110c02a1bb4b0a605d9500d2f126ca8421429817650434bc49b2a09050e609d94411e7092eca420e32918706541cc13aa3081c8e609d854120f128ca64215398276105484c3b21a9085624dc8595020512aec82072,
      0x32981076541cc12bb2081c8e61c8594120f12c86a4215398721605484c3a3299085624c9d855020512ea8c207298437652102241cbb29083a24c9d94501f30e6ca8241489327654107cc39b2a108522485d950c130240a86ed2c,
      0x2198076543110c2821bb4b0a61c59500d2f12c6a8421429871650434bc4b1aa09050e61c994411e708f2ca420e32981706541cc12ba3081c8e61c9854120f12c8a64215398726105484c3a31a9085624c9c595020512eac82072,
      0x2198706543110c2a01bb4b0a61d85500d2f12ca68421429876150434bc4b29a09050e61d894411e708ed2a420e32987106541cc12a3b081c8e61d8854120f12ca864215398762105484c3a1b29085624c85d95020512eca82072,
      0x90876543210c4bb2a19081a25d950c804c070eca924288976543021301c3b2a148a00e1d9508650730eca842032198760543110c2a183b4b0a61d94500d2f12ca86421429876510434bc4b2a189050e61d948411e708ecb2420e,
      0x91287654306148c3b2a180a44a1d90d4144610eca92289128764530511843b2ca0a0c821da550503250eca860a91287654305148c3b2a1808c821d9650504610eca92283208765491411843b2ca0a24861d950c043250eca860a,
      0x91287654306948c3b2a180a44a1d50d8184610eca92289128754630611843b2ca0a244a1d0d94143250eca860a91287564306148c3b2a180a44a1d18d4144610eca92289128746530511843b2ca0a0c821e5950503250eca860a,
      0x91286754306948c3b2a180a44a15d0d8184610eca92289128574630611843b2ca0a244a11cd94143250eca860a91285764306148c3b2a180a44a11d8d4144610eca92289128476530511843b2ca0a0c8225d950503250eca860a,
      0x82097654313148c3b2a180a44a1950dc1a4610eca92289128654730691843b2ca0a244a150dd8183250eca860a91286574306948c3b2a180a44a151cd8184610eca92289128547630611843b2ca0a244a10dd94143250eca860a,
      0x91268754306948c3b2a180a44961d0d8184610eca92289125874630611843b2ca0a244921cd94143250eca860a91258764306148c3b2a180a44921d8d4144610eca92289124876530511843b2ca0a0c8261d950503250eca860a,
      0x82079654313148c3b2a180a449a150dc1a4610eca92289126854730691843b2ca0a2449610dd8183250eca860a91268574306948c3b2a180a449611cd8184610eca92289125847630611843b2ca0a244920dd94143250eca860a,
      0x82076954313148c3b2a180a4499610dc1a4610eca92289126584730691843b2ca0a2449520dd8183250eca860a91265874306948c3b2a180a449521cd8184610eca92289125487630611843b2ca0a24490e1d94143250eca860a,
      0x98076543210948c3b2a180a081d950e44c4610eca92288207654931311843b2ca0a2449950e1c1a3250eca860a82076594313148c3b2a180a4499520dc1a4610eca92289126548730691843b2ca0a244950e1d8183250eca860a,
      0x3982107654183c990b2a41e50e1d885408312a86ec04c943876251020c4aa1b831324ca1d855007024a860ed2c943876521024983b2a10c1e4ca1d945006312ca86e04d932876541018c4b2a1839364861d950c04730eca84207,
      0x2981076543103c90b2a1c18e6085d9410631286eca04a398217605418c4a1bb0292a50e1c859408512a8ec20723982170654183c9930aa41e50e1c985408312a8e6c04c943872651020c4aa39831324ca1c595007024a806ed2c,
      0x2981706543103c930aa1c18e609c5941063128e6ca04a398271605418c4a39b0292a50e09c59408512ae8c20723982710654183c9b10aa41e50e09d85408312ae86c04c943827651020c4aba1831324ca05d95007024a086ed2c,
      0x98706543210c38cb2a19014a605d9500c45072eca820829817650431141cbb28a020e609d9441067092eca420e2981760543103c9328a1c18e609d8541063128ec6a04a398276105418c4a3b18292a50e085d9408512aec82072,
      0x2987106543103cb10aa1c18e61c8594106312e86ca04a398721605418c4ba1b0292a50ca1c59408512ea8c20723987210654183cb190aa41e50ca1d85408312ea86c04c943287651020c4baa1831324c861d950070240a86ed2c,
      0x98760543210c38b4aa19014a61c59500c4506f2ca820829871650431141bcb28a020e61c9944106708f2ca420e2987160543103cb128a1c18e61c9854106312e8c6a04a398726105418c4ba318292a50ca05d9408512eac82072,
      0x98765043210c38b2ca19014a61d85500c4506ed2a820829876150431141bb4a8a020e61d8944106708ed2a420e2987610543103cb290a1c18e61d8854106312ec86a04a398762105418c4bb218292a50c861d9408512eca82072,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca8420398765403210c38b2a499014a61d94500c4506ecb2820829876510431141bb2c8a020e61d9484106708ecb2420e],
    ![
      0x102543876960812a1c3b4b040950e1da58204a870ed2c102543876960812a1c3b4b040950e1da58204a870ed2c102543876960812a1c3b4b040950e1da58204a870ed2c102543876960812a1c3b4b040950e1da58204a870ed2c,
      0x10243876595148c3b2a182c4090e1d96545230eca860b10243876595148c3b2a182c4090e1d96545230eca860b10243876595148c3b2a182c4090e1d96545230eca860b10243876595148c3b2a182c4090e1d96545230eca860b,
      0x10248376595148c3b2a182c40920dd96545230eca860b10248376595148c3b2a182c40920dd96545230eca860b10248376595148c3b2a182c40920dd96545230eca860b10248376595148c3b2a182c40920dd96545230eca860b,
      0x21098765434148c3b2a182c84261d950d05230eca860b21098765434148c3b2a182c84261d950d05230eca860b21098765434148c3b2a182c84261d950d05230eca860b21098765434148c3b2a182c84261d950d05230eca860b,
      0x10284376595148c3b2a182c40a10dd96545230eca860b10284376595148c3b2a182c40a10dd96545230eca860b10284376595148c3b2a182c40a10dd96545230eca860b10284376595148c3b2a182c40a10dd96545230eca860b,
      0x21089765434148c3b2a182c84225d950d05230eca860b21089765434148c3b2a182c84225d950d05230eca860b21089765434148c3b2a182c84225d950d05230eca860b21089765434148c3b2a182c84225d950d05230eca860b,
      0x21087965434148c3b2a182c8421e5950d05230eca860b21087965434148c3b2a182c8421e5950d05230eca860b21087965434148c3b2a182c8421e5950d05230eca860b21087965434148c3b2a182c8421e5950d05230eca860b,
      0x21098765431148c3b2a182c84261d950c45230eca860b21098765431148c3b2a182c84261d950c45230eca860b21098765431148c3b2a182c84261d950c45230eca860b21098765431148c3b2a182c84261d950c45230eca860b,
      0x984765321024c23b2990812101d94ca45d080eca6522e840765392174203b29c90ba249d9450c15124eca2860a840765932174203b2c990ba249d9504c15124eca8260a892765431054493b2a18829e61950c840ef30ca864207,
      0x3291087654181c10cbb2a38c148521e5a130eca842616305214897684c3b2a11885a24dd8855023120ca4286f5305214987684c3b2a19085a24dd8945023120ca4826f589376254108c48329218bd6249d8550c17024860ecb2a,
      0x3291807654181c148bb2a38c149061e5a130ec8a42616305241897684c3b2291885a24dc9855023120c4a286f5305241987684c3b2299085a24dc9945023120c4a826f589372654108c48312a18bd6249c5950c17024806ecb2a,
      0x2190876543110c021bb2ca8a605d9500d61304ca862f52981765043584c132a09bd4e609d944122f128ca642162981760543584c1328a1bd4e609d854122f128ca4621639827610548bc4a3290985940d0861da61061242eca8e,
      0x3298107654181c490bb2a38c150861e5a130e8ca42616305421897684c3a3291885a24c9d8550231204ca286f5305421987684c3a3299085a24c9d9450231204ca826f589327654108c48132a18bd62485d950c17024086ecb2a,
      0x2198076543110c201bb2ca8a61c59500d6130c4a862f52987165043584c312a09bd4e61c9944122f12c8a642162987160543584c3128a1bd4e61c9854122f12c8a4621639872610548bc4b2290985940c9061da61060522eca8e,
      0x2198706543110c2183b2ca8a61d85500d6130ca4862f52987615043584c329209bd4e61d8944122f12ca8642162987610543584c3290a1bd4e61d8854122f12ca84621639876210548bc4b2a10985940c8521da61060432eca8e,
      0x90876543210c4bb2a19081e25d950c804e530eca8620a8976543021394c3b2a09828a61d95040d4090ecb2642e8976540321394c3b28a1828a61d94500d4090eca7242e298765104350243b29948b8121d94c865c930eca64204,
      0x91287654306148c3b2a180a44a1d90d4144610eca92289128764530511843b2ca0a0c821da550503250eca860a9128765430511843b4aa0a0c821d9650503250ec8a60a320876549140c943b21a82a4861d950c043250eca860c,
      0x91287654306948c3b2a180a44a1d50d8184610eca92289128754630611843b2ca0a244a1d0d94143250eca860a9128756430611843b4aa0a244a1d18d4143250ec8a60a912874653050c943b21a828c821e5950503250eca860c,
      0x91286754306948c3b2a180a44a15d0d8184610eca92289128574630611843b2ca0a244a11cd94143250eca860a9128576430611843b4aa0a244a11d8d4143250ec8a60a912847653050c943b21a828c8225d950503250eca860c,
      0x82097654313148c3b2a180a44a1950dc1a4610eca92289128654730691843b2ca0a244a150dd8183250eca860a9128657430691843b4aa0a244a151cd8183250ec8a60a912854763060c943b21a82a44a10dd94143250eca860c,
      0x91268754306948c3b2a180a44961d0d8184610eca92289125874630611843b2ca0a244921cd94143250eca860a9125876430611843b4aa0a244921d8d4143250ec8a60a912487653050c943b21a828c8261d950503250eca860c,
      0x82079654313148c3b2a180a449a150dc1a4610eca92289126854730691843b2ca0a2449610dd8183250eca860a9126857430691843b4aa0a2449611cd8183250ec8a60a912584763060c943b21a82a44920dd94143250eca860c,
      0x82076954313148c3b2a180a4499610dc1a4610eca92289126584730691843b2ca0a2449520dd8183250eca860a9126587430691843b4aa0a2449521cd8183250ec8a60a912548763060c943b21a82a4490e1d94143250eca860c,
      0x98076543210948c3b2a180a081d950e44c4610eca92288207654931311843b2ca0a2449950e1c1a3250eca860a8207659431311843b4aa0a24499520dc1a3250ec8a60a912654873068c943b21a82a44950e1d8183250eca860c,
      0x3982107654183c990b2a41e50e1d885408312a86ec04c943876251020c4aa1b831324ca1d855007024a860ed2c943876521020c4aa183b1324ca1d945007024a86e0d2c93287654101c092a1bb04b24861d950c04e10642ca927,
      0x2981076543103c90b2a1c18e6085d9410631286eca04a398217605418c4a1bb0292a50e1c859408512a8ec2072398217065418c4a1b83292a50e1c985408512a8e2c07294387265102144aa38831ca4ca1c595007024860ecb2a,
      0x2981706543103c930aa1c18e609c5941063128e6ca04a398271605418c4a39b0292a50e09c59408512ae8c2072398271065418c4a3983292a50e09d85408512ae82c07294382765102144aba0831ca4ca05d95007024806ecb2a,
      0x98706543210c38cb2a19014a605d9500c45072eca820829817650431141cbb28a020e609d9441067092eca420e29817605431141cbb0aa020e609d8541067092ec4a20e398276105419c24bb10a83a50e085d9409061242eca8e,
      0x2987106543103cb10aa1c18e61c8594106312e86ca04a398721605418c4ba1b0292a50ca1c59408512ea8c2072398721065418c4ba183292a50ca1d85408512ea82c07294328765102144baa0831ca4c861d95007024086ecb2a,
      0x98760543210c38b4aa19014a61c59500c4506f2ca820829871650431141bcb28a020e61c9944106708f2ca420e29871605431141bcb0aa020e61c9854106708f2c4a20e398726105419c23cb10a83a50ca05d9409060522eca8e,
      0x98765043210c38b2ca19014a61d85500c4506ed2a820829876150431141bb4a8a020e61d8944106708ed2a420e29876105431141bb48aa020e61d8854106708ed24a20e398762105419c23b490a83a50c861d9409060432eca8e,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca48203298765104311cc3b290a00ce61d9484106930eca64204],
    ![
      0x98765432101cc3b2a19080d0e1d9648052870ecb2402943876590214a1c3b2c810a50e1d9644094870ecb2204a8976543210444bb2a19082225d950c841112eca8642088976543210444bb2a19082225d950c841112eca864208,
      0x98765432102243b2c99083a1d95040e4a652ca906e034876541093299c32a49380d0419521cca66730eca8420e8976534210740b2a03994ce0d950a45c2846ca912e2148365429710a11b2a448b850419521cca66730eca8420e,
      0x98764532102243b4a99083a1d94500e4a652cb086e034876514093299c32ca1380d0419611cca66730eca8420e8976354210740b2823994ce0d949245c2846cb092e2148365249710a11b2c248b850419611cca66730eca8420e,
      0x32109876541cc3b2a1081c8c84195225e630a8ec72417321065498798c2a3b19485c41521d8ca62730eca8420e392187065471b082a143cce49950e041eb30eca8624179265438017acc3b2a19085c41521d8ca62730eca8420e,
      0x98746532102243cb299083a1d85500e4a652d0a86e034876154093299c34aa1380d041a151cca66730eca8420e8973654210740b02a3994ce0d895245c2846d0a92e2148362549710a11b42a48b85041a151cca66730eca8420e,
      0x32190876541cc3ab21081c8c85815225e630ae8c72417321605498798c2ba319485c41611d8ca62730eca8420e392817065471b0a82143cce49914e041eb30eac8624179264538017acc3ab219085c41611d8ca62730eca8420e,
      0x32198076541cc3aa31081c8c85941225e630aec872417321650498798c2bb219485c4161d18ca62730eca8420e392871065471b0aa0143cce4990d6041eb30ea8c624179264358017acc3aa319085c4161d18ca62730eca8420e,
      0x210987654311082a1c3b4b08661d9500d2e70ca92421421987650434b9c32a489050ca61d94411e730eca8420e29187605434144bb28a1825c4d95208268f30ca8640347136548029a3cc32a1810d0ca61d94411e730eca8420e,
      0x98476532102244bb299083a1c59500e4a6530ca86e034871654093299c4b2a1380d0421951cca66730eca8420e8937654210740832a3994ce0c995245c28470ca92e2148326549710a11c32a48b850421951cca66730eca8420e,
      0x32910876541cc2bb21081c8c98415225e630ea8c72417326105498798c3aa319485c42151d8ca62730eca8420e398217065471b2882143cce49194e041eb30aec8624179246538017acc2bb219085c42151d8ca62730eca8420e,
      0x32918076541cc2ba31081c8c98541225e630eac872417326150498798c3ab219485c4215d18ca62730eca8420e398271065471b28a0143cce4918d6041eb30ae8c624179246358017acc2ba319085c4215d18ca62730eca8420e,
      0x2190876543110a821c3b4b08625d9500d2e6d0a92421421897650434b9b42a489050ca25d94411e730eca8420e29817605434143cb28a1825c58d5208268f2d0a8640347163548029a3cb42a1810d0ca25d94411e730eca8420e,
      0x32981076541cc2a3b1081c8c99441225e630eca872417326510498798c3b2a19485c421d518ca62730eca8420e398721065471b2a08143cce490d96041eb30a8ec624179243658017acc2a3b19085c421d518ca62730eca8420e,
      0x2198076543110aa01c3b4b0861e59500d2e6cb092421421879650434b9b2c2489050ca1e594411e730eca8420e29871605434143b4a8a1825c594d208268f2cb08640347165348029a3cb2c21810d0ca1e594411e730eca8420e,
      0x2198706543110aa1843b4b0861da5500d2e6ca912421421876950434b9b2a4489050ca1da54411e730eca8420e29876105434143b2c8a1825c5950e08268f2ca90640347165438029a3cb2a41810d0ca1da54411e730eca8420e,
      0x90876543210c4bb2a0990148661d9500c4530eca682082198765043114c3b298a020ca61d944106730eca8420e8976540321294c3b28a18080a1d94e4510490ecb26029028765319441243b2c818a4ca61d944106730eca8420e,
      0x948765321024a43b298812a521d94c4815290eca60429948765321054a43b29900a6521d94c8412730eca8420393876542101a4c3b29908264e1d9508406930eca6420993876542101a4c3b29908264e1d9508406930eca64209,
      0x39210876541cac3b2188132561d90c48192b0ec86042b958764321064ac3b21900ae561d90c8416730eca842039487635210240b2a03994cd0e1da54805c46ca912e2144387695021711b2a448b852461d914c81e330eca8640f,
      0x39218076541cac3a3188132561d18c48192b0e8c6042b958746321064ac3a31900ae561d18c8416730eca842039487365210240b2823994cd0e1e594805c46cb092e2144387965021711b2c248b852461d194c81e330eca8640f,
      0x291087654314b43aa1881365a1d50c481a1086ecb2429968754321068421bb2948a4210dd948652730eca84203392187065419b082a143cce4a1d5184c2530eca862417928754631094c3b2a19085e461d518c822330eca8640f,
      0x39281076541cac23b1881325611d8c48192b08ec6042b958476321064ac23b1900ae5611d8c8416730eca842039483765210240b02a3994cd0e25d94805c46d0a92e2144389765021711b42a48b8524611d94c81e330eca8640f,
      0x291807654314b42ba1881365a15d0c481a108e6cb24299685743210684239b2948a4211cd948652730eca84203392817065419b0a82143cce4a15d184c2530eac862417928574631094c3ab219085e4615d18c822330eca8640f,
      0x291870654314b42a39881365a151cc481a108ec6b2429968547321068423b1a948a4211d8d48652730eca84203392871065419b0aa0143cce4a151d84c2530ea8c62417928547631094c3aa319085e46151d8c822330eca8640f,
      0x98076543210c3cb2a19081a1e5950c804c106eca9242887965430213041bb2a148a020dd9508650730eca8420329187605431144bb28a1824a0550c1e598f30ca864034281543097663cc32a1810d2461951cc826330eca8640f,
      0x39821076541caa43b1881325521d8c48192a90ec6042b954876321064aa43b1900ae5521d8c8416730eca842039438765210240832a3994cd0e61d94805c470ca92e2144398765021711c32a48b8524521d94c81e330eca8640f,
      0x298107654314b2c3a1881365961d0c481a10e86cb242996587432106843a1b2948a421d0d948652730eca84203398217065419b2882143cce4961d184c2530aec862417925874631094c2bb219085e4561d18c822330eca8640f,
      0x298170654314b2c2398813659611cc481a10e8c6b242996584732106843a31a948a421d18d48652730eca84203398271065419b28a0143cce49611d84c2530ae8c62417925847631094c2ba319085e45611d8c822330eca8640f,
      0x98706543210c3b4aa19081a1da550c804c10e6ca92428876954302130439b2a148a021cd9508650730eca8420329817605431143cb28a1824a1450c1e598f2d0a864034285143097663cb42a1810d245a151cc826330eca8640f,
      0x298710654314b2a4398813659521cc481a10ec86b242996548732106843b21a948a421d90d48652730eca84203398721065419b2a08143cce49521d84c2530a8ec62417925487631094c2a3b19085e45521d8c822330eca8640f,
      0x98760543210c3b2ca19081a1d9650c804c10ec6a9242887659430213043b1aa148a021d8d508650730eca8420329871605431143b4a8a1824a1504c1e598f2cb0864034285413097663cb2c21810d2459611cc826330eca8640f,
      0x98765043210c3b2a499081a1d9524c804c10eca69242887654930213043b29a148a021d94d08650730eca8420329876105431143b2c8a1824a150c41e598f2ca9064034285431097663cb2a41810d2459521cc826330eca8640f,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a180a09d952440cc490ecb26029827654901331243b2c818a4261d94c8510330eca8640f],
    ![
      0x89765413207c4bb2a09903e0d952485c2906ca9242e148365492710a41b2a4938850419521cca6620ca90e653389765432104c4bb2a19082625d950c841312eca86420989765432104c4bb2a19082625d950c841312eca864209,
      0x987654321024c3b2a1908121d95040e4a70eca820725387654109329c3b2a084994c419521cca6620ca90e653389765143207c4bb28a1903e0d950a45c2906ca8522e148365429710a41b2a14b8850419521cca6620ca90e6533,
      0x392180576484c3b2a190866499520c41eb30eca8624189265483017acc3b2a19086041521d8ca62730eca842108976354210840aa03b194c4e5da150806f12ec6a804373976854021bc4bb1aa100dc41521d8ca62730eca84210,
      0x321098765418190cc3b2a38c84195225e652cb086e0353210654987994b2c21838d441521d8ca62730eca84210392185076484c3b29a1086649950e041eb30eca6824189265438017acc3b29a1086041521d8ca62730eca84210,
      0x392810576484c3ab2190866499160c41eb30eac8624189264583017acc3ab219086041611d8ca62730eca842108973654210840a823b194c4e5e1950806f12e6ca804373978654021bc4b9b2a100dc41611d8ca62730eca84210,
      0x3219087654181948c3b2a38c85815225e652d0a86e0353216054987994b42a1838d441611d8ca62730eca84210392815076484c3ab1a1086649914e041eb30eac6824189264538017acc3ab1a1086041611d8ca62730eca84210,
      0x2918704653481cbb142a0ddc4d9610826830aec6924187136584029a0c2bb1a14860ca61d94411e730eca84210392871065479c4bb10aa0404a1d95240eef30ca8640359035476218bbcc32a1810d4ca61d94411e730eca84210,
      0x2109876543110821c3b2ca88661d9500d2126eca9043721987650434849bb2a140dcca61d94411e730eca842102918740653481cbb412a0ddc4d9520826830aec8724187136548029a0c2bb2194860ca61d94411e730eca84210,
      0x398210576484c2bb2190866491960c41eb30aec8624189246583017acc2bb219086042151d8ca62730eca84210893765421084082a3b194c4e61d950806f126eca804373987654021bc49bb2a100dc42151d8ca62730eca84210,
      0x3291087654181c90c3b2a38c98415225e6530ca86e0353261054987994c32a1838d442151d8ca62730eca84210398215076484c2bb1a1086649194e041eb30aec6824189246538017acc2bb1a1086042151d8ca62730eca84210,
      0x2981704653481bcb142a0ddc58d610826830eac6924187163584029a0c3ab1a14860ca25d94411e730eca84210398271065479c3cb10aa04049e195240eef2d0a8640359053476218bbcb42a1810d4ca25d94411e730eca84210,
      0x2190876543110a01c3b2ca88625d9500d212e6ca904372189765043484b9b2a140dcca25d94411e730eca842102981740653481bcb412a0ddc58d520826830eac8724187163548029a0c3ab2194860ca25d94411e730eca84210,
      0x2987104653481bb4942a0ddc594e10826830eca6924187165384029a0c3b29a14860ca1e594411e730eca84210398721065479c3b490aa04049da15240eef2cb08640359054376218bbcb2c21810d4ca1e594411e730eca84210,
      0x2198076543110a1843b2ca8861e59500d212ec6a904372187965043484bb1aa140dcca1e594411e730eca842102987140653481bb4c12a0ddc594d20826830eca8724187165348029a0c3b2a194860ca1e594411e730eca84210,
      0x8976502431301c3b14aa0a00a1d8d6451026ca8530e140287635194409b2a14bc050ca61d944106730eca84210038762154941cc3b10aa00c0a1d90e455270ca820f253028764319549c32a084b94cca61d944106730eca84210,
      0x90876543210c4bb290a18188661d9500c4530ec86a2092198765043114c3b218a824ca61d944106730eca842108976520431301c3b492a0a00a1d94e451026ca9250e140287653194409b2a493c050ca61d944106730eca84210,
      0x9487653210240b2a38194cd0e1d964805c46ca930e2144387659021711b2a4c0b852461d950c81e330ec8a640f93876542101acc3b219082e4e1d9508406b30ec86420b93876542101acc3b219082e4e1d9508406b30ec86420b,
      0x39210876541cac3b2188132561d90c48192b0ec86042b958764321064ac3b21900ae561d90c8416730eca842039487635210240b2a03994cd0e1da54805c46ca912e2144387695021711b2a448b852461d914c81e330eca8640f,
      0x392180765419b0829243cce4a1d5904c2530eca682417928756431094c3b29a1085e461d590c822330ec8a640f9487365210240aa03b194c50e1e594805d12ec6a804374387965021744bb1aa100de461d194c81e330eca86411,
      0x291087654314b43aa1881365a1d50c481a1086ecb2429968754321068421bb2948a4210dd948652730eca84203392187065419b082a143cce4a1d5184c2530eca862417928754631094c3b2a19085e461d518c822330eca8640f,
      0x392810765419b0a81243cce4a15d904c2530eac682417928576431094c3ab1a1085e4615d90c822330ec8a640f9483765210240a823b194c50e25d94805d12e6ca804374389765021744b9b2a100de4611d94c81e330eca86411,
      0x291807654314b42ba1881365a15d0c481a108e6cb24299685743210684239b2948a4211cd948652730eca84203392817065419b0a82143cce4a15d184c2530eac862417928574631094c3ab219085e4615d18c822330eca8640f,
      0x29187065431144bb0aa1824a05500de598f30ca684034281540397663cc329a010d246195d0c826330ec8a640f392871065419c4bb10aa0424a151d84c24f30ca864035928547631093cc32a1810d646151d8c822330eca86411,
      0x98076543210c3cb2a19081a1e5950c804c106eca9242887965430213041bb2a148a020dd9508650730eca8420329187605431144bb28a1824a0550c1e598f30ca864034281543097663cc32a1810d2461951cc826330eca8640f,
      0x398210765419b2881243cce4961d904c2530aec682417925876431094c2bb1a1085e4561d90c822330ec8a640f943876521024082a3b194c50e61d94805d126eca8043743987650217449bb2a100de4521d94c81e330eca86411,
      0x298107654314b2c3a1881365961d0c481a10e86cb242996587432106843a1b2948a421d0d948652730eca84203398217065419b2882143cce4961d184c2530aec862417925874631094c2bb219085e4561d18c822330eca8640f,
      0x29817065431143cb0aa1824a14500de598f2d0a684034285140397663cb429a010d245a15d0c826330ec8a640f398271065419c3cb10aa04249611d84c24f2d0a864035925847631093cb42a1810d645611d8c822330eca86411,
      0x98706543210c3b4aa19081a1da550c804c10e6ca92428876954302130439b2a148a021cd9508650730eca8420329817605431143cb28a1824a1450c1e598f2d0a864034285143097663cb42a1810d245a151cc826330eca8640f,
      0x29871065431143b48aa1824a15040de598f2cb0684034285410397663cb2c1a010d245961d0c826330ec8a640f398721065419c3b490aa04249521d84c24f2cb0864035925487631093cb2c21810d645521d8c822330eca86411,
      0x98760543210c3b2ca19081a1d9650c804c10ec6a9242887659430213043b1aa148a021d8d508650730eca8420329871605431143b4a8a1824a1504c1e598f2cb0864034285413097663cb2c21810d2459611cc826330eca8640f,
      0x9876504321094c3b0aa180a09d965040cc490ed2a6029827659401331243b4a818a4261d8d48510330ec8a640f298761054311cc3b10aa00e459521c08da70ca820f253916548720369c32a084b94c261d90c8552330eca86411,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a180a09d952440cc490ecb26029827654901331243b2c818a4261d94c8510330eca8640f],
    ![
      0x84765930217423b2c9810ba11d964c085d08ecb26042e87654109329c3b2a084994e1d950424ca70eca82126538976543210544bb2a19082a25d950c841512eca86420a8976543210544bb2a19082a25d950c841512eca86420a,
      0x987654321024c3b2a19081261d950c840930eca86420487654109329c3b2a084994e1d950424ca70eca821265384765390217423b29c810ba11d94e4085d08eca72042e87654109329c3b2a084994e1d950424ca70eca8212653,
      0x302159847684c32a193885a61950c9c06d12ec8a604393210654987994b2c21838d4a59610c05ea730eca8421189763542108c4b292180bd6259490c1c6ac6204a930f33210654987994b2c21838d4a59610c05ea730eca84211,
      0x321098765418190cc3b2a380c8661d915c064330eca903210654987994b2c21838d4a59610c05ea730eca84211302158947684c32a11b885a619508dc06d12ec86a04393210654987994b2c21838d4a59610c05ea730eca84211,
      0x302519847684c322993885a61914c9c06d12e8ca604393216054987994b42a1838d4a5a150c05ea730eca8421189736542108c4b12a180bd6258950c1c6ac6240a930f33216054987994b42a1838d4a5a150c05ea730eca84211,
      0x3219087654181948c3b2a380ca461d915c065230eca903216054987994b42a1838d4a5a150c05ea730eca84211302518947684c32291b885a619148dc06d12e8c6a04393216054987994b42a1838d4a5a150c05ea730eca84211,
      0x29187056435849328a41bd424994521cea8604330aed921987650434849bb2a140dc24dd950862e730eca8421139287106548bc23290c9859e11948640ed07242ec0a9021987650434849bb2a140dc24dd950862e730eca84211,
      0x2109876543110821c3b2ca88410e1da55526420ca90f321987650434849bb2a140dc24dd950862e730eca842112918750643584932a0c1bd424995061cea8604312aed921987650434849bb2a140dc24dd950862e730eca84211,
      0x305219847684c232993885a61194c9c06d128eca604393261054987994c32a1838d4a61950c05ea730eca8421189376542108c4932a180bd6249950c1c6ac6420a930f33261054987994c32a1838d4a61950c05ea730eca84211,
      0x3291087654181c90c3b2a380e4861d915c072430eca903261054987994c32a1838d4a61950c05ea730eca84211305218947684c23291b885a611948dc06d128ec6a04393261054987994c32a1838d4a61950c05ea730eca84211,
      0x2981705643584b128a41bd425894521cea8640330aed92189765043484b9b2a140dc25cd950862e730eca8421139827106548bc32290c9859e19148640ed06522ec0a902189765043484b9b2a140dc25cd950862e730eca84211,
      0x2190876543110a01c3b2ca88500e1da55526240ca90f32189765043484b9b2a140dc25cd950862e730eca842112981750643584b12a0c1bd425895061cea8640312aed92189765043484b9b2a140dc25cd950862e730eca84211,
      0x2987105643584b290a41bd425948521cea8642130aed92187965043484bb1aa140dc25d8d50862e730eca8421139872106548bc32a10c9859e19508640ed06432ec0a902187965043484bb1aa140dc25d8d50862e730eca84211,
      0x2198076543110a1843b2ca8850c21da55526204ca90f32187965043484bb1aa140dc25d8d50862e730eca842112987150643584b2920c1bd425949061cea8642112aed92187965043484bb1aa140dc25d8d50862e730eca84211,
      0x8976503421394c3b0a29828a61d85140d4090ec72a42e2198765043114c3b2a0982ca61d95040d6730eca84211298761054350243b192c8b8121d8c9465c930ec64a2042198765043114c3b2a0982ca61d95040d6730eca84211,
      0x90876543210c4bb2992081e25d94c9004e530ec86a20a2198765043114c3b2a0982ca61d95040d6730eca842118976530421394c3b20a9828a61d90540d4090ed26a42e2198765043114c3b2a0982ca61d95040d6730eca84211,
      0x9487653210240b2a38194ce05951c0e4a630ca80f26534387659021711b2a4c0b850c9952245c28690ed2a042e93876542101acc3b219082d661d90c8056b30ec86420c93876542101acc3b219082d661d90c8056b30ec86420c,
      0x39210876541cac3b2188132561d90c48192b0ec86042b958764321064ac3b21900ae561d90c8416730eca842039487635210240b2a03994ce059501ce4a630ca8e126534387695021711b2a448b850c9952605c28690ecb2042e,
      0x392180765419b0829243cccd84149225e630a8e0d2651928756431094c3b29a1085e61d94d0806e690ed2a042e9487365210240aa03b194c605501d8e4a2c6204a930f34387965021744bb1aa100de25d8d50842e530eca86212,
      0x291087654314b43aa1881365a1d50c481a1086ecb2429968754321068421bb2948a4210dd948652730eca84203392187065419b082a143cccd84150a25e630a8ec12651928754631094c3b2a19085e61d950c806e690ecb2042e,
      0x392810765419b0a81243cccd85409225e630ae80d2651928576431094c3ab1a1085e61d58d0806e690ed2a042e9483765210240a823b194c605411d8e4a2c6240a930f34389765021744b9b2a100de25cd950842e530eca86212,
      0x291807654314b42ba1881365a15d0c481a108e6cb24299685743210684239b2948a4211cd948652730eca84203392817065419b0a82143cccd85410a25e630ae8c12651928574631094c3ab219085e61d590c806e690ecb2042e,
      0x29187065431144bb0aa1824a25d85500d2712ec4a820f281540397663cc329a010d1e6194d004a8690ed2a042e392871065419c4bb10aa040e25d885412107242ec0a90928547631093cc32a1810d65e10d94086a530eca86212,
      0x98076543210c3cb2a19081a1e5950c804c106eca9242887965430213041bb2a148a020dd9508650730eca8420329187605431144bb28a1824a25d94500d2712eca4820f281543097663cc32a1810d1e61950c04a8690ecb2042e,
      0x398210765419b2881243cccd94409225e630ea80d2651925876431094c2bb1a1085e615d8d0806e690ed2a042e943876521024082a3b194c604151d8e4a2c6420a930f343987650217449bb2a100de24dd950842e530eca86212,
      0x298107654314b2c3a1881365961d0c481a10e86cb242996587432106843a1b2948a421d0d948652730eca84203398217065419b2882143cccd94410a25e630ea8c12651925874631094c2bb219085e615d90c806e690ecb2042e,
      0x29817065431143cb0aa1824a1e585500d270f2c4a820f285140397663cb429a010d1e5a14d004a8690ed2a042e398271065419c3cb10aa040e1e5885412106522ec0a90925847631093cb42a1810d65d20d94086a530eca86212,
      0x98706543210c3b4aa19081a1da550c804c10e6ca92428876954302130439b2a148a021cd9508650730eca8420329817605431143cb28a1824a1e594500d270f2ca4820f285143097663cb42a1810d1e5a150c04a8690ecb2042e,
      0x29871065431143b48aa1824a1da45500d270ed24a820f285410397663cb2c1a010d1e5960d004a8690ed2a042e398721065419c3b490aa040e1da485412106432ec0a90925487631093cb2c21810d65d0e194086a530eca86212,
      0x98760543210c3b2ca19081a1d9650c804c10ec6a9242887659430213043b1aa148a021d8d508650730eca8420329871605431143b4a8a1824a1da54500d270ed2a4820f285413097663cb2c21810d1e59610c04a8690ecb2042e,
      0x9876504321094c3b0aa1808a61d85500c4730ec4a82038176594032291c3b4a820a08e1da540510690ed2a042e298761054311cc3b10aa00ce61d8854106930ec64a204097652184330cc3b2192828661d90c8154530eca86212,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca482038176549032291c3b2c820a08e1d9640510690ecb2042e],
    ![
      0x8976542310944bb2a11884a25d9508c42512eca84621232106549879990832a4c3ccc84195261e66420ca930f38976543210644bb2a19083225d950c841912eca86420c8976543210644bb2a19083225d950c841912eca86420c,
      0x302198746571810cc3a32b8c08661d195c604330e8cae32106549879990832a4c3ccc84195261e66420ca930f38976524310944bb2921884a25d9490c42512eca48621232106549879990832a4c3ccc84195261e66420ca930f3,
      0x302189746571810c4ba32b8c08625d195c604312e8cae32106549879990832a4c3ccc84195261e66420ca930f38976254310944bb12a1884a25d8950c42512ec4a8621232106549879990832a4c3ccc84195261e66420ca930f3,
      0x3210987654199084c3b2a0cc84261d9506642130eca8332106549879990832a4c3ccc84195261e66420ca930f3302187946571810c3ca32b8c0861e5195c60430f28cae32106549879990832a4c3ccc84195261e66420ca930f3,
      0x39281067549c810b2a39c564085951e0ea6124ed02a97219876504348b9c32a049505ce19500a68730eca8421389736542109c398b2a014d21cc595024a90522eca0869219876504348b9c32a049505ce19500a68730eca84213,
      0x201498736548389932c24d01c4c996252924026a90ed7219876504348b9c32a049505ce19500a68730eca8421339281607549c810b22b9c564085915e0ea6124f0c2a97219876504348b9c32a049505ce19500a68730eca84213,
      0x201489736548389b12c24d01c4d89625292402a690ed7219876504348b9c32a049505ce19500a68730eca8421339286107549c810a32b9c564085195e0ea61250ec2a97219876504348b9c32a049505ce19500a68730eca84213,
      0x21098765431010cc3b2a1a008661d94d1004330eca869219876504348b9c32a049505ce19500a68730eca84213201487936548389b29424d01c4d94a25292402a870ed7219876504348b9c32a049505ce19500a68730eca84213,
      0x39821067549c80932a39c564049951e0ea6052ed02a97218976504348bc1b2a049505e0d9500a68730eca8421389376542109c389b2a014d21c4d95024a90432eca0869218976504348bc1b2a049505e0d9500a68730eca84213,
      0x204198736548398932c24d01cc4996252924206a90ed7218976504348bc1b2a049505e0d9500a68730eca8421339821607549c809322b9c564049915e0ea6052f0c2a97218976504348bc1b2a049505e0d9500a68730eca84213,
      0x204189736548398b12c24d01cc589625292420a690ed7218976504348bc1b2a049505e0d9500a68730eca8421339826107549c809232b9c564049195e0ea60530ec2a97218976504348bc1b2a049505e0d9500a68730eca84213,
      0x219087654310148c3b2a1a00a461d94d1005230eca869218976504348bc1b2a049505e0d9500a68730eca84213204187936548398b29424d01cc594a25292420a870ed7218976504348bc1b2a049505e0d9500a68730eca84213,
      0x298710564364990c3a8234a4c861d4192480650f22cae219876504311021c3b0aca4810e1d86552730eca8421393218760549201943b0cab900ca1d8565d26430ec0a83219876504311021c3b0aca4810e1d86552730eca84213,
      0x8032976154394c38aa31830a61c55180d926430a80ed2219876504311021c3b0aca4810e1d86552730eca84213298715064364990c2b8234a4c8615c1924806512e2cae219876504311021c3b0aca4810e1d86552730eca84213,
      0x8032796154394c3a8a31830a61d45180d92642b080ed2219876504311021c3b0aca4810e1d86552730eca84213298751064364990ac38234a4c8561c1924806530e2cae219876504311021c3b0aca4810e1d86552730eca84213,
      0x90876543210c0193b28a49e00c9d94650e530ea86c20c219876504311021c3b0aca4810e1d86552730eca842138032769154394c3aa0b1830a61d50580d92642a900ed2219876504311021c3b0aca4810e1d86552730eca84213,
      0x9487653210240aa3b0194c60551d80e4a2c620a8530f34387659021744bb2a1900de25d950c842e530ea8c621293876542101c021bb290ca6010dd94a452d30ea86420d93876542101c021bb290ca6010dd94a452d30ea86420d,
      0x392108765419b0812a43cccd84095225e630a80ed2651928765431094c3b1aa1085e61d8d50806e690f2ca042e9487635210240aa383194c60551c18e4a2c620a4930f34387695021744bb29a100de25d94d0842e530eac86212,
      0x392180765419b0829243cccd84149225e630a8e0d2651928756431094c3b29a1085e61d94d0806e690ed2a042e9487365210240aa03b194c605501d8e4a2c6204a930f34387965021744bb1aa100de25d8d50842e530eca86212,
      0x291087654314b43aa1881365a1d50c481a1086ecb2429968754321068421bb2948a4210dd948652730eca84203392187065419b082a143cccd84150a25e630a8ec12651928754631094c3b2a19085e61d950c806e690ecb2042e,
      0x392810765419c4b90b2a040e25c85941210724ec20a90928576431093cc321a810d65e1194c086a530ea8c62129483765210241c93b28823e0e49d94501f0522eca0869438976502174bc1b2a009525e0d95008690420a872ecc,
      0x29180765431144b8b2a1824a25c59500d2712e4ca820f281504397663cc31aa010d1e618d5004a8690f2ca042e392817065419c4b930aa040e25c98541210724e2c0a90928574631093cc3229810d65e118d4086a530eac86212,
      0x29187065431144bb0aa1824a25d85500d2712ec4a820f281540397663cc329a010d1e6194d004a8690ed2a042e392871065419c4bb10aa040e25d885412107242ec0a90928547631093cc32a1810d65e10d94086a530eca86212,
      0x98076543210c3cb2a19081a1e5950c804c106eca9242887965430213041bb2a148a020dd9508650730eca8420329187605431144bb28a1824a25d94500d2712eca4820f281543097663cc32a1810d1e61950c04a8690ecb2042e,
      0x398210765419c3c90b2a040e1e485941210652ec20a90925876431093cb421a810d65d2194c086a530ea8c6212943876521024194bb28823e0ca5d94501f0432eca0869439876502174b9c32a009525ce195008690420a872ecc,
      0x29810765431143c8b2a1824a1e459500d270f24ca820f285104397663cb41aa010d1e5a0d5004a8690f2ca042e398217065419c3c930aa040e1e498541210652e2c0a90925874631093cb4229810d65d218d4086a530eac86212,
      0x29817065431143cb0aa1824a1e585500d270f2c4a820f285140397663cb429a010d1e5a14d004a8690ed2a042e398271065419c3cb10aa040e1e5885412106522ec0a90925847631093cb42a1810d65d20d94086a530eca86212,
      0x98706543210c3b4aa19081a1da550c804c10e6ca92428876954302130439b2a148a021cd9508650730eca8420329817605431143cb28a1824a1e594500d270f2ca4820f285143097663cb42a1810d1e5a150c04a8690ecb2042e,
      0x298710654311cc390b2a00ce61c8594106930e64ca204097621584330cc3a1b12828661d0d88154530ea8c621239872106541a4c3990b281250ca1d8540926430ec0a83097632185438cc3aa193030661d50c81990420a872ecc,
      0x9876054321094c38b2a1808a61c59500c4730e4ca82038176954032291c3cb2820a08e1e5940510690f2ca042e298716054311cc3930aa00ce61c9854106930e6c4a204097625184330cc3a3192828661d18c8154530eac86212,
      0x9876504321094c3b0aa1808a61d85500c4730ec4a82038176594032291c3b4a820a08e1da540510690ed2a042e298761054311cc3b10aa00ce61d8854106930ec64a204097652184330cc3b2192828661d90c8154530eca86212,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca482038176549032291c3b2c820a08e1d9640510690ecb2042e],
    ![
      0x8976543210744bb2a19083a25d950c841d12eca86420e8976543210744bb2a19083a25d950c841d12eca86420e8976543210744bb2a19083a25d950c841d12eca86420e8976543210744bb2a19083a25d950c841d12eca86420e,
      0x987654321024c3b2a190811521da4c8060a90ed264030548769302182a43b49810c1521da4c40a2a90ed262051548769032182a43b48190c1521da44c0a2a90ed22605154876910328aa43b4881945521da4840e4a90ed242072,
      0x392180765471a882143b4c61194e485c2c1042a6ed2998465392710b0410a9bcb26615d924c843286cb30042f68465397210b0410a9cbb26615d9248c43286cb30402f68576492130ca1b2cc1083d95040ca1da63126420eca8e,
      0x321098765418190cc3b2a38c841521e5a292ed0a4207932105489768a4bb429009e661d9504c8350a42608ed3932105498768a4bb428109e661d950c48350a4260e8d399876543210d4290983b24e55040ca1da63126420eca8e,
      0x392810765471a8a0143b4c6118d6485c2c104a26ed2998463592710b041289bcb26615d1a4c843286d2b0042f68463597210b041289cbb26615d1a48c43286d2b0402f68574692130ca1b4ac1083d9504c0a1da63126420eca8e,
      0x3219087654181948c3b2a38c854121e5a292f0ca4207932150489768a4bc329009e661d5904c8350a46208ed3932150498768a4bc328109e661d590c48350a4620e8d399875643210d4291883b24e5504c0a1da63126420eca8e,
      0x29187065434144bb0aa182c0499650de2a112ca486e350126594738a844b292398d524084e1d972112ec8a42790126597438a844b293a18d524084de1972112ec84a2794902137685c844bb210a9e5500c861da61126420eca8e,
      0x2109876543110821c3b2ca88661d9500d6052cb0862f521987650435814b2c209bd4ca61d944122e90cb26421621987605435814b2c0a1bd4ca61d854122e90cb24621632987610548ba432c909859500c861da61126420eca8e,
      0x398210765471aa08143b4c610d96485c2c10a426ed2998436592710b042909bcb266151da4c8432872cb0042f68436597210b042909cbb266151da48c432872cb0402f68547692130ca1cb2c1083d950c40a1da63126420eca8e,
      0x3291087654181c90c3b2a38c944121e5a2930eca4207932510489768a4c3b29009e6615d904c8350a64208ed3932510498768a4c3b28109e6615d90c48350a6420e8d399857643210d4299083b24e550c40a1da63126420eca8e,
      0x29817065434143cb0aa182c0589650de2a10d2a486e350162594738a8434a92398d524804e1d97210f2c8a42790162597438a8434a93a18d524804de197210f2c84a2794920137685c843cb210a9e550c0861da61126420eca8e,
      0x2190876543110a01c3b2ca88625d9500d604d2b0862f5218976504358134ac209bd4ca25d944122e8d0b264216218976054358134ac0a1bd4ca25d854122e8d0b24621632897610548ba342c90985950c0861da61126420eca8e,
      0x29871065434143b48aa182c0594a50de2a10cb2486e350165294738a8432c92398d524840e1d97210ed28a42790165297438a8432c93a18d524840de197210ed284a2794921037685c843b4a10a9e550c8061da61126420eca8e,
      0x2198076543110a1843b2ca8861e59500d604cb30862f5218796504358132cc209bd4ca1e5944122e8cb1264216218796054358132cc0a1bd4ca1e5854122e8cb124621632879610548ba32c490985950c8061da61126420eca8e,
      0x8976504321294c3b0aa1808861da50c1544b0ed28602b2187694035512c3b4a018ac0e1d924855c6b0ed2820512187690435512c3b48218ac0e1d90a455c6b0ed228051038764219571ac3b4882146610c85d9409126420eca8e,
      0x90876543210c4bb28a190148661d9500c4530ec6a82082198765043114c3b1a8a020ca61d944106730ec8a420e2198760543114c3b18aa020ca61d854106730ec84a20e329876105419cc3b210a83a610c85d9409126420eca8e,
      0x948765321022cc3b2190842521d94c8408b30ec864210948765321022cc3b2190842521d94c8408b30ec864210948765321022cc3b2190842521d94c8408b30ec864210948765321022cc3b2190842521d94c8408b30ec864210,
      0x39210876541cac3b21081ca561d9084c252b0ec820651958764231094ac3b2098146561d904c8232b0ec806430958764321094ac3b2188146561d90c48232b0ec86043095876432108cac3b21900c2561d90c8420930eca64204,
      0x392180765419a882143b4c420ca45d915c1042a6ed299083291746570410a9bcb26420ca45d51a086cb30042f6083291476570410a9cbb26420ca455d1a086cb30402f60832915476821b2cc1083da54c8061d920b264210ec90,
      0x29108765431128821c3b4b094410e1e5992d0ea820653251043897664b43aa09814e5a1d504c82610a8ed26430251043987664b43aa18814e5a1d50c482610a8ec7243096875432109842a3b1948c02151d8c8660930eca64204,
      0x392810765419a8a0143b4c420e485d915c104a26ed29908392174657041289bcb26420e485d51a086d2b0042f608392147657041289cbb26420e4855d1a086d2b0402f60839215476821b4ac1083da54c0861d920b264210ec90,
      0x29180765431128a01c3b4b094500e1e5992d0ae820653251403897664b42ba09814e5a15d04c82610ae8d26430251403987664b42ba18814e5a15d0c482610ae8c7243096857432109842ba31948c0215d18c8660930eca64204,
      0x29187065431144bb0aa182ca050c1da554112ca486e3528143079655044b292398d658c40961d26112ec8a427928143097655044b293a18d658c40a15d26112ec84a27996310287549844bb210a9e654c40a1d922b264210ec90,
      0x98076543210c3cb2a19081e1e5950c804e512eca8620a87965430213944bb2a09828a25d95040d4108ecb2642e87965403213944bb28a1828a25d94500d4108eca7242e289765104350423b29948b8211d94c865c930eca64204,
      0x398210765419aa08143b4c4224c85d915c10a426ed29908932174657042909bcb264224c85d51a0872cb0042f608932147657042909cbb264224c855d1a0872cb0402f60893215476821cb2c1083da540c861d920b264210ec90,
      0x2981076543112a081c3b4b095040e1e5992cb0e820653254103897664b2c3a09814e5961d04c82610ea8d26430254103987664b2c3a18814e5961d0c482610ea8c7243096587432109843aa31948c021d518c8660930eca64204,
      0x29817065431143cb0aa182ca104c1da55410d2a486e35284130796550434a92398d6584c0961d2610f2c8a4279284130976550434a93a18d6584c0a15d2610f2c84a27996130287549843cb210a9e6544c0a1d922b264210ec90,
      0x98706543210c3b4aa19081e1da550c804e50f2ca8620a87695430213943cb2a09828a1e595040d410e8cb2642e87695403213943cb28a1828a1e594500d410e8ca7242e28796510435043a329948b821d194c865c930eca64204,
      0x29871065431143b48aa182ca10c41da55410cb2486e35284310796550432c92398d65840c961d2610ed28a4279284310976550432c93a18d65840ca15d2610ed284a27996103287549843b4a10a9e65440ca1d922b264210ec90,
      0x98760543210c3b2ca19081e1d9650c804e50ed2a8620a87659430213943b4aa09828a1da55040d410ec8b2642e87659403213943b4a8a1828a1da54500d410ec8a7242e28769510435043b229948b821d914c865c930eca64204,
      0x9876504321094c3b0aa180a0dd9648410e4b0ed28602b8376592014392c3b4a018ac921da4c41546b0ed2820518376590214392c3b48218ac921da44c1546b0ed228051248769103551ac3b4882144261d90c855cb264210ec90,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca48203298765104311cc3b290a00ce61d9484106930eca64204],
    ![
      0x89765432107c4bb2a19083e25d950c841f12eca86420f89765432107c4bb2a19083e25d950c841f12eca86420f89765432107c4bb2a19083e25d950c841f12eca86420f89765432107c4bb2a19083e25d950c841f12eca86420f,
      0x987654321024c3b2a19081261d950c840930eca864204548769302182a43b49810c1521da4c0860a90ed260430548769032182a43b48190c1521da40c860a90ed20643054876910328aa43b4881945521da440ca2a90ed220651,
      0x392180765484c3b2a10986661d950840f26f30c4a821a3021859476cac3b4a19086e61d9508c43700426a92ed93021854976cac3b4a11886e61d950c843700426b28ed99876543210d4290983b24e61484c1da533126420eca90,
      0x321098765418190cc3b2a380c8661d915c064330eca9032105489768a4bb429009e525da1480c7290cb260e43632105498768a4bb428109e525da1408c7290cb26e04369876543210d4290983b24e61484c1da533126420eca90,
      0x392810765484c3ab210986661d590840f2b2f0c86421a3028159476cac3cb219086e61d5908c43700462a92ed93028154976cac3cb211886e61d590c843700462b28ed99875643210d4291883b24e6148c41da533126420eca90,
      0x3219087654181948c3b2a380ca461d915c065230eca9032150489768a4bc329009e525e19480c7290d2a60e43632150498768a4bc328109e525e19408c7290d2a6e04369875643210d4291883b24e6148c41da533126420eca90,
      0x2918706543481cbb12a40dc0e5d895062e712ec4a82110297638154bcc3b2a1180f261d9508c438f30ca8604360297631854bcc3b2a1900f261d950c8438f30ca80643632987610548ba432c909859d21964840ed126420eca90,
      0x2109876543110821c3b2ca88410e1da55526420ca90f321987650435814b2c209bd40a596105cea092ed0a643921987605435814b2c0a1bd40a596051cea092ed06a43932987610548ba432c909859d21964840ed126420eca90,
      0x398210765484c2bb2109866615d90840f2b30ec86421a3082159476cac4bb219086e615d908c43700642a92ed93082154976cac4bb211886e615d90c843700642b28ed99857643210d4299083b24e614c841da533126420eca90,
      0x3291087654181c90c3b2a380e4861d915c072430eca9032510489768a4c3b29009e5261d9480c72912ca60e43632510498768a4c3b28109e5261d9408c72912ca6e04369857643210d4299083b24e614c841da533126420eca90,
      0x2981706543481bcb12a40dc0de5895062e70f2c4a82110279638154bcc33aa1180f2619d508c438f2d0a8604360279631854bcc33aa1900f2619d50c8438f2d0a80643632897610548ba342c909859d1a164840ed126420eca90,
      0x2190876543110a01c3b2ca88500e1da55526240ca90f3218976504358134ac209bd409a56105cea08f2d0a6439218976054358134ac0a1bd409a56051cea08f2d06a43932897610548ba342c909859d1a164840ed126420eca90,
      0x2987106543481bb492a40dc0dda495062e70ed24a82110276938154bcc32ba1180f26195d08c438f2cb08604360276931854bcc32ba1900f26195d0c8438f2cb080643632879610548ba32c4909859d19624840ed126420eca90,
      0x2198076543110a1843b2ca8850c21da55526204ca90f3218796504358132cc209bd409966105cea08ed30a6439218796054358132cc0a1bd409966051cea08ed306a43932879610548ba32c4909859d19624840ed126420eca90,
      0x8976504321301c3b12a48a00e1d8950650730ec4a82030287639154409b2a143c8504d950a1c2686b0ed2804300287631954409b2a13c48504d9509e02686b0ed208430329876105419cc3b290a040e61d9484121126420eca90,
      0x90876543210c4bb2921881a25d9490c04c070ed2a84282198765043114c3b2289824a61d91440d2730ec8a420f2198760543114c3b20a9824a61d90540d2730ec84a20f329876105419cc3b290a040e61d9484121126420eca90,
      0x948765321022cc3b2190841661d90c8060b30ec864211948765321022cc3b2190841661d90c8060b30ec864211948765321022cc3b2190841661d90c8060b30ec864211948765321022cc3b2190841661d90c8060b30ec864211,
      0x39210876541cac3b21081ca561d9084c252b0ec820651958764231094ac3b2098146561d904c8232b0ec806430958764321094ac3b2188146561d90c48232b0ec86043095876432108cac3b21900c2561d90c8420930eca64204,
      0x392180765419a882143b4c4d4410a1e5a26f30c4a821a083291746570410a9bcb26420854de51b300426a92ed9083291476570410a9cbb26420854e5d1b300426b28ed90832915476821b2cc1083d90d966085c2d006432a8ed0,
      0x29108765431128821c3b4b094410e1e5992d0ea820653251043897664b43aa09814e5a1d504c82610a8ed26430251043987664b43aa18814e5a1d50c482610a8ec7243096875432109842a3b1948c02151d8c8660930eca64204,
      0x392810765419a8a0143b4c4d4500a1e5a2b2f0c86421a08392174657041289bcb26420944de51b300462a92ed908392147657041289cbb26420944e5d1b300462b28ed90839215476821b4ac1083d90da56085c2d006432a8ed0,
      0x29180765431128a01c3b4b094500e1e5992d0ae820653251403897664b42ba09814e5a15d04c82610ae8d26430251403987664b42ba18814e5a15d0c482610ae8c7243096857432109842ba31948c0215d18c8660930eca64204,
      0x29187065431144bb0aa182ca25d85500d6712ec4a821128143079655044b292398d42259491c4eaf30ca86043628143097655044b293a18d4225949d04eaf30ca80643696310287549844bb210a9e4225d9084d73006432a8ed0,
      0x98076543210c3cb2a19081e1e5950c804e512eca8620a87965430213944bb2a09828a25d95040d4108ecb2642e87965403213944bb28a1828a25d94500d4108eca7242e289765104350423b29948b8211d94c865c930eca64204,
      0x398210765419aa08143b4c4d5040a1e5a2b30ec86421a08932174657042909bcb26421484de51b300642a92ed908932147657042909cbb26421484e5d1b300642b28ed90893215476821cb2c1083d90e596085c2d006432a8ed0,
      0x2981076543112a081c3b4b095040e1e5992cb0e820653254103897664b2c3a09814e5961d04c82610ea8d26430254103987664b2c3a18814e5961d0c482610ea8c7243096587432109843aa31948c021d518c8660930eca64204,
      0x29817065431143cb0aa182ca1e585500d670f2c4a8211284130796550434a92398d421a5491c4eaf2d0a860436284130976550434a93a18d421a549d04eaf2d0a80643696130287549843cb210a9e421e59084d73006432a8ed0,
      0x98706543210c3b4aa19081e1da550c804e50f2ca8620a87695430213943cb2a09828a1e595040d410e8cb2642e87695403213943cb28a1828a1e594500d410e8ca7242e28796510435043a329948b821d194c865c930eca64204,
      0x29871065431143b48aa182ca1da45500d670ed24a8211284310796550432c92398d42196491c4eaf2cb0860436284310976550432c93a18d4219649d04eaf2cb080643696103287549843b4a10a9e421da5084d73006432a8ed0,
      0x98760543210c3b2ca19081e1d9650c804e50ed2a8620a87659430213943b4aa09828a1da55040d410ec8b2642e87659403213943b4a8a1828a1da54500d410ec8a7242e28769510435043b229948b821d914c865c930eca64204,
      0x9876504321094c3b0aa1808a61d85500c4730ec4a8203827659104331243b49828a4921da4c05526b0ed280430827659014331243b481a8a4921da40c5526b0ed208430098763215440cc3b219283c661d90c815f006432a8ed0,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca48203298765104311cc3b290a00ce61d9484106930eca64204],
    ![
      0x89765432108c4bb2a19084625d950c842312eca86421189765432108c4bb2a19084625d950c842312eca86421189765432108c4bb2a19084625d950c842312eca86421189765432108c4bb2a19084625d950c842312eca864211,
      0x302198547681810cc2a3b40c0866151da0604330a8ed09476853021cca3b429810e651da14c087328ed0a604399476850321cca3b428190e651da140c87328ed0a064399876543210d4c3b2a19086a61d950c843530eca86421a,
      0x302189547681810c4aa3b40c0862551da0604312a8ed03021859476c9810c2ca3b64c0861651db260430b28ed93021854976c9810c2a4bb64c0861525db260430a92ed99876543210d4c3b2a19086a61d950c843530eca86421a,
      0x3210987654199084c3b2a0cc84261d9506642130eca833210548976899082a44bb44c8415225da26420a912ed13210549876899082a4c3b44c8415261da26420a930ed19876543210d4c3b2a19086a61d950c843530eca86421a,
      0x392810765489a0490bb42e6410dd8861730724ec20a912098657143aa4bc3298907125e194c40b90124ca2e8752098651743ac4ba3298817225d194c48390124cae2875329876105489824bb10c2e6500c85da173126420eca91,
      0x2918057643594818abb245ca40c55da12e2412f0ca8750297368154bcc3b2a1180f661d9508c43b1262408ecbc0297361854bcc3b2a1900f661d950c843b126240e8cbc329876105489824bb10c2e6500c85da173126420eca91,
      0x291850764359481a8bb245ca40d45da12e24130eca8750297638154bcc3b229180f661d9148c43b1262048ecbc0297631854bcc3b229900f661d914c843b126204e8cbc329876105489824bb10c2e6500c85da173126420eca91,
      0x21098765431010cc3b2a1a008661d94d1004330eca869219876504359049bb28a45c824dd94612e2052cb0e875219876054359049bb0aa45c824dd85612e2052caf0875329876105489824bb10c2e6500c85da173126420eca91,
      0x398210765489a4810bb42e640d1d8861730652ec20a912089657143aa4c3b2989071261d94c40b90052ca2e8752089651743ac4a3b2988172251d94c48390052cae287532897610548984a3b10c2e650c085da173126420eca91,
      0x2981057643594980abb245ca4c055da12e2520f0ca8750279368154bcc33aa1180f6619d508c43b1226408ecbc0279361854bcc33aa1900f6619d50c843b122640e8cbc32897610548984a3b10c2e650c085da173126420eca91,
      0x29815076435949828bb245ca4c145da12e25210eca8750279638154bcc33a29180f6619d148c43b1226048ecbc0279631854bcc33a29900f6619d14c843b122604e8cbc32897610548984a3b10c2e650c085da173126420eca91,
      0x219087654310148c3b2a1a00a461d94d1005230eca86921897650435901cbb28a45c80e5d94612e2124cb0e87521897605435901cbb0aa45c80e5d85612e2124caf087532897610548984a3b10c2e650c085da173126420eca91,
      0x2987106543502439932c8b8121cc99465c930e64ca204028743916548932a1c843d449950e41e2b0620a852ed1028743196548932a184c3d449950c25e2b0620a924ed132987610541982a4390b4c0c1521c865a1126420eca91,
      0x8976035421394c38a329828a61c51940d4090e72ca42e0287369154414bb429820dca5da14c052f20430a68ed90287361954414bb4281a0dca5da140c52f20430a86ed932987610541982a4390b4c0c1521c865a1126420eca91,
      0x8976305421394c3a0b29828a61d05940d4090f26ca42e0287639154414bb2c1820dca5d960c052e68ed0b204390287631954414bb2c01a0dca5d9600c52e68ed0a1243932987610541982a4390b4c0c1521c865a1126420eca91,
      0x90876543210c4bb192a081e25d8c95004e530e86ca20a2198765043114c3aa30982ca61d51840d6730ea8c42112198760543114c3aa0b182ca61d50580d6730ea84c21132987610541982a4390b4c0c1521c865a1126420eca91,
      0x94876532102402a3b190cc20151d8ca460d30ea86421394876532102402a3b190cc20151d8ca460d30ea86421394876532102402a3b190cc20151d8ca460d30ea86421394876532102402a3b190cc20151d8ca460d30ea864213,
      0x392108765419a881243b4c4d440921e5a26f304ca821a0832197465704109abcb2642084d5e51b30042a692ed90832194765704109acbb2642084d65d1b30042a728ed90832195476821b2c49083d90d962485c2d006522a8ed0,
      0x392180765419a882143b4c4d4410a1e5a26f30c4a821a083291746570410a9bcb26420854de51b300426a92ed9083291476570410a9cbb26420854e5d1b300426b28ed90832915476821b2cc1083d90d966085c2d006432a8ed0,
      0x29108765431128821c3b4b094410e1e5992d0ea820653251043897664b43aa09814e5a1d504c82610a8ed26430251043987664b43aa18814e5a1d50c482610a8ec7243096875432109842a3b1948c02151d8c8660930eca64204,
      0x392810765419a8210c3b4c0d410861e5a10724ec20a91083921746574bc2329009da5e119480c6d0124ca2e875083921476574bc2328109da5e119408c6d0124cae287508392154768404a3b109ae60251d8854f2d264210ea93,
      0x29180765431144b8b2a182ca25c59500d6712e4ca821128140379655044b12a398d42258951c4eaf30c8a6043628140397655044b12ba18d4225895d04eaf30c8a0643696312087549844ba310a9e4225d1884d73006522a8ed0,
      0x29187065431144bb0aa182ca25d85500d6712ec4a821128143079655044b292398d42259491c4eaf30ca86043628143097655044b293a18d4225949d04eaf30ca80643696310287549844bb210a9e4225d9084d73006432a8ed0,
      0x98076543210c3cb2a19081e1e5950c804e512eca8620a87965430213944bb2a09828a25d95040d4108ecb2642e87965403213944bb28a1828a25d94500d4108eca7242e289765104350423b29948b8211d94c865c930eca64204,
      0x398210765419aa010c3b4c0d500861e5a10652ec20a91089321746574ba4329009da5d219480c6d0052ca2e875089321476574ba4328109da5d219408c6d0052cae2875089321547684024bb109ae60125d8854f2d264210ea93,
      0x29810765431143c8b2a182ca1e459500d670f24ca821128410379655043492a398d421a4951c4eaf2d08a6043628410397655043492ba18d421a495d04eaf2d08a0643696132087549843ca310a9e421e51884d73006522a8ed0,
      0x29817065431143cb0aa182ca1e585500d670f2c4a8211284130796550434a92398d421a5491c4eaf2d0a860436284130976550434a93a18d421a549d04eaf2d0a80643696130287549843cb210a9e421e59084d73006432a8ed0,
      0x98706543210c3b4aa19081e1da550c804e50f2ca8620a87695430213943cb2a09828a1e595040d410e8cb2642e87695403213943cb28a1828a1e594500d410e8ca7242e28796510435043a329948b821d194c865c930eca64204,
      0x298710654311cc390b2a00ce61c8594106930e64ca204916587024369c32883ca14ce19441e49270620a852ed1916587204369c32884ba14ce194425c9270620a924ed1098743216548cc3aa193044661d50c81a2d264210ea93,
      0x9876054321094c38b2a1808a61c59500c4730e4ca8203827695104331243cb1828a4921e58c05526b0f2c80430827695014331243cb01a8a4921e580c5526b0f2c08430098736215440cc3a319283c661d18c815f006522a8ed0,
      0x9876504321094c3b0aa1808a61d85500c4730ec4a8203827659104331243b49828a4921da4c05526b0ed280430827659014331243b481a8a4921da40c5526b0ed208430098763215440cc3b219283c661d90c815f006432a8ed0,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca48203298765104311cc3b290a00ce61d9484106930eca64204],
    ![
      0x584076392181a28bb4490616101d8e486068a2ed1241887936524107aa183b4c10de1e4d949041ea860ed304375341768920ba9a0bb44905d4d05da2482ea682ed124175341768920ba9a0bb44905d4d05da2482ea682ed12417,
      0x31290584768bb2ca0091c751e41a094c724b06ed2821b3204189576c882ca33941f65e0d94904365120ec8a6392810573649cb12380a9cc75ca25458d0325302eca86192810573649cb12380a9cc75ca25458d0325302eca8619,
      0x31295084768bb2c82091c751e421894c724b06ed2821b3204819576c882cb23941f65e0d58904365120ec8a6392810753649cb1238829cc75ca24558d0325302eca86192810753649cb1238829cc75ca24558d0325302eca8619,
      0x2910874635494c0bb2a18600e49da1452e4b06ed2821b7310652894a1944b2b820f05609da4c1305120ec8a639392187064579c10b283a4f0e249d8541205302eca8619392187064579c10b283a4f0e249d8541205302eca8619,
      0x987465321022a41bb49084261d194c8408a906ed2421087936524107aa183b4c10de1e4d949041ea860ed3043789716543027c4b8b2a1813e25c5950c09f12e2ca8604f6987543210a34c3aa190851a61d50c8428d30ea864214,
      0x32190876541990c02a3b4c40ca065d915c92e4d0a26193298176054810c4abb1a0665e0994500f2f040a26c9393925180746818138c2cb26661cd9508072b0e2d28605b7982615430c90c4abb1a065580d085e63af040a26c939,
      0x32198076541990c2823b4c40ca245d915c92e50ca26193298716054810c4bab1a0665e0958500f2f0402a6c939392581074681813c0acb26661cd5908072b0e32c8605b7982165430c90c4bab1a065580c905e63af0402a6c939,
      0x2109876543110cc3b2a182484210dda554430ea8c721721987650434994c3b28a03c24d5d90862e730aec8403029148706354b89b2a4148500e61d89452e30a8ec720587136548092a194c3b28a03c2515d8c8630730aec84030,
      0x384217965749a93b42085e614dd8508227302ec8a04f984376251024389aa0314c5624dd8900605120ec8a6399820764531cca293b41886061cd5018a626b04ed28210853276941084389aa0314c55249da0c4305120ec8a639,
      0x2189047365539b042ca10d2618dd4508267302ec8a04f038429716574b90428b1a640a2455cd1b25120ec8a6392879150436b89b92b424860e1c6589411e6b04ed282104723980615ccb90428b1a649e4618d41365120ec8a639,
      0x2189407365539b02c4a10d2618d5c508267302ec8a04f03849271657193a42b0c8640a2545cd1b25120ec8a6392879510436b89b932c24860e1c5a49411e6b04ed282104723890615c993a42b0c8649e45a0d41365120ec8a639,
      0x8970652413314c03b2298a40e09da545107302ec8a04f2189437065518c4aa383144a1e550c41ae5120ec8a639038276159440933aa1cc050e609d8541066b04ed282109813652704998c4aa383144624dd89015e5120ec8a639,
      0x329810765419934082a3cce6149d850c2526a2ed08417984376251024389aa0314c5624dd8900609120ca462f539852107468184390acb2666105948c1eb28a2ed06418853276941084389aa0314c55249da0c4309120ca462f5,
      0x2198076543110c24bb29824856011ce598e6c50b28034329817605419942cbb0a040c56011ca5a2f040a26c93929841706354813acb1c20dde188d45026826f2ad08418318726905479942cbb0a040c19c9606538f040a26c939,
      0x2198706543110c23cb29824856101ce598e6c4b128034329871605419942bcb0a040c56101ca5a2f0402a6c93929847106354813ab49c20dde1894c5026826f2cb08418318762905479942bcb0a040c19d4a06538f0402a6c939,
      0x9087654321090cc3b2a180a25c994500cc5308ec6a02921987650431194c3b28a00ca611d8c4152730aec84030897265041330143b29ca0a00e25d89451024d0a872e1402876531494194c3b28a00c4da5509c228730aec84030,
      0x352910847688bc12a31c85e54c1d92086e7124eca820f3804219576cc228bb1c81621145d8e483070a0ec9243081795460328c0bcaa301945261d94c842a930eca6421581795460328c0bcaa301945261d94c842a930eca64215,
      0x25190483765bb18c2a49051d8c615240a87124eca820f2509143876b8398a32cc1601cc51964a3070a0ec9243038209716548493a42b09865ca25458d0325302eca861938209716548493a42b09865ca25458d0325302eca8619,
      0x25194083765bb18ac249051d8c561240a87124eca820f2509413876b8398b22cc1601cc59164a3070a0ec92430382079165481b90428b4a65ca24558d0325302eca8619382079165481b90428b4a65ca24558d0325302eca8619,
      0x291087654311448bb2a1824a245d9500d27124eca820f082176935440b1baa41485058dd520826870a0ec92430392187065419c092a03b4c4e249d8541205302eca8619392187065419c092a03b4c4e249d8541205302eca8619,
      0x39281076541cac13b2081ca5609d904c252b02ec80651389721605484a43b2990856521d94c806a30f2a8c0651948376521024a41bb290811660dd908060b306ec840308350764921841a83b2490c12145d8e40b090a2ec72058,
      0x29180765431128c021bb4b0946010de5992d02ea8065328971650434bb449aa09051da24d5040a830f28ca064f39281706541841b948b2a38d460109e5a2104e2a6c9393815240976883941a8a34e5c50941a60fa30eb2c8605b,
      0x29187065431128c201bb4b0946100de5992d02ae8065328976150434bb44a9a09051da254d040a830f2c8a064f39287106541841bc90b2a38d461009e5a2104ea26c939381542097688394298a34e5c50815a60fa30ead28605b,
      0x98076543210c3cb2a19081a1e5950c804c106eca9242887965430213041bb2a148a020dd9508650730eca8420329187605431140aa183b4b0a25d94500d2f30ca8642142815430976648c32a39814de61950c04a8330eca8604f,
      0x24891073655043921b2c8a421c90d946527304eca8203098432716571420b29cb854a10594e41ea70a0ec9243035891024768924032c9b8d461cd5018a626b04ed282109420653817b4201b2938cf01e0d9490678530eca86216,
      0x8379026154384391b2a48a021c8d9506507304eca82032489137065512bcc230985c95e611840ee70a0ec924302589041376582b91b4a40dce1c6589411e6b04ed282100469132758acb01aa0b94749e4618d4136530eca86216,
      0x83792061543843931aa48a021c98d506507304eca82032489317065512bca430985c95e521840ee70a0ec924302589401376582b931ca40dce1c5a49411e6b04ed282100469312758acb01a28b94749e45a0d4136530eca86216,
      0x9870654321094c0bb2a1808a605d9500c47304eca82038379216054392c4a1b830ac96250dc059670a0ec92430298176054311240bb49a824e609d8541066b04ed282102841760935511a8bb44a05c624dd89015e530eca86216,
      0x298710654314b28c3a1813659461d0c81a10f286ca429398721605419b2c08213cccd960410a5e630f2a8c065139872106541844b990b2a38d96040925e6490ecb26035358721906481cc390a83265c08d961247848f2cb0063c,
      0x98760543210c3b14aa1881a1d8a550c04c10f26ca842829871650431143a4b289824a1d259440d230f28ca064f29871605431142389832ca8a1d258540d20af06d2843724871690534843acb1920dc95d21a440f030eb2c8605b,
      0x98765043210c3b12ca1881a1d89650c04c10f2c6a842829876150431143a34a89824a1d1a5440d230f2c8a064f29876105431142398832ca8a1d1a4540d20af0c72843724876190534843ab49920dc95d1a2440f030ead28605b,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca8420398765403210c13b2a489818a61d94500c4490ecb262098276549031304c3b29920a0921d96404d2330eca8604f],
    ![
      0x7586941230dbac34a09186dd61a5048c36eb0d282461b4650123798ea328091bcc75194048de63a8ca0246f31d7986543210c3cc32a190861e61950c8430f30ca8642187986543210c3cc32a190861e61950c8430f30ca864218,
      0x392108574681c90842ba34191625c08c6cc8b12e046367968521430cbcb4290a1865a1480c5d278d0a4062e93c6485923701b3242c91b80d9ce618945036e730c4a281b7968521430cbcb4290a1865a1480c5d278d0a4062e93c,
      0x3291805764832a43c8109d8ca46015d920ca90f2042767698251403cb2c1180bca71da6094500f2cb04602f29c6845293710b3c9c1328826da114a4dc42cf2704ca209b7698251403cb2c1180bca71da6094500f2cb04602f29c,
      0x3210987654188194c3b2a3c4c0a25d915e024712eca9b3219876054832c2390c81d9a1509c64c2cf306420ca9b310287946578811c3cab26c480de2551b730eca86421e3219876054832c2390c81d9a1509c64c2cf306420ca9b,
      0x2987103654c18cbc12a306ce45ca1501b632eca69041e3127896054d90a329cbc0599148c4225ecf306420ca9b3987210654d923298844bd989054e5e02ce24712c0a9b3127896054d90a329cbc0599148c4225ecf306420ca9b,
      0x2918074635480934a41abd4e4a05d1815e32704eac09b31289760547994c3aa0b0419148c4225ecf306420ca9b0397251684bc8aa394031f4e25c94185204c90f20a27631289760547994c3aa0b0419148c4225ecf306420ca9b,
      0x21987046534994c38a3283c0859260dd6a2730e4ac81b3218796045790a329cbc058e4a15d041a0f306420ca9b0937521648b9cc3a90320c254509e00dba48d12e0a6363218796045790a329cbc058e4a15d041a0f306420ca9b,
      0x2109876543110cc3a1b2824a4611cd8152530ea86c21832198760541994c3aa0b040e4a15d041a0f306420ca9b2104879365510c2b9ca305ca054de501ae4b0f282c61b32198760541994c3aa0b040e4a15d041a0f306420ca9b,
      0x398201574683c942b081a64e608055d1a0f250ac206998426953701b10cc3ab021e6109a54dc06c4330eac0879893756420183c821b290c6224dd5908060f2086ca4318893756420183c821b290c6224dd5908060f2086ca4318,
      0x29810746354b8b1c2a148500de49a1452e30ea6c920587163854092a1944bb28a03c25d0d948630730eac84030398217064579c31028ba4f0e1e4985412052f0ac286194029786351c91cc3b28a06e4861d5810f2490d2a6e036,
      0x329180765419944b8b2a040ca4601d95066512e2ca8103281504976890cc3ab021e4ca054125da24330eac0879398251074683c9c1328826ce609441d1a0f2704ca209b8426359701b00caba31c1761098d65c06c032ae8c705d,
      0x2190876543110c4bb2a182485020dda55442b0e8c7217218976504349944bb28a03c25cd590862e730eac840302981470635494bc2b0a18600de6189452e4af12c6821b0142659783a91cc3b28a06e441591ce0ba490d2a6e036,
      0x2987014635498c3c932283c0d5ca6105ae24f126ca81b0146925783a992c3cb020c25580c49e13a4f30c8a063639871206457923298844bd8e15ca4501a0e24712c0a9b4028796351cbc810c2a1b64de6094501b2d126240e8bc,
      0x8976052413301439b2ca0a00e1c9a5451024ca6912e1402873651494194c3b28a00c4d94925c228730eac840300387261594409329a3cc050e61c98541066b0f2c482109316857240989cc3b21283ce1d450249a2490d2a6e036,
      0x21987065431194c38b2a00c8611c1964d42712e4ca80f21487960354992c3cb020c0261d4d085ae4f30c8a0636298741063549cc3a90320c00d5e24905ae48d12e0a6367126538094a3c810c2a1b64625d14c81b0d126240e8bc,
      0x9087654321090cc3b2a180a25d894500cc530e8c6a02921987650431194c3b28a00ca61d18c4152730eac840308976250413314c3a30298a40e1e5894510730e8c2a04f0298763154409cc3b21283c4e1a549c128490d2a6e036,
      0x389210576481c49082bb241ca6194410f2e530ca208798246593710b41232c9b8858a4615d80d325230aec06998397654210841cbb2a10841c6158d0a430e30ac6852188397654210841cbb2a10841c6158d0a430e30ac685218,
      0x392108765419c90843b2a0ce0a45d9412070522eca090382105497689c1082a4bb44a4615d80d325230aec0699389215076481c490a83b241ce618945036e730c4a281b8246539710b412329cb885824551d8ca3a122a8ec651d,
      0x28917046534839cb142a0ddd84d61082682f0ac6924187613584029a0bc2b1a14860e0a5d94411e712eca84210389271065479c3cb10aa040da09405e5384f30ca280794209876315cc90c2bb01a64a4e1d944136508cb26e216,
      0x2910876543112081c3b2ca8a065d9500d20f26ca904372819765043483c9b2a140dce0a5d94411e712eca8421028917406534839cb412a0dc9e6194500f06f30ca4821b0412659738ac80aa3399474a4e1d944136508cb26e216,
      0x28971046534829bc94230dce05ca59015e2e5072ca09b0416295738acb280993a474d4a25d8052052f08ca0276389721065479ac3c90a304189054e5e02ce24712c0a9b4208976315c9cbc290a3065c24a05518f2d306420ea9c,
      0x29180765431140a03b29ca8e4a05d9410630724eca08f24189760534844b9aa130dcd4a25d8052052f08ca027628971406534829bcc1230dce25c94185204c90f20a2767216358049a0cc3aa193061c24a05518f2d306420ea9c,
      0x87965024313041bb14aa0a0209d8d645102c6a8530e14082763519440b1aa14bc050e4a1d944106712eca84210083762154941cc3b10aa00c58950de422870aed248030913658720499c3aa084b14464e1d90815e508cb26e216,
      0x98076543210c3cb290a1818a461d9500c4512ec86a20929187650431144bb218a824e4a1d944106712eca8421087965204313041bb492a0a0a25d90144d2712ec82a40f092876315440c1b2c93a05064e1d90815e508cb26e216,
      0x398210765419c288123b4c4d604811e5a26ca0248f31d0873219465703c109acb26421c8c5651b22b0f28c461b943876521024182a3b10cc200d5d18a460e2068ac5318943876521024182a3b10cc200d5d18a460e2068ac5318,
      0x298107654311428821bb4b0a1e459500d2f2d06a842142851043976648b43aa1814de5a0d5004a8330e8ca604f398217065419c288213b4c4e1e4985412052f0ac286190873291465703c10a9cb2664861d5810f2492f0ca0279,
      0x29817065431143cb0aa1824960500de598ed30a684034258140397663b4c29a010d258615d0c826312ec8a640f398271065419c3cb10aa040d605009e5a24f30ca2807908739214657490c2bb01a6421c944e51b2528ed0a0639,
      0x98706543210c3b4aa19081a1da550c804c10e6ca92428876954302130439b2a148a021cd9508650730eca8420329817605431143cb28a1824a1e594500d270f2ca4820f2871430965513b42a0c985c9da150640ee6a90ed20430,
      0x298710654311243c8b1a824a11c658c15248af12c62182874103965511bac0a4b05c9cd461241ae2b0f28c461b398721065419ac3c90a3040e15ca4501a0e24712c0a9b087932146571cbc290a3064de6094501b2130eca8643d,
      0x98760543210c13b4aa09818a61c59500c4490f2ca62098276954031304c39b2920a0921e59404d2330e8ca604f298716054311243cb09a824e61c98541066b0f2c4821028751409366394b429820d0e1d450249a2492f0ca0279,
      0x9876504321094c3b0aa180a1c9965040cc508ed2a6029872659401331423b4a818a4225d8d48510312ec8a640f298761054311cc3b10aa00ca11da44c15270aed248030287541096361c3aa084b145e49960c0528528ed0a0639,
      0x98765432104c3b2a19080661d950c8042530eca862029876543021094c3b2a09808a61d95040c4730eca842039876540321094c3b28a1808a61d94500c4730eca4820382176590433121c3b4828a490e1da405526a90ed20430]]
  let code (k : Fin 16) (m : Fin (2^9)) :=
    (blocks k (Fin.ofNat 32 (m.val/16))) >>> (45*(m.val%16))
  let choice (k m) := Fin.ofNat 31 ((code k m)%32)
  let lab (k m) (i : Fin 10) := Fin.ofNat 10 (((code k m) >>> (5+4*i.val))%16)
  have ok : ∀ k m,∀ i j : Fin 10,
      ((decide (i=j) || decide (lab k m i≠lab k m j)) &&
       (!ext k m i.val j.val || next (choice k m) (lab k m i).val (lab k m j).val))=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  have inj : Function.Injective (lab k m) := by
    intro i j eq
    have ck := ok k m i j
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
    exact ck.1.resolve_right (fun bad => bad eq)
  have hom (i j : Fin 10) (edge : ext k m i.val j.val=true) :
      next (choice k m) (lab k m i).val (lab k m j).val=true := by
    have ck := ok k m i j
    simp only [Bool.and_eq_true] at ck
    simpa only [edge,Bool.not_true,Bool.false_or] using ck.2
  have bj : Function.Bijective (lab k m) := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let e := Equiv.ofBijective (lab k m) bj
  refine ⟨choice k m,e,fun i j h => ?_⟩
  calc
    next (choice k m) (e i).val (e j).val = next (choice k m) (lab k m i).val (lab k m j).val := rfl
    _ = true := hom i j h

/-- Every triangle-free graph of order ten embeds as a spanning subgraph of a listed representative. -/
lemma cover_ten :
  let adj (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  ∀ G : SimpleGraph (Fin 10),G.CliqueFree 3 →
    ∃ k : Fin 31,∃ f : Equiv.Perm (Fin 10),∀ i j,G.Adj i j → adj k (f i).val (f j).val=true := by
  intro adj
  let g1 (k : Fin 1) (i j : ℕ) := (0x0 : ℕ).testBit (100*k.val+10*i+j)
  let g2 (k : Fin 1) (i j : ℕ) := (0x402 : ℕ).testBit (100*k.val+10*i+j)
  let g3 (k : Fin 1) (i j : ℕ) := (0x100406 : ℕ).testBit (100*k.val+10*i+j)
  let g4 (k : Fin 2) (i j : ℕ) := (0x180902406000000000000000004010040e : ℕ).testBit (100*k.val+10*i+j)
  let g5 (k : Fin 3) (i j : ℕ) := (0x3018090601400000000000000e044110440e000000000000001004010041e : ℕ).testBit (100*k.val+10*i+j)
  let g6 (k : Fin 4) (i j : ℕ) := (0xc0e044110c02c000000000001c0701c380e038000000000007821084210841e000000000000401004010043e : ℕ).testBit (100*k.val+10*i+j)
  let g7 (k : Fin 6) (i j : ℕ) := (0x901c07118380e0700000000007078210846018058000000000307821084211805c000000000701c0701c781e078000000003e10441104411043e000000000100401004010047e : ℕ).testBit (100*k.val+10*i+j)
  let g8 (k : Fin 10) (i j : ℕ) := (0xa8072502321468340580000006c0701c8421078380e0000000640701c86218781e0e0000000240701c07218781e0f00000001c3e10441104c0300b80000000c3e1044110441300bc0000003c0f03c0f3c0f03c0f00000001c0701c0701cf83e0f8000001f88120481204812047e00000004010040100401004fe : ℕ).testBit (100*k.val+10*i+j)
  let g9 (k : Fin 16) (i j : ℕ) := (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i+j)
  let g10 (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  have h1 : ∀ G : SimpleGraph (Fin 1),G.CliqueFree 3 →
    ∃ k : Fin 1,∃ f : Equiv.Perm (Fin 1),∀ i j,G.Adj i j → g1 k (f i).val (f j).val=true := by
    intro G _
    exact ⟨0,Equiv.refl _,fun i j h => False.elim (h.ne (Subsingleton.elim i j))⟩
  have h2 := grow_catalog g1 g2 h1 extensions_1
  have h3 := grow_catalog g2 g3 h2 extensions_2
  have h4 := grow_catalog g3 g4 h3 extensions_3
  have h5 := grow_catalog g4 g5 h4 extensions_4
  have h6 := grow_catalog g5 g6 h5 extensions_5
  have h7 := grow_catalog g6 g7 h6 extensions_6
  have h8 := grow_catalog g7 g8 h7 extensions_7
  have h9 := grow_catalog g8 g9 h8 extensions_8
  have h10 := grow_catalog g9 g10 h9 extensions_9
  exact h10

private lemma grow_last {n a : ℕ} (base : Fin a → ℕ → ℕ → Bool)
    (old : ∀ G : SimpleGraph (Fin n),G.CliqueFree 3 →
    ∃ k : Fin a,∃ f : Equiv.Perm (Fin n),∀ i j,G.Adj i j → base k (f i).val (f j).val=true) :
  let ext (k) (m : Fin (2^n)) (i j : ℕ) :=
    if i=n then decide (j<n) && m.val.testBit j else if j=n then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ G : SimpleGraph (Fin (n+1)),G.CliqueFree 3 →
    ∃ k m,∃ f : Equiv.Perm (Fin (n+1)),∀ i j,G.Adj i j → ext k m (f i).val (f j).val=true := by
  intro ext G tri
  let R := G.comap (Fin.castSucc : Fin n → Fin (n+1))
  have clean : R.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj i.castSucc j.castSucc from ij,show G.Adj i.castSucc k.castSucc from ik,
       show G.Adj j.castSucc k.castSucc from jk⟩)
  obtain ⟨k,f,hf⟩ := old R clean
  let last := Fin.last n
  obtain ⟨m,hm⟩ := pack_bits (fun i : Fin n => decide (G.Adj (f.symm i).castSucc last))
  have bit (i : Fin n) : m.val.testBit (f i).val = decide (G.Adj i.castSucc last) := by
    simpa only [Equiv.symm_apply_apply] using hm (f i)
  let up (e : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases last (fun i => (e i).castSucc)
  have cancel (e : Equiv.Perm (Fin n)) (i : Fin (n+1)) : up e.symm (up e i)=i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [up,last]
  let e : Equiv.Perm (Fin (n+1)) := ⟨up f,up f.symm,cancel f,fun i => by simpa only [Equiv.symm_symm] using cancel f.symm i⟩
  refine ⟨k,m,e,?_⟩
  intro i j edge
  change ext k m (up f i).val (up f j).val=true
  revert edge
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      intro adj
      simpa [up,last,ext,bit,(f j).isLt] using (show G.Adj j.castSucc (Fin.last n) from adj.symm)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      intro adj
      simpa [up,last,ext,bit,ne_of_lt (f i).isLt] using adj
    | cast j =>
      intro adj
      have sep : ¬ (G.Adj i.castSucc last ∧ G.Adj j.castSucc last) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨adj,h.1,h.2⟩)
      have elem := hf i j (show R.Adj i j from adj)
      by_cases hi : G.Adj i.castSucc last
      · have hj : ¬G.Adj j.castSucc last := fun h => sep ⟨hi,h⟩
        simp [up,ext,ne_of_lt (f i).isLt,ne_of_lt (f j).isLt,bit,elem,hj]
      · simp [up,ext,ne_of_lt (f i).isLt,ne_of_lt (f j).isLt,bit,elem,hi]

/-- Delete one vertex and record its neighborhood in a representative of order ten. -/
lemma cover_extensions (G : SimpleGraph (Fin 11)) (tri : G.CliqueFree 3) :
  let base (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  let adj (k : Fin 31) (m : Fin 1024) (i j : ℕ) :=
    if i=10 then decide (j<10) && m.val.testBit j else if j=10 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∃ k m,∃ e : Equiv.Perm (Fin 11),∀ i j,G.Adj i j → adj k m (e i).val (e j).val=true := by
  intro base adj
  exact grow_last base cover_ten G tri

/-- Label the eleven distinct open neighborhoods and embed their quotient. -/
lemma project_extensions (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    (size : (univ.image (fun i => G.neighborFinset i)).card=11) :
  let base (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  let adj (k : Fin 31) (m : Fin 1024) (i j : ℕ) :=
    if i=10 then decide (j<10) && m.val.testBit j else if j=10 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∃ k m,∃ f : Fin 22 → Fin 11,Function.Surjective f ∧
    (∀ i j,G.neighborFinset i=G.neighborFinset j → f i=f j) ∧
    (∀ i j,G.Adj i j → adj k m (f i).val (f j).val=true) := by
  intro base adj
  let S := univ.image (fun i => G.neighborFinset i)
  let e : S ≃ Fin 11 := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans size)
  let q (i : Fin 22) := e ⟨G.neighborFinset i,mem_image_of_mem _ (mem_univ i)⟩
  have onto : Function.Surjective q := by
    intro a
    obtain ⟨v,_,hv⟩ := mem_image.mp (e.symm a).property
    refine ⟨v,?_⟩
    change e _=a
    rw [←e.apply_symm_apply a]
    exact congrArg e (Subtype.ext hv)
  let g := Function.invFun q
  have same (i) : G.neighborFinset (g (q i))=G.neighborFinset i :=
    congrArg Subtype.val (e.injective (show q (g (q i))=q i from Function.apply_invFun_apply))
  have rep (i j) : G.Adj (g (q i)) j ↔ G.Adj i j := by
    simpa only [G.mem_neighborFinset] using
      (show j∈G.neighborFinset (g (q i)) ↔ j∈G.neighborFinset i by rw [same])
  let Q := G.comap g
  have clean : Q.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj (g i) (g j) from ij,show G.Adj (g i) (g k) from ik,show G.Adj (g j) (g k) from jk⟩)
  obtain ⟨k,m,h,hom⟩ := cover_extensions Q clean
  refine ⟨k,m,h ∘ q,h.surjective.comp onto,fun i j eq => congrArg h (congrArg e (Subtype.ext eq)),?_⟩
  intro i j edge
  exact hom _ _ (show Q.Adj (q i) (q j) from (rep i _).2 ((rep j i).2 edge.symm).symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Extending a triangle-free representative preserves triangle-freeness after removing
the old edges between neighbors of the new vertex. -/
lemma extension_rules :
  let base (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  let adj (k : Fin 31) (m : Fin 1024) (i j : ℕ) :=
    if i=10 then decide (j<10) && m.val.testBit j else if j=10 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  ∀ k m,
    (∀ i j : Fin 11,adj k m i.val j.val=adj k m j.val i.val) ∧
    (∀ i : Fin 11,adj k m i.val i.val=false) ∧
    (∀ a b c : Fin 11,adj k m a.val b.val=true → adj k m a.val c.val=true → adj k m b.val c.val=false) := by
  intro base adj
  have sym : ∀ k,∀ i j : Fin 10,base k i.val j.val=base k j.val i.val := by decide +kernel
  have diag : ∀ k,∀ i : Fin 10,base k i.val i.val=false := by decide +kernel
  have tri : ∀ k,∀ i j h : Fin 10,base k i.val j.val=true →
      base k i.val h.val=true → base k j.val h.val=false := by decide +kernel
  intro k m
  let r (i j : Fin 11) := adj k m i.val j.val
  have last : r (Fin.last 10) (Fin.last 10)=false := rfl
  have left (i : Fin 10) : r (Fin.last 10) i.castSucc=m.val.testBit i.val := by
    simp [r,adj,i.isLt]
  have right (i : Fin 10) : r i.castSucc (Fin.last 10)=m.val.testBit i.val := by
    simp [r,adj,ne_of_lt i.isLt]
  have both (i j : Fin 10) : r i.castSucc j.castSucc=
      (base k i.val j.val && !(m.val.testBit i.val && m.val.testBit j.val)) := by
    simp [r,adj,ne_of_lt i.isLt,ne_of_lt j.isLt]
  refine ⟨?_,?_,?_⟩
  · intro i j
    change r i j=r j i
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · rfl
    · rw [left,right]
    · rw [right,left]
    · rw [both,both,sym k a b,Bool.and_comm (m.val.testBit a.val)]
  · intro i
    change r i i=false
    refine Fin.lastCases last (fun a => ?_) i
    simp [both,diag k a]
  · intro a b c
    change r a b=true → r a c=true → r b c=false
    refine Fin.lastCases ?_ (fun i => ?_) a <;>
      refine Fin.lastCases ?_ (fun j => ?_) b <;>
      refine Fin.lastCases ?_ (fun l => ?_) c <;>
      simp only [last,left,right,both,Bool.false_eq_true, false_implies,Bool.and_eq_true,Bool.not_eq_true']
    all_goals grind
private lemma common_neighbor (G : SimpleGraph (Fin 22))
    (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    {i j : Fin 22} (ij : i≠j) (absent : ¬G.Adj i j) : ∃ v,G.Adj i v ∧ G.Adj j v := by
  obtain ⟨s,hi,hj,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ij absent
  have one : s.card=1 := by have h := ci.2; rw [card_insert_of_notMem hi] at h; omega
  obtain ⟨v,rfl⟩ := card_eq_one.mp one
  have ni : i≠v := by simpa using hi
  have nj : j≠v := by simpa using hj
  exact ⟨v,ci.1 (by simp) (by simp) ni,cj.1 (by simp) (by simp) nj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Every one-vertex extension of the order-ten list either has twin rows,
has a missing pair without a common neighbor, or is one of four explicit graphs. -/
lemma inspect_extension :
  let base (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  let adj (k : Fin 31) (m : Fin 1024) (i j : ℕ) :=
    if i=10 then decide (j<10) && m.val.testBit j else if j=10 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  let model (t : Fin 4) (i j : Fin 11) := (0x1e05a14a50ac0d80680a812823041f03c0b42d0a52a4a85c0740d415420781e0521144d1164c2d0350660b2103c0e02a08c22482a03681a82c847081e : ℕ).testBit (121*t.val+11*i.val+j.val)
  ∀ k m,
    (∃ a b : Fin 11,a≠b ∧ ∀ j : Fin 11,adj k m a.val j.val=adj k m b.val j.val) ∨
    (∃ a b : Fin 11,a≠b ∧ adj k m a.val b.val=false ∧
      ∀ j : Fin 11,(adj k m a.val j.val && adj k m b.val j.val)=false) ∨
    (∃ t,∃ e : Equiv.Perm (Fin 11),∀ i j,adj k m i.val j.val=model t (e i) (e j)) := by
  intro base adj model
  let table : Fin 31 → Fin 16 → ℕ := ![![0xa0a13130b0b0a0a0a0a0b0b13130a0a,0xa13130b0b0a0a0a0a0b0b13130a0a,0xa010000010a00000a010000010a00,0x13131313141414141b1b1b1b13131313,0x131313131b1b1b1b1414141413131313,0x1313131b1b1b1b1414141413131313,0xa1313130b1414140a1b1b1b13131313,0xa1313130b1b1b1b0a14141413131313,0x1301130b1b1b1b0a14141413131313,0xa0a222222220a0a0a0a1b1b1b1b0a0a,0xa0a1b1b1b1b0a0a0a0a1c1c1c1c0a0a,0xa0a1c1c1c1c0a0a0a0a1b1b1b1b0a0a,0xa0a1b1b1b1b0a0a0a0a222222220a0a,0xa011b001b0a0a0a0a222222220a0a,0xa0a13220b220a0a0a0a1b1b1b1b0a0a,0xa0a131b0b1b0a0a0a0a141c0c1c0a0a],![0xa0a131c0b1c0a0a0a0a1b1b1b1b0a0a,0xa0a131b0b1b0a0a0a0a14220c220a0a,0xa011b001b0a0a0a0a14220c220a0a,0xa0113000b0a0a000a010b00130a0a,0xa0a222222220a0a0a0a222222220a0a,0xa0a282828280a0a0a0a282828280a0a,0xa0a232323230a0a0a0a232323230a0a,0xa012200220a0a0a0a222222220a0a,0xa012800280a0a0a0a282828280a0a,0xa012300230a0a0a0a232323230a0a,0xa0a282828280a0a0a0a1b1b1b1b0a0a,0xa0a1b1b1b1b0a0a0a0a282828280a0a,0xa0a2d2d2d2d0a0a0a0a1b1b1b1b0a0a,0xa0a1b1b1b1b0a0a0a0a2d2d2d2d0a0a,0xa0a292929290a0a0a0a1b1b1b1b0a0a,0xa0a1b1b1b1b0a0a0a0a292929290a0a],![0xa011b001b0a0a0a0a282828280a0a,0xa0a1c2d1c2d0a0a0a0a1b1b1b1b0a0a,0xa011b001b0a0a0a0a222d222d0a0a,0xa0a1d291d290a0a0a0a1b1b1b1b0a0a,0xa011b001b0a0a0a0a232923290a0a,0xa0a1c281c280a0a0a0a1b1b1b1b0a0a,0xa011b001b0a0a0a0a222822280a0a,0xa0a1c291c290a0a0a0a1b1b1b1b0a0a,0xa011b001b0a0a0a0a222922290a0a,0xa0a1d2d1d2d0a0a0a0a1b1b1b1b0a0a,0xa011b001b0a0a0a0a232d232d0a0a,0x28280000282800001b1b00001b1b00,0x1b1b00001b1b000028280000282800,0x2d2d00002d2d00001b1b00001b1b00,0x1b1b00001b1b00002d2d00002d2d00,0x29290000292900001b1b00001b1b00],![0x1b1b00001b1b000029290000292900,0xb020000282800001b1b00001b1b00,0xb0200001b1b00000c030000282800,0xa0100001b1b000028280000282800,0xa0100001b1b00002d2d00002d2d00,0xa0100001b1b000029290000292900,0xa0100001b1b00000c030000282800,0x22220000222200001b1b00001b1b00,0x1b1b00001b1b00001c1c00001c1c00,0x1c1c00001c1c00001b1b00001b1b00,0x1b1b00001b1b000022220000222200,0xb020000222200001b1b00001b1b00,0xb0200001b1b00000c0300001c1c00,0xb0200001c1c00001b1b00001b1b00,0xb0200001b1b00000c030000222200,0xa0100001b1b000022220000222200],![0xa0100001b1b00000c030000222200,0x131300002828000028280000131300,0x131300002d2d00002d2d0000131300,0x131300002929000029290000131300,0xa0100000b0200000a010000131300,0x131300002222000022220000131300,0x131300003131000031310000131300,0x131300002e2e00002e2e0000131300,0x131300002323000023230000131300,0x22222222222222222222222222222222,0x28282828282828282828282828282828,0x23232323232323232323232323232323,0x1220122222222220122012222222222,0x14282828282828282828282828282828,0x15232323232323232323232323232323,0x14222222222222222222222222222222],![0x14232323232323232323232323232323,0x15282828282828282828282828282828,0xb222222222222222222222222222222,0x1220122032222220122012222222222,0x222222002222222222222222222222,0x282828002828282828282828282828,0x232323002323232323232323232323,0x1b2828002828282828282828282828,0x1c2323002323232323232323232323,0x1b2222002222222222222222222222,0x1b2323002323232323232323232323,0x1c2828002828282828282828282828,0xa0122002222220122012222222222,0x220222002222222222222222222222,0x221322002222222222222222222222,0x1b1328002828282828282828282828],![0x1c1323002323232323232323232323,0x1b1322002222222222222222222222,0x1b1323002323232323232323232323,0x1c1328002828282828282828282828,0xa012200222222012201220c222222,0x28282828282828281b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b2828282828282828,0x546e5467545e545e1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b536f536753585358,0x53705363535e535e1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b5471546354585458,0x4d4d4d4d4c4c4c4c1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b4d4d4d4d4c4c4c4c,0x4c4c4c4c4d4d4d4d1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b4c4c4c4c4d4d4d4d,0x128012828282828011b011b1b1b1b1b],![0x11b011b1b1b1b1b0128012828282828,0x546841414141545e1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b5368414141415358,0x536841414141535e1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b5468414141415458,0xb282828282828281b1b1b1b1b1b1b1b,0xb1b1b1b1b1b1b1b0c28282828282828,0xf0f2a2a41414c4c1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b0f0f2a2a41414c4c,0xf0f2e2e41414d4d1b1b1b1b1b1b1b1b,0x1b1b1b1b1b1b1b1b0f0f2e2e41414d4d,0x1b1b1b001b1b1b2828282828282828,0x43434242434342421b1b1b1b1b1b1b1b,0x1b1b1b001b1b1b4242434342424343,0x1c1c4242434342421b1b1b1b1b1b1b1b,0x1b1b1b001b1b1b2222434342424343],![0x1d1d4242434342421b1b1b1b1b1b1b1b,0x1b1b1b001b1b1b2323434342424343,0x11c012828282828011b011b1b1b1b1b,0xa011b001b1b1b0122012828282828,0x1f1f41411f1f42421b1b1b1b1b1b1b1b,0x1b1b1b001b1b1b2525414125254343,0x1b021b001b1b1b0c28282828282828,0x1b131b001b1b1b2828282828282828,0x1c1c2a2a1f1f42421b1b1b1b1b1b1b1b,0x1b131b001b1b1b22222a2a25254343,0x1d1d2e2e1f1f42421b1b1b1b1b1b1b1b,0x1b131b001b1b1b23232e2e25254343,0x11c01280d282828011b011b1b1b1b1b,0xa011b001b1b1b012201280d282828,0xa0a597359720a0a0a0a585858580a0a,0xa0a3f773f760a0a0a0a3f753f740a0a],![0xa0a5a795a780a0a0a0a585858580a0a,0xa0a3f7d3f7c0a0a0a0a3f7b3f7a0a0a,0xa0a545454540a0a0a0a535353530a0a,0xa0a3f543f540a0a0a0a3f533f530a0a,0xa0a535353530a0a0a0a545454540a0a,0xa0a3f533f530a0a0a0a3f543f540a0a,0xa0a022802280a0a0a0a282828280a0a,0xa0a42424a4a0a0a0a0a4a4a42420a0a,0xa0a3f393f390a0a0a0a394a39420a0a,0xa0a14280c280a0a0a0a282828280a0a,0xa0a17170f0f0a0a0a0a4a4a42420a0a,0xa0a17170f0f0a0a0a0a394a39420a0a,0xa012800280a0a000a012800280a0a,0xa0a4b4b43430a0a0a0a4b4b43430a0a,0xa013f003f0a0a000a013f003f0a0a,0xa0113000b0a0a000a012800280a0a],![0xa0a424243430a0a0a0a4a4a42420a0a,0xa013900390a0a000a013f003f0a0a,0xa0117000f0a0a000a013f003f0a0a,0x2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d,0x4f4f4f4f656365635252525265635858,0x4f4f4f4f655e655e53535353655e5858,0x4f4f4f4f686368635252525268635858,0x4f4f4f4f685e685e53535353685e5858,0xc2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d,0xd2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d,0x2222222222222222222222222222222,0x1220122222222222222222222222222,0x12d012d2d2d2d2d2d2d2d2d2d2d2d2d,0x12501251d391d393952395239633963,0x12a012a1d391d3939533953395e395e,0x12501251e391e393952395239633963],![0x12a012a1e391e3939533953395e395e,0x12d012d1d2d1d2d2d2d2d2d2d2d2d2d,0x1130122222222222222222222222222,0xa0a2222222222220a0a222222222222,0x23234343232343432323434323234343,0x28284444282844442828444428284444,0x24244343242443432424434324244343,0x29294444292944442929444429294444,0xc232d2d23232d2d23232d2d23232d2d,0xd282d2d28282d2d28282d2d28282d2d,0xa0a1422222222220a0a222222222222,0x12d012d1b2d2d2d2d2d2d2d2d2d2d2d,0x12d012d1c2d2d2d2d2d2d2d2d2d2d2d,0xa0122002222220a0a222222222222,0x12301251b231d392323394323233943,0x128012a1c281d392828394428283944],![0x12401251b241e392424394324243943,0x129012a1c291e392929394429293944,0x10b0122222222222222222222222222,0x10b012d1b231d2d23232d2d23232d2d,0x10b012d1c281d2d28282d2d28282d2d,0xa0122002222220a0a032222222222,0x5555555565635e5e5454545458585858,0x47474f4f474765634747545447475858,0x3f503f503f663f5e3f543f543f583f58,0x3f473f4f3f473f6a3f473f543f473f58,0x5454545468635e5e5555555558585858,0x47474f4f474768634747555547475858,0x3f503f503f693f5e3f553f553f583f58,0x3f473f4f3f473f673f473f553f473f58,0x32d2d2d2d2d2d2d032d2d2d2d2d2d2d,0x1c2d1c2d1c2d1c2d2d2d2d2d2d2d2d2d],![0x12d012d1c2d1c2d2d2d2d2d2d2d2d2d,0x3a393a393a393a393954395439633963,0x12e013923392339233a233a233a233a,0x1c391c391c391c39395439543966396a,0x12e01391c391c39233a233a233a233a,0x3a393a393a393a393955395539633963,0x131013924392439243a243a243a243a,0x1c391c391c391c393955395539693967,0x13101391c391c39243a243a243a243a,0x10b012d232d232d232d232d232d232d,0x1c2d1c2d1c2d1c2d052d2d2d2d2d2d2d,0x10b012d1c2d1c2d032d232d232d232d,0x1b1b2d2d1b1b2d2d2d2d2d2d2d2d2d2d,0xa0a2d2d2d2d2d2d2d2d2d2d2d2d2d2d,0xa0a2d2d1b1b2d2d2d2d2d2d2d2d2d2d,0x44444242444442424242545442425e5e],![0x1b1b42421b1b4242424254544242656a,0xa0a2f3f2828423f2828443f2828443f,0xa0a2f3f1b1b423f2828443f2828443f,0x44444242444442424242555542425e5e,0x1b1b42421b1b42424242555542426867,0xa0a323f2929423f2929443f2929443f,0xa0a323f1b1b423f2929443f2929443f,0x1b1b2d2d1b1b2d2d0e2d2d2d2d2d2d2d,0xa0a022d28282d2d28282d2d28282d2d,0xa0a022d1b1b2d2d03282d2d28282d2d,0x11b012d1b1b2d2d2d2d2d2d2d2d2d2d,0xa0a1c2d1c2d1c2d2d2d2d2d2d2d2d2d,0xa012d001b1c2d002d2d2d002d2d2d,0x1d393a391d393a39394239543942396a,0x11b01391b1b2339233a233a233a233a,0xa0a1c391c281c392828393f2828393f],![0xa012a001b1c390028233a0028233a,0x1e393a391e393a393942395539423967,0x11b01391b1b2439243a243a243a243a,0xa0a1c391c291c392929393f2929393f,0xa012a001b1c390029243a0029243a,0x1d2d2d2d1d2d2d2d2d2d2d2d2d2d2d2d,0x10b012d1b1b232d0c0c232d232d232d,0xa0a022d1c281c2d0428042d28282d2d,0xa0113001b1c2d000c042d0028232d,0xa0a2d2d2d2d0a0a0a0a2d2d2d2d0a0a,0xa0a5f635f630a0a0a0a5f635f630a0a,0xa0a4f4f47470a0a0a0a4f4f47470a0a,0xa0a3f7f3f7e0a0a0a0a3f6c3f6c0a0a,0xa0a3f4f3f470a0a0a0a3f4f3f470a0a,0xa0a606360630a0a0a0a606360630a0a,0xa0a3f813f800a0a0a0a3f6c3f6c0a0a],![0xa0a152d0d2d0a0a0a0a152d0d2d0a0a,0xa0a13130b0b0a0a0a0a2d2d2d2d0a0a,0xa0a525252520a0a0a0a5f635f630a0a,0xa0a13130b0b0a0a0a0a47474f4f0a0a,0xa0a3a523a520a0a0a0a3a833a820a0a,0xa0a13130b0b0a0a0a0a3f3a3f3a0a0a,0xa0a525252520a0a0a0a606360630a0a,0xa0a3a523a520a0a0a0a3a853a840a0a,0xa0a13130b0b0a0a0a0a152d0d2d0a0a,0xa0a022d022d0a0a0a0a2d2d2d2d0a0a,0xa0a535353530a0a0a0a5f6c5f6c0a0a,0xa0a4c4c44440a0a0a0a4c4c44440a0a,0xa0a023f023f0a0a0a0a2f3f2f3f0a0a,0xa0a535353530a0a0a0a606c606c0a0a,0xa0a023f023f0a0a0a0a323f323f0a0a,0xa0a022d022d0a0a0a0a152d0d2d0a0a],![0xa0113000b0a0a000a012d002d0a0a,0xa0a525252520a0a0a0a5f875f860a0a,0xa0a13130b0b0a0a0a0a474744440a0a,0xa0a022a022a0a0a0a0a2f3f2f3f0a0a,0xa0113000b0a0a000a013a003a0a0a,0xa0a525252520a0a0a0a608960880a0a,0xa0a022a022a0a0a0a0a323f323f0a0a,0x131300003434000034340000131300,0x131300008d8c00008b8a0000131300,0x13130000919000008f8e0000131300,0x131300009594000093920000131300,0x131300009998000097960000131300,0x131300009d9c00009b9a0000131300,0x13130000a1a000009f9e0000131300,0x13130000a5a40000a3a20000131300,0x13130000a9a80000a7a60000131300],![0x5a5a5a5a5f5fab6c65aa63635e5e5e5e,0x4f4f4f4f565656564f4f4f4f656d6363,0x48485757484857574848666c48485e5e,0x48484f4f4848565648484f4f4848ac6a,0x5b5b5b5b6060ae6c68ad63635e5e5e5e,0x4f4f4f4f565656564f4f4f4f686d6363,0x48485757484857574848696c48485e5e,0x48484f4f4848565648484f4f4848af67,0xc0c2d2d2d2d2d2d2d2d2d2d2d2d2d2d,0x10b012d0b0b2d2d012d012d2d2d2d2d,0x3a433a5a3a433a6d3a433a633a433a63,0x10b012e0b0b433a013a013a233a433a,0x3a433a573a433a573a433ab03a433a6a,0x3a433a5b3a433a6d3a433a633a433a63,0x10b01310b0b433a013a013a243a433a,0x3a433a573a433a573a433ab13a433a67],![0x10b012d0b0b2d2d012d012d232d2d2d,0x42d2d2d042d2d2d2d2d2d2d2d2d2d2d,0x10b011b0b0b2d2d012d012d232d2d2d,0x131313002d2d2d002d2d2d002d2d2d,0x3b4c3b4c3b5f3b6c3b4c3b4c3b5e3b5e,0x3b4c3b4c3b563b563b4c3b4c3bb23b6a,0x131313002f483b003b283b003b483b,0x3b4c3b4c3b603b6c3b4c3b4c3b5e3b5e,0x3b4c3b4c3b563b563b4c3b4c3bb33b67,0x1313130032483b003b293b003b483b,0x32d032d2d2d2d2d2d2d2d2d2d2d2d2d,0x131313002d2d2d002d282d002d2d2d,0x131313001c2d2d002d282d002d2d2d,0xa0113000b022d000a012d002d2d2d,0x3a433a4c3a433ab43a433a4c3a433a6a,0x10b012e0b0b3b3a013a013a233a3b3a],![0x131313002f3a3b003b283b003b3a3b,0xa0113000b023a000a013a003a433a,0x3a433a4c3a433ab53a433a4c3a433a67,0x10b01310b0b3b3a013a013a243a3b3a,0x13131300323a3b003b293b003b3a3b,0x52d2d2d2d2d2d2d2d2d2d2d2d2d2d2d,0x10b01140b0b2d2d012d012d232d2d2d,0x131313000d2d2d002d282d002d2d2d,0x59405940514051406140674051405140,0x4f404f40564056404f404f4061406740,0x5a405a40514051406540634051405140,0x4f404f40564056404f404f4065406340,0x5939413941395939396139413941395e,0x1515413941394a39394a394139413967,0x5a39413941395a39396539413941395e,0x1616413941394a39394a394139413963],![0xc0c2828282828282828282828282828,0x10b01280b0b28280128012828282828,0x3a433a593a433a513a433a673a433a51,0x10b013a0b0b433a013a013a4f3a433a,0x3a433a5a3a433a513a433a633a433a51,0x4373739043737393937374139373767,0x10b01310b0b37390137013a2437373a,0x5373739053737393937374139373763,0x4282828042828282828282828282828,0x10b011b0b0b28280128012828282828,0x3c3b3c3b3c3b3c3b3c3b3c3b3c3b3c3b,0x3b3c3b3c3b3c3b3c3b3c3b3c3b3c3b3c,0x131313002828280028282800282828,0x3280328282828282828282828282828,0x293829383839383929382938383b383b,0x31503383839383929382938383b383b],![0x2d382d38383938392d382d38383c383c,0x3160338383938392d382d38383c383c,0x131313001c28280028282800282828,0x3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b,0x10b013a0b0b2a3a0122013a3c3a3c3a,0x3a3c3a3c3a3c3a3c3a3c3a3c3a3c3a3c,0x10b013a0b0b2e3a0123013a3b3a3b3a,0xa0113000b0228000a012800282828,0x10b01140b0b28280128012828282828,0x437293804373739293729383837373b,0x10b01140b0b2a39012201382437373a,0x5372d38053737392d372d383837373c,0x10b01140b0b2e39012301382437373a,0x131313000d28280028282800282828,0x33404940514049405840494051404940,0x5b40494051404940b640494051404940],![0x4f4049405f4049404f4049405e404940,0x4f404940564049404f40494035404940,0x48405f404840514048405e4048405140,0x48405740484051404840364048405140,0x48404f404840b74048404f4048405e40,0x48404f404840564048404f404840b840,0x5b39413941395b39395e39413941395e,0x33903390339033939b9394139413963,0x4f39413941394a39394a39413941395e,0x339033903390339394a394139413967,0x4839413941394239394239413941395e,0x3390339033903393942394139413963,0xd0d413941394239394239413941395e,0x30d0339033903393942394139413921,0x3b433b2c3b433b513b433b583b433b51,0x3b443b433b443b433b443b433b443b43],![0x13b013b433b443b013b013b433b443b,0x10b013b0b0b433b013b013b4f3b433b,0x3b433b5f3b433b513b433bba3b433b51,0x23233b4323233b4323233b4323233b43,0x10b013b0b0b433b0123013b2323433b,0x3b3737393b3737393937374139373767,0x3370339033703393937374139373743,0x1370139293737390137013b2937373b,0x10b01140b0b03390137013b2937373b,0x5373739053737393937374139373712,0x3230339032303392323374123233743,0x10d0139053737390137013b2937373b,0x10b01140b0b03390123013b2323373b,0x3c4b3c493c303c493c4b3c493c583c49,0x3c4d3c493c4b3c493c4d3c493c4b3c49,0x3c4b3c493c5f3c493c4b3c493cbb3c49],![0x222222223c4b3c49222222223c4b3c49,0x3c483c003c483c003c483c003c483c,0x131313003c483c003c483c003c483c,0x131313003c483c00222222003c483c,0x3c383c38383938393938393838413863,0x338033803390339393839383841384b,0x438043838393839393839383841381a,0x322032203390339222222223841384b,0x382d380039383900382d38003c383c,0x131313000c033900382d38003c383c,0xd04380039383900382d38003c383c,0x131313000c033900222222003c383c,0x3a433a4b3a433a273a433a4b3a433a58,0x3b3a3b3a3b3a3b3a3b3a3b3a3b3a3b3a,0x13b013b3a3b3a3b013b013b3a3b3a3b,0x10b01220b0b3c3a012201223c3a3c3a],![0x3c3a3c003c3a3c003c3a3c003c3a3c,0x13131300233b3a00233b3a00233b3a,0xa013b003b3a3b000a013b003b3a3b,0xa0113000b023a000a01220023433a,0x6373738383737393937373838373709,0x337033803370339243737383837373a,0x115011529373739013701382937373b,0x10b01140b0b0339012201222937373a,0xe2d38000e373900372d380037373c,0x131313000c033900232d380023373a,0xa0115000e3739000a01380037373b,0xa0113000b021b000a01220023373a,0x4e4049406d4049403040494051404940,0x46404e404640334046406c4046405140,0x3e4e3e493e353e493e6a3e493e513e49,0x3e463e4e3e463e673e463e363e463e51],![0x4e3737383837375e5437373838373758,0x46373738383737634637373838373758,0x3e3737383837375e3e37373838373758,0x3e373738383737bc3e37373838373758,0x3a393a393a393a393963394939513949,0x4839463948394639393a393a393a393a,0x3a393a393a393a3939bd394939513949,0x3e393e393e393e39393a393a393a393a,0x3a373738383737393937373838373763,0xb0b373838373739393737383837373a,0x5373738383737390537373838373709,0xb0b063806370639053737383837373a,0x444042404440424042405e4042405140,0x44404240444042404240be4042405140,0x3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e,0x4437373838373742423737383837375e],![0xe373738383737420e37373838373712,0x23702383837373e3f3737383837373e,0x21002381010373e0e3737383837373e,0x3a393a393a393a393942392139423951,0x1e391e3944394239393a393a393a393a,0x1f1f3a393a393a39393e393e393e393e,0x1f1e3900393f39003a393a003a393a,0x1d3737381d373739393737383837376d,0xb0b1e381d3737390e3737383837373a,0x21f02381d373739053737383837373e,0xb023800100639003737380037373a,0x4b404940bf4049404b40494058404940,0x46404840464048404640484046404840,0x3e3f3e3f3e3f3e3f3e3f3e3f3e3f3e3f,0x163737383837371a4b37373838373758,0x16373738383737484637373838373748],![0x163737383837373f3e3737383837373f,0x31919190337373f033737380337373f,0x3a393a393a393a39394b394939273949,0x2439463924394639393a393a393a393a,0x13901393a393a39393f393f393f393f,0x126013924393e392626393a393a393a,0x1637373838373739393737383837376c,0xb0b233824373739233723383837373a,0x137013838373739053737383837373f,0x10b011903370639032623380337373a,0x444042404440424042404b4042402c40,0xa0a4240444042404240484042404840,0x2a3e423e2a3e423e423e443e423e443e,0xa0a2b3e2a3e423e2b3e2b3e423e443e,0x1637373838373742423737383837376a,0xa0a3738383737420e37373838373748],![0x22802382a37373e282837383837373e,0xa0a02190310373e03282b380337373e,0x3a393a393a393a393942394b39423967,0xa0a1e3924394239393a393a393a393a,0x11f01392a393a39393e393e393e393e,0xa01290029292900262b3a003a393a,0x131313131d37373939373738383737c0,0xa0a13130c0c37390c0c23380c0c373a,0x113011304370439042804380437043e,0xa0113000c0429000c0438000c043a,0x0,0x0,0x0,0x0,0x0,0x0]]
  let index : Fin 31 → Fin 8 → ℕ := ![![0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8000000000000000],![0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8000000000000000],![0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402],![0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402],![0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402],![0x200c08030200c0803,0x200c08030200c0803,0x200c08030200c0803,0x280c08030200c0803,0x38180e06038180e06,0x38180e06038180e06,0x38180e06038180e06,0x40180e06038180e06],![0x602c14090602c1409,0x602c14090602c1409,0x602c14090602c1409,0x682c14090602c1409,0x88401e0e088401e0e,0x88401e0e088401e0e,0x88401e0e088401e0e,0x90401e0e088401e0e],![0x0,0x0,0x0,0x98000000000000000,0x0,0x0,0x0,0x98000000000000000],![0xa0542c140a0582a14,0xa0542c140a0582a14,0xa0542c140a0582a14,0xa0542c140a0582a14,0xb86032170b8643017,0xb86032170b8643017,0xb86032170b8643017,0xb86032170b8643017],![0xd8683e1e0e870361a,0xd8683a1c0f878361a,0xd8683e1e0e870361a,0xd8683a1c0f878361a,0x13094482311084401a,0x1309454291409c401a,0x13094482311084401a,0x1309454291409c401a],![0x160ac602f170b4582b,0x160ac5c2d180bc582b,0x160ac602f170b4582b,0x190c45c2d180bc582b,0x198ac6a2f1a0b4662b,0x198ac682d1a8bc662b,0x198ac6a2f1a0b4662b,0x1b0c4682d1a8bc662b],![0x602c14090602c1409,0x602c14090602c1409,0x602c14090602c1409,0x602c14090602c1409,0x682c14090682c1409,0x682c14090682c1409,0x682c14090682c1409,0x682c14090682c1409],![0x1d0e470371d0e47037,0x1d0e470371d0e47037,0x1d0e470371d0e47037,0x1f0f4783b1d0e47037,0x1f8e470371f8e47037,0x1f8e470371f8e47037,0x1f8e470371f8e47037,0x200f4783b1f8e47037],![0x1d0e470371d0e47037,0x1d0e470371d0e47037,0x1d0e470371d0e47037,0x1f0f4783b1f0f4783b,0x1f8e470371d0e47037,0x1f8e470371d0e47037,0x1f8e470371d0e47037,0x200f4783b1f0f4783b],![0x0,0x0,0x0,0x0,0x98002600098002600,0x98002600098002600,0x98002600098002600,0x98002600098002600],![0x209048643211088241,0x2090484422190c8241,0x209048643211088241,0x2090484422190c8241,0x221048843221088841,0x2210488422210c8841,0x221048843221088841,0x2210488422210c8841],![0x0,0x0,0x0,0x0,0x98000000098000000,0x98000000098000000,0x98000000098000000,0x98000000098000000],![0x229188c45229088445,0x2290884452291c8e45,0x2291c8e45229088445,0x229088445229188c45,0x221188c45221088445,0x2210884452211c8e45,0x2211c8e45221088445,0x221088445221188c45],![0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402,0x10080402010080402],![0x229049045229208245,0x229049045229208245,0x229049045229208245,0x229049045229208245,0x221049045229208245,0x221049045229208245,0x221049045229208245,0x221049045229208245],![0x2492896492492c9449,0x2612896492492c9449,0x29144a049279389a49,0x29944a049279389a49,0x2a154ac542a158aa54,0x2e16cb4542c960ae54,0x2e954ac542a158aa54,0x3218cc45e30980be5e],![0x33194d4693419ccc65,0x381bcdc6d361accc65,0x3b1d4e873391c4cc65,0x381bcf4793c1dccc65,0x3d994fa7c3e9f0f665,0x41a0902803f9f8f665,0x431d50a8442a10f665,0x46a31168a44a210e65],![0xa855229047a382a15,0x4b2592a9449a482a15,0x4c85530974c25c2a15,0x4b259369a4da682a15,0x4e0553c9d4f2753815,0x4fa593c9d4f2753815,0x4e05542a050a813815,0x4fa59449a512693815],![0x24a95484924a8d4649,0x552a5504924a9d4c49,0x55ab95aab55ab158ab,0x592c562ab55ac15eab,0x59ad5684959a8d4649,0x5d2e5704959add6c49,0x5eafd7cab5eaf176ab,0x62b1186c25eb0580ab],![0x64b218ec651a8d46a3,0x6728d46a366b3196ca,0x6a34da4d16833d58a3,0x6db69b2a36c35dacd5,0x71385c0df6f375b8a3,0x74ba1cea373395c8e3,0x783bddced763add4a3,0x7c3ddecf57a3cde4f1],![0x7ebf1f6fa7cbe5f2f9,0x80401f2f97ebfdf6fe,0x82c12070280be602f9,0x8440202f982c1e0706,0x86432170a84c25f2f9,0x87c3df2f98743a170d,0x8a44e25118842602f9,0x8843e02f98a45a2515],![0x22c5e2e45229088445,0x22908844522c5e2e45,0x22c663045229088445,0x22908844522c6e3445,0x22c763845229088445,0x22908844522c7e3c45,0x2245e2e45221088445,0x2210884452245e2e45],![0x91c8a432051a8d46a3,0x9428d46a393c9a4b24,0x95cb2572a94a8e52a3,0x994c660a3974be5d2d,0x9b4da6b3499ccd46a3,0x9e4ee74a39cce67137,0xa0d027f3e9ecce52a3,0x9ed1e8d45a0d128742],![0x2512a974aa4d20944a,0xa812a9f4ea6d30944a,0xa892aa754a9d4aa24a,0xacd62ad57ab556a24a,0xae572b75bad568944a,0xb1572c360afd7aba4a,0xb3d72cd65b258ea24a,0xb3db6d96bb55a6d04a],![0xbadd2e772b8dc2df6e,0xbedf2f77abcde2ef76,0xc26030782c0e02ff7e,0xc662f1589c461f0d85,0xc9e472591c863f1d8d,0xcde6b3398cbe5b2b94,0xd1e8b43a0cfe7b3b9c,0xd5eab53a8d3e9b4ba4],![0xd9ecb63b0d7ebb5bac,0xddeeb73b8dbedb6bb4,0xe170781bfdf6fb7bbc,0xe572791c7e371789c3,0xe8f439fcee6f3799cb,0xecf63afd6eaf53a7d2,0xf0f83bfdeeef73b7da,0xf4fa3cfe6f2f93c7e2]]
  let label (k : Fin 31) (m : Fin 1024) :=
    let r := ((index k (Fin.ofNat 8 (m.val/128))) >>> (9*((m.val/16)%8)))%512
    ((table (Fin.ofNat 31 (r/16)) (Fin.ofNat 16 r)) >>> (8*(m.val%16)))%256
  let pairs : Fin 55 → Fin 11 × Fin 11 := ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]
  let win : Fin 83 → ℕ := ![0x2a46090d5d83,0x2a460914dd83,0x2a46108d5d83,0x2a461094dd83,0x25c169a0490d,0x25c169a0508d,0x254dc9062981,0x254dc9061a81,0x59ce8260951,0x59ce8261491,0x25c15aa0490d,0x25c15aa0508d,0x254dd0862981,0x254dd0861a81,0x59cc2a60951,0x59cc2a61491,0x1ea421590c85,0x1ea4215908c5,0x1ea601590c85,0x1ea6015908c5,0x254c905ea182,0x254c905e9a02,0x254d085ea182,0x254d085e9a02,0xd81ea449611,0xd81ea44a151,0xd829e449611,0xd829e44a151,0x1d1960e4a87,0x24a860dd15b,0x1d1960ca687,0x24a860d1d5b,0x1d194e24a87,0x24a84e1d15b,0x1d194e0a687,0x24a84e11d5b,0x1d15a0e4a87,0x2486a0dd15b,0x1d15a0ca687,0x2486a0d1d5b,0x1d158e24a87,0x24868e1d15b,0x1d158e0a687,0x24868e11d5b,0x11d960e4a87,0xa6860dd15b,0x11d960ca687,0xa6860d1d5b,0x11d94e24a87,0xa684e1d15b,0x11d94e0a687,0xa684e11d5b,0x11d5a0e4a87,0xa46a0dd15b,0x11d5a0ca687,0xa46a0d1d5b,0x11d58e24a87,0xa468e1d15b,0x11d58e0a687,0xa468e11d5b,0x21941e690c84,0x1d9422690c84,0x1660299c90c5,0x2195c2690c84,0x1d9602690c84,0x1662819c90c5,0x165c29a0c491,0x165e81a0c491,0x15e42a18c851,0x15e68218c851,0x159c2a604d09,0x159e82604d09,0x299c26144d09,0x10c86a61d940,0x90c5da96601,0x10c9d9406a60,0x11c1a14e6887,0x101d960e4a87,0x299c8d05660,0x2989cd65060,0x2899d4e5204,0x12195e4e884,0x10c86a61d94]
  let idx (s : ℕ) := Fin.ofNat 83 (s-110)
  let group (s : ℕ) := Fin.ofNat 4 ((win (idx s))%4)
  let f (s : ℕ) (i : Fin 11) := Fin.ofNat 11 (((win (idx s)) >>> (2+4*i.val))%16)
  let pair (s : ℕ) := pairs (Fin.ofNat 55 s)
  have distinct : ∀ v : Fin 55,(pairs v).1≠(pairs v).2 := by decide +kernel
  have inj : ∀ v : Fin 83,∀ i j : Fin 11,
      (Fin.ofNat 11 (((win v) >>> (2+4*i.val))%16))=(Fin.ofNat 11 (((win v) >>> (2+4*j.val))%16)) → i=j := by decide +kernel
  let old (k : Fin 31) (i : ℕ) := ((0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ) >>> (100*k.val+10*i))%1024
  let row (k : Fin 31) (m : Fin 1024) (i : Fin 11) :=
    if i.val=10 then m.val else if m.val.testBit i.val then
      (old k i.val &&& (m.val ^^^ 1023)) ||| 1024 else old k i.val
  have digits : ∀ k,∀ i j : Fin 10,(old k i.val).testBit j.val=base k i.val j.val := by decide +kernel
  have upper : ∀ k,∀ i : Fin 10,(old k i.val).testBit 10=false := by decide +kernel
  have maskHi : ∀ m : Fin 1024,m.val.testBit 10=false := by decide +kernel
  have unit : ∀ j : Fin 10,(1024 : ℕ).testBit j.val=false ∧ (1023 : ℕ).testBit j.val=true := by decide +kernel
  have eqRow (k) (m : Fin 1024) (i j : Fin 11) :
      (row k m i).testBit j.val=adj k m i.val j.val := by
    by_cases hi : i.val=10
    · by_cases hj : j.val=10
      · simp only [row,adj,hi,hj,if_true,lt_irrefl,decide_false,Bool.false_and,maskHi]
      · have hj' : j.val<10 := by omega
        simp [row,adj,hi,hj']
    · let a : Fin 10 := ⟨i.val,by omega⟩
      have up : (old k i.val).testBit 10=false := upper k a
      by_cases hj : j.val=10
      · have topBit : (1024 : ℕ).testBit 10=true := by decide
        by_cases mark : m.val.testBit i.val <;> simp [row,adj,hi,hj,mark,up,topBit]
      · let b : Fin 10 := ⟨j.val,by omega⟩
        have dig : (old k i.val).testBit j.val=base k i.val j.val := digits k a b
        have u : (1024 : ℕ).testBit j.val=false := (unit b).1
        have z : (1023 : ℕ).testBit j.val=true := (unit b).2
        cases e : m.val.testBit i.val <;> cases v : m.val.testBit j.val <;>
          simp [row,adj,hi,hj,e,v,u,z,dig]
  let ok (k : Fin 31) (m : Fin 1024) :=
    let s := label k m
    let a := (pair s).1
    let b := (pair s).2
    if s<55 then decide (row k m a=row k m b)
    else if s<110 then !adj k m a.val b.val &&
      decide ((row k m a &&& row k m b)=0)
    else decide (∀ i j : Fin 11,adj k m i.val j.val=model (group s) (f s i) (f s j))
  have check : ∀ k m,ok k m=true := by
    intro k
    fin_cases k <;> decide +kernel
  intro k m
  let s := label k m
  have chk := check k m
  have ne : (pair s).1≠(pair s).2 := distinct _
  by_cases tw : s<55
  · have eq : row k m (pair s).1=row k m (pair s).2 := of_decide_eq_true (by
      change (if s<55 then _ else _)=true at chk
      simpa only [tw,if_true] using chk)
    refine Or.inl ⟨_,_,ne,fun j => ?_⟩
    rw [←eqRow,←eqRow,eq]
  by_cases hole : s<110
  · right; left
    have cc : (!adj k m (pair s).1.val (pair s).2.val &&
        decide ((row k m (pair s).1 &&& row k m (pair s).2)=0))=true := by
      change (if s<55 then _ else if s<110 then _ else _)=true at chk
      simpa only [tw,hole,if_false,if_true] using chk
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at cc
    refine ⟨_,_,ne,cc.1,fun j => ?_⟩
    rw [←eqRow,←eqRow,←Nat.testBit_and,cc.2,Nat.zero_testBit]
  · right; right
    have mono : Function.Injective (f s) := fun i j eq => inj (idx s) i j eq
    let e := Equiv.ofBijective (f s) (show Function.Bijective (f s) from ⟨mono,Finite.injective_iff_surjective.mp mono⟩)
    refine ⟨group s,e,?_⟩
    change (if s<55 then _ else if s<110 then _ else _)=true at chk
    have hh : ∀ i j : Fin 11,adj k m i.val j.val=model (group s) (f s i) (f s j) :=
      of_decide_eq_true (by simpa only [tw,hole,if_false] using chk)
    exact hh

/-- The four possible open-neighborhood quotients on eleven vertices.
The map is onto and reflects both adjacency and nonadjacency. -/
lemma four_templates (G : SimpleGraph (Fin 22)) (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    (size : (univ.image (fun i => G.neighborFinset i)).card=11) :
  let model (t : Fin 4) (i j : Fin 11) := (0x1e05a14a50ac0d80680a812823041f03c0b42d0a52a4a85c0740d415420781e0521144d1164c2d0350660b2103c0e02a08c22482a03681a82c847081e : ℕ).testBit (121*t.val+11*i.val+j.val)
  ∃ t,∃ h : Fin 22 → Fin 11,Function.Surjective h ∧ ∀ i j,G.Adj i j ↔ model t (h i) (h j)=true := by
  intro model
  let base (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  let adj (k : Fin 31) (m : Fin 1024) (i j : ℕ) :=
    if i=10 then decide (j<10) && m.val.testBit j else if j=10 then m.val.testBit i
    else base k i j && !(m.val.testBit i && m.val.testBit j)
  obtain ⟨k,m,f,onto,ident,hom⟩ := project_extensions G sat.1 size
  obtain ⟨sym,diag,triangles⟩ := extension_rules k m
  let K : SimpleGraph (Fin 22) := {
    Adj := fun i j => adj k m (f i).val (f j).val=true
    symm := ⟨fun i j he => (sym _ _).symm.trans he⟩
    loopless := ⟨fun i he => Bool.noConfusion ((diag _).symm.trans he)⟩ }
  have clean : K.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,l,ij,il,jl,_⟩ := is3Clique_iff.mp h
    have impossible : adj k m (f j).val (f l).val=false := triangles (f i) (f j) (f l) ij il
    change adj k m (f i).val (f j).val=true at ij
    change adj k m (f i).val (f l).val=true at il
    change adj k m (f j).val (f l).val=true at jl
    rw [jl] at impossible
    exact Bool.noConfusion impossible
  have sub : G ≤ K := fun i j h => hom i j h
  have eq : K=G := le_antisymm (sat.2 clean sub) sub
  have refl (i j) : G.Adj i j ↔ adj k m (f i).val (f j).val=true := by rw [←eq]
  rcases inspect_extension k m with ⟨a,b,ne,tw⟩|⟨a,b,ne,missing,disjoint⟩|⟨t,e,he⟩
  · change ∀ j : Fin 11,adj k m a.val j.val=adj k m b.val j.val at tw
    obtain ⟨i,hi⟩ := onto a
    obtain ⟨j,hj⟩ := onto b
    have twin : G.neighborFinset i=G.neighborFinset j := by
      ext v
      simp only [G.mem_neighborFinset,refl,hi,hj,tw]
    exact False.elim (ne (hi.symm.trans ((ident i j twin).trans hj)))
  · obtain ⟨i,hi⟩ := onto a
    obtain ⟨j,hj⟩ := onto b
    change adj k m a.val b.val=false at missing
    change ∀ j : Fin 11,(adj k m a.val j.val && adj k m b.val j.val)=false at disjoint
    have diff : i≠j := fun eq => ne (hi.symm.trans ((congrArg f eq).trans hj))
    have absent : ¬G.Adj i j := by rw [refl,hi,hj,missing]; decide
    obtain ⟨v,iv,jv⟩ := common_neighbor G sat diff absent
    have h := disjoint (f v)
    have ai := (refl i v).1 iv
    have bj := (refl j v).1 jv
    rw [hi] at ai
    rw [hj] at bj
    rw [ai,bj] at h
    exact False.elim (Bool.noConfusion h)
  · change ∀ i j : Fin 11,adj k m i.val j.val=model t (e i) (e j) at he
    exact ⟨t,e ∘ f,e.surjective.comp onto,fun i j => (refl i j).trans (by rw [he]; rfl)⟩

private lemma update_mass (lo : Fin 11 → ℕ) (i : Fin 11) (v : ℕ) :
    (∑ j,Function.update lo i v j)=(∑ j,lo j)+v-lo i := by
  have h := sum_erase_add univ lo (mem_univ i)
  rw [Finset.sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,←h]
  omega

set_option maxRecDepth 10000 in
/-- Soundness of binary interval certificates. The last argument caches
the sum of the lower bounds in the current box. -/
lemma search_boxes (x : Fin 11 → ℕ) (P : Prop)
    (leaf : ℕ → (Fin 11 → ℕ) → (Fin 11 → ℕ) → ℕ → Bool)
    (valid : ∀ s lo hi, (∀ i,lo i≤x i) → (∀ i,x i≤hi i) → leaf s lo hi (∑ j,lo j)=true → P) :
  let run (t : BinaryTree ℕ) := BinaryTree.rec
    (motive:=fun _ => (Fin 11 → ℕ) → (Fin 11 → ℕ) → ℕ → Bool)
    (fun _ _ _ => false) (fun s _ _ l r lo hi a =>
      if s<128 then leaf s lo hi a else
      let i := Fin.ofNat 11 ((s-128)%11)
      let k := (s-128)/11+1
      l lo (Function.update hi i k) a && r (Function.update lo i (k+1)) hi (a+(k+1)-lo i)) t
  ∀ t lo hi, (∀ i,lo i≤x i) → (∀ i,x i≤hi i) → run t lo hi (∑ j,lo j)=true → P := by
  intro run t
  induction t with
  | nil => simp [run]
  | node s l r hl hr =>
    intro lo hi low high h
    by_cases tip : s<128
    · exact valid s lo hi low high (by simpa only [run,BinaryTree.rec,tip,if_true] using h)
    let i := Fin.ofNat 11 ((s-128)%11)
    let k := (s-128)/11+1
    change (if s<128 then _ else _ && _)=true at h
    rw [if_neg tip,Bool.and_eq_true] at h
    by_cases side : x i≤k
    · refine hl lo (Function.update hi i k) low ?_ h.1
      intro j
      by_cases eq : j=i
      · subst j; simpa using side
      · rw [Function.update_of_ne eq]; exact high j
    · refine hr (Function.update lo i (k+1)) hi ?_ high ?_
      · intro j
        by_cases eq : j=i
        · subst j; simpa using (show k+1≤x i by omega)
        · rw [Function.update_of_ne eq]; exact low j
      · rw [update_mass]; exact h.2

lemma tighten (x lo hi : Fin 11 → ℕ) (mass : ∑ i,x i=22)
    (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (i : Fin 11) :
    max (lo i) (22+hi i-(∑ j,hi j)) ≤ x i ∧
    x i ≤ min (hi i) (22+lo i-(∑ j,lo j)) := by
  have sl := sum_erase_add univ lo (mem_univ i)
  have sh := sum_erase_add univ hi (mem_univ i)
  have sx := sum_erase_add univ x (mem_univ i)
  have al := sum_le_sum (s:=univ.erase i) (fun j _ => low j)
  have au := sum_le_sum (s:=univ.erase i) (fun j _ => high j)
  exact ⟨max_le (low i) (by omega),le_min (high i) (by omega)⟩


lemma split_box (x : Fin 11 → ℕ) (P : Prop) (lo hi : Fin 11 → ℕ) (i : Fin 11) (k : ℕ)
    (left : (∀ j,lo j≤x j) → (∀ j,x j≤Function.update hi i k j) → P)
    (right : (∀ j,Function.update lo i (k+1) j≤x j) → (∀ j,x j≤hi j) → P)
    (low : ∀ j,lo j≤x j) (high : ∀ j,x j≤hi j) : P := by
  by_cases h : x i≤k
  · apply left low
    intro j
    by_cases eq : j=i
    · subst j; simpa using h
    · rw [Function.update_of_ne eq]; exact high j
  · apply right _ high
    intro j
    by_cases eq : j=i
    · subst j; simpa using (show k+1≤x i by omega)
    · rw [Function.update_of_ne eq]; exact low j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Weighted cuts for eleven nonempty classes on representative 1. -/
lemma weights_0 :
  let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,8),(2,9),(3,6),(3,8),(3,10),(4,7),(4,9),(4,10),(5,10),(6,9),(7,8)}
  let cost (x : Fin 11 → ℕ) (m : ℕ) := ∑ e∈E,
    if m.testBit e.1.val=m.testBit e.2.val then x e.1*x e.2 else 0
  ∀ x : Fin 11 → ℕ,(∀ i,1≤x i) → (∑ i,x i)=22 →
  (∃ m : ℕ,cost x m≤16) := by
  intro E cost x positive mass
  let mask : Fin 66 → ℕ := ![30,58,60,62,86,92,94,124,126,142,158,188,190,220,222,225,236,237,244,245,248,249,252,253,282,286,314,318,342,350,368,369,370,372,376,382,481,497,538,542,570,574,654,670,680,681,682,684,696,702,737,745,794,798,801,811,819,825,826,827,865,881,929,937,993,1001]
  let missed : Fin 66 → Finset (Fin 11 × Fin 11) := ![{(5,10),(6,9),(7,8)},{(0,2),(1,5),(2,8),(2,9),(6,9),(7,8)},{(0,1),(1,6),(1,7),(2,5),(6,9),(7,8)},{(1,5),(2,5),(6,9),(7,8)},{(0,3),(1,6),(3,8),(3,10),(5,10),(7,8)},{(0,1),(1,5),(1,7),(3,6),(5,10),(7,8)},{(1,6),(3,6),(5,10),(7,8)},{(0,1),(1,7),(2,5),(3,6),(7,8)},{(1,5),(1,6),(2,5),(3,6),(7,8)},{(0,4),(1,7),(4,9),(4,10),(5,10),(6,9)},{(1,7),(4,7),(5,10),(6,9)},{(0,1),(1,6),(2,5),(4,7),(6,9)},{(1,5),(1,7),(2,5),(4,7),(6,9)},{(0,1),(1,5),(3,6),(4,7),(5,10)},{(1,6),(1,7),(3,6),(4,7),(5,10)},{(2,8),(2,9),(3,8),(3,10),(4,9),(4,10)},{(0,1),(0,4),(2,5),(3,6),(4,9),(4,10)},{(0,2),(0,3),(2,5),(3,6),(4,9),(4,10)},{(0,1),(0,3),(2,5),(3,8),(3,10),(4,7)},{(0,2),(0,4),(2,5),(3,8),(3,10),(4,7)},{(0,1),(0,2),(2,8),(2,9),(3,6),(4,7)},{(0,3),(0,4),(2,8),(2,9),(3,6),(4,7)},{(0,1),(2,5),(3,6),(4,7)},{(0,2),(0,3),(0,4),(2,5),(3,6),(4,7)},{(0,2),(2,5),(2,9),(3,8),(5,10),(6,9)},{(2,8),(3,8),(5,10),(6,9)},{(0,2),(1,5),(2,9),(3,8),(6,9)},{(1,5),(2,5),(2,8),(3,8),(6,9)},{(0,3),(1,6),(2,8),(3,10),(5,10)},{(1,6),(2,8),(3,6),(3,8),(5,10)},{(0,1),(0,2),(0,3),(1,7),(2,9),(3,10)},{(0,4),(1,7),(2,9),(3,10)},{(0,2),(0,3),(1,5),(1,6),(2,9),(3,10)},{(0,1),(0,3),(1,7),(2,5),(2,8),(3,10)},{(0,1),(0,2),(1,7),(2,9),(3,6),(3,8)},{(1,5),(1,6),(2,5),(2,8),(3,6),(3,8)},{(2,9),(3,10),(4,9),(4,10),(7,8)},{(0,4),(2,9),(3,10),(4,7),(7,8)},{(0,2),(2,5),(2,8),(4,9),(5,10),(7,8)},{(2,9),(4,9),(5,10),(7,8)},{(0,2),(1,5),(2,8),(4,9),(7,8)},{(1,5),(2,5),(2,9),(4,9),(7,8)},{(0,4),(1,7),(2,9),(4,10),(5,10)},{(1,7),(2,9),(4,7),(4,9),(5,10)},{(0,1),(0,2),(0,4),(1,6),(2,8),(4,10)},{(0,3),(1,6),(2,8),(4,10)},{(0,2),(0,4),(1,5),(1,7),(2,8),(4,10)},{(0,1),(0,4),(1,6),(2,5),(2,9),(4,10)},{(0,1),(0,2),(1,6),(2,8),(4,7),(4,9)},{(1,5),(1,7),(2,5),(2,9),(4,7),(4,9)},{(2,8),(3,8),(3,10),(4,10),(6,9)},{(0,3),(2,8),(3,6),(4,10),(6,9)},{(0,2),(2,5),(3,8),(4,9),(5,10)},{(2,8),(2,9),(3,8),(4,9),(5,10)},{(1,6),(1,7),(3,6),(3,10),(4,7),(4,10)},{(0,1),(0,3),(1,5),(3,8),(4,7),(4,10)},{(0,1),(0,4),(1,5),(3,6),(3,10),(4,9)},{(0,3),(0,4),(1,6),(1,7),(3,8),(4,9)},{(0,2),(1,5),(3,8),(4,9)},{(0,1),(0,3),(0,4),(1,5),(3,8),(4,9)},{(1,7),(3,10),(4,7),(4,10),(6,9)},{(0,4),(1,7),(3,10),(4,9),(6,9)},{(1,6),(3,6),(3,10),(4,10),(7,8)},{(0,3),(1,6),(3,8),(4,10),(7,8)},{(3,10),(4,10),(6,9),(7,8)},{(0,3),(3,6),(3,8),(4,10),(6,9),(7,8)}]
  have correct : ∀ r,missed r=E.filter (fun e => (mask r).testBit e.1.val=(mask r).testBit e.2.val) := by decide +kernel
  let leaf (s : ℕ) (lo hi : Fin 11 → ℕ) (a : ℕ) :=
    let h (i : Fin 11) := min (hi i) (22+lo i-a)
    if s<66 then decide ((∑ e∈missed (Fin.ofNat 66 s),h e.1*h e.2)≤16)
    else false
  have valid s lo hi (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (check : leaf s lo hi (∑ j,lo j)=true) :
      (∃ m : ℕ,cost x m≤16) := by
    have force := tighten x lo hi mass low high
    by_cases cut : s<66
    · let r := Fin.ofNat 66 s
      refine ⟨mask r,?_⟩
      change (∑ e∈E,if (mask r).testBit e.1.val=(mask r).testBit e.2.val then x e.1*x e.2 else 0)≤16
      rw [←sum_filter,←correct]
      apply le_trans _ (of_decide_eq_true (by simpa only [leaf,cut,if_true] using check))
      exact sum_le_sum (fun e _ => Nat.mul_le_mul (force e.1).2 (force e.2).2)
    · simp [leaf,cut] at check
  have cap (i : Fin 11) : x i≤12 := by
    have hx := sum_erase_add univ x (mem_univ i)
    have low := sum_le_sum (s:=univ.erase i) (f:=fun _ => 1) (g:=x) (fun a _ => positive a)
    have size : (univ.erase i).card=10 := by simp
    simp only [sum_const,size,smul_eq_mul,mul_one] at low
    omega
  let tip (s : ℕ) := BinaryTree.node s .nil .nil
  let br := @BinaryTree.node ℕ
  let blk (code : ℕ) := Nat.rec (motive := fun _ => ℕ → List (BinaryTree ℕ) → BinaryTree ℕ)
    (fun _ stk => stk.headD .nil)
    (fun _ go a stk => if a≤1 then stk.headD .nil else
      let b := a%16
      let index := if b<12 then b else 12+(b-12)*32+((a >>> 4)%32)
      let s := ((0x8b01020405182641bcbebd09c0c1bf8c141012b70e298d1d081b2b0c358e9c9d23a0249b3c3e31329e3b172f9f38392e2221360f8f203013153711bbb9bab81e2c3d3f3325a3a42834a51a1c2aa2070d0ba1409a99989727a896aaa9a6aba7199091929593940a03063a8a89878886852d1f16808281838400 : ℕ) >>> (8*index))%256
      let rest := a >>> (if b<12 then 4 else 9)
      if s<128 then go rest (tip s :: stk) else match stk with
        | l :: r :: tail => go rest (br s l r :: tail)
        | _ => .nil) 201 code []
  let t0 := (br 147 (br 144 (blk
    0x538bc261f1e58ec11e131c23adc4b03182418d63c0060b1c008dc5d1d5c18cc68e2eaf70c8e23c591e3bbb0518d8995a589886c4cac0c626131c28318984c14ae96b8e18cb5c8ec48cccfc5e31f0792c7608f0990d95a47806a3c96059600211e18f1198478683c661264366362611b321b13098bc63e0f0498c783c246643600)
    (br 148 (blk
    0x2bc4e3c31f88c3063c275b8063071c0181c7a60ba800216364656063170518d95ae0b88c63c50e0f0b85c7e1a3938babdc320b93ab831989c616a1dc4a9a76d46634e713b21333271dd8fc861398f105d5c383c0151e071c1438e0064e8e2ee4e82ece463c1467462e1a0f078283c2e1708dd1dcc4783c14700)
    (br 149 (blk 0x57910c963b11ce085d5c59002b02c705163801a3938bba390bb3a1c093393130ca204a0984c437277318812700) (blk
    0x2bc963f2188c3064cb14c04ad500b4c00830704cc30650cc28c46cc6c5c43662362e170518e2109988d80218fc764b0c610995cb84ae4c64261566621566661426626130c91999885198b85c3426666)))) (br 144
    (blk
    0x2bc64e1f1e392c76239318b2b8318055818e0a0c6002473716647317664261366362611b309b1309884c6ee42cc26c007c8e3b1f84c62c8cae1c704165606300ab4b02cb00130a31b01a30010f0c4788e082e0048c6cc866e160316002164661436636043600)
    (br 148 (blk 0xa71d791c7e431189cc595c18c02ac0c705063002139b8b31398bb312309b31b1710d984d8b85c2463774166316002374773417717041700) (blk
    0x2bc4e4b2191c463261657163810b2b0318055a9816980118858d80c58011cc9c5c049c01058d984f5a4c064c0082c4cc426cc6c026c009c437277231771703170042666))))
  let t1 := (br 145 (br 149 (br 144 (blk
    0x13e231b94c8e1ba410f059438f2d4c134c1c1e050b2000918d8595838e6c43616561639b058dd698d86c8e09c24142c5331a4142c071d920878b23c6e3710a5a3be37631df13b10b332322594c8e0b241932c53012b5402d30020b131b1b0588d8d86c1483266266428832866416388126632600)
    (blk 0x28c83e432991c374812758163812b8b201458e0086e4e2c6c37217361b0d2049dc9db88510250cdc3472774188217004381881328828032800)) (br 144 (blk
    0x27c460f1f91ca610f058d194792c08ad23c059600121e18f1198878683c662164366363609b321b1b0d824c8cc463c1e21b00232594c7e0b193232c5c02132b53012b4b02d3000b11b2301a30008f0c8789008500028c6cc86ce260326001462664236636023600)
    (blk 0x28c3e531f90c1831e2142c58f009479700b7000630904ee30850ce263c2468462e1a0f078483c2e1704e1220c8783c428001384883428828042800413266266323e3b2b970959984c8f8ecb06c2566632766)))
    (br 144 (br 147 (blk 0x27c1e272992c761c08f10a162c7804a3cb805b800311e10f11dc478483c6713842682626194421413098630910243c1e21400098f08783c3241e0f10780483c00) (blk
    0x27c4e3b2394c3721e0a3a8f038e08ae1c1e02871c00c87823c476e10f05078cdc2374167163618bba0b9b0d864e8ee423c1e0a380118f04783c3141e0f10780283c00213466466344e3b2b931159984d138ecb06c4566634766))
    (blk
    0x28c3e27218eca61ba138bab8b1c085d5c38e02b1700b7000702905008500063c211e23820b801a393ba16745c085c00c87823c1e10a0f07883c0141e00270d2062104a20a004a000c6198f89c34727742177170217003276634766)))
  let t2 := (br 148 (br 149 (br 147 (blk
    0x1662f01d802f2370e02ba3831c0c380ae8e2c70570e020b1c00c9c38eae041c75700e002f21804f4371602b93831c0c580ae4e1c70571601071c00d1c58eae082c75701600431d864e8eae1c016002ba138b00380041c0160007000c9d1d5c091c38e0ae068e4eae084e2c70570)
    (br 144 (blk 0x5791c0f7213030158d858e040c056360e382b8300c386c00246061b15810186c56006003b23848e6eae0c00e002b9a38700180080c00e000700091cdd5c10dc18e0ae046e8eae068e1c70570) (blk
    0x15e4323884e6eae0c016002b9938b00180040c016000300109cdd5c08dc18e0ae086e4eae064e2c705703472757042757025700))) (br 145 (br 147 (blk
    0x5985c863f14d0b84e1c7067b2c78084c0c60e0b69809c181c7a600e58f0010cb85cd0636729800cb9a1c1e672c780041c063e71c0199c7000e0333957cd00000342e17354383c2e1710b9aa0c62e1714b9a5c2e3f0d39aa4e1c762e6ba29383198b9aca4eee69cd66)
    (blk
    0xb3238fc246563606048020300cb8ad9c6050601870b92001c90000601870b80048cac6c080c2e197014185c007e123031958018c8ac0048c00fc8647108d818cac060c2e2b828318008d5c38e0ae0a61c7000423600043272e33121b170b85c))
    (br 144 (blk
    0x28c763f08c78ae83c0e0480187010b8a3cce0f01438080c2e480032400038080c2e00118f147883c030e1710b80a1c2e003f08c781c1e2b8070786a3c00231e0013f1d91c4360632b01871d5c15c10d800d1c010d800d1f81c06170b80c2e000715c014380c0000)
    (blk 0xbf1190c761923871d5c10385c57050e380122b831815c15018e000648e000684e5c7623470002341e170b85c)))) (br 149 (br 144 (br 147 (blk
    0x2bc263b258a644c47163833d970048c0c6160765811c182c7960165c001193137a0c6ce4b001a6f45919cb8004060b1f38e02cce3800b0199c9bde800001913137aa2c826130937aa0c626131537a4c264b08f7aa8e0c664deb1aa38b1d937aea8eee47bd66)
    (blk
    0xaf2392c426563606050010300c98ad9c60506018b0994002ca00006018b0980084cac6c040c26193014184c0096213031958018c4ac0084c012c7647090d818cac060c262b828318010d5c58e0ae0a62c7000243600023472633211b130984c))
    (br 145 (blk
    0x28c864b10e15ca058140062c02262c67201458040c26500032800058040c260021c2c14018b09844c051613002588702c85701641ac0021c0024b2191c2360632b018b1d5c15c08d800c9c00c9800ca582c06130980c26000b15c014580c0000)
    (blk 0x6588c76430d09c58eae042c262b828b1c01095c18c0ae0a40c700034270003247263b21938002194130984c))) (br 144 (blk
    0x2bc464b1f848c64c56900613010cb8ad400c2e02c85003180fd920048d25c360432e5170164b800fc426a261b0119324980b44c00246007e4b23884c0c656020632b02831801098010980091800a588c763f0fd88ac0c605063001fb00d3d84c6436003f6132588c763f0d17380c65f3803183380c6005ce4dfb000015018c0000c04c)
    (blk 0x5788fc46432587ec25606302831800fd8065ec2e311b001fb0b8fc464325864b9c063039c018c19c063002e72afd80000a40c60000602e211fb18b84c))))
  let t3 := (br 148 (br 149 (br 144 (br 145 (blk
    0xa31b91ca6292370dc38e2c0ec8f010dc58e1c16d401b8b038f5001c91e0021370efa2c8ce540011df4383cce48f000c382c7ce380b338e002c0e6726afa0000048dc3bea87078dc6e21df54590dc6e29df5b8dca6215f54dc58ec77d625370e3b1df594dd8d8857d77)
    (blk
    0x28c76530c878ae83c0e0580107011b8a3cce0f01438082c6e5800b2c00038082c6e00190f147883c020e3711b80a1c6e00530c8781c1e2b8070784a3c00321e0053238ec23470e3ab82071b8ae0a1c700345716382b82a0b1c0008d1c00090dd8d86c3241e371b8dc))
    (br 147 (blk
    0x15e43298690ae502c0b0041601371633900a2c020e372c003960002c020e37000d2160a01058dc26e028b1b8014c3481642b80b2116000d2000e990c76123871d5c1058eae0ae048e0084e0085000854c0e0b1b8dc163700058ae00a1c27000)
    (blk 0xd31791c8621938b1d5c0858dc570516380192b871c15c14838e000864e000846ec6c361a138001a14371b8dc))) (br 144 (blk
    0x518bca63f0c87885c51e58070b8048dc51e48071b80b21601c1e020b6c008c7925c41e01a172cb80b25c007e190f2db883c0246e4b7016db800463c00a63f1d8463c0e0f1478061c1e28f014383c00231e00118f000c8780054c5e471f882d3570e0f014383c004168218b58d8683c00416b7298bc8e3f10d7381c75f380707819c0e0f001739342d0000530e0f00000d80dc)
    (blk 0xa30df8bc8653105a4ae1c1e02870780082d04216971c90780082d2e3f1790ca6212e7038ede700e0f03381c1e002e72e85a0000a41c1e0000381708d05aec5c))) (br 149 (br 145 (blk
    0x518cc965310e09b8b1402c6e01913162c0584c05a0b016401076c00d22db850084dca6e02db70029887144c280322659301689800690014c964310e0590b0062c858051640021c0021c001a4002531991c961074d5c5900a2c80020e8118758d86500041d6e531991c9611ae7058e0e70164067059000b9ca90e8000298b200000d80dc)
    (blk 0x28c396331d94c20ea2b8b20145900041d0240e931d0a00083a4c96331d94c245ce0b1dbce02c80ce0b2001739721d0000541640000381310c83aec4c)) (blk
    0x518cc5e531f92c436713396a7c0046ce59af001add380010d9c0046ce003467001926f4000d0b9a0008477d000)))
  let t4 := (br 148 (br 146 (br 149 (blk
    0xc7598bc4604700180a8e4e084dd00463b00380a6e4e064dd0028e3b0dba8dd57036e823741418e1c0006002f1190c016029ba381a374012390c36e93755c0dba04dd051638300018008c3764311ba4dd57046e813741438e2c000e0029b802f1988c08e003001190c016002a37401988c7600700149ba00a6dd00)
    (blk
    0x5988c5e171d91d7e11fb143800c600e0007014d0b800047ec0023f60011870b8000bc8e475f8482d5060071c018000c05432e000120b400905a00480c2e00011a3740023afc5e23218a685c270e0f0109c18c05cd0342e173410b9a00a68dd762e2118b4000c93d8000a685c2e170b8a865c000))
    (br 149 (blk
    0x518cc5e371d91da61907543802c700e000701491b8000641d00320e8019071b8000bc8647698682d5160071c058002c05426e0001a0b400d05a00682c6e0001923740023b4c662f238a84dc37164011b87078077d0426e1df408efa00a84dd776e11a0740010c85a000a84dc6e371b8a48dc000)
    (blk 0x166231794c8ebf0c85a85c51681237145a0a1c1e00118b4014c5a00642d00320e0f0000905a00682d00))) (br 149 (br 146 (blk
    0x2bc66230991c8ecb1083aa0c0163803000180a464c000420e80210740108184c000464323b2c43f628b0018c02c001602991300010fd80087ec0043161300010c9ba0011d9623198ec53226238b20091c18c09bd0232626f40d37a00a64dd76261a17b000090c3a000a644c2613098a644c000)
    (blk 0x5788c664b23b4c340e913143a084dc50e828b2000d03a00a61d00430e801a0b20001083a00641d00)) (blk
    0x156331788c96475f885ec32e2fb008c98bec0506300127b00153d80085ec002406300011fb0010fd80068ce00)))
  let t5 := (br 147 (br 149 (br 144 (blk
    0x2ac3e04b001e82d40ac6c2c801a05636b8058a03b260020b51315806898ac14007ca600fc4e2c16122a00ec161205900b16094dc00318b6e2c00db71602c02992c1483858b0a0058348b0a004a0b00b0014838580438a8058013848580348b80580)
    (br 146 (blk 0x9f21804f4371602b8bd4018b015c5ee01605803500068e2c75704163ab80b002192c4381858a016002c18c0b02800680580140083070b00271500b0087030b006302c80580) (blk
    0x9f2990c3184858b016002c20c0b02c006c0580160069030b008302c8058031848580148b805804381858031858015800))) (br 146 (br 148 (blk
    0x16617218fc5342e0c5c5730383c0416a6b2e8318062ae018c161c1e00219706db4d8c0630018db6c798c0e0f0006ae3190178c800abc6030396d00000432e0db5698b85c31b6ad8f0b85c51b6970b8fc34b6a8c5c30db5d14629986daca30ee696d66)
    (blk
    0xb3258fc1465636a09004a032e2b63181680ecb92017200140765c00146563604a2e1970168b800fc146a6560a645600146007e43258826d4cac0745c5805a6001358b8058053b8000413600043182e330a1b170b85c))
    (br 144 (blk
    0x4f94c7e098f1610796120076085c51e630780b60945c900a9000b04a2e00098f147883c03b2e217016cb800fc131e58f1602c786a3c00131e000bf2992c346b85804a6560580436003480043600347e55970b965c00b58005ba0000)
    (blk 0x5f87c86530c522e16012cb8b00b700028b14c0b00a950000629000068305c7613480001341e170b85c)))) (br 149 (br 148 (br 144 (blk
    0x2ac3653238a266c46a616036580d1c58f5cc0e382450b22580581c7003136207858f8c0e3800a07a9b192c0082ca8c64056320005958c90e07800000c4d881e51639b0d8281e5a6361b1503c6c364704c3ca914cc81e63548163b2079d5221b8621e66)
    (blk
    0x5590c8e21bab8b8b00180062c01362be31c14580346c06005030000580346c00437571703161b04d80a2c36004710dc58eae02c735700437008e53218682e2c75701161b1601458e0082b14c0b00a350000682e00062906c6e3218b9b0d86c))
    (br 146 (blk
    0x1664b23882cac6d400c001a03362b63181680c586c06000b0180014062c360020b2b1b00d1b0cd80b46c008e20b532b0530ab0020b002472192c136a65603163ab82c009b0018b8018b0018c728586c360b0d8002c57005a16000)
    (blk 0xc71994c960a1b532b01d1b1601698010d6058e0b00a62c8000143600013483633218c000209b1b0d86c))) (br 144 (blk
    0xab0f91c7e20b19715818145c013362b4851b016401814c07cc90014692e1b021970185c0592e003f1058186c360133649b014186c00416007e4725882d4cac034cac0b4c0082c0082c0028c0031c3e531f87cc456a605a6003e601a730d8c86c007cc36470f94c7e1a2e32997d014c18ca6005c64873980000a94c0000c06c)
    (blk 0x5588fc3e432387cc156a605a6003e6018f30b8c26c007cc2e3f0f90c8e18ae32989d014c18ca6005c603039cc000051a60000602e209f318b86c))))
  let t6 := (br 147 (br 149 (br 146 (br 144 (blk
    0x27cae4b1d8a295c38b816036478086e2c7b2e831c0e2c59123c016031c0106b87dd163e3018e0027ddb1e63247800762c8c6400b31900162cc60327ba00000835c3eea8b1ddc4fbab63c7753eebbbb107baa702c763eeb0a9c5c31f7594e189829dd77)
    (blk
    0x4f90c761a3ab8b8b00380082c01757c63828b006eb81c00b0e0000b006eb80068eae2e082c71705163803b0d1c58eae02c74570034700764b218862e2c75701163ac028b1c00c562e0160146e00010c5c00104e18984c3417777))
    (br 148 (blk
    0x5994c76188f161079601c001b04ae28f3183c05b0416387000581c000b041657000c478a3c41e00dd712b80b75c0076188f2c78b0163c151e00188f000dd90ca60a3dc2c020b1d5c16005200105c0105c0105d962cae57058e002c57005b18000)
    (blk 0x5d8cc965304d22e16012eb8b00b700068b02c705805416400009a40000a1c31309868300006283c777))) (br 144 (blk
    0x9f158fc76188f10b8a3c0e05970052b8a3c90bae02c80702c78085d900311e072b883c014ae4d7014395c0076098f24b883c0342e070b80b25c00131e003b1f94c311e58f14780363c51e02d8f0004c7800263c00311e000bb1592c7e2174d62c780b63c0042e821975898683c0042ed71d8ac963f10d71970be80b1e0632c7800b8c90617400014ec7800004c07)
    (blk 0x9f0df8ac863b10ba2b163c05b1e002174104ba5c7141e002174b8fc56431d882b8cb8774058f031963c005c6070185d000051b1e0000381704d0bb0c5c))) (br 149 (br 146 (blk
    0x4f8cc8e3b10dc5d5c1802c7031362b8700586c050e0030058e020d0e001a3871c5c105c18e0a1c7007621b830d82e0626c0e1b014186c0034700764721886e2c75703163ab828b1c00d1c010dc00d1c011d8cc9647041a6ae2c70516380083404c1ac4c31700106bbb1992c8e09ae3058e4e80163863058e00b8c06483400014c58e00004c07)
    (blk 0x13e1c71994c76083515c58e0a2c70010680a034d8dc417001069b238cca63b0517182c777400b1c3182c7005c607241a0000a82c700006e01b10c41aec6c)) (blk
    0x156330f8fc76470d0dc26e50e4780104dca0cbf000accb80010cdc00686e00133700209f74000d06da0006281e000)))
  let t7 := (br 147 (br 145 (br 149 (blk
    0x2fd56330f812c0a05481804166801f21802c053848043668024b2186cd166ac01b34059a0a2c8a00a00661f298160a3070062cd00196530d9a8cd5803668233416a2c02800f874c860b3519ab008cd0166828b22c005800a70007c662b02981600ac8600b0014d9a00cc564b02801459a00a8cd00)
    (blk
    0x5987c5617298fd7e09f316c2982c02c14d0b800027cc0013e60009d970001592c7ebf050bab4170140140a865c000142e800a17400528b8000268cd0007ebf1587c8629a17062c7808314c036d0342e0db4106da00a68cd862e209974000c5398000a685c2e170b8a685c000))
    (br 149 (blk
    0x9f198acae531faec3106ad80b1c2c02c1452b8000620d0031068018dd70001590c7ebb0d0baa2c0b8016000b01506b8000685d00342e801a0b1c000d059a000fd76331592c541ae1c0b1c04e2c7807dd041ae1f7404fba00a82cd78713406800218974001506b8eeea835c000)
    (blk 0x4f8cc563b1fafc312ea1714ba0295c52e82d8f0004cba00a65d00312e8018d8f0000d0ba00285d00))) (br 149 (br 145 (blk
    0xab1987c364b1fb1c4106ad00b1c28028144cd8000820d0041068020d1b0000f90c7ec710f98a2c0a6016000b014c4d800087cc0043e600218b0d8000862cd0007ec70f8cca62899b122980d2058e081e0313620780503c00a62cd76361a0f3000050c1a000a626c361b0d8a626c000)
    (blk 0x5587c66471faec340689b141a0835c506828b1c00d01a00a80d004306801a0b1c001041a00620d00)) (blk
    0x578cc561f238fd7e20f30cb8bcc013362f30169800539800a9cc0041e6000a5300009f30010f9800686e00)))
  let t8 := (br 149 (br 164 (br 165 (br 148 (br 146 (blk
    0x15e2319810c016029a3dc02031c00d019400000cc8e003015058e6e02c7041619b0002390c516020300dc0180082c03060000b001058ae0008a2c700046331d801c053163a380b1c0c588e000ec8628b00c3808e01c0031602070000580062c5700035163800331d91c516383003800862c7060003000c38000a0c0e00002870180000a2c700)
    (br 147 (blk 0x578cca6058298b21200590062c46e00053218a2c03b0480b003160258000b000c58ae0006a2c8000663b298a62c70e05805807000ec038001c0035b1e0001a870780006a2c7000) (blk
    0x15e531991c516241bd0726fa000698c7ce4007318e00959c80003416632338e19cc607289d0000002c0e63338e000082cace63200000145886ec6c361b145890000a2c34776e371b8a62c7000))) (br 147 (br 145
    (blk 0x15633258140a82c8380164020b0c980012c8628b01280e028010580740002c004162b800228b20001994c9628b2282c010c59140140076000b560000b740000a2c800) (blk
    0x2ac96331d8a2c4738065cef4000d318f9c80bce400203318e000862cc64671c3199cb06039c00000580cc6671c0000c5979cc640000028b0d1ddddd45870000a2c43762613098a62c8000)) (blk
    0x578ac6647258a82c7a00600030280128018000c0045a600045063000228b1c00150590000a82c7000))) (blk
    0x27c562f118cc08ec30058000cc8e0030014580008c663b003800a2c000516070000118bc664769816000a2c00050e00028b10dc000158bc463323b2c0a000516000283000145868e0000a2ca0000)) (blk
    0x11ea3178ac3e3301fb0c016000332581400a2c0003e332981600a2c000516500001f158cc7ebb0038000a2c0005b00051621b80002f1587c663f63800c0005160002d00028b0d1c00014580c00005e231587c00000))
    (br 164 (br 165 (br 145 (br 146 (blk
    0x2cc461f0b92c7e2d02030b865c00648005021970028b81485c003e471f8a0c04a2e19702a4000180865c000617001885c004a060000230f8fc862a19728185cb2e0030385c003b0e1728b801c061700019561c5f8000219728185c003b0e1700014d295e5c762e29a170b85c2e21d1700010c185c000)
    (blk 0x518cc3e531f8b6061c2e2170039200160685c00b2e059970016e80000d2cb8000a879cc62fa8393cc000000000)) (blk
    0x27c4633158ec7e28700ecb885c0b90000e01a17000385c00e197000ec380000681c2e0002830380000a698cce2f81973ec000000000)) (blk 0x2ac3e33118bc2e070001800a685c000a00b00)) (blk
    0x47a8c5e330f8ac2e58050029a17000038000c000)))
  let t9 := (br 148 (br 147 (br 145 (blk
    0x29c56053007e27160b05123c03b058280e0f014796052dc00318b6e2c00db71602c0158fc0ff10b482b1b070780320ac6d63c051e481870b80024d25c560292e2b0480531f8243c31e28f242c01478643cb0900290b00b00121e18f14780463c91e028f004c7843c51e0190f2c780a3c0)
    (br 149 (blk
    0x1563b005e64e1c05717b1e0107015c5e4780a3c0e00cd7000c9c38eae041c75700e003b298623c21e28f2c03800a3c211e0702c006c03801600623c21e28f00487963c051e0190f0478a3c0211e070780a3c0) (blk
    0xab1d8fc231e08f1479201c0051e188f03812003201c000e00108f0c78a3c0131e48f014780463c11e28f00c4781c1e028f00c47843c51e0090f147804a3c00))) (br 149 (br 145 (blk
    0x5586ca647144cd84d2c1c5ed30193871e7b82c7021e4870794c01c16380189b0bfa1c7be0b1c004bfb2d7ca600290e0f2f83c00e5f0780121cbe50b3fa00000266c2feacb1b0d865fd50e39b0d8a5fd361b23827fd521e4b317f58d48781c762feba90f21b827fd66)
    (blk
    0xab1d91c23757170e003000c38026c57be382870064d80c00906000070064d80046eae2e061c3609b014386c008e11b871d5c038e6ae0046e011ca63b0c85c38eae021c3628f01438e0042a3c96051e028c8f0000c85c000c48786c6e3118b9b0d86c))
    (br 146 (blk
    0x2bc7e47085958da40180032066c56be302c81870d80c000e03000240c386c0021656360193619b0164d8011c2169656096156002160028e3b1f862c1c757019656051e009b0018b8018b0018c724386c36070d8001c57005916000)
    (blk 0x31c5e531f8246d2cac0726c51e02cb0011a8f038e0a3c0530e0f000048d80004c8786c662311e000109b1b0d86c)))) (br 147 (br 146 (br 149 (blk
    0xaf098ec962919305a5ad5a0c60318b89ee0b200479363c063058b2000c89833db8be0b2000867b2d7c063000cd8f2f83c0bbe0f0026ef80c164f4000008c9833d59626130c67ab704c2628cf4984c96194f5447970c33d72511e4b30cf594478ee653d66)
    (blk
    0x15e3f25824cac6d2140052064c56be302c81d932802e800240ec980024cac6c0524c32602c930025824d2cac12c4ac0024c012c763f084da59580e498a3c0596001351e5c028f014ec78000426c0004623c2633091b130984c))
    (br 145 (blk
    0xa72992c1385828b0a003b02262c5f2016c0a4994013400160524c00138582803b26113016c98012c138b8580b83580013800196531f864d70b0052cac0a3c023600328003260032964d9309964c00b58005b90000)
    (blk 0xcb138eca618945c2c0159314780b700024a3c96051e02948f0000c4a0000c84784c761321e0000994130984c))) (br 145 (blk
    0x156272392c2163262b03024980266c56a093602d00302580fb940024d44c3602326030980b44c009610b030d86c0266ca3602830d80042c012c8e3f085a59580659581658008580085800498006389ca64b0fb84ad2c0b2c007dc032ee1b188d800fb86c8e272992c325be4b0387812c17c96005be50b3b80000a52c0000c06c)
    (blk 0xab0a589c76470fb82ad2c0b2c007dc031ee13184d800fb84c96271d91c315be4b1387812c17c96005be03059dc0000519600006026091f718d84c))))
  let t10 := (br 147 (br 148 (br 145 (br 146 (blk
    0x14e6b1f90c5211e1b871ed5a0c70138b80e2f6a00c7961c1e54007018e0043ac3f6871ef80c70013f6dc5f2a000ec383cbe0f00397c1e005872f80caf68000010eb0fdaa1c77713f6adc3ba9fb5de1825ed531e5c31fb5894c781c763f6b298f18b843ed77)
    (blk
    0x14e53218630b051602c001b02858be402d81071c58001c160005810735800630b0500370500b70010c318b8580b81580031800863f298265170b00570a3c05b8003251e071c14780a41c1e00009940000918f18b85c3128777))
    (br 149 (blk
    0x558ec86193ab8b8700580041c01757be38287006e0580162c0000e00deb000c9d5c5c0838e2e0a1c70086193871d5c038e4ae0064e0070c7653085c38eae0370b00a3c01280021700217002186072f58f70001c57005b18000)
    (blk 0xc3158fc76118b871d5c0438ea3c050e38018a8f2e014780a363c00023170002131e3170b86423c0003217777))) (br 145 (blk
    0x538ac96430c60898b02c0b2600942c505c02d00b02e008fc2c0031816414009454028b20021827144c28032260b0980b44c0031800864b29863170b00370b00b700063000270006300030c563f2584ad358b805b800256811ab58b8650004ad8862b1f92c235be5c0387817017cb8005be50315a0000a77000005c07)
    (blk 0x53872c563b2184ad158b805b800256810ab498e250004ad264b158ec8610adf2e13c3c0b80be5c002df0580c56800028dc0000381304c95b0c4c))) (br 148 (br 146 (blk
    0xa71790c8e19389b15c5801c36010bab830038e0a2c0060071c051c0c00237061b05c0c4d82c3602830d8011c3271638b810b831c1458e0064e011c863b0c9c38eae041c757050e380193801938011b80143178fc8e0af4d5c38e0a1c70015e809af58b862e002bd7862f1f91c135be071c9c3c00e385f038e00b7c0652f400014c38e00005c07)
    (blk 0x29c38e2f2990c15e92b871c1438e002bd0125e9b1b842e002bd36471794c86092df038e9e1e0071c2f81c7005be0b297a0000a41c700006e01b0c857ae6c6)) (blk
    0x15e2b1391c96430cb5a3ad51663800875aa0c3f000ad238000c75a0027ad0021d680109eb4000c4b5a000643ad000)))
  let t11 := (br 144 (br 147 (br 148 (blk
    0x61a9c5e2b0298160a63c11e018ff40158ec00e0298f08780473d0037653047c43e51e008f8087c0a1c1e5800700178ac7e048290f0478043ed001a63f0c7c43e51e010f80c7c0b23cb009005613f1d863e11f28f00c7c023e0591e070024014c7800ac5e2701f812009c76007001487c00bc4e5302c01447c00a63e00)
    (blk
    0xaf1589c263f21b2c1256ac85c048048291930000495a0024ad0012926000272990d9609f716c2582c02c14c89800027dc0013ee0009d9300004ca7a0010d962b138ec5322608f2e0084792c033d023260cf40c67a00a473d6826109ab4000c4bb8000a644c2613098a644c000))
    (br 148 (blk
    0x2ac4e2f0d8ec86c708fb8a1c09600e0007014c4d800047dc0023ee0011870d8000bc7e4363842bd5900e38480482899b0000857a0042bd0021936000118cf40021b1c5e27298a266c21e4b0190f038e05fd0313617f404bfa00a63fd7636091af4000c87b8000a626c361b0d8a626c000)
    (blk 0x15e2b1392c86c704bb866c5ee0119317b80b2c0043dc0052ee00097700086580004fb80047dc00))) (br 148 (br 147 (blk
    0xa7178acd65321b0c315ead8071c2c02c144b5800062bd00315e8018dc0002b1d90d86192b543817001c000e0290eb0000c95a0064ad00320e3800190cf40021b0c5e2b1f8a43ac31e071c04c797007ed021d61fb404fda00a25ed8771325e800118ab400148758eeea25ac000)
    (blk 0x5589c5e4321b1c324709b157a043ac55e82871c008d1c00a6bd0032470019071c000857a0062bd00)) (blk
    0x518bc4e2b2190d96189f8898aad012d62ab416e0004cfc00a6ad00313f0018dc000092b400c95a0047ad00)))
  let t12 := (br 147 (br 163 (br 164 (br 144 (br 148 (blk
    0x29c5e2b0298160a6301c1e00d40009d4800002b1d801c053b1e08f02c7807635c000765316c0c38023c00e001d80870002c00ed60000d6c78000bc563f024146c7863c0b1e00d9970001f94c5b019031e04800d81c8005800dac0000ad8f000158ec7e2d8f24038006363c9000e000c8002c870000143920000b63c00)
    (br 145 (blk 0x29c564b028146e0e02e006cc980012ca62d80d01c05000d81d0005800dac0000adc0002b258fc51b890a0090a00190a00900159600015a600015b8000) (blk
    0x14e4b158ec5b3811e48b019dd00013c60f2f90138c1e0018b2f900002778c8be0f03197c916039c00002e7197c1e00001d8b2f98c8000005b31877775b380005b13862613098a363c000))) (br 145 (br 149 (blk
    0x13e2b21802c053b8180b803b18000865316c0c5803002c003b01160005801dac0001adc0002b2192c5b8a0160018dc5000b0006800168580000a2ca00005b800) (blk
    0x13e43158fc5b31e0c5070196d00013be463078157c80030e630780006377c1e63202f98ca0e2f9c00002c398cbe0f000006eaf98c8000005b13862e170b8b663c0005b318777751b8000)) (blk
    0x9f138ac863b14ee05801c000e00b000c3802c000e001a871c000d458e0006b70000a763c00053b8000))) (blk
    0x538bc661f1580fda6058002b2581400b60007c5643005800b6000b7400007c662b1faec00e0002d80028b00016c4e0000178cc3e2b1fafc090005b0005a0005b31800005b90000)) (blk
    0x1369f198bc4e2b021b4c0b000563f024016c00138ac760070016c0016c3800009c5e2b21b0c0160002d80028700016c4e0000198bc4e2b21b2c0a0005b000590005b31800005ba00005e271987c00000)) (br 163 (br
    164 (br 148 (br 149 (blk
    0xab198bc363b238a1c03161b04d802c060000700c4d8001c360070cd800bc86471458061c3609b00380c000160189b000586c01619b000c382c0000662f2394c513364d1b0386c0a161b000c382c3649b005946c00a90e0b03e0000266c9a36001870586c0005131607cd8ce6c513361b0d86c310e1b0000c4586c000)
    (blk 0xb3158bc7e47164068d866c0a0600048099b0024d81226c0050e4800009c9b000144f197c27072819cc000000000)) (blk
    0x15e331589c9647168064d866c090600050099b0028d81426c0019a000013a3600028b2800014c6f98c270b2419dc000000000)) (blk 0x29c5e2b0f8cc360b0028014c4d80001c00900)) (blk
    0x4da7c662b138bc360700240144cd80002c00a000)))
  let t13 := (br 142 (br 148 (br 163 (br 165 (br 149 (br 146 (blk
    0x28c662f01d801c05327b1e01031c00c819200000bc8600b014c38e4e01c7030e13800431d8a1c031601380b000c38042c0000e0018715c000d438e000cc5e4700180a41c73700e381070cd80011c762870081806e00c0020e01830000380041c57000250e38002f2191c50e383005800641c706000b000818000a0c16000028b0180000a1c700)
    (br 147 (blk 0x2cc5e5302c14c383c21e007078061c26e000531d8a1c03b021e058018700ac000380061c57000350e0f0001790ca629871c581601602c0031605800b000d6e0000d45900006a1c7000) (blk
    0x2cc8e2f298a1c3721e48b2afa000659c1e5f1c0597c70029ce0f00008c397c1e671c3397c91613a0000003939cbe0f00000c382cbe671c0000143864eedc6e3714386e000a1c2376361b0d8a61c7000))) (br 147 (br
    144 (blk 0x1562f1f8120a41c1e18f00383c020e1970001f8ec50e014818f024008380720001c0020e2b8001287078000bca63f14383c90b00230e0f2402400ec00166c00016e400014383c00) (blk
    0xab218bc7e2870c784e0cbae6800195f1f383c0bce0f0008197c7000320e5f0799c70be670196be7000000e5e72f83c000020e032f99c70000050e11bb170b85c50e138002870c9ddddd4c383c000)) (blk
    0x598ac5e471f8a41c79006000302400a4018012004b2c0004a0c6000250e38002907078000a41c7000))) (blk
    0x29c5633118bc08ebb0038000bc8e0030014380008c5e43005800a1c00050e030000118cc5e4769816000a1c00051600028708dc000158cc462f23afc0900050e000283000143864e0000a1c90000)) (blk
    0x11ea3198ac4e2f021aec00e0002f1f81200a1c0004e2f2981600a1c00050e4800027158bc86c30058000a1c0005b00050e11b8000331589c5e4363800c00050e0002c8002870c9c00014380c00005627118cc00000))
    (br 165 (br 163 (br 147 (br 149 (blk
    0x2bc56330990c9628b00ec9844c0ba0001601913000584c016193001994c962d818b09844c0165000581913002c981664c003b160000331592c762919324184cb260030584c003165930184c0b9260003245969f000023260324980062cb260002990311e4c7626291930984c26195930000c8584c000)
    (blk 0x598bc563f258b2040c261930019400120464c00926049130016e400008e498000a659cbe03ac195ec000000000)) (blk
    0x2ac662f1391c9628300a49864c09a0000601193000184c006113000a4180000460c260002830580000a659cbe0385935dc000000000)) (blk 0x28c662f1589c2648058029193000058000c00)) (blk
    0x4faac4e2f118cc260b0001800a644c000900b000))) (blk
    0xa70f88c1e9f4dacc5e2b02980b6000ac76028700016c00158bc86028b0001458000a2c0005e2b000198bc000562f0001586d3e8f598bc8e02830001438000a2c00000050e0b0dc000118bc1e9f4dacc564b01680016c001458000000a2cb3800005a0003e231983d369f578ac7e02c8002d8002870000001439663c00005900059000))
  let t14 := (br 144 (br 146 (br 147 (blk
    0x29c3e04b001e82d40ac4c0c601a0562696056a029260020b51315806898ac14007c7e07f885a41591818c0320ac8d4c0ad20945c0021692e2b00c971582401f92c1264656a090056426a0900290a0090014626560426a6056012646560246960560)
    (br 148 (blk 0x5391c0f72130301585a9808180ac2d2c0ac0c0193600213030d8ac040c362b00300238fc24616569006002b20b0302400640180120042c8cac028d2c0ac048c2cac082c0c60560) (blk
    0xa72392c4162656a006002b0935003000818140140082c4cac024d4c0ac084c2cac042c0c605602164656014656045600))) (br 148 (br 149 (blk
    0xa31b91ca629230b4b5274383c0416a69268b2005a698383c0a164001237065b23cb60707800832da8b60b2000669ad8c156c6009ab6070592d00000426e0cb56a1b8dc2196ac8f1b8dc5196b71a98852d516a66196b128b4b30cb594598d8492d66)
    (blk
    0x28c7e5304878ac83c90b0029046e28f2d83c05904a6b00ab000904a6e00090f147883c0296e2370165b8014c121e48f15824784a3c00121e0053238fc214696560496e2b02cb000a2b5302b02a5300010a3000120b31b0d82483c666))
    (br 147 (blk
    0x29c9653052158a282c012809b8b16c805a0296b009b000a0296e000a42c140253709b80b4dc00a60a4542b05422c000a4000d3258fc246965604a656056024600426002480024a654b71b92dc009560059a0000) (blk
    0xd31391c962093532b01537158169800495a5815814a58001049800108598d86c12460001428666)))) (br 146 (br 148 (br 147 (blk
    0xa7358fc86290b23031a93a1c70146a606236e011a818d7000c0e38010eb129a0c7b6071c00529b516cb8004a0635b180196c600a065b2c394d0000021d62535418eee294d5a87754a6bb4304a9aa8d4cc94d625460633253595198b8254d66)
    (blk
    0x29c8e43109d585c1802c0020600babdb1c1418034c2c00a1600003006b580084eae2e040c717050638043109c18eac00c72570042700863f238482c0c65601063ab02831801055a9815814698000905800085198b85c4217666))
    (br 149 (blk
    0x1464b218830ac51402c001a02858b6402d01031858000c160005010335800830b0500350500b50010c418a8560a815800418004864725842c0c65601a65605601260021600217001286032b58f50014ac00b40c0000)
    (blk 0x186231f92c1426a65602a85605a600425606302b0290318000509800049198b85c41260004128666))) (br 149 (blk
    0x5187ca64310609b8b02c0a6e00942c585402d80b02a008bc2c004181641400945c028b2002182916dc280426e0b1b80b6dc0014800a64325883150b00350b00b500083000830002900094c3e4721849d156a805a80024e810a758d82500049d6a61f2390c215b65327982a02d95000b6c160713a0000a35000006c06)
    (blk 0x51830c3e3f29849d456a805a80024e8122758b88500049d6861f1f94c245b65337982a02d95000b6cb0e274000152a00000b80c8249d666))))
  let t15 := (br 144 (br 146 (br 149 (br 147 (blk
    0x4f95c963b145189a58188db1e0213031a49a2c7026064b0b1c26c7800835c2ae831ed82c70012aec8f2d963c002064b5b1826d8c000c9b658b2ba00000835c2aea831ddc4abab23c7752aebb3b106baa4c0c662aeb0a934b315759499898295d66)
    (blk
    0x27c8e3b091d585c1801c0040600babdb1c1418032c1c0090e000030066b80048eae2e080c71705063803b091c18eac00c74570024700764b238842c0c65601063ab02831800855a5815814658001085800104998984c2417666))
    (br 148 (blk
    0x28c7e3b08478ac83c900e000c825714796c1e02c82031838000c0e000482032b800423c51e20f0066b895c059ae003b0847923c56091e0a8f0008478004ec8e3f105818cac032cac0ac028c0082c0082e0028ec064d71e6b8012ac00b20c0000)
    (blk 0x5d88c963f0491a5958126b8ac0b2c0048ac0c605605406300009230000a13313098428c0004283c666))) (br 148 (blk
    0xa31394c76108f11b8a3c0e04b70052b8a3cb09ae02d80702478084db00211e072b883c014ae5d7014395c0076090f2db883c0246e071b80b6dc00211e00531d8fc211e48f14780323c51e02c8f000847800423c00121e001531391c76213455a4780b23c004268209358d8283c00426b531391c7620adb259dcc123c0b648f0016d81c1613400014647800006c06)
    (blk 0x1460bb1392ca6213495a4780b23c00426821135898483c00426b3b1392ca6212db259bcc123c0b648f0016d962c2680002948f00000980c2484d666))) (br 146 (br 148 (blk
    0x14e231d90c24717570e0031c105d5c5800c7050e00b0018e02ae0e002138b1c5c085c38e0a2c70086123871c5c105c58e0a1c70024700764323848e0c75704063ab82831c0091c0109c0091c00a188c7e3b051a8ac0c705063800a340511ac5c41700146b43118fc760a2db018cee6006385b018e00b6c0e5a3400015018e00005c06)
    (blk 0x14e23b1192c860a3495818e0a0c70014680923589842e0028d676232590c125b603193cc00c70b6031c016d82cb46800029031c0000980c4828d666)) (blk
    0x1461f1390c76530533a59d5b5700216754590e00250e178000533a00499d0042ce8009267400050b3a0008439d000)))
  let t16 := (br 146 (br 144 (br 145 (blk
    0x176a71187c0960502a30b020d7400f91c00602a3130214b4012591c21708b958085c022e05a606005001f118fc09052616021a6801471f822e4172b008b8105c0a0c6900900460cb1f882e2172b010b8105c0b2d401200a8c008c3e2701f812009c960500288b800f89c8e003001485c00a82e00)
    (blk
    0x9f1189cae3f1daec2146ac80318240241452b8000428d0021468010cd70001391c76bb0909aa0c096006000301506b8000484d0024268012031c0009065a000ed76231392c514ae1348f0109818e055d014ae157410aba00a835d66612446800210934001506b8ccea835c000))
    (br 145 (blk
    0x29c461f3592c76c31051ab400c60a00a0512d600020a3401051a0083500007c8e3b618849d506053003000180a43ac000424e8021274010818e0008432d00076c31187c7e2896b11aa0091818e094d021d625340529a00a434d66614246800120a7400148758ccea43ac000)
    (blk 0x5387c463b1db0c42570d7151a043ac54682831c01095c00a88d0024570012031c001051a00428d00))) (br 145 (br 144 (blk
    0xa30f89c6e3f1db4c124eac853048048292370000493a00249d001296e00027258eda60a13568258280281509b8000284d001426800a537000050a5a000eda61f1391c5426e0b54010b48f0065a084dc196810cb40150a5accc4289d000412268002a137199b8a48dc000)
    (blk 0x146270f94c76c3050bc5ac54e82137153a0b5000825e00544e800a1780052a0000493a00849d00)) (blk
    0x1661f1189c763b698244d4ae2934091b8a4d0591e000913401489a00424d001291e0001213400509a00299d00)))
  let t17 := (br 146 (br 165 (br 162 (br 145 (br 144 (blk
    0x13e2711811c00602a135301071c0092438000008c7e04829031918018c040c42e0003f238a0c029046090020602480003000818ac0004a0c60004e23258140a80c6260063020308980012c8e283012809828010180540000c004062b000228318001192c7e2831a428009018d20120094000b340000b520000a0c600)
    (br 149 (blk 0x4f88c8600b015018e4e00c704061380043238a0c041601380b001018042c00006002031580011418e0008c964315018d402c00a0160020b02802801145900008b500008a0c6000) (blk
    0x27c86231f8a0c46270e55f3800092d8f9c600e5b1c012b38c000840cb63671c3396ca0e2f9c000001959cb6300001030396cce38000028309198b85c2e28309c00141884ccecca80c6000))) (br 149 (br 148 (blk
    0x166231d801c052063a38031c08188e000ec8e2830083808e01c0020602070000180040c560002506380023218ec506387005800480c70e0007001058000a1c16000028b0380000a0c700) (blk
    0x2cc7623258a0c47269165eb80010b38d6c70165b1c00a738c000480cb63671c2d99c164839c000001939cb6300002030596cce38000028310998984c2628311c00141848ccecca80c7000)) (blk
    0xb30f88c763f14818d201c00900e0014807002400964780004a1c1e0001283180014818c000a40c7000))) (blk
    0xaf1987c4e2301db1c006000231f81200a0c0004e232581400a0c00050650000270f88c76c30058000a0c0005a0005061230000330f89c463b5d801c0005060002c800283109800014181c0000)) (blk
    0x7f87c4e2f1988c08ec700180008c8600b001418000cc463b003800a0c000506070000198bc46475f812000a0c00050e0002831098000138bc662323b2c0a00050600028b000141848c0000a0ca00003e27178cc00000))
    (br 162 (br 165 (br 145 (br 149 (blk
    0x146330f8dc96531681058dc26e00b2c0028109b8014dc0a46e001f2194c5160253709b81560002c0426e000b1b802c46e0020b280001987ca6471491b921c6e53700382c6e00250b1b92dc016071b80121ca164b4000091b921c6e0020b29b8000a8527f6666e2a1371b8dc6e2153700010858dc000)
    (blk 0x5988c3e3f298b2041c6e237003960012048dc0096e049370016680000925b8000a499cb637a83962d000000000)) (blk
    0x27c6623138eca628700a5b88dc09b0000e0123700038dc00e13700083920000481c6e0002870580000a859cb637a45961d000000000)) (blk 0x29c3e23178cc6e0b0003800a48dc000a00900)) (blk
    0x47acc5e231387c6e50048029237000038002c000)))
  let t18 := (br 143 (br 145 (br 162 (br 164 (br 144 (br 146 (blk
    0x146270f812c0a0541606300dc000a4d800001f1f8120a34c8c14c03485c0007e4b16806411824006812400280069580005698001387c8e003015298582981284d80011c962d020300580180094020c000a004a5600045a60003e471f8b4d200c0041a60600030006400164180000a0c900005a600)
    (br 147 (blk 0xa70f94c0b051a8480a801a46e00053258b403609016003409600140034ac0002b500007c7e531469a42c0242c00642c0240056c780002b23c00015a6000) (blk
    0xa72387ca62d240b48b039be00014b6463182718c0082cb6400020d6322d8c18cb648b1bcc0000142cb6632000006a7196c6000005a14666e332d240002d20b31b0d86c51a6000))) (br 147 (br 149 (blk
    0x2ac3e4300580a95030150094300010c962d020b00600580094022c000a004a5600045a80003e43298b51602c0041a816000b0006c0016c580000a2cb00005a800) (blk
    0x5590c3e3f16918601961ce70000a5b2318c176c800406631800106ad8d8c80b6632c189e600000a06632d8c00003576cc64000002d0a33170b85c5a180005a416676651a8000)) (blk
    0x5589c3e47218a94c0c016000300580080c01600030011458e0008a0c700045a600054a600054a8000))) (blk
    0x14627198ac3e03f658140007ca605802d0002b0f90c016002d0002d0b0000198ac3e3f5f812000b4000b6000b482c00009c56330f8fd8e003000168001458000b428c0000b40c0000)) (blk
    0x136b31588c4e1f01db2c0a0003e3f0240168001387c8e00300168001681800008c4e1f1db4c0b0005a000590005a416000056271187c76c30058000b4000a0c0005a14600005ab00004e23158cc00000)) (br 164 (br
    162 (br 146 (br 149 (blk
    0x27c66232b91c7628301058e35c016070000180835c000657001895c0046431d8a2c040638d700181c00016020d7000595c0162570010182c000066231d92c541ae03058f35c0165d700066eb80cae058b2b8000c164dd74000052b9375c00416031c0015064decccea835c777410657000104595c000)
    (blk 0xb30f88c7e3b16406eb895c0b0e000480a570026b81235c00506480000a4d70001453196c77032c388d000000000)) (blk
    0x146330f89ca63b16c066b895c090e000580a57002eb81635c001b9000014bae0002d8b00001507196c7748b0380d000000000)) (blk 0x2cc561f1388cae03002401452b80016002c00)) (blk
    0x7f88c4e1f158ccae0b002c01452b80012000c000))) (blk
    0x538bc561b7f83d66230f812c05a0003e4701418000a0c000461f2180a2c0005a0005160001f198000cc3e000231980008c1eff0da7c6653016c001458000b4000000b42c480000561f0dbfc1ea3198ec050e00028b0001418000000a0c162380002d8002b178cc368f7f88c3e3f016400168001418000000a0ca4600005900059000))
  let t19 := (br 142 (br 143 (br 144 (br 162 (br 163 (br 145 (br 146 (blk
    0x28c3e2701f8120a42c0c601a600210607000001392c0a05196260960192260004b1f8b203404c14003205400120032ac0002b2c0007c4e4700180a52c2c12c05226c0008e3f164081802c00c0029010600048014ab00012cb000272392c596a00600094b500500103000168180000a0ca000059600)
    (br 147 (blk 0x4f89ca605828c8f0878123c01926e000531f8b2036043c0b001902b00090019560001591e000272992c5196a0b00a0b001a0b00b0015a800015b80001596000) (blk
    0x27c8e27298b22c43ca0e0b37c000256c1e5f182af8c0041cb60f00004a6d8d7c1e05b2f941c6f3000004d5f2d8c0000521cb65f07800000b224ccdc665921e0002c90b31b0d86c5196000))) (br 147 (br 148 (blk
    0x5589c76007014a47823c091e0148d70001d8fc59020e008f00380052021c00090029560002591e000271d94c591e5807000864781c000e000d8002d870000143960000b23c00) (blk
    0x2ac96271d8b24c23c0658b35c000436c1e5f180197c6001bb60f0000866d8d7c1e05f2d80cb073800004832f96c6000019bb65f07800000b242cceccb223c0005912662613098a323c000)) (blk
    0xab0f89c8e3b14a581801c000600700083800c00060012871c0009418e0004b2c000a52c000a523c000))) (blk
    0x5187c5e2b13810d7e04800272981600b2000ac4e3b003800b2000b360000bc562721b2c0a000590005b0005921600003e2b1789c86c70018000b2000a1c00059126000059a0000)) (blk
    0x13eaf1588c3e2701dafc090004e4b0280164000f89c8e003001640016680001187c4e3b69816000b2000b4000b242c0000ac3e23138ed76007000164001418000b224c0000b21c00003e23178ac00000)) (br 163 (br
    162 (br 145 (br 147 (blk
    0xa71587cd64b218b403705ac0b1600050096b002b58143ac003e53218b603505ac0a1600058096b002f58163ac001ab0000561f218fc521d603038f5ac00e5eb0006ae019ac0b0e6b002e8181ca68000096b2ea0008181c7000521a2fb333a90eb1ddc4ab58000257ac000)
    (blk 0x2ac4e1f2390c50601071c75801c1600003008758000cd60030b5800b40c000021066b0001486f96c4f5070589d000000000)) (blk
    0x13e2b1388c76431438040c71d60030580001c021d6000735801c2d6001030380000421cd60002d870000144af96c4f032c588d000000000)) (blk 0x2bc56271187cd65000300144b580016001c00)) (blk
    0x7f88c3e27158bcd607002c0144b580014000c000))) (blk
    0x9f198ac3eff07a9c462f01d80a1c0005e4701418000a1c000462f1f80b2000b2000a0c0004e230001789c000462f0001183dfe1f5789ca602d8002c8002870000001643843c000056270fbfc1ea31790c05160002870001418000000a0c0e1380002d80033158bc3e8f7f88c4e4b016800164001418000000a0c92600005a0005a000))
    (blk
    0x5988c3e63579fc369f538ac0a602d8002b1f80b2000b6000ac004e002b000dbfc3eab138ec050e0002c8002d8000002f138000bcc69f4dbfc56272580b4000b2000b60000000b3623c0000562f31a7d36ff0f89c8e0283000164001680000001418000b522c00009c462f31bfc3e9b4f8ac86028b00016c001680000001438000a0c0005ab180000))
  let t20 := (br 145 (br 147 (br 148 (blk 0xab358cc6e5321862e9051602c0014828b0160021370581600516006902e500830500250006309050029050084dc00) (blk
    0x2cc56132594c1364828a0b00348226585002137282c00a28004e120a00d20a0109b80029070500870500644c00564b21886c2e51402c003182260b028004a2805800514008702e5006305002500083070500270500644c003184828014828042800))
    (br 146 (blk
    0xb30f86c8e4b109858d818140042c64c060500099b28018006d40082c4c6c024c6c0464c00426163602163601336001f2390c43627170600b0008dc5c1802c0031360b0018002e0c0043727170327170217004273717023717031360020939b3993314010eb4f5a027ad00)
    (br 144 (br 148 (blk
    0x6394c13362134f1a9a478053c696a809e4b5304d1b000d09a78e2c70e0f00a78e1c716404f058e1c7016070d80084dc9e0b22a00594dc0029e48f0383c00e4b7002781c92700000213704e2790c73c86e37084e2783c639e0f1b8dc319e531b0d8dc613462636214b678c6c29e31b0d86857d9e39b0a78e6c36214f0383c361b0d86c)
    (blk 0x228506d4c064cc550008471074c00473ca60000)) (blk 0x50c49dca058e0431022c7003123e38390b200086782c70000)))) (br 146 (br 148 (blk
    0x166232b91c7611b238b8300380086e2e0c00e00189b03800c0017060011ba38b81a38b820b801239b8b821b8b8189b001190c761a3938b8700580084e2e2c00e0010b870058002e1c00327471702471704170034727170427170217004372717032717021700)
    (br 144 (br 147 (blk
    0xbb25882e464c9e3031a478073c7163d8f02780c716380b018e00464c19e34b031c2792c0c60064930004e791702c709e48f2c781735c0039e0b22e02c584c009e4831dc00000644c4169e413067904c26120b4f189833c626130527963c26130984c412737732decf1dca78ece2473d9e0f18e783c77239e0318984c67)
    (blk 0x2482e6c0c603166106380209bb98318004e780c60000)) (blk 0x50c85e05c58e024ee42c8003214640408b1c0086782c70000))) (blk
    0xa30f8cc76530c5ca1079601c00211e2370381600295cb00e0020f2c00c4785083c0121e20f0091b800643c11e20f00847883c014ae0019240bc20b8f05c10b3a39d012ce8018a140f0a2e0092212c7800284cc1e00f0ae00092797000007c324171e0b871c051dd0383c00241660f007821c700419e071c0000c920986c6)))
  let t21 := (br 146 (br 145 (br 144 (blk
    0x9f1185c8e3f091858d818120028c66c900600219701812006d20042c8c6c028c6c0865c002461636041636013360023258fc146263690a0042632e504801193242800da40049918d80918d810cb80028c4c6c084c6c0464c004162636012636023600)
    (br 147 (br 148 (blk
    0x1863f0d0b842d3c70e3831806791714c13cb1e0707801cb2e0020934f1a9ac78053c60630707813ca606305030b80042f3c063871c0380c70019e545c05d4004f28189e00000342e10b4f0785c19e0f0b85c42169e3170678c5c2e10cf2e0b85c2e17084dd1dcd39b3c7749e3b389a5b6790e93c867439e58f0b85c67)
    (blk 0x282506d4c064cc550002471074c00473ca60000)) (blk 0x5084d9cd818c062cc20c7002133e38398318004e780c60000))) (blk
    0x13e33118fc7611b0ba0f2403800623c42e070240052b9201c0041e480118f05d0780623c41e00a57000847863c41e0098f10780685c002417361e18b30b81a1b84dc0286e00234171e0b871c051dd0383c00341460f007821c700419e071c0001984286c3c369603466491e000a1a307803c39600439e4b00000a18f18985c))
    (br 144 (blk
    0x9f118bca63f04d8a107921600643c42e584801237242c01079200243c3641e0118f10780685c00131e10f10780643c41e01237000c47843c41e0090f10780483c0021346641e4b0218f07872c00268bc606491e0021cf2580001788c1428361e193314021b3899c064ce0014260001326000)
    (blk 0xa30f862491083cb80421e0f0ae00049179010963c00429e5c000009a30002190f0b8c6c)))
  let t22 := (br 183 (br 149 (br 147 (br 145 (blk
    0x2ac66130f9ac4313f140b0004a2800a004cfc500644c00661f1b82875e28a00328b0028034af1130109b8007c3412f140b0004a2c00a0104bc4dc012800134260000) (blk
    0x13e331595c3218720f03800283cb0041e010c391b80295c00342ce8b8b00085c38002e0859d1702170032148662b1d84c260022b198ec26130009882cc564b1c98002c06130006e498000284cc564b1c98015c2906130001081924c0000))
    (blk
    0x5587c662f0d84872e17060018b870005c10e5c2e0626c005e211a385c180062e2c00170324709b0085c008d058000178843ad36060009b5001b010eb4c980266c0024360005e2118c1f1991c6e1b0005987c8e370d800dc13661f2986c360050b0d80062ca360000991f1994c361b000d8521c36000190724d800004683c000))
    (br 144 (blk
    0x558bc461f0b82854e36a0023690036042a7197008c98007c2418f1b030004da400d81063c65c01336000a11b00001f084cdc83c900341e070010780266e4ae01a1700084d8001187c5e0994f9079600483c90041e0194f90b8048dc0013246000014360001236000)
    (blk 0x15e23048d20f8ac7e3970011587c7e3970035886ac3e430b85c00a0617000ec385c000432561f2185c2e0017081945c000320e030b80000846c0006483c000))) (blk
    0x29c5e231987c6e2b0982695e0003e2b3586285e0004313f0002b0f8cc3621923800104b1c000626c003e2b118ccae1a12b80008d25c0006250e00041ae00330f88c5e2b0b82653e000231bf000120c7800050a9c000685c00))
  let t23 := (br 165 (br 161 (br 146 (br 148 (br 149 (br 145 (blk
    0x16623023800c02436ce4f1800f386c0043ce1b0001190c01601a146727900059c80042ce4000219432380c01606718018c02c80060b000580042c0600030005800642c060003000580040c000) (blk
    0x5988c76007008d0799c9e0f0013395c0034ce5700008d238ec060070338c01c1e003180181c000e00207018000c0006002183038001c000600187000118648ec8607005819c8016400707802c0e00070010382c0016000b00090581c000e00070010580008460c60000))
    (br 144 (blk 0x5788c2e471f84865c0604801830338c00c00432e03000c180004865c0002436000463b1f84685c0e048020703383c00e001a170380081c0002342e00011a0f000090c385c0000) (blk
    0x17e2f1190c342e1670393c1e030b813c06300072783c00ce4f03965c000042ce03278c1c2e04f0383c00064f1803393c0651700000b393c060713c0000000685cd2e3b219030b800006841c2e00001a170b85c))) (br
    149 (br 145 (blk 0x166230991c9621193018140060c0ce30030008c980c0030600021193000108d8001190c9621913058140042c0ce400b000c8982c002160002191300010ca000108c584c0000) (blk
    0x32c66231d8644c4ce0b27900c2604f018c002c9e400672782cb26000012670193c6161302782c800064f1803393c06493000013393c060b1dc0000000649bd263b11a0309800006482c26000019130984c)) (blk
    0x2cc5e23258fc432e153a8008c9920074e0432e00119300108d80008d3d8000865ec000))) (br 148 (br 149 (br 147 (blk
    0x598bc6e3b298648dc0e058020703383c00e0012370380081c0003246e0001920f0001790ca61a137058160042c0ce400b00109b82c002160001a1370000d0a0000d0838dc0000) (blk
    0x698cc5e47109b879c164f2038dc09e07078002c9e400672782ca6e000011e70393c1e0b1b813c16400072783c00ce4f0392dc00003ce4f0581c270000000121df5b86c36121871b800008462c6e000012371b8dc))
    (blk 0x5988c5e531f8685c29f5801237240127c0685c00246e001920f000090c5a0006842d000)) (blk 0xa71788c6653258644c4af58021372800abc0644c00426e002194000211874000c903a00068ce00))) (blk
    0x1561f1399e5e3311811c006002321802c00423160000033118ec00e0012183000000d083800000cc46000331788c2e211970000c90b8000865c005e271988c26121930000d089800074e0232600230f89c662f1b8468dc0004326e00024f80abc084dc00))
    (blk
    0x63a9cde2b0f8cc5e23023800c00463b0038004861c000005e2321802c00423160000019207000001788c661310c8980008464c0003226001f118cc5e370c91b8000684dc000426e0015781587c6623000001587c666f1788c2e1219700008d0b80000685c003a7024f81587c4e6f1988c0000000))
  let t24 := (br 143 (br 163 (br 161 (br 144 (br 147 (br 148 (br 146 (blk
    0x14e2f01d801c03217be4f1c006f8e00437c70005e3f024084daf93c6003be170004ef85c0002317e3b2403817c600e384b0487000380021c9009000e0018c8700038001c0019000) (blk
    0x15e2729816026517c9e40015f1b800657c6e000099531f921617c60960b809b00b002b900900b00329b00b00b00290004e190bb2981c0b0be385c0071c2c38001c0010e58058058009587000380160041c000321b80000))
    (br 145 (blk 0x2ac4e131f92c12326485001c85f1824008c99200720002464c00012360004e532582644cb0a002b0be4058019132c00ac0004c898000265000024764c0000) (blk
    0x32c56271d8464c1be4cf1ac9813cb80099e3005f27920c26000018df2e79124c09e4b005cf2002f93cb1613000006f93c9b770000000190cf498ec46324c0000321b26000011930984c))) (br 148 (br 146 (blk
    0x2bc4e1b1f91c213364803000e42f8c1200266c9003900021336000109b000271d91c231360700180021c0be3807000c4d81c0010e0001189b00008c5c00084c386c0000) (blk
    0x18e2f1394c133615f2678c1c3604f038e0133c600be4f268d80000657c0e4f1e4d813c96000e4f1c02f93c0e0b0d8000057c9e4871bc0000000625fd3637184ca4d800006241c360000099b0d86c)) (blk
    0x558bc4e47258464c1c7030004cd940078e0232600099b00084d80008c7b8000265dc000))) (br 147 (br 148 (br 149 (blk
    0x15e2b3594c861894580b000ac2f90160025acb002b00031280003128000563b218642e1c0160008702f8e01c0021d607000438000642e000642e0006421c70000) (blk
    0x618bc563f04b5877cb9e40735813c0e3805cf2002f93cba8000023be07278f7ac09e5c0007278e017c9e07018e000077c9e58717c0000000427ed72e17048ee0000084c38e000043ac77)) (blk
    0x5789c5643258644c13f0b0004b5940047e0322600096b000c4a000048cfc0006427e000)) (blk 0x27c56271790c8e10eb0d1c0c0031360b00051c0626c0021d600190b800109a38000c491c00063ad00))) (blk
    0xb31187ccf2b1789c07e0480271d801c002139000005e272981600265600000643600000bc4e0002f1589c26109930000c4898000464c00561f1789c360919b0000c84d800078e0313600271187c562f358463ac000132d600011f8051c043ac00))
    (blk
    0x61accde230f89c562f01d801c005e5302c00c86c0000178ac7e0480091d8000010987000001789c561304c8980002464c0003226001f158bc4e1b084cd80004626c0003136001e381187c5e2b000000f88c4e6f178acd61896b0000c8758000043ac00147011f81987c466f138ac0000000))
    (blk
    0x9f47bbc3e2b1388c662f01d801c005e43005800642c0000662f23800c0023060000118300001988c5e3f024008e400008e400008ef99c0e4f2d3c0000000008c4e331794c0b0032b000032b000032b000023be670393c92700000000033158bc4e230980c009003226005800b000f8ac6623138000000ac4e1f3788c6600000000f518cc3e6f1589c00000000))
  let t25 := (br 143 (br 141 (br 164 (br 161 (br 145 (br 147 (br 149 (br 146 (blk
    0xb30f812c0a01436c64f1800f184c0043c6130000f90c01601a0be3278e0038c70041c63800218c3259402c0c6305300b1c2858002c001165005000b0004c5940140140062c000) (blk
    0x2cc3e5302c04d0798c9e0f001318dc0034c637000050e594ca0b0c63058f02982e802800eac02c02800d2ac02c02c0128000f86830ca6580b0318e163c0163858b000580022cb00b0016000a0b2c02c02c0105800068363c0000))
    (br 144 (blk 0xab0f85c963f050cb9412007418c60a00432e5001d0000a197000050d8000f94c7e09a172c24012c3183c0b00342e5802580009a1700004d07800028765c0000) (blk
    0x17e2b0f90c432e0e32a78d65c09e58f002a78c018c9e5030b80000638cb9e0f28b813ca600b9e0f003193cb0e17000007193cab4f00000001a0db4b8ec86345c0000341b2e00001a170b85c))) (br 149 (br 146
    (blk 0x2cc3e1b2591c413365003000e8318c1400266ca003a00041336000209b0001f2191c431360b00180022c0c6380b000c4d82c001160002189b00010c5c00104c586c0000) (blk
    0x18e330f94c13362632a78c2c3604f058e0153c600c64f2a4d80000698c164f1e8d813ca600164f1c03193c16070d8000098c9e50b1bc00000006281e3637184d28d800006282c360000189b0d86c)) (blk
    0x598ac3e471f8865c18f030004cd920071e0432e00099b00104d80004d398000863cc000))) (br 147 (br 149 (br 148 (blk
    0x1662b2b94c7618a572c038009618c1e05800a572c012c000c52b80006283c00056431d8682e2c00e0008b0318e02c0041ae0b000458000682e000682e0006282c70000) (blk
    0xbb198ac960a570f1973c1e0b2b813c163805cf078018c9e5cd7000010f182c9e3dd7027963c00164f1c03193c16031c0000f193c165838000000050fbae4c260a1dd70000104c58e0000295c77)) (blk
    0xb30f8ac763f0d0b837e0e000a5724012fc0685c0014ae0018a0f000050cba0006825d000)) (blk 0x29c561f198ec8e189b125c1c0041ae0300065c0626c0041ae001a0b800209834000c501a000626e00))) (blk
    0xaf1189ccf2b1987c09605001f21802c00413a000003e332981600629600000269600000cc3e000331587c2e209970000c50b8000685c0056271987c360a19b0000d04d800071e03136001f1189c662b2b82695c000431ae00025f8065c0835c00))
    (blk
    0x5fa9cde2f118cc561f025814007ca605800a1d800002b0f90c016002098b000000d06c0000158cc3e1b104cd80008626c000313600230f8cc56570c52b80006835c00014ae000cb81788c662b000001788c666f0f8ac2e09a17000050cb80000685c0038f025f81789c466f0f8ac0000000))
    (blk
    0x4da7dde231987c5e2715814c0b00563f024004e4000138ac76007000c4380000621c00005e271592c0a0013a0000139000013c65f2e7920e0000000004e1f178ac8600b000c4580000621c00001316000009e32f973ca5f00000000033178ac4e1f0d9401200626c000e000b00118cc5e1f1380000007c6623378bc4e00000001f5789c466f0f8cc00000000))
    (br 141 (blk
    0x1368f7789c3e2b1788c66043005800cc8e0030010c1800008c663b003800681c00003406000023178cca605801a580001a5800021e33382c9e513800000000178ac46332581400874000087400008740000879cc60b2780c070000000002f158cc461f0b94000c00342e005800700138ac5e1f1180000007c56273788c5e00000000f518bc4e6f0f8ac00000000)
    (blk 0x3bc3e231387d1e9b598bc0000000000)))
  let t26 := (br 142 (br 143 (br 162 (br 161 (br 146 (br 144 (br 145 (br 148 (blk
    0x1462701f81202483cb64f0780096c2e00125b0b80009c8e00300905ed93c7001b61b00106d86c0002148e3f2401816c7091e0031c019201200920c0006004800a483000180120080c000) (blk
    0x5388c960500a145b27900056c2600215b0980008251c96500302d8e15000c7006500500150300018014004340c0006000300068001182852c7e48505b20247815013401400552012014004934014012009400084323c0000))
    (br 148 (blk 0x146272b8fc7610a5724038009216c1e04800a57240124000852b80004283c0004e471d8482e0c00e0008302d8e00c0041ae03000418000482e000482e00042935c0000) (blk
    0xbb1189c9620d70ad80c9e3cd7027923c00064f1c02d93c060b1c00004ad933c1e032b813c063804cf078016c9e4dd700000ad93c064838000000050abae4c260a14d70000104818e0000835c77))) (br 145 (br 149
    (blk 0x9f119ac8e431085c1802c0010605b1c0180043ac06000830001085c001085c001192c862094500b000a82d90140025aca002a00041280004128000412a80000) (blk
    0x6188c3e3f0875896c064f1eb5813ca800064f1c02d93c06071c000052d953c8066b02780c700a9e4005b279570000096c9e50317c00000002494d72e170492a0000085018e000043ac77)) (blk
    0x9f1388c863b106b84ae160010eb038002ae041ae0010eb000905c0008515c000824ae000))) (br 145 (br 144 (br 147 (blk
    0x9f138dc7e530491b9216009216c1e04801237240124000491b80002483c0004e4b298284dca0b002a0b64050021372800a8000509b800028500002492dc0000) (blk
    0x6987c4e47109b836ca9e44b7027923c00a9e4005b27942c6e000010db26783ca6e04f2a0026783c00b64f2438dc00001b64f2689c00000004832d6e1b0d84832dc0000421a6e000021371b8dc)) (blk
    0x5189c3e4329884dc12f0b0004b5960045e0426e00096b00104a0000490bc0008425e000)) (blk 0x2cc3e23138eca61237061c1c0014ae5802438091b800295c001241e0001209340005089a000299d00))) (blk
    0xb3158bccf231387c09605001f1f812002852000009c3e470018008434000004832000008c3e0001f1189cae092570001086b8000835c00462f0f89c6e10a370001049b800090e0426e0027158bc461f358285ac000241d60000ab808bc043ac00))
    (blk
    0x5daccde2f1588c4e1f025814007c7e04800a14800001f1391c0060010a03000001086800001187c4e370491b8000284dc000426e002b0f88c4e570852b80004835c00041ae002438178ac461f00000178ac4e6f1187cd62096b000108758000043ac0022f00ab8198bc566f1187c0000000))
    (blk
    0x11eff378ac662f1387c460470018008c96050021500001f118fc0900249000042900003e27118ec00e00120700000924000093396c064f0580e0000000004e2f0f88c8600b001085800008540000841c000042ce5b0193ca4f0000000001f1988c5e271b92001c00426e000b002801589c5e330f8000000cc5e2b3787c4e00000007f1387c566f198bc00000000))
    (br 143 (blk
    0x4dbfcde2f1388c662b0f812c0a003e5302c0052c0001587c8600b001045800008360000ac661f23800c004106000020830000107196ca9e0b09c000000000cc462b0f8fc090014900001490000419000041b6632a780c4f0000000002b1387c46332b82c00060020d7002402c0178ac4e33118000000cc562f3788c4e00000007f1388c5e6f198ac00000000)
    (blk 0x3bc5e271586d1eff1187c0000000000)))
  let t27 := (br 142 (br 143 (blk
    0x4fbfcde33178ac461f1380fc09004e4b028004a80000f89c8e0030008418000043400008c3e27298160025600002560000437cb64cf29bc0000000007c5623138ec00e0010870000084180000421c000012be5b26780c770000000001f1589c5e233580c000e0010eb002c0280198ac3e2f118000000ac5e333788c3e00000007f0f88c666f178ac00000000)
    (blk 0x3bc561f199fc1e9f518bc0000000000)) (blk 0x71bbc5e33119fc3e9b5589c00000000000))
  have done : (∀ i : Fin 11,1≤x i) → (∀ i,x i≤12) → (∃ m : ℕ,cost x m≤16) := by
    refine split_box x _ _ _ 0 2 ?_ ?_
    · refine split_box x _ _ _ 1 2 ?_ ?_
      · refine split_box x _ _ _ 2 2 ?_ ?_
        · refine split_box x _ _ _ 3 2 ?_ ?_
          · refine split_box x _ _ _ 4 2 ?_ ?_
            · refine split_box x _ _ _ 7 2 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t0 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t1 _ _ low high
                decide +kernel
            · refine split_box x _ _ _ 4 4 ?_ ?_
              · refine split_box x _ _ _ 7 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t2 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t3 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t4 _ _ low high
                decide +kernel
          · refine split_box x _ _ _ 4 2 ?_ ?_
            · refine split_box x _ _ _ 3 4 ?_ ?_
              · refine split_box x _ _ _ 6 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t5 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t6 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t7 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t8 _ _ low high
              decide +kernel
        · refine split_box x _ _ _ 4 2 ?_ ?_
          · refine split_box x _ _ _ 3 2 ?_ ?_
            · refine split_box x _ _ _ 2 4 ?_ ?_
              · refine split_box x _ _ _ 5 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t9 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t10 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t11 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t12 _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t13 _ _ low high
            decide +kernel
      · refine split_box x _ _ _ 2 2 ?_ ?_
        · refine split_box x _ _ _ 3 2 ?_ ?_
          · refine split_box x _ _ _ 4 2 ?_ ?_
            · refine split_box x _ _ _ 1 4 ?_ ?_
              · refine split_box x _ _ _ 6 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t14 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t15 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t16 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t17 _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t18 _ _ low high
            decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid t19 _ _ low high
          decide +kernel
    · refine split_box x _ _ _ 1 2 ?_ ?_
      · refine split_box x _ _ _ 3 2 ?_ ?_
        · refine split_box x _ _ _ 2 2 ?_ ?_
          · refine split_box x _ _ _ 4 2 ?_ ?_
            · refine split_box x _ _ _ 0 4 ?_ ?_
              · refine split_box x _ _ _ 10 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t20 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t21 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t22 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t23 _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t24 _ _ low high
            decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid t25 _ _ low high
          decide +kernel
      · refine split_box x _ _ _ 2 2 ?_ ?_
        · intro low high
          apply search_boxes x _ leaf valid t26 _ _ low high
          decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid t27 _ _ low high
          decide +kernel
  exact done positive cap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Weighted cuts for eleven nonempty classes on representative 2. -/
lemma weights_1 :
  let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(1,5),(1,8),(1,9),(2,6),(2,7),(2,10),(3,6),(3,8),(3,10),(4,7),(4,9),(4,10),(5,6),(5,7),(5,10),(6,9),(7,8)}
  let cost (x : Fin 11 → ℕ) (m : ℕ) := ∑ e∈E,
    if m.testBit e.1.val=m.testBit e.2.val then x e.1*x e.2 else 0
  ∀ x : Fin 11 → ℕ,(∀ i,1≤x i) → (∑ i,x i)=22 →
  (∃ m : ℕ,cost x m≤16) := by
  intro E cost x positive mass
  let mask : Fin 42 → ℕ := ![30,60,62,90,94,126,154,158,190,202,210,218,222,308,309,316,318,338,342,369,372,373,374,382,556,557,572,574,650,654,684,685,686,702,805,812,813,820,821,828,829,830]
  let missed : Fin 42 → Finset (Fin 11 × Fin 11) := ![{(5,6),(5,7),(5,10),(6,9),(7,8)},{(0,1),(1,8),(1,9),(6,9),(7,8)},{(1,5),(6,9),(7,8)},{(0,2),(2,7),(2,10),(3,6),(5,7),(5,10),(7,8)},{(2,6),(3,6),(5,7),(5,10),(7,8)},{(1,5),(2,6),(3,6),(5,6),(7,8)},{(0,2),(2,6),(2,10),(4,7),(5,6),(5,10),(6,9)},{(2,7),(4,7),(5,6),(5,10),(6,9)},{(1,5),(2,7),(4,7),(5,7),(6,9)},{(0,2),(0,4),(2,10),(3,6),(4,9),(4,10),(5,10)},{(0,2),(0,3),(2,10),(3,8),(3,10),(4,7),(5,10)},{(0,2),(2,10),(3,6),(4,7),(5,10)},{(2,6),(2,7),(3,6),(4,7),(5,10)},{(0,1),(0,3),(1,9),(3,6),(3,10),(6,9)},{(0,2),(0,4),(1,9),(3,6),(3,10),(6,9)},{(0,1),(1,9),(3,8),(6,9)},{(1,5),(1,8),(3,8),(6,9)},{(0,2),(0,3),(1,8),(2,7),(2,10),(3,10),(5,7),(5,10)},{(0,3),(1,8),(2,6),(3,10),(5,7),(5,10)},{(0,4),(1,9),(2,7),(2,10),(3,10),(5,6)},{(0,1),(0,3),(1,9),(2,6),(3,10),(5,6)},{(0,2),(0,4),(1,9),(2,6),(3,10),(5,6)},{(0,3),(1,5),(1,8),(2,6),(3,10),(5,6)},{(1,5),(1,8),(2,6),(3,6),(3,8),(5,6)},{(0,1),(0,4),(1,8),(4,7),(4,10),(7,8)},{(0,2),(0,3),(1,8),(4,7),(4,10),(7,8)},{(0,1),(1,8),(4,9),(7,8)},{(1,5),(1,9),(4,9),(7,8)},{(0,2),(0,4),(1,9),(2,6),(2,10),(4,10),(5,6),(5,10)},{(0,4),(1,9),(2,7),(4,10),(5,6),(5,10)},{(0,1),(0,4),(1,8),(2,7),(4,10),(5,7)},{(0,2),(0,3),(1,8),(2,7),(4,10),(5,7)},{(0,4),(1,5),(1,9),(2,7),(4,10),(5,7)},{(1,5),(1,9),(2,7),(4,7),(4,9),(5,7)},{(0,2),(3,6),(3,10),(4,7),(4,10)},{(0,1),(0,4),(3,8),(4,7),(4,10)},{(0,2),(0,3),(3,8),(4,7),(4,10)},{(0,1),(0,3),(3,6),(3,10),(4,9)},{(0,2),(0,4),(3,6),(3,10),(4,9)},{(0,1),(3,8),(4,9)},{(0,2),(0,3),(0,4),(3,8),(4,9)},{(1,5),(1,8),(1,9),(3,8),(4,9)}]
  have correct : ∀ r,missed r=E.filter (fun e => (mask r).testBit e.1.val=(mask r).testBit e.2.val) := by decide +kernel
  let leaf (s : ℕ) (lo hi : Fin 11 → ℕ) (a : ℕ) :=
    let h (i : Fin 11) := min (hi i) (22+lo i-a)
    if s<42 then decide ((∑ e∈missed (Fin.ofNat 42 s),h e.1*h e.2)≤16)
    else false
  have valid s lo hi (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (check : leaf s lo hi (∑ j,lo j)=true) :
      (∃ m : ℕ,cost x m≤16) := by
    have force := tighten x lo hi mass low high
    by_cases cut : s<42
    · let r := Fin.ofNat 42 s
      refine ⟨mask r,?_⟩
      change (∑ e∈E,if (mask r).testBit e.1.val=(mask r).testBit e.2.val then x e.1*x e.2 else 0)≤16
      rw [←sum_filter,←correct]
      apply le_trans _ (of_decide_eq_true (by simpa only [leaf,cut,if_true] using check))
      exact sum_le_sum (fun e _ => Nat.mul_le_mul (force e.1).2 (force e.2).2)
    · simp [leaf,cut] at check
  have cap (i : Fin 11) : x i≤12 := by
    have hx := sum_erase_add univ x (mem_univ i)
    have low := sum_le_sum (s:=univ.erase i) (f:=fun _ => 1) (g:=x) (fun a _ => positive a)
    have size : (univ.erase i).card=10 := by simp
    simp only [sum_const,size,smul_eq_mul,mul_one] at low
    omega
  let tip (s : ℕ) := BinaryTree.node s .nil .nil
  let br := @BinaryTree.node ℕ
  let blk (code : ℕ) := Nat.rec (motive := fun _ => ℕ → List (BinaryTree ℕ) → BinaryTree ℕ)
    (fun _ stk => stk.headD .nil)
    (fun _ go a stk => if a≤1 then stk.headD .nil else
      let b := a%16
      let index := if b<13 then b else 13+(b-13)*32+((a >>> 4)%32)
      let s := ((0x8c9eb4ca09190e03ce17212906010a1c1311bfc0180db9c11fbebdbbbab7bc20162815a0981d252308058f8e1eb8141291a792101ba28ba8a39baba4a696951a260f24a1a5908d979d9c999aa9aa000c22070489880b9493828a838487868580812702 : ℕ) >>> (8*index))%256
      let rest := a >>> (if b<13 then 4 else 9)
      if s<128 then go rest (tip s :: stk) else match stk with
        | l :: r :: tail => go rest (br s l r :: tail)
        | _ => .nil) 201 code []
  let t0 := (br 149 (br 139 (br 148 (blk 0xd3c27ec1024140d906b8a81884be0580a9bd20d76f2934281b20d72e8417589a520da6f13681a4d) (blk
    0x368d017a8389533a41b02c083d0a06c83587b05d072ea8f4a99d20d8670503641a3d4ea349c542058281b20d4306802838c0b0503641a02f2715082eb1b641a3d72ea9b60bac6d1e92b39cbac6d1ea9b5cba3d468fca0581cbaa6d9069360bac6d72ea9b49a505d66f29b49ac6d82e9349cbaa6d6368a9b5cba3d))
    (br 161 (blk
    0x1cb04e80fca0581dbd4de500608a06b8a13428dae84d00626943f9dbc1140d126da3405e4e2a10cea67300283d0360507a146d841e8028f49ddd0ce07a0688f53a8d281716050a3683c0d03541802281ac0a0146d500278156750342281aa00a00f06da0684503400a1cdb40d6007a06b00300439b681a0f40d00)
    (blk 0x71d9609d0602871176f0451b402d1a0a04f0230ce07a368013c1b68daa01146d600a368439b68da0f46d00cb060200b502002781000))) (br 171 (br 139 (blk
    0x6f011a02f71250a6740a33814119d50ce007772b38a99c03dc4e80fe049829bce28de06046f53b78021fccde2a6f01353a8d28171a436a83003028040b8d21b5801140009e06901a23148ce66702802803c0d2034022919c00050e3480d117a406ab7818018021c6901a00f48de000)
    (blk 0x65b9609d0821a76f21341c40981dbc0c0168d0721a86720f4204094219c0a0050e3486d117a43688d21b401e28da348de008a46700063af01c86a19c0040190434ede002002871000b00)) (blk
    0x1fefbaf011a0e24a10208ce0c4e84093038823780a1c690da22f486d11a4500008711710bc046838862742042043dd2dbc0721a8100200c821a710020028100b00c00)))
  let t1 := (br 139 (br 149 (br 148 (blk 0xfb6c13a30fea706921fa5fcafe1437f483466ba2f5d297f2bf850dfc23ceb14e8c0d3d7508fc22f5d1b181711) (br 168 (br 147 (blk
    0x28d117b89285257a066bc090275e0810540a817483424c1a00950ce3af045782a241a222eee25675257845519c03d) (blk
    0x28d4eb8940d22834cfd20d0590699f824c1a22b27e33f021c9f8006a050d41b20d15068ac83406054e41a0024f0340d52e8c3fa9141a0d26835e0681a31480d112693c0d034562bd480d00a8af0345e0681a0b480d101))
    (blk 0x3ceb468b8a5157a2bc04a2e002517083940d203446044a290fc2348a7e111a481111b714a21111711))) (blk
    0x77bedbc0468b8a5433899e10cf0a281000c4e8c0d3a12934549a2422846a7e111174211117812a45068888945257846914e5c7e00000810cb181a7111b714a81111711bc1f6fb9c52a0444447dbeec81a711171011))
    (br 149 (br 161 (br 168 (br 147 (blk 0xe0235c4869205ca01d0085096e83401401205ca00a00e43500d40682a000128baa2bc01490ce000) (blk
    0x389d81a742690a93641a0428b24dc6b7400271a2d100059c6834001c851649b8d109c68802ce344000851671add000000a78069213549a284d26c10a63444492549a2224d821711724592688893449e06901a231495e11a4590680003d403501a1021508a6d1000))
    (blk 0x1cb1e753c0a10a83448460844845e048460469e04446f9cf442902224225502234902e0007107a81111)) (blk
    0x3edc75e0390d41b50da1082e002a8170b85d5082e000c4ebd41b48509a10428a2e00210a82146e9b4009145c000502014f06d1117a2810000bc0721007a8368005e3b05cf4420002e7a8211111)) (blk
    0x6e5b83bdf6b90d4088954088d240b8001c41c43db80e42002ef6ef65b90434e2234e842a4d021042100721007a8100082100810811)))
  let t2 := (br 146 (br 139 (br 149 (br 147 (blk 0x93b011a2eeea8069227a5dccee143774834667a313d297733b850ddc23bec1468b8d44f5093c2313d1c171811) (br 167 (br 148 (blk
    0x29d11fc0930525b9c66dc08e276e0710640a70f483424c1a0094ede3b703db829e41a2230fe266f525b84591bc04d) (blk
    0x29d46c0938d23034d3d20d069069a7824c1a22d29e34f021ca780069c50d81b20d16068b483405c58e41a00250e340d62e8bbba9181a0d1e8361c681a2f480d111e9438d03459edd480d00a7b703461c681a0d480d101))
    (blk 0x3bec4e8c0a515b9edc04c1e00260f084138d203445c449e913c2348c9e111a471111c814a21111811))) (blk
    0x77a4ecb04e8c0a53b7897e0ebf0a271000b468b8d42130f4587a2422846c9e111184211118712a4606888893d25b846918e5c9e00000710bc171a8111c814a71111811cb1277ba0529c4444449deeb71a811181011))
    (br 149 (br 161 (br 167 (br 148 (blk 0xd8276048691c3cc02d00760966834018011c3cc00c010434e0d4068320001307a9edc0148ede000) (blk
    0x368d71a841e90b0f641a0428d23dc6b3400271a1d100069c68340020851a47b8d109c688034e344000851a71acd000000a8706920f587a283d1eb90a63444492587a2223d721811824691e8888f44a1c6901a22f496e11a46906800045383501a0e214e8c6d1000))
    (blk 0x1bc1df5438a10b0344845c8448461c4845c46a1c444737d14428e22242254e22348e1e0008108a71111)) (blk
    0x24ec7658410d39b50da0e81e002a70f0783d4e81e000b46c539b48507a0e428c1e00210a7214669b4009183c0004e20150e6d1118a2710000cb0821008a736800663ac3d14420001e8a7211111)) (blk
    0x725b63bd27410d3888953888d238780020420409d61042001e276f65b6e435022350842c3d021042100821008a7100072100710711))) (br 139 (blk
    0x1be93bdb7828d171a4823718891c9b844608445208444713a30348e50e3112392f888b9088a390888a751b02e348472cd37088888bc088c3888e58c0d238888df39c692044445c47db782e349022239be81a4711111811b11bc171a481111c81a471111811)
    (blk
    0x24ef6df65b782f502422423508421d9370090821080421080064538908908d3a108b661c0242084200e84200150e2223798ea8714171083a07884108400851c3c00420f5042000114e420001972d1210810710bc968d3a2bc001c420472e5a3508af000810711)))
  let t3 := (br 166 (br 146 (br 145 (br 149 (br 139 (blk
    0x1cb04e88fc982055fd25d710816906a8197424baa65d1182e933795fc2d20d026da3445e4a0e2cee92ec0838ac83580cba125d632e88b974959ccee1590680f53a8d25060817192e8328483605c41641ae302125d811256072ec8341a41ae20e22ac6d9068b483444994db20d8105906c08408b29b641a2b20d11)
    (blk
    0xcb6f011a40e2a1145d691e80349b4009c54228ba00eb46d9368408ab000f713a4102c0f45d5926802c9b400a058164da010d46d9368388b280134a1c5940059401c4158daf0200d0e20038ebc027150057a36803c51b4000a305c418021e8dac00c00c0056010f46d000))
    (blk 0x1deff72c13a3024c0e20ca00368d17125081056001287156001765001500781181096e58140b004388b0013d88a803c08a8015803c55e0000007f7dd780e2423902422502018232dbc02002000)) (br 149 (blk
    0x7fa4ebc1468b8933ba5dc2d2ee11c4e8c093499743c1e9a710006932e8009438b17459e4ba3265d0071187116932e888de0b8c08e6fa0484460449d2dcb1821a7111260f0b53c9740002dc86044a046298ba200502038ecb208a7169368038853f343c000502004e2004012dcb1810211210)
    (blk 0x1feef49d963024236e242302182382392db1210200710))) (br 145 (br 149 (blk
    0x7fbedcb14e8c092bfa5fc2b2fe11b468b892c99745c2e9a810005932e80093c0a9745624ba3265d0081178115932e888e58c0b88df39c48445c47db2dbc1721a811125170ad4497400032085c449c45e94ba2004e2038ebc207a81593680408547345c0004e200502004012dbc1710211210)
    (blk 0x1feef7db782e2423902422e2162362372dc1210200810)) (blk 0x1275f7fbedcb181211b71211811c11f6cb72c6041c408407fb6223fdb111))) (br 145 (br 146 (br 149 (blk
    0x3fdbf658a74604994015fc2d25d01b468b892b0033b8564ba024ac5d92eb88349760424ba2ac5d92e8b4974472c604846dc484495800065b7ebc12507117593688ab49b40049b01402045964db0210210225622ad25d111c75f8af01402041964da1145d0078100200200)
    (blk 0x7fbbdbf5e0b8908e4090894080588d88ef65b7e2b118711112001)) (blk 0x37dfefb6fd96302b2fe11b71211711c11c11f6cb6fd78242042224203fdb111)) (blk
    0x8fafbfd275faf05c5a5dc239024230236236224e96dfb2c484084448407fb8223fdc111)))
  let t4 := (br 139 (br 148 (blk
    0xd8a744bd7d1f7761a3f6028197f281bf8204dfd2afe0066f43f8a5fc04dceb104a934cba0a00502afe08116200086ff980a05400dfc0c00c4001dd86fb604dfc4afe118118118111f6f61bdd6081250006008108108111f5f61bdd273107a04e50000204a4d19afe0000081062000810810811)
    (br 146 (br 149 (br 145 (br 163 (br 144 (blk
    0x1b4680bd409c65dcc06ee0713774b3b80159ceee297700f53a8d25060932ec0b8840b88283049975c40e040095824c1a00d260d82e8388388ab04983401a4c1a0024ca1260d0059306b97420420459424c1a00b260d001)
    (blk 0x39db468a904b0f4cba0c004e2cee07112560932e80349974024cba00ad26d0932e80349974006efca412c5d1121112650000)) (blk
    0x30dff5a341409c5800ddc04ca1265d005932e8049c08002b003005a3414014033bfeb520960002112500011)) (blk
    0x93bbb0db468b89bb899dc228d4e9338c0c9bb80205c42058e5dc003042004e2239db468b8893388088c37fd68d171162710001186f76f7c8d1711181111)) (blk
    0x97b7b0deeda341c5409800095821c4021c45c415801c43fd68d0500250000eee76d1a2e204a000230deefbad1a0e20502000030deeef49d68d17118101111)) (blk
    0x25ebefb61bddb468a90b9c4e500001c4a4d1baee000004ea349605c64dfc00e3020e2a72fe0017210028111bff23454800054a04003bb9db468b8812c080888c37bb7ce468b880b8888c37bb7bdf6a345c4045c40461bddbefb49d68d171181111111)))
    (br 146 (br 145 (br 149 (blk
    0xcb7bb0dbc046828138b003c0806274180a054021c4009941e040161c401c4194014033b9604c1020ca010204b600e20ac00e205622cb3782000230dff5e02810063010012800600676f0080080061bddc75e028100630100128006006007773b8e2b006500002000)
    (blk 0x61bdddecb72c13a0c0168d050027100c00b00c00eee777b2dbc02002000010)) (blk
    0x61bddcbecb49d609d216081062000b12102758107803d61e210becb49d68d2171848f34e344000001c84449c4008449c401c432c3c4204217d274b7bb9dcb12102101120011)) (blk
    0x4bd0deeddf65bedc04690a838829000609087b70085c02ec171085f65bedc4e90c0ba479671a2000001042225020042250201021782e210210befb65bddcede09081080890008c37bb792d121071081011)))
  let t5 := (br 149 (br 139 (br 144 (br 141 (br 148 (blk 0xeb6c13a0c4d952691c3a89ae4d03426d134289a0a4d2a6f3b780d09a019eb04e8304a934ca1c00a4d0b060500) (br 164 (br 147 (blk
    0x28d017a8138c987d8293c06c089e060073196b6d0342901a0072c0d44f0307c25a87a000ace27774987c01cddc23d) (blk
    0x28d4ea813049b83521d40d07a06a4382901a00f49e48701a5438002580d1c1b40d070683d0340181d289a0004ac124d7268337a4dc1a4d2693558249a0d260d002692b048341d93d260d11964f034158241a0f260d000))
    (blk 0x39eb468281c907d83e04f6d0027b680293049834018009a4d3c0126f0e0009360000b503920000500))) (blk
    0x7bbadbc0468281cb3b883e0c1f09260000c4e8304a9939341c9a0400648f0e0000532000056029370680001349a78024dd23d0e00000600cb06095000b503960000500bc0d6ff940e580000035bfec609500050000))
    (br 141 (br 166 (br 164 (br 147 (blk 0xe023540824dadae21d10671a5e83401c40dadae20e20a412c3d30683988013db6583e0126cee111) (blk
    0x389d609530690393689a0406f40de6af4402b9a2d00007ae6834001480deabbcd00ae68003d734000080deb9abd1000009562691835c9a060d26b101f340008e9c1a0004d6205005237aae800134095824c1a00d269e00937a0680002cb034c1a0c012c6e5d0010))
    (blk 0x1cb0cf4ab01903934080188008015808018025580002f3cb2406c00040052c00126d6d0005005960000)) (blk
    0x3adbf5e0a904b1b4cba0c76d00296b6db6db2c76d111c4eacb1b480cba2c406f6d00201962035e974008deda0024c0012ac6d000592600000bc1520105962e8005dfb2dab2400016d596200000)) (blk
    0x6f3b81ddd6a904b00014b00049b5b40014014035b82a40016dd6f773b8c412a0012a640e5d02003200052000596000062000600600))) (br 161 (br 141 (blk
    0x61badcb04e83013b7a9bc0f44d00b4682813d21b6db6da9600007a43680012b039b41da9bc1484d0060056007a426800658302805e794080014035b9dbc05209600027b683cb51b400031881400940165c9a0004a0017ebc2059607a36803004b636da0004a0004c0004019dbc0500200200)
    (blk 0x186f775b780a04018c0400a0160160179dc0200200600)) (blk 0x2fd86eb71d960c0f44d00b50200500c00c00d6e771d780400400040010db000))) (br 144 (blk
    0x17eeb77bfdbc0468395b54128c400140a90d7ace00000c4e83023789dbc009d4693b02852378014180141d29bc000a40004c0012dbc0468280627418009d80002c03fbeebc04683908062741801c980002c02c032c3fbbdcf2741800003fbbdbcf2341400140002f03fbbdeeeb51a0a000001fddef775b89d06005000000)
    (blk 0x7fbbdb7ee775b808d207150072100c0200d6e095b42db96d2007ee775b89d206053973d7340000001880009800080098001802f2da400400fdd6e777b2dbc02002000020000)))
  let t6 := (br 139 (br 147 (br 148 (tip 26) (br 149 (br 167 (blk
    0x61afdd6a34dc65ada56d44f07445293c56d6b6815b5ada0e256d4a90e8af593c00bd0e8804b33400025a97a1d10000072b69bba913c225261f60f89b07c44e59dc223dcf234e4adad6d44f03db4ada0f6d2b681c907c444e4ada001ddd6a34dadb256d710710712b681b8889cb5b4000dada00fdd6e751a56d7136b6883908895b44ada056d0)
    (blk 0x61afdd6ef91ae26949e94f0cb5b444ada2e4222e226f6d1137111711)) (blk 0x30d7eeb77a4e46b895b528c3a20000e4222e22e20f6d0710710))) (br 149 (br 167 (br 144 (br 141 (br 164 (blk
    0x389d460a70f1078edc2d0039b71079c3c041e70f0301078e685a0cd78700b345a0014ebd1000a79668b4000001883c8de93b7001525b9edc08f0e004a76f001351a9d267b6ca78d3c0f49e44f0d21a78040da5293ccd78700b35d3c028e9e0094a74f0344451e97ad6e100002670f037809dada20d1)
    (blk 0xe6793ac08736eab70538780083c0c4000c004cf6d000)) (blk 0x7bbadc4eb01078e505a00000c4000c4f6d000600600)) (blk
    0xeb5fb9dc4e93049b36b9af6d5e8b4001eda0f6d0ae6bdb40019b4f6d0003a7b6800349b379a02d011680b3697ae5d0000366f3400024d9b5cd75e88008000310780099eda0224d6d006200026000)) (blk
    0x61afdd6e6f93a9441e70f1db8183c41e060f1078128adc0009441e000276b6888a30780183c04d6d00)) (blk 0x186bf75b9bd272751c3d441e6006006020f0230002538780011c3c00e4d6d0004600060026000)))
    (br 144 (blk
    0x72c3cfdd6df49d2d4e9079811c3c00c400041e020f010781801801fbad275f65b68d271a45ece35adacd0e80035b41ada138d6b68002f65ada00092d6d0007a45ee3443a201d105ecb358da02008bdc68800522f671accd0000000072b68893b5b40009eda00e42004e2224f6d0027100)
    (blk 0xdf49cfdd6cb73b7840ed6dae687801a71b6d0002710026000210200200200210200)))
  let t7 := (br 145 (br 149 (br 139 (br 168 (br 147 (blk
    0xe0235c540e528a7c1d05e8807409ba000541d06e80074003a00941d025e88007400a83a000094521d05e88074003a00521d00002a90e800002b9503641a140d9068149d78024d00001ca913c234862020526955e00000)
    (br 148 (br 169 (br 130 (blk
    0x51c9a733e529f37417a0d02870b61c1253e5268b67c04abd9f374017add1680002af5ba0000ea4d929f18357a0d0235e8b761c0bd1035e8804a9834a7cdd268994f85b3e126eaf45a00000a653e6eaf41a024bd6e8000192f5ba2d000000)
    (blk
    0x1935aea394f97a2dd26814f85b3e0276ec397a20dd5e8b40001dbabd101057069237417a7e06e802374001d0a1cbd6e934009babd1000426eaf45a0000006ae80d26e82f441babd101426e82f4fc0dd0026e8002392f45bb0e05e8812f5ba2d00000725e880023a92f45ba00bd6e80012f440149ba0000ea4bd10000))
    (blk 0xd3a13549b253e269350e67c50e26c94f89a4d953069341a4d953aeb8349a6853e268349aae680d269349a4d)) (blk
    0x29d46ba9483681a680d00a06c8340a921d260d114936e834400690e41a2222a5273ea406801d22f41a000126940d00002934a9f0080035d4a81a00204af40d269349a4d))) (blk
    0x1bc1e73a90d20344690844454a4ebc2e171ca0740000128c3a02000e21cec4ed3a2834a1c66f159069d7464a7c228733e529f08c94f84654eba222e86b20d29f0c94f84566ba22b35d114395ae8888d3a28349a4d06835e90941a222234e8b1f1111))
    (br 161 (br 168 (blk
    0xde03928522f44445690002903a0000a4005481d00000c4ebd2134949b2bd6e93400149a084b24d5eb7400257b8d6e9340001649a004b2dd00000a429526af71add268002f571add0000059268012cb7400000965ba000014e84d269349af44a84d00000)
    (blk 0xdf3b1e903a042a0042b21d000040e8108108207428840288401e90840001e903a000014e84b24d111111)) (blk 0xdfb71d80e54a000000f48420000f484d000))) (br 139 (br 171 (br 168 (blk
    0x3780e8d121052004a0e8000277129c949abd13b702934d7a2006a52e5ecf9ba00bd6e8004b97add000025ecb9ba2d00000025eacb9ba000000e4a72e5e8b7401ba00bd105e8829cb97a200006b2e26e8000005392af44e5cdd00005e8829cb97a200004a72e5eb740000001c94e5cdd00000007a425397134000000291c949a4d269349a4d)
    (blk 0x3782e2148e4bd111111)) (blk 0x3782e2094e4bd100000)) (blk 0x6e5bbdf6e0390800740001e9097aa4d000000))) (br 139 (br 149 (br 167 (br 168 (blk
    0xde0a35c528c3a3249e10290e880018744028a4c3a220000e422389d4a72871cc385b0e15e8b61c207250e16c38497a2d1000295e8b440001c8e59b0e6ec3857a212cd5e88001cb357a20000724cd6ec38000029ca4d9b0e6ea7859abd1005e882f4c400a4d9add5e8b444040000e499aedd5e8808000025394389a4d2683529c97a69e111111)
    (blk 0x3782e2094e4bd111111)) (blk 0x3782e2294e56e0000)) (blk 0x3782e2094e4bd100000)) (blk
    0x6f25b7d277b51c3d4421d000e803d10874008428840129c3a0000094e1e000470f0010781c840291c97b30e000000)))
  let t8 := (br 145 (br 149 (br 139 (blk
    0x3edcede0a938c9b740001e4c4464c3a0000e4225261d00000c4eac9d749ebb4dd5e834001eba064f55d6eaf44029bbcd5ed740001eaba004f4bd10000932a7aeb779abdae800b75f9abd100017aae8893d2f4400049e97a200032a75d268349ab24e60d00101bbf60a94b880000ac9d740033b782e20b275d1111)
    (blk 0x3ed96e76f081d6683a18d100e805074002a79a1d0000059ac68740000009c40095e697a0d000000210200210)) (blk 0x37fdceef7db82e202224004f4abd100000)) (blk
    0x39dbfee0b8810814d3b379a6bd1000000011))
  let t9 := (br 145 (br 147 (blk 0x7fb7df6c37bb80a8d02007211390e800060280677bb82a4000230deee0a9cb8800008c3705c4061bddbecb7db80a001d00000200) (br 149 (br 139 (br 168 (br 144 (blk
    0x3dd4ee1ca93bf9ba087e077f23740011ca3cdd872f441babd1008f3757a20004dd8f2f45a0000004dd78f2f440000149d23cdd05e882f441ba00dd00748f374000011e3c4bd10000095276e824797a2000dd00748f374000009d23cdd5e8800000293a4797a2000000b264e91e06800000049a93bf81a4d069349a72a4dd000000)
    (blk 0x564c9bae5d000000)) (blk 0x26b2efe1111)) (blk 0x24b2edd000000)) (blk 0x9aa3cba3c4bd100000000))) (blk 0x37fdc171021039466b74a3cebd1000000000))
  let t10 := (br 147 (br 145 (br 139 (br 149 (blk
    0xfb61afdc0cf2b9049834024c80001ca913d6db6a5187400000e503a00000a01ddc050007ee773d8b261d020710207a0e800018740800800c3a12400124000b26400000b261d000005932000000e80435fbcecf60740d25428de14e200b2e20008f4a00000ea1d00000e80074003a001d10)
    (blk 0x61afddefb701d294000003a00001d00)) (blk 0x61afdbecb7db80a001d00000200)) (blk
    0xc35fbfdbe93bdb99e40e853878e45a00006e2001d039a7100000e803a515b400003a2094e1e0000e8023878003a001d10)) (blk
    0x25ebeff5fb0df6e7b13b2a6e0d29f21bc1e89a84d0a287001a5439ca1c01450e00a742680029a3d134a1c1450e007a26803d13400d29c9a00012a6e0d269349a4d5932706800004a9ba7c000291d53e4dae9341b2a64f40d00000093526e8000003d21340011e949a000094e50e0000))
  let t11 := (br 139 (br 142 (br 144 (br 141 (br 147 (blk 0xc77011a0a3d961e919ba87b03d0341ed0f4287a0c3d2a6743380d07a01aec0468284b0f4c8dc00c3d0c050600) (br 165 (br 148 (blk
    0x29d01fb0140c983d428fc06a087e050083195a6d0342901a0072a0d43f0283c25689a000cde287f4983c020dfc24d) (blk
    0x29d46b012849c0350dd40d08a06a1b82901a01147e43701a51b8002540d201b40d080684503401421287a0004ca123d81e82b3a4e01a3d1e8f594247a0b260d001e93284834214fd260d11953f034194241a11260d000))
    (blk 0x3aec4e8301c903d41e0514d0028a68031284983401400964cfc012706e0009350000c603920000600))) (blk
    0x7bb1dcb04e8301cabf881e0a0f09250000b468284b1940f4207a040064906e00006320000650293806800012c99f8024e123c6e00000500bc05096000c603950000600cb08eff980e540000023bfeb509600060000))
    (br 141 (br 166 (br 165 (br 148 (blk 0xd827580824d69b022d10581a5683402040d69b021020c412a4d30684188014536541e0126afe111) (blk
    0x368d50963069040f687a0407140de6ab4402b9a1d00008ae6834001880e2a7bcd00ae680045734000080e2b9aad1000009651e9183607a060d1ea901f340008ea01a0003d5206006238a9e8000f4099424c1a00b267e00938a06800034a834c1a0a012a705d0010))
    (blk 0x1bc0d74b2819040f408014800801940801402594000335cd2406a00040052a00126b4d0006006950000)) (blk
    0x31dbf658b104a9b4cba0a74d00295a6d369b2a74d111b46b4a9b480cba2a40714d002019520356974008e29a0024a0012ca6d000692500000cb1620106952e80065fae9ad2400014d695200000)) (blk
    0x733b61dd8eb104a80014a80049ad340018018023b62c40014d8ef773b6a412c0012c64105d02003200062000695000052000500500))) (br 144 (blk
    0x17eeb63b9609d06093523f20012517c00148000d480002d1a0a126c49e40024a37000310001b100002353aa0c126494bd37000000328002b0005e02849b000066b9824d4000018023b960c126a000179e5093600000500b00bc0509360000c609350000500)
    (blk
    0x3ad8ebf73b780b2c04004012c6401da8780100190003190000634a81001004a9900b69fe0040064000a6400012ac0001797e95603a690031db4800c800080d69a00400b2c400000d2a400001799d0200500600cbce84b1a3c001801402f33a12a68f000500600)))
    (br 161 (br 142 (br 141 (blk
    0x61b1dbc0468281433a99c1143d00c4e83014521b69b4da9500008a436800132841b421699c1483d0050065008a41e8005e02830066b98080018023b9dcb06209500028a6844ad1b40002d4818009801a607a0004c0017ecb2069508a36802804ae369a0004c0004a0004019dcb0600200200)
    (blk 0x186f763b960c04016a0400c0180180199db0200200500)) (blk 0x1d6bf61b1dbc050200c60200500b008ee76f0140180080021b80010dc000)) (blk
    0xab9fb0d8ee3af0142287a018c0400c016016011dcee3b2c0800800080021b80010db000)))
  let t12 := (br 144 (br 142 (blk
    0x17ec777bfdcb04e8415358128c400180a90d5ade00000b468282338a19c008d4e942830523380181401821299c000c40004a0012dcb04e83005a341400a140003003fbeecb04e8410805a3414020940003003002f03fbbdd72341400003fbbdcd727418001800032c3fbbdeec753a0c000001fddef763b68d05006000000)
    (blk 0x1cb0feef5fb1dd6a74180000003fbbd7eeb63b68d050050000000)) (blk
    0x55dfddee3f73b1db04e9040b004108058100476c4a9a14dba69003f73b1db46902831cba2b9a0000000a40004a0004004a000a01974d2002007ec773bbd96e5810010000100007f77b799d020050060000))
  let t13 := (br 142 (br 139 (br 148 (br 147 (tip 15) (br 149 (br 168 (blk
    0x61afd8ea74e06569a54d43f0b44528fc54d5a68153569a10254d4a9168ab54fc00ad168804ab7400025695a2d10000082a69bfa90fc225260f50789a83c44e55fc224dd7274e4a9ab4d43f04534a9a114d2a681c903c444e4a9a001dd8ea74d69b254d810810812a681c0889cad34000d69a00fd8ee753a54d8135a6884108895344a9a054d0)
    (blk 0x61afd8ef393b026947e93f0cad3444a9a304223022714d1138111811)) (blk 0x30d7ec777bed4ec0953528c5a200010422302302114d0810810))) (br 149 (br 168 (br 144 (br 141 (br 165 (blk
    0x368d450a81710b8ebc1d0039af10ba05c042e81702810b8e683a0dd83700b743a00150ad1000a896e874000001485c8ce93af0015257a2bc0906e004a867000f53a8d285a6d1f90fc2b27e33f05219f8041228e4fcad53f082b56bc206a7e10a3953f034000d65bb07e010102581703380a169a20d1)
    (blk 0xdeb91aa08735eaaf0540b80085c0a4000a004b14d000)) (blk 0x7bb1db46a810b8e503a00000a4000a514d000500500)) (blk
    0xc75fb9db4692849b76b9b14d5687400229a114d0ae6c534001bb514d0003a8a68002c9b779a01d010e80b7695b05d000036ef3400024dbb5cd85688008000290b8009629a0224b4d005200025000)) (blk
    0x61afd8edf391a9442e8171d78145c42e051710b8128abc0009442e000285a6888a28b80145c04b4d00)) (blk 0x186bf63b7bdf6a35205d442e500500502170228002540b8001205c0104b4d0004500050025000)))
    (br 144 (blk
    0x6f05cfd8edf7db2d4690b941205c00a400042e0217010b81401401fb1df6df65b89d281a456ce3569add168002d34169a138d5a68002b6569a00092b4d0008a456e3445a202d1056cb754da02008adc68800522b671aadd0000000082a688942d34000a29a010420050222514d0028100)
    (blk 0xbf63b7df6cb73b96410b4dae68b801671b4d0002810025000210200210200200200))) (br 147 (br 144 (blk
    0x73da1fdbebf75b1de718742569a942d0000450000e8254a8000007400e569a0001d000e80074003a01fdbebf63bedd6a3540e503a1455e002a0e800020740024a903a000000a4000a00a7242e0000500500500500)
    (blk 0x1fedf7db99d7ec775a6b4d9200e800740164803a004012400072a1d00000395a68001ad3400a9a0a40006b4d00200200)) (br 149 (br 139 (br 168 (br 144 (blk
    0xbf63badc4e9ca91f928fc2d3f03745a7e014a23f0b4fc04dd168000153745a00000a494ad9f2f4fc0dd00a56b740001295add000004a256af4fc000012a548ad9f2f4fc0ad6e80037401ba8000548ad5eb745a00000000944ad55eb7400000000e548fc4d7f1349a72a4dd43f0000001ca9374000000e548fc000072a4dd000000)
    (blk 0x64d49bb47e000000)) (blk 0x272a47e1111)) (blk 0x954aab71a8dd000000000)) (blk 0x14a356af4a5cadd0000000000))))
  let t14 := (br 142 (br 141 (br 144 (br 165 (br 148 (blk
    0xd82760580e5288dc2d056880b4099a000542d066800b4005a00942d02568800b400a85a000094522d056880b4005a00522d000029a1680000341503641a140d9068149db8024d000020a90fc234862020548725f00000)
    (br 147 (br 170 (br 130 (blk
    0x5207a726e623733415a0d0237074dc1246e61e874dc04cadef334015acd0e800032b59a00010c3d923718355a0d023568b34dc0ad103568804b18348dccd1e8991b83a6e1256b343a00000c65de66ab41a024ad668000192b59a1d000000)
    (blk
    0x19369ea411b95a2cd1e817783bde028669b95a20cd56874000219aad101068069233415a9e066802334002108dcad668f40099aad10004266ab43a0000006d080d26682b4419aad101426682b53c0cd002668002412b459a6e0568813355a1d000008256880024312b459a00ad6680012b4401899a0000d04cd00000))
    (blk 0xd420f587b246e1e8f50e4dc46e1ec91b87a3d963068f41a3d9639ec0347a685de1e8347ad0680d1e8f47a3d)) (blk
    0x28d4ec31483681a680d00a06c8340a90dd260d1149366834400690e41a2222c527dea406801d22b41a000126940d00002934a37008003618a81a00204d140d1e8f47a3d))) (blk
    0x1cb0d7341049834024c800020a90fd4da6a518b400000e505a00000c01aeb46cb1c034bbc84f08a1ea0f4288dc006946e823700511b802a107a000c69143d2370511b802287a01143d0034a81e80004b1c0347a3d1e8f5a4ca01a000012c70ef0000))
    (br 166 (br 165 (blk
    0xe58b140c9b34000224c4464c5a000104225262d00000b46b49cf4a27b4cd5683400227a065153d66ab440299bcd56cf400022a7a00514ad10000932a89eb379aad9e800b3639aad100018a9e889452b440004a295a200032c73d1e8347ad25060d00101)
    (blk 0xe6bada4c5a04102041142d0000316810010018b424800248001a4c800001a4c5a000012c65140d000000)) (blk 0xe476fd62c530200002d26400000d273d000))) (br 144 (br 163 (br 165 (blk
    0x3960c9d0200821139168000236ce58a1dccd044f043b919a0009051e669b95a20cd568804799aad1000266c795a1d000000266c4795a200000c5091e6682b4415a20cd006680424799a00000911e2568800004b14334123cad10006680424799a000005091e66ab440000018a123cad10000006932848f03400000024d8a1dc0d1e8347a3d)
    (blk 0x3960c0126c4cd000000)) (blk 0x3960c0072c4cd000000)) (blk 0x733bdd8ed8b10000b40045a4c99b05d000000))) (br 144 (br 141 (br 164 (br 165 (blk
    0xe5827580e505a1456e002a16800020b40024a905a000000c400168d39624f252783a9e0668753c029449e0ea78099a1d00002a668740000189297bde56a7819a014bd668000252f59a00000944bd56a780000258a917bde56a7817acd00066803350000a917aad66874000000012897acad66800000001cb12787aee1e8f4e5899a89e000000)
    (blk 0x3960c0072c4cd000000)) (blk 0x3960c0072c49e0000)) (blk 0x3960c0072c4cd000000)) (blk
    0x72f3afdd6c74dadb2402d00168034900b40080248000e585a0000072d6d00036b68015b41880024d899b49e000000)))
  let t15 := (br 142 (br 141 (br 144 (blk
    0x31d96e584130522b44445a90002905a0000c4005482d00000b46c520f4987b2ad668f400187a084d23d56b3400255b8d668f40001a47a004d2cd00000a42961eab71acd1e8002b5b1acd00000691e80134b34000009a59a000015083d1e8f47b144c83d00000cc75841530000004520f40025b960c011483d0000)
    (blk 0x31dcecb72c821aa45a1cd00168048b4002a79a2d0000069ac68b4000000a0400a1aa59a3d000000200210200)) (blk 0x390d96f763b60c000004004d30cd000000)) (blk
    0x32dc86d8300100154b2f71a8cd0000000000))
  let t16 := (br 142 (br 148 (blk 0x61afd8eff77b6109d121062004a168000584084b77b610420001fdded8425300000007f6c18003fbbd7ee763b630202d00111200) (br 141 (br 144 (br 165 (br 139 (blk
    0x3bd46da54130f55a275e061e9ab4400d8a5cadef334015acd000972b59a00004ad973343a0000004ad697334000002098e5cad16680334015a20ad1063972b440000da5c4cd000000a8265689cb99a0000ad1063972b44000098e5cad6680000004131cb99a00000011484c72e1e8000000524130f47a3d1e8f47a9504ad100000)
    (blk 0x629095ac3d000000)) (blk 0x2914c3d0000)) (blk 0x2514cad100000)) (blk 0x9b244ba3c4ad100000000))) (blk 0x390db06002004a35eab4a5cccd0000000000))
  let t17 := (br 148 (br 142 (br 144 (br 141 (blk
    0xc77fb7db1df4310d20344690844458a4edc1e0f1ca0b40000128c5a02001021bdb18101becb77d71482d021600216916800020b4084084105a144201442011484200011482d000008a421000016807f6fbaedf58b40d2a0649e12c000d302000914c000010c2d000016800b4005a002d00)
    (blk 0x7fb7deec76c58e60400005a00222d00)) (blk 0x7fb7d7ee763b630202d10111210)) (blk
    0xff6fb0d7eeb63b7be31684b5b5283a00008c0002d04a9600000168031c907800005a0072d6d00016801b5b4005a002d00)) (blk
    0x2ae7ec36fbfd8eefad1b508c0d237193c5a41a73d192ef08a1cf798bbc2325de119639e888c21b4834bbc325de11699e88b4cf4450e5a7a2223508c0d1e8f41a0d8a4260688888d4231fc44464da0ff3d1e8f47b5084d23d111111a48256888888b49cf4444da61dc222272c49e1111))
  let t18 := (br 142 (br 148 (br 139 (blk
    0x6e3a30d7edf49dedd720b42a05c721d0000381001681cd4080000b4012a05c0002d1016800b4005a210d7edf7db1d272760528c5a3247e102916880018b44028a4c5a2200010422302109454d0000811810810810)
    (blk 0x186bf63b72dbefb49c902ea2116800b40228845a00421442009502d000004a817000240b80085c104200902e00210210)) (br 141 (br 144 (br 165 (br 139 (blk
    0xdf7da4eb46a5411b8e4dc1d370ab43a6e1039237074dc24ad0e880014ab43a200010472dd37334dc2ad1096eab44000e5baad100003926eb34dc0000150526dd37334fc2dd568802b4415a6200526dd66ab43a22020000724dd866ab4404000012a08dc3d1e8f41a9504ad33f088888a5412b44444452a0abc00009504ad100000)
    (blk 0x692095b26e000000)) (blk 0x295046e0000)) (blk 0x94d43779a6ad100000001)) (blk 0x13946eb34a3d0ad1000000000))) (blk
    0xff6fb0d7eeb7db971d2721d487405a04ad1001680740243a02d000e80548b403a001d000e801cd0b403a001d000e800740128e45a00000072942d00000034a9216af4fc0000000875241d56a78000000128e43a00000072941d00000030e800187440103a00082d000))
  let t19 := (br 142 (br 141 (br 143 (blk
    0x37808d40317150a06c8360ba02f72ea8f4e7a83d9068f5cbaa3d39e8f713a628102c140d906b97407f05d626a134ebb40d26b1360ba75d26a751ae5d536c1758da720d0072ea9b58da28d636c1754da2a6d1) (br 147
    (blk 0x31dc046a030f64d403a3da1e82850f40d42a07a00a00c3d51ec9a0f47a0181ae46b0f5024d4000187a0c3d0) (blk
    0x18ee27580e541a2d14081040811688204a8b60689a1143d00816880450b44001a49a700d4004003916bf941a302d1009516c3f800013a8d691ea81a0001ca835201a028a0012a80000ca3d00651e8066b993a1260d003916a75015fc0080080128000c00d23d00)))
    (br 143 (br 163 (blk
    0x39609d31609540726c08204082a04082003293649a70200725d810957268005a34c542590207ae2080e20c80e20800ac3d91e9b8801c975c425a07a0008d4e9ab04835c41a41b02125d0650982e802cb974001949a00ac3d00)
    (blk 0x3febc04698a84b2000029c97400313a62c12a80000c725d0003560000bc0310310)) (blk
    0x3961dd8ea7580e545a28002d10540009540000639500000600600eedc751aa072c8103d04006400096400005600050065000500))) (br 143 (br 141 (br 148 (blk
    0x3adb04ea029364d805a4da2683051340d829c9a00c00a4d626c9a1349a01619e4ea935024d8000149a0a4d0) (blk
    0x1d6da3540e581a1d14071040710e88204b075c687a0f43d0070e8803d0744001647a6e0d400400390ebb981a2e1d100960ebbb800011a9d5926b01a0001cb0351c1a028c0012c80000ac4d00561e805e7951a1260d00390ea35019dc0080080128000a00b24d00))
    (blk 0x3781ddd6a3540e583a28001d10640009640000539600000500500eee6b53ac072a80e4d04005400095400006500060056000600)) (blk
    0x6f01fbad8ea3540e59003b43d004004009640000591e8049b28000028028063f63bad4eb01caa00b689a008008012a80000d24d0093560000060060056000)))
  let t20 := (br 142 (br 143 (blk
    0xbf73b9629d92e98c0b29b68ba0ae5d0182ec97594da0368d92e98b8ab1b68ba0d05d0172ec97558da029d46c97558dae5d1682e88b97460ba377ec172ec974c47064ba397e82ec974c464ba325d1eee76f051a632ac3d710682e80ab388001c9740313a632ca4d810572e80b2c08001c97400e4ba017826226239dbc13103101)
    (br 148 (br 166 (br 141 (br 165 (blk
    0xd98cb29f607b43d168828b45db034ad100a806800b46295a2000cb02d176850f41da02d108a168f347a22d10168828b45db02002d104eb4983547b00d0358116884082c3b45a2000072a2d18111688a8b4446545b020220d2a4d001)
    (blk 0xdeb8e594fa2d181e828b443b4d01688328b45da002d1016884b29f607a0a2d768800328b6040000e594fa0000d26a3d0000)) (blk 0x1beec74c6594fa2d1051688032bb40000e594fa000062072ca5d0000))
    (blk 0x2fd8edfacc6594db05d1516888b2c0b44444658cba22262272ca2d111111311)) (blk
    0x73afd8eda3658c1aa3d81e81a8779a3d568345dbcd568340443bcda81e8888abb695a0d001e8b1abb639a0ad368734039a3d18a9e802bb6287a00006aede68740044425947a3d006951e880cb1a8f4000258d47a00012c65d111)))
    (br 143 (br 147 (br 166 (br 141 (br 164 (blk
    0xe18cab1f5c9b44d0e8830745dae34bd100a706800745e97a2000ace1d176851341da01d107a0e8f349a21d100e8830745dae2001d1046ac983587ae0d036710e8838833bb43a2000072c1d17110e88b074446583ae20220b2c3d001)
    (blk 0xe678e558fa1d17268307445b6d00e882b0745da001d100e884ab1f5c9a0c1d7688002b075c40000e558fa0000b26c4d0000)) (blk 0x1ceeeb4c6558fa1d1060e8802b3b40000e558fa000062072ac5d0000))
    (blk 0x2fdd6dfb0c6558dae5d160e888ab38744444654cba22262272ac1d111111311)) (blk
    0x73afdd6e27654c1ac4d72681b0b79a4d5e8345dbcd5e8340445bcda7268888b3b697a0d00268a9b3b5f9a0bd368734039a4d17aae8033b5e89a00006cede68b40044425589a4d0059626880ca9b134000254d89a00012a65d111))
    (blk 0x73b78fdd6c74e558fa2d10e88307445a202d1065168874405a20a1d1009563e8745a200c2d0e880032bb40000e594fa000072ac7d000039653e80004ab0f40025949a00072ac1d111111)))
  let t21 := (br 144 (br 147 (br 148 (br 141 (br 142 (blk
    0x57c8e3140a06c8360bae5d53e837cc50281b20d82e81cf50fb40d3ec751c6812c7d168a9f43a22c7d168a9f41018fb2a7d169f405b503d00043e9cb1f45a22c7d163e9f75c8e340963e8b4418fa080c7d0400400) (blk
    0x57dad471a04a9f43a2c7d1688a9f43a2c7d04053ecb1f43a7d00ed39340010fa72a7d0e88a9f454fa7dcf238d0254fa1d1053e82029f410010023bad471ca9f58fa80080c7d040953e801ca9f4000e54fa00072c7d000))
    (blk
    0x7babe57238c50254fac7d0e9f414fac7d03a721f654fa21ad471ca9f58fa800a7d4004053e81ca9f4000e54fa000ae8ea38e58faa7d40063ea002031f40e58fa00072c7d0003953e8002f95dfe4718a04a9f400c40c40e54fa00072c7d000))
    (blk
    0x17eab97c8e46a0f4e7aa3d72ec8347aa3d72e9cf4107a73d51e9f63a8e46a0f587a72a7d10041e820f4fa83d05f6b51c8d593ea01b1f400e43b3d4600140e800a074005647a00a8020b27d003953e8002f95ddd47234e4baac7d40069e82c9f58fa08c002725d00392e801ca9f4000d64fa00072ca7d0000))
    (br 148 (blk
    0x17eaf95c8e4ea134ebb05d626d034fac4d82e9d74109a75d6269f75a8e4ea13549a72c7d10042682134fa84d0574751c9d693ea01a9f400e45b5d45001416800a0b4005a49a00c8020d27d003963e8002b97ddd47274e4baca7d4005ae8349f54fa08a002725d00392e801cb1f4000da4fa00072ac7d0000)
    (blk 0x55cbe7ea393a8d3706c03541a08c3d51e8c17414da2c6d13806801c97401a47a00b24d00))) (br 142 (br 143 (blk
    0xbf73b788e3192eb29b60bb45d1572ed17460ba273d92eab1b4451c8d39ec975cba7d72e89cf4fb88e4e9d764bb05d3ec1744eba7d92e8de18c97558ba2325d192e8f773b96632ac7d72e8b417445961c44444e4ba22725d11311311)
    (blk 0xe3f63b9db471cb03545a21d111688b28b460445a222d119653ec0f4545b500d113e8b28b6287a227d1139606889f4e581a22272c5d11139653e88889cb29f4444658c1a7d11)) (blk
    0x36be7eeb73b88e39506b07445a221d11560e8b88874443a232ac7d7268b0769c1a227d1560ebd13444fa2272a0d113e9ca834444e54ba22272ac7d111139563e88889cb29f4444654c1a7d11)))
  let t22 := (br 168 (br 162 (br 143 (br 142 (br 141 (br 144 (blk
    0xe58a74c5ebb49022daec8342066ba09032b5d008107aec57690eba4d11b46b8a540343a062a0062a01d0031a80ea848341641a02a1d000590e80003d035141a620620941d1ec034143a001501d56708802353af40d81431014a8069a83440e0402a0c4445e0ba22f05d11)
    (blk 0xe772c53a6302f5d18ae8db98d1744d1a22b345d00178111cb1311711)) (blk 0xc37bb7828d31715400073100c4e98c0a3acd740000e0444dc402f04c40c43bb9dbc131031111)) (br 144 (br 141 (br 147
    (blk 0x1d6e2018acb8343a142dae803d1343a001d007a0e848b49a001d00a90e80002350dc5403a00ea141d000500357190e8003883ac8340015cd01a000199e3400e84ab8340010165e89a000068000a72e0d0000)
    (blk 0x3adc4e9a53936549a2d9f028b49a012b5d716d7401d41a012b5da70688abd13400529c9b2a4d007592680053a93440129c9a4d269355e81a002872ae4d00000)) (blk
    0x37ddcd698a02c8740000c3a0006b2e2000062072af5d0000)) (blk 0x36fdceeb70c655ebb41d1007a0e88802bd0744000164dc40004e543a200006226212a75d111))) (br 144 (br 147 (br 141 (blk
    0x55d1dc4031a90e80b4615a2002d10e80487405a201d0046a18742a5421ba3d10856a80002800742a15aa0000072a1d06ebb40443b4dd56c0f40000543a000b21d000040ea800066b8d005a32a1d0000409168740000d000103a00191dd69a04a87405a201d000e80204a8740000e543a000007280000681d0000)
    (blk 0x715ddd8e98a04a8740000c5a20062072a1d000003540000)) (blk
    0x1573f723a9d34168cd40aab5fc00add81010810168cab760444452a05a2ad768800b655add5268000040b4402285a220062d81111316c08001a542b5db2dd06880000081ca8b440000e545a953e000000)) (blk
    0x38ae7ec773b6632a2d16ebb695a200202d105168801c8b44444c44c5a20062072a2d100003956ebb43bcd01110100))) (br 143 (br 142 (blk
    0x5fb0dcb47218d39343a100d16803d743a115d0317aed45743b4e10ecad74004eba94e4d0e803d741eba7d47274ebaf5d4a8068009d744eba7db47235e81a62900d004a0e8f4e0400c3a20061d1107a0680398803d0344733b68e317aed457444c44eba2622e62230deede238c503a0a00eb35d0003103710038100310311)
    (blk 0xc35fb79ad472187425405a014e2001d0a726801874656ba221d7a526800134d03a0020681d0000430eb880001a4ad740040c3a20072b5d111)) (blk
    0x30dbc7eaba3a8e340e80b42a6040005a321d11040e850b40003b22da8568800000a18740004d05a0000681d000034168000207540000c5b0200062d111))) (br 143 (br 141 (blk
    0x55d90d0758f393af5d31a4811117ae8bd746f9c8e431a70687401eba062f5d03103103ae883b3b6262226230db07739d1a3480d004a0ea34c619c0062062146200e20f55d007aae88b88c36f35a0ee721887429d41a00062f4b20d000043100430e80001a0740001d2941a0000694ea0d11111310)
    (blk 0x186df755c0ec171031031013111)) (blk 0xc36f1faae074779c8621d0a816880018d0745a002086200681d0000430e80001a0740000c4103aa000062d111310)))
  let t23 := (br 167 (br 162 (br 142 (br 143 (br 141 (br 144 (blk
    0xde0a34c627b48e21d9ec8341c667a08e32d3d0071089ebcf690e7a3d11c4ec0a538345a062c0062c02d0031a716b048341a41a02c2d0006916800045035181a620620942d26b834185a0014e2d66f08802751b140d71431014a7069b03440dc4029cc44461cba230e5d11)
    (blk 0xe76f051a62e313d179e8e418d1744d3a22d345d00187111bc1311811)) (blk 0xc37bb9629d31816400083100b4698b8a434cf40000dc444e04032c4c40c43bb9dcb131031111)) (br 144 (br 141 (br 148
    (blk 0x18ed98a034c0345a141d9e80450f45a002d008a16848747a002d00a9168000274d205805a00d0322d0008104860a16800300435034001a0d01a00017ae3401684b403400101a6287a000068000c7300d0000)
    (blk 0x31db46a1d40f6587a1d37030747a012d3d80ecf402181a01503d961e804348f4000e5a7b500d1168a1e800cb4034040e5a7a3d1e8f61a81a020872d03d00000)) (blk
    0x39ddb8e98a0348b40000c5a0006d302000062072d13d0000)) (blk 0x38fdcec76cc65a27b42d1008a1688803450b440001a4e040004e585a200006226212c73d111))) (br 144 (br 148 (br 141 (blk
    0x57dadb31409a0e88b4199a0002d00e88507445a001d104ea18b42a581d9a4d1075eb00003000b429d7ac0000072c2d066bb40445b4cd5eb9340000585a000d22d0000416b00005e78d003a32c2d00004090e8b40000d000105a0017ad8e9a04b0b403a202d001680204b0b40000e585a000007280000682d0000)
    (blk 0x6d7dddd698a04b0b40000c3a20062072c2d000003640000)) (blk
    0x15f3f6f5a8d340e8cd38b2f5dc00ccd710107100e8cb335c4444529c3a2bd7688007657acd61e800003874401e83a220061d7111130eb88001a4b335db4bd06800088081cb07440000e583a95de000000)) (blk
    0x36be7eeb73b8632c1d166bb697a200201d1060e8801c8744444c44c3a20062072c1d1000039666bb45bcd01110100))) (br 142 (br 143 (blk
    0x5fb0dbc47218d40f45a0e0d0e8044f45a0f3d03189ed3cf45b4e116cb4f4004e7a9503d168044f4227a7d47234e7b13d4a7068009cf44e7a7dc47276281a628e0d004a16934dc400c5a20062d1108a0680418804503446f3b88e3189ed3cf444c44e7a2623062230deee5a38c505a0c010d33d0003103810037100310311)
    (blk 0xc35fb971d471a0b42a043a012c0002d1969e88a0b42a07a002d698068000f50c5a0002682d00004316c080001a540f40040c5a20072d3d111)) (blk
    0x30dcb7eafb5a8e341680742a5c40003a322d110416850740005b21da6668000000a18744004d03a0000682d0000340e800020b580000c3ae200061d111))) (br 142 (br 141 (blk
    0x57d70d0760ef91b13d31a47111189e8c4f4737c8e431a8068b40227a06313d031031039e883b3b8262226230dc076fa13a3480d004a16a74c5dbc0062062146201021153d008a9e88c08c372e3a0edf2188b42a181a0006314d20d00004310043168000218b4000212981a00006950c0d11111310)
    (blk 0x186e7757c0eb181031031013111)) (blk 0xc372dfabe076b77c8622d0a70e880018d0b43a002086200681d1000431680001a0b40000c4105ac000061d111310)))
  let t24 := (br 144 (br 141 (br 148 (br 142 (blk
    0xafafda4e070a392a2baf3d310318a7018d45740129e7a0020e14a8a7000838529e9c0024e077b53b0294e622d906809881885398888c55744691e0444452a2ba22302371df68389c863502d00e800b4005a0063502d10004a81688000218b4400128c40010c5a0000862d1101)
    (blk 0x1b5f6b49c0ef6a18d387405a001d000e8018d3874400129c3a20000861d10004a31000430e80001a0b4000129c5a730e001001)) (blk
    0x2be575fb41c4e46b8a541887641a026206215062222f53d11a487111114a79e888b88c3888a187444052a03a726e001001)) (blk 0x1572fbbb780e13103103101310310)) (blk
    0x2ae5f3f73b780e131171181111310310))
  let t25 := (br 144 (br 141 (br 142 (br 143 (br 147 (br 148 (blk
    0x83877a5e1f23900c6a2baf3d16d38229cf4e043e9d3aa2ba01ed47253d3a2ba620f4e310317a70253d3800529e9c0003e272392a29cf3d3108a718818c53812a29c0029514e0004a8a70000f8bdee472018d3d38010010012a29c00094f4e000)
    (br 145 (blk
    0x47dbd0723501c6a0c587aa0062a01062a00620f05da9ea2800250f5402a187a0008e46a50f5e07a62103d07a9ec1740e0401287a00943d01077b91a80e35062000e94ce0004004a73680003b7bed46b8a540740c403a01062015062000e95020000e20e208f54e000)
    (blk 0x8387dbd27235c52a0c587a0621062015062000f0222e22e20e20950e0d0001))) (br 148 (br 146 (blk
    0x4bdbd0727502069cc549ac0062c00e62c006210e5daaea3000251358029d49a0008e4ea51361c9a620e4d08aaeb9740dc401289a00944d01077b93a81034e62001094de0004004a83680003b7a4e4ec0a538b40c405a00e62014e62001094e200010210209154e000)
    (blk 0x838bdbdf6a760529cc549a0620e62014e620010e22302302102094f00d0001)) (blk 0x47c5e076f53a8d4781a06a80450358028da10e34c6d007a5368003c174021cba0090e2000946d008710078100))) (br
    148 (blk
    0xc76c1c5e1f06f7da8063502d100040e8002000fb7a4e40318a16800020b40010012a05a000003ede9791c8062d181068a1e80020020b40010010c3a00003ede9781c9d406083100640004600048a60000040048310001f6f4bc0eb06004004000400)
    (blk 0x23e2f6f41d1db46a0281b450f400011400118001001140010012a187a00009501d00000))) (br 143 (br 147 (blk
    0xeb701c3e2f06f49c80634e1d100041680020017b7bed40317a0e8000207400100129c3a000005ede8f91c8061d171057a2680020020740010010c5a00005ede8f81c8d405073100540004500047a50000040047310002f6f47c0ec05004004000400)
    (blk 0x25e1f6f41dadc4ea0301abd134000118001140010011800100129d49a000094e2d00000)) (blk 0x12f0fb7b780e04004004000400400))) (blk
    0x55cbeeede0384bc3edea38c501e0401001000c40c40bc3ede8391a6280a00a80006e200800e206203e2f6f41d89d31406006400037100381004008103102f0f81dbdcb0310310031011c1f17b7a0eb060040003103104002f0fb7b780e04005004000310310))
    (br 142 (br 143 (blk
    0xbf73a0e1f17b7b782f0262268d108a69e80064389889a7441e96ba000f0201782e21021963020e225ebc17108111bc2f6f47c8e318a73d384c44c44c44c45cc4460c444bc3e076f6f05c460444c44441c5e1f6f7bb9dbc131031011111311)
    (blk 0x707dbd2f03b3afd8ed98b40b46b9aed00005973b4000205a2007020062d1003103113168889881881881b2cb9db1cd00000000)) (blk
    0x25ede8f81cbebcebf75b862ae1d1ae6bb40001a5ced000070e8801b8801874400c40c44d5a5ced7e6800000001b2cb83a20000061d111310310310)))
  let t26 := (br 162 (br 145 (br 146 (blk
    0xdf65b9609da36a030439b64da0ea4d00626d1b61cda0168da36a0283c1b64da10c3d0051ed1b5e0da009d46d1b61cdac3d075268029b418da178ec051ed1b5003028da198e626d1b50028da146d0decb6f011a814f06d500861e803c28000250f40313a8150e6d60075268043b0000251340128da017808008012dcb04004000)
    (br 147 (br 161 (br 149 (br 168 (blk
    0xe2053c03549b20d0e8040741daa12dd000950680074165ba0000f0a1d076849741da21d00590e86341a01d000e8040741daa0001d0046bd203601aa0d048500e8028042bb43a000009501d05000e804074002a03aa00000f500d000)
    (blk 0xe73929e01a1d05068407405a2e00e803c0741da201d000e8053c1756ba101d7680083c07540040129e2ba0000f4900d0000)) (blk 0x1cdefb5029e2ba1d0080e8003c3b4400129e2ba000080094f06d0000))
    (blk 0x37df6e3b1029e0daa4d080e8003c2874000029d0da00080094f01d000000400)) (blk
    0x65b7df6e2769d09b00d5268a40b71b5d6e9341db8d6e8344005b8d9526800043b65ba0d102683a43b571a2dd268634431a5d059268043b564ba022090edc68b44000029e01a4d117a80680053a403444469d20da00014e84d000)))
    (br 146 (br 148 (br 161 (br 149 (br 167 (blk
    0xda054383587b20d168038b41dac12cd0009606800b41a59a00010ec2d076849741da22d00691686341a02d00168038b41dac0002d004ec52035c1ac0d0476016803003b3b45a0000094e2d0600168038b40029c5ac0000114e0d000)
    (blk 0xdef92a1c1a2d0606838b403a1e01680438b41da202d001680543975a7a0e2d768008438b58004012a1e7a0001148e0d0000)) (blk 0x1bde93902a1e7a2d0071680043bb440012a1e7a0000800950e6d0000))
    (blk 0x37d2763ad02a1cdac3d071680043b0b400002a10da000800950e2d000000400)) (blk
    0x65b7d275a36a107ae0d61e8a38771b3d668f41db8d668344003b8d961e80003bb659a0d101e8423bb5b1a2cd1e8634431a5d0691e803bb5a4ba02208eedc6874400002a1c1a3d118a70680054238344446a11cda00015083d000))
    (blk 0x65b797d277b52a1c1a1d0168038b403a001d0078168074003a0102d000a782e8745a00102d0e800043bb4400129e2ba0000950f3d00004a87a7000053c174002a1cba000950e2d000000))) (br 145 (br 146
    (blk
    0xdf65b788e40a36c39b58fb23d0753ec93418fa087da36c39b4011c8d41ed1b547a7d51e820f4fb88e4ea1368dac4d3eb134109a7da3685e2051b5e0da0146d0a3686f65b78814f06d5268430f401e15800001287a00944d00400400)
    (blk 0xddf7db2dc4725393603a02d000e803c07414003a001d00a7806a934203b2a3d001e83c07564ba004d004a726801f529c1a00094e4d0004a78068000253c1b400029d09a4d00)) (blk
    0x383ebe93a5b68e4a81eb8b403a002d00871683000b4005a0150e0d61e838b6589a003d08716b4974007a009503d003ea540340012a07a000950e0d00004a8736800025438340002a107a3d00)))
  let t27 := (br 145 (blk
    0x23ebee03a5badb04ea0302934189a160801adb0400096eb6d1c80a7d963e80200213410010035a0e96daa048f4111a00f526d0005600050054000500076b77b2dbc0400400000400bedcb41dadf6e2053a93643a000b21d00007590e800003d22800002538740000100129c9a0008014e84d000400)
    (blk 0x1d683b07d7d274b6d029c5a0bd76cb34000005a00e2d0004a16800020020b400100129c5a0000094ebd768771a2000000082d000400))
  let t28 := (br 142 (br 146 (blk
    0x25ebed83a5b1dc046a02830f4147a1808011dc0400096c7711c80c7d953e8020020f410010023a0e96e3204934113a011526d0006500060064000600074777b2dcb0400400000400bee4b41d1d275a05430f645a000d22d000086916800004523000002540b4000010012a07a0008015083d000400)
    (blk 0x18e83acbd7df6cb7102a03a0ad76cb74000003a0101d0004a0e800020020740010012a03a00000950ad768b71a2000000081d000400)) (blk 0x25e1f5f65b960e040060050000400400))
  let t29 := (br 145 (br 146 (blk
    0xdf65a0e572fbbb780ac080088d006981e800632820022740165c9a000ac001780a00c01960c00a00bebc05006000bc5f7755c8e4053eb1f4100100100100150001900015cbe07776f014018001000001cae5f7777b2dbc040040000000400)
    (blk 0x6d7ddd5703a5b7df6e203a874271aed000088f3b4400143a0008a00081d00040040040e80020020020023c479dab8d10000000)) (blk
    0x2aeeeaf81c3ec96df49d6810c2d09c6bb40001e3ced10006168002300020b400100100121e3ced6c688000000243c785a00000082d000400400400))
  let t30 := (br 143 (br 141 (br 142 (br 166 (br 162 (br 145 (br 146 (br 149 (br 161 (blk
    0x6f29cbb05d936ab1b79a6d06e69b40254dac6d8736e34ba0f8d2e804397594daedc68802bb71a2000eac6d76e344019db8d100056368023564daf46d636831b41e8bb05d0a82e802bd1b400713b145d6936b9741cba0d26d53685397401a28da002ac6d11)
    (blk 0xe3af29e0daa6d9368431b64da126d0875636c9341a47a00d23d00759268005439b40029e0da0014f06d000)) (blk
    0xef65b9714e5de6b3b41401daa000ced500107567684b8ba0ed1067688032bb40001eb9aaed060076b0002bb58004159da00015cd65000008a72e8003d41740029e39aac00000010f54e000)) (blk
    0x6fbed96de3d41754bb25d08592ebb4424ba0b38d2e8005473654badd0683b571a20012a5d1095c6b741a00011cd76acb771a20000000f505d0007a82e888d3c174001ea0ba000f515d000)) (blk
    0x11f5f49d2dcb8a72eb1764ba0ed25d768849741a71a5d000a7e6cb1759a0d076b634400258ba212d8d668340001f9aed6966e344000000229cba00114e5d111a872e80045397400229e7a00150e5d000)) (blk
    0x12f5f47d2dbc4754175cbb26d3eca9b58da0d782e9f4fb2a6d3e9f69cba7d3ed4174fa7da78369f4fa7da782e9349a4da872e8f47a3da872e8f47a3d)) (blk
    0xdf4bc3e074b6fd972ac6d736d1b45a0db46d1a2e8ab439768ba2f45d117a2e88b45174446558da2232ca6d11196536888cb29b47a4d36cb29b47a4d36bd417444629cba2230f45d111)) (blk
    0x12f5f47c0ed6cb73b78b2c7d726d13419e89aed00a3683d7349a0012d8da736af41a0ed7e68000539b4029f9abd0680003635daf4bde6800000002cb0f40016589a0012ac6d1115963e8002cb1f4002558fa7d3e9f5e9671a0d000007a5e6bb400000269d9abd676e379a1d00000000000))
    (blk
    0x12f5f47c0e96abbbb9dcb5963ee35dda3020ed8100776c0800343bb423c6d076803bb4001e1da2000d38d8768b883b5c4021dae20010eed10009c6bc0800034a9340016587a0012ad8d8711111115693e8002cb1f40015a4fa0012ca7d3e9f4fab2f8d768800002b3b40001a631aed100000))
    (blk
    0x11f5f4bd2d072b9fb1dcee5b4a9f607b43d058a1ebb4028da115cd1e8004ae36a0daad0683b639a0001506d00a8e6ab41a0000b8d76c52b79a00000000d2a3d0006951e8004b29b4445a54fa000d2a7d0009563e8004b29f4fa7d3eb4a9f400229a71a0d000008a6e6bb4000002a61baad576f371a1d00000000000))
  have done : (∀ i : Fin 11,1≤x i) → (∀ i,x i≤12) → (∃ m : ℕ,cost x m≤16) := by
    refine split_box x _ _ _ 1 2 ?_ ?_
    · refine split_box x _ _ _ 4 2 ?_ ?_
      · refine split_box x _ _ _ 3 2 ?_ ?_
        · refine split_box x _ _ _ 2 2 ?_ ?_
          · refine split_box x _ _ _ 5 2 ?_ ?_
            · refine split_box x _ _ _ 6 2 ?_ ?_
              · refine split_box x _ _ _ 7 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t0 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t1 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t2 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t3 _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t4 _ _ low high
            decide +kernel
        · refine split_box x _ _ _ 7 2 ?_ ?_
          · refine split_box x _ _ _ 6 2 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t5 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t6 _ _ low high
              decide +kernel
          · refine split_box x _ _ _ 3 4 ?_ ?_
            · refine split_box x _ _ _ 2 2 ?_ ?_
              · refine split_box x _ _ _ 5 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t7 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t8 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t9 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t10 _ _ low high
              decide +kernel
      · refine split_box x _ _ _ 6 2 ?_ ?_
        · refine split_box x _ _ _ 7 2 ?_ ?_
          · refine split_box x _ _ _ 10 2 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t11 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t12 _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t13 _ _ low high
            decide +kernel
        · refine split_box x _ _ _ 7 2 ?_ ?_
          · refine split_box x _ _ _ 6 4 ?_ ?_
            · refine split_box x _ _ _ 10 2 ?_ ?_
              · refine split_box x _ _ _ 0 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t14 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t15 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t16 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t17 _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t18 _ _ low high
            decide +kernel
    · refine split_box x _ _ _ 0 2 ?_ ?_
      · refine split_box x _ _ _ 10 2 ?_ ?_
        · refine split_box x _ _ _ 6 2 ?_ ?_
          · refine split_box x _ _ _ 7 2 ?_ ?_
            · refine split_box x _ _ _ 1 4 ?_ ?_
              · refine split_box x _ _ _ 5 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t19 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t20 _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t21 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t22 _ _ low high
              decide +kernel
          · refine split_box x _ _ _ 7 2 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t23 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t24 _ _ low high
              decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid t25 _ _ low high
          decide +kernel
      · refine split_box x _ _ _ 5 2 ?_ ?_
        · refine split_box x _ _ _ 2 2 ?_ ?_
          · refine split_box x _ _ _ 4 2 ?_ ?_
            · refine split_box x _ _ _ 3 2 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t26 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t27 _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t28 _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t29 _ _ low high
            decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid t30 _ _ low high
          decide +kernel
  exact done positive cap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Weighted cuts for eleven nonempty classes on representative 3. -/
lemma weights_2 :
  let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(1,5),(1,7),(1,9),(2,6),(2,8),(2,10),(3,7),(3,9),(3,10),(4,8),(4,9),(4,10),(5,6),(5,8),(5,10),(6,7),(6,9),(7,8)}
  let cost (x : Fin 11 → ℕ) (m : ℕ) := ∑ e∈E,
    if m.testBit e.1.val=m.testBit e.2.val then x e.1*x e.2 else 0
  ∀ x : Fin 11 → ℕ,(∀ i,1≤x i) → (∑ i,x i)=22 →
  (∃ m : ℕ,cost x m≤16) := by
  intro E cost x positive mass
  let mask : Fin 22 → ℕ := ![30,60,62,90,94,126,180,188,190,254,330,346,350,382,673,676,677,692,693,700,701,702]
  let missed : Fin 22 → Finset (Fin 11 × Fin 11) := ![{(5,6),(5,8),(5,10),(6,7),(6,9),(7,8)},{(0,1),(1,7),(1,9),(6,7),(6,9),(7,8)},{(1,5),(6,7),(6,9),(7,8)},{(0,2),(2,8),(2,10),(5,8),(5,10),(7,8)},{(2,6),(5,8),(5,10),(7,8)},{(1,5),(2,6),(5,6),(7,8)},{(0,1),(0,3),(1,9),(3,9),(3,10),(6,9)},{(0,1),(1,9),(3,7),(6,9)},{(1,5),(1,7),(3,7),(6,9)},{(1,5),(1,7),(2,6),(3,7),(5,6),(6,7)},{(0,2),(0,4),(2,10),(4,9),(4,10),(5,10)},{(0,2),(2,10),(4,8),(5,10)},{(2,6),(2,8),(4,8),(5,10)},{(1,5),(2,6),(2,8),(4,8),(5,6),(5,8)},{(2,6),(2,8),(2,10),(3,10),(4,8),(4,10)},{(0,1),(0,3),(0,4),(3,10),(4,8),(4,10)},{(0,2),(3,10),(4,8),(4,10)},{(0,1),(0,3),(3,10),(4,9)},{(0,2),(0,4),(3,10),(4,9)},{(0,1),(3,7),(3,9),(4,9)},{(0,2),(0,3),(0,4),(3,7),(3,9),(4,9)},{(1,5),(1,7),(1,9),(3,7),(3,9),(4,9)}]
  have correct : ∀ r,missed r=E.filter (fun e => (mask r).testBit e.1.val=(mask r).testBit e.2.val) := by decide +kernel
  let leaf (s : ℕ) (lo hi : Fin 11 → ℕ) (a : ℕ) :=
    let h (i : Fin 11) := min (hi i) (22+lo i-a)
    if s<22 then decide ((∑ e∈missed (Fin.ofNat 22 s),h e.1*h e.2)≤16)
    else false
  have valid s lo hi (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (check : leaf s lo hi (∑ j,lo j)=true) :
      (∃ m : ℕ,cost x m≤16) := by
    have force := tighten x lo hi mass low high
    by_cases cut : s<22
    · let r := Fin.ofNat 22 s
      refine ⟨mask r,?_⟩
      change (∑ e∈E,if (mask r).testBit e.1.val=(mask r).testBit e.2.val then x e.1*x e.2 else 0)≤16
      rw [←sum_filter,←correct]
      apply le_trans _ (of_decide_eq_true (by simpa only [leaf,cut,if_true] using check))
      exact sum_le_sum (fun e _ => Nat.mul_le_mul (force e.1).2 (force e.2).2)
    · simp [leaf,cut] at check
  have cap (i : Fin 11) : x i≤12 := by
    have hx := sum_erase_add univ x (mem_univ i)
    have low := sum_le_sum (s:=univ.erase i) (f:=fun _ => 1) (g:=x) (fun a _ => positive a)
    have size : (univ.erase i).card=10 := by simp
    simp only [sum_const,size,smul_eq_mul,mul_one] at low
    omega
  let tip (s : ℕ) := BinaryTree.node s .nil .nil
  let br := @BinaryTree.node ℕ
  let blk (code : ℕ) := Nat.rec (motive := fun _ => ℕ → List (BinaryTree ℕ) → BinaryTree ℕ)
    (fun _ stk => stk.headD .nil)
    (fun _ go a stk => if a≤1 then stk.headD .nil else
      let b := a%16
      let index := if b<14 then b else 14+(b-14)*32+((a >>> 4)%32)
      let s := ((0x80a2a90da6a5a8aaab09a10e03a40a00010615140fa0999a9d9e9f9b9c97969813949512818e8f9189939092080c878d8b8c838a82118488868510050b070402 : ℕ) >>> (8*index))%256
      let rest := a >>> (if b<14 then 4 else 9)
      if s<128 then go rest (tip s :: stk) else match stk with
        | l :: r :: tail => go rest (br s l r :: tail)
        | _ => .nil) 201 code []
  let t0 := (blk
    0xcb7ab29fd40eab7753a87d1e773787c4bea371396bab2881cbea1f16ba8dc5944becaa753fa87d1e7753b5d43e2ca37116bb287d1e7f53ba1e3e2ca37116438f858447cc6663e6b1aaa1f35c0884798dd1eaa)
  let t1 := (br 135 (br 129 (blk 0x59c4e5be257157889e590c7664d63f226b93002) (br 140 (blk 0x59c4e5be2571578b218cfc64d6ee226b93122) (br 142 (blk
    0x198f53897d1ed7479af05fc219000190e2751e) (br 151 (blk 0x77d31e2780f935ce1bf8d5c0190030019002e9300174bf8c003215c47e333f5bb888fd72fe32222) (blk
    0x390d62e02e15701b9f86c6dc2a7eb13b336b93470af8c45d268e177239c01dc8e73f0c9bb8fd626ee3f5bb9dcee6b97f1f38dc05fd022be8000174bf8dc39c60fe80007f40003fa1cfc36e19523f588b85dd66ee3f5c9af8c45d26448e797713b88fd73ce3df47817dce300174f3a048002edd3ce32222)))))
    (br 138 (br 132 (blk 0x59d56eedf50b9dd2e7713ea1dbc026ee) (br 143 (blk 0x16755bbb7d42e7743b78dc0c00c06ae6f1b80ccd1cede37053b9dcee) (br 142 (blk
    0x16f56ba81d50f4ea37089b98cccdcd68e1aaaa) (blk
    0x30ede3706782cd828dcc00e0f8839873c7e013611b357378dc19e0337301f804cdcc2e133f1919b9ad1c38e16f6f89c09dc8e701717d5c042ec7382b809dbc004e048e76f00383e7e13573780fc247eb1223f5b79c89dd8e702276f111239dbd9e0bd71b09d03b3cc07e036b1136135737ad8ceb3cc266d66678e76f6faadb5c69540ecf30555679addd5556eea))))
    (br 149 (br 142 (blk 0x6697d4dea07543d3a984dc7e11137358d551b9af5d48e11aaa) (br 153 (blk
    0xcbb97d6ee6f53b9bc6e2707d43838dc0c14c26e3f0089b9ac55c047eb1226333735a3875d428e7002473911239c1d4eeaa) (br 136 (blk
    0xbb78dc0c967e1b704986780fc00c26e0707cfc36e127038fc39eb70138cfc266e6b15700b8ebc06ae6f01f841c1f33f588b8ebc0166de225737ad84fc26c2e1970867805c60d6227e336b11719d9d79bc2e3313) (blk
    0x26e6b935f0fd1c38e141749a3857c3f047382b825c60e12ee03f5c9a3857c3f247380b8d5c002e9322473b7801c1f772b9bc0ee773e39bc0ee277239dbd6c7267e45f18678245c6ee6406b3cf01838fd67260ee36b3171e795c066ae6f59f8cc5c6066d726be3cf6385105d279e5f1823e3b3c06457267e5f1803e39bd2ee0322))))
    (br 146 (br 142 (blk 0x16f1038a63cbe8f35c0c7a3d1e) (br 153 (blk 0xb7881c4d73ee5f40c7a0005d31e80080098f1fad7d1e222) (blk
    0x5ae609ce8e0c70378039c68e14815f23879d8e14047000ba5e011c010ae0af01f38d5c010e028e008705700384ba55c00007eb97806f023801c01ce36f2b80a09c10e1ce105f239c1bc00410e0ae0e70b8c005d2e8e0057000043b7801c1ceb70902b9bc1ce070085dbb9c6000ede047038002edd2de20000)))
    (br 142 (blk 0x39e6f14c781c4d6be8f409438478b9d0f4e22751173a69bd50e0ea6127552fdbc531e6b8122294fd5b139dcf0882de7842a87414) (br 157 (br 133 (blk
    0x37304ee71ba381bd8e0236f2b89c6702be4713b9dbe771ba223875dcedf10000ba5e011c18e0df12738e15c04e572381121c15c028e70e72b81017cf8e044087057073abd2e102047382b809e65d8e02002) (blk
    0xf3a1dbc00e3f06f880fc34eb7010ab9bc07eb1170803aedc64467eb117195b7abd6e322223f5c9a39c0d7cede242047380b95d260402e97700239dbc00eb9770012b9bc44572ee003f5cbc03791c048e046f2ba00a09c504e4870447204382b809d1c0010ede007002b9bc044ede202))
    (blk
    0x79d0ede64b3f0cdb800245c800c20e3f2593809cae6f5b09f8649c8c2e14171f908184fc66d622e33b33473b7ad8e4fc6ee3f2048b991dcc80c80d664e3f138dacc5c6567e3226b935f1a0ba4d0ae5dc450ede60b40610720359ab9055cdeb40146b97271af89c02e97272003a39bd727e4000424)))))))
  let t2 := (br 132 (blk 0xdc1eaa38d9cb8e3633d8750b9616fd4dea51741b3951c7be53674b961d50b52e83df2a38cf7d0b0ea5876f13d47c00aa8e76f0f815561cee3) (br 136 (br 130 (blk
    0x57c6c7ae33f1db8d9e6eded2013) (br 141 (blk 0x15f1b1eb8cfc6eded8710f8047c020ed871088ab9bdb0e23333) (br 143 (blk 0x7565c6ce576f6f961c010e1f088c387ccae03555) (blk
    0x176f6c38afc4c23e05870f819c0f0670f82fc6e0011f003083b61c57e21870f80dc0030e1f1f804dc222ae6f6c38afc4d2e11f00ac387c0ce079b8059d7e1f01b8047cc0023e01870f980fc2f07119b9801c420ed211076b0f8456fc3e0111f3088c387cd5e0dd71b788ccfd5e6f00380dbda446de233736b7a8cebcde2336f6a99df87cd2e3d6f6b8cbc667eaf3780ccebcded5333d53))))
    (br 148 (br 143 (blk 0x3b4ceab770b9dc3e6973b9c11cae000473b78155dc8e76f6f94dc00aaee) (br 154 (blk
    0x7699cdeab7755a38d87eee1f30b91c2e0ee70472b80011cede03f012b9bc066e448e76f1b837ca06e60133731999b985ceeaaa) (br 135 (blk
    0x5ad1c2e8de57057834871c2ae0170470b8beae0af01785cae0c75780bc4ae02473b780fc20e2b7091fac55c02e2f92b9bc00e2b708b78acc8fd6de705701383829c038e107103b78015c44ede00711378add60e2202)
    (blk
    0x1473b7b499c0f370678101da46e06703c4dcc07e1a710b0ed09b9ac55c02e2fd2b9bc40e23f089fac6a95cded26703cc1da466d9eb1a3a3735b79cb495c8ce21c70e838a9d05dbc58e02172b9bc5a4144ede2071638fc2447eb6f2b8881c4244eded267163b3c0880ed2c7338811b3d8e12226f692b99c422d9ebda1222))))
    (br 147 (br 143 (blk 0x1b3171eab395dbc3e0555) (br 154 (blk 0x1b3171bb7b7bcce1f028f8001daa3e011f08eaab9bcce5333) (blk
    0x5dbda3e2f31b833c16237e237020f819c6e0bf678104dc020ed61f01b8047c7e0b7015f88fc203e60037088f980fc22c34ed3f0880ab9bdac3e1b13708b846fc43e3f097acc47cc37e01671b986c40c47cc27e1bf0388441dac6e113f08888f9ac45c37eaf01784fd637e17080b7abd7e21116b1370b8445bd5edb31111)))
    (br 143 (blk 0x1c759ea8b8ddbcce51f018f9814efc3e69719794cefdb56ee1f30b9dce05e773b9ff67aaede1f0199eabe9bce5ea61f2205b0f90ddc3e6404) (br 158 (br 134 (blk
    0x2ded1f17afc4c6e0bcf09159f8bc443e0671b8bd7ed7513221b837d7ed7180803b587c06e0cf0eb8d2fc43e3f0178fc6e1441f301f800dcc17e3f020339b3c28823e603f0dfa9d6e021137309f84db69d9e13113) (blk
    0x37e1f3588b95c1ae315704bb5c6007eb15737801c022e6f5788bc5e25737801c46debb75788c88cdcd62ae6f108b9bdb4224ae6f1038fd624427eb3225737b499cd668420eda116b3225737b587c366e13370a59f87c263e2f10f8bc83e61437208f984fc26c6e1111f3588b844fd625e36b313))
    (blk
    0x6fc3e6b746f2b836bc223a0e41170172b91bc5e12f1fadbce0ae0d2f23838101cae42f0b82b889dbc00e226f111b9adbce5aae2a5720e839d29d05d05dbc45e571789dbc40e236f2b8889dbda4ce24076921b7b688ddbda3e262f10f819c5e01f30839001dac5e4011f35b79045c807eb6f20823795dad66e4244111)))))))
  let t3 := (br 132 (blk
    0xec3aad6fd42e56f52b3ad45cb0ea6f542dfa977d70aee1742bba1cdea7742b7a9d1caab6c67e3b71b7ce1549e2e63857743b7a1d43e0007302aab9bd0ea555870f9a5c60ee773b791c3e0001f000f9a5c60002e633f1bc1387c0070ede600600573787c0c0023e87300000fa1cc00e00e8e000)
    (br 136 (br 130 (blk 0x58cfc76e5f1eb8c7c26df5f1bb7909d0e1f2b84ccd7daace576f438009cb0e76f69003b48b4887cde2d22a76f69003b4809bcaed2022) (br 134 (blk
    0x2c2e11f09b85bc82ded8712f96fc47e12870f819c0f37003397ca3e041f0203b61c4be53f0df8b5ca10e1f0338dc146e00675f87c0be505f280f8021c3e3f0d38b57ca23b4e25f289b8fc14e6710089f8757cb4ebf0f84006fc3e100)
    (br 145 (blk
    0x2ded5f2c38985c32e1bf00eb96fc47e10870f819c6e05f2b091b81877d40ce5f2df87c0c24c27e101f5f8180186fc6e010870f980fc0e0170ed0038b6adc246e60076933880fc2ba0e2a610733944585c23e1d072f944441dabe5bf0f88fc227e11672f96fc3e0001f086af94fc223e11)
    (blk
    0x61c3e6171eaf975d55e02f4b8ebc0ce2f01f85c75e6f06d06d33a81bd5e0d22daaf03884b57cadea6370b868e8dcc2e3af37819d40cea33f0b8ebcde0226f5130b8d9d42dea16171cb8f57cadeaf5f884bc03ebf3397ca0025ed5f2b7abdae53f0b84035ca27e1f0b84446bcde672f96fc3e0111f5f80447d7e3f08888fafc7e3311))))
    (br 148 (br 131 (blk 0xafab5d4de72571578a81ce4ae21f3178a87cd62e007eb470b80380390a39e9c42c22c6eb1010) (br 135 (blk
    0xb5af87e8e170d733a845c05cbe67523855c05e470ab80bc8e5704b97c600ae02f1fad7ccea470bb7801bc468e16f1386b9dc0ede047002395c02e5f1b78017d402e5f3b8891cede00715bac57cee05f292b9bc00e2b758915bad7c6de226f1137889dbc00e25f3b81bc56ee0)
    (br 146 (blk
    0x2d6be1fa3875cceac70a379c1045c8e705f18af99d4e86e8ce2047382b819d44f8e005711239dbc00e67101f857ca4ae6f33880fd620e0107119facc5c64dea23f5af99d4de70336f3813838011dbc18e005f503b7881c44de22)
    (blk 0xa39dbcce07ef97d59e04b6140073397cac84c8be306cf009f8cd5cde672f95ac48ad84d85c228d639e116750b598b8cacc97cceab63773b7b1cc2e40040476f338b1d6c8008d9eb67039040111af3ccea1242))))
    (br 147 (br 134 (blk
    0x2ded5f77987c06e0b44bf11f9087cc00ce5f5a8b95900dc0c886e05f59a203b57cac3e037021f87c06e04bf16b9407cc07e0bf003397cac27e10615f1830f84dc2be31bf0f8fc2bed55b7096af969c7e1313f09eaf94fc207e10)
    (blk
    0x15f6adb19f8d9ca6ce6f2b85ca3e2f2aab0b8c7cae000573787c0000ae6f6b588b847c05aeb5bf11f902cfc2443e61bf02339ac46cfc2808c3e1370883b4fd623e01bf108f8fc0023e3f088b58f84c7c2e1bf6eba80075bc2e32111f1fac6fc2ed6f1784006fcdeaf1199b7b6bd67e322111))
    (br 159 (blk
    0x47cd6beda673b9c05c35db422e02e5f6d33a855c1baea005702fa80fd6beda67537911bce0ae0d2f0ba6bb6801dbc00e00172f9dcae0257013b7801c4bea05f6d3b9bc44beda6753599b9c041dbc6e04043735eb79d15c940e74416f3820bb78005dade211476f103891bcae22476f693388341c423adea11)
    (blk 0xafb71d6adeef2b79ed8bc454d63e43aab61f2bd9cee1133f0f9bc886de71f00003b787c0ce2f00f80187c2e101076f6e398bc443e06717807cc07e00076b17800187d622e10b37208b795db67e400011))))))
  let t4 := (br 135 (br 129 (blk 0x2e4ae2af16c799d31e5f4798bc4d73be8f220ba77d1e32f17a77d1eb3f18059f97dce30000) (br 131 (blk 0x331e5f47b5d1e670b8145701781c47eb817000720) (br 133
    (blk 0x372ce8f38738d5c06be677ba05c1205c11c05d2ce8f2b839c7be8f02fb9d02cea06747820415c12ce8f4bb9d00001ce8000) (blk
    0x13f5cb3a3ce0e0a70738437d1ee71ab8017cce8f73a05c0dc15c011ce170070d733a3c00e0e080917339dc0002e96747b9d06ae0057002f99d1ee740004004b3a3cae008007071538a59ceebb7738c09c11ce5f3394000a59d1ebb76fa3cae070006f9dc0ae807000073a15c0e2b758815db8c82edcbe770005db97d1e000))))
    (br 131 (blk 0x65bd5cea0753b97cdea0755bbb9d55ae6f503aaddcc6e8f55379c95c55e2207392b89ac4058dd702210210f4e2000) (br 146 (br 133 (blk
    0xdcb3bdcf008e06f22738d5c870e02be6737a3c0e8f3a0a385d111c2ce6f1220ba59d1e78047022ba011c09ce3df47821c15c1ce115f33a3ce0ae017067103c023819c412e9674795d001be8f042b839ccea00671042b819d40ce20)
    (blk
    0x59d31e6f392b897d1e25f59f81d1e8273ba3d1e707141f8000fd7020007eb976f0038200f7cde8f738d5c82de57019c38738517cede006f2b81011e011c002e95737820039c610ae0008570003b7a00a01c1ce9df28004d8388c0215cde0e703a6c9c0021cebb719115cdb9bcae222000))
    (br 160 (blk
    0x61dbcce955f530030efa6801841cce955f501f8277ca007e16728ab9bcce955f55a25b09f8649c0c9be95006b117088399d47e133f09b588b8d9d42ce95ab33674d2fa9dbc48e61006b470a0a239dbd36c87e4770b99102d8501ac441d366008d662e34b3f19235c9af8c245c60136ee00)
    (blk 0x1674e79bd1ebf747ad9bce4e33773b7a109dd4de784fafa80095d168856d02222d702be2704083c0380005ae73ce4e33815f13821c15c222e97270803c37801c00de4720059fa5bcae411000)))))
  let t5 := (br 160 (br 136 (br 134 (blk
    0x5ac45c23e03700b7b6557ddebf11f8519d2abeb5bf000f8107c1be9b4444076caaf94fc37e24674aafafd47e043f001f847d7e009df2801fac47c23b2abe5a76bafd4002ce955f2848fafdbe50000) (br 145 (blk
    0x2ded955f779ac45c2967e1b7215f88fc20ce955f5a8b9592fc00c367e14bf003588b852cfc36e49df2800fafc013be5006b11708fafc03b2a220ed955f29fac46fc42ce955f5a9f840fc207eb119df2806caaf94fc227eb11951)
    (blk 0x1d955f2b588b8c7d7ed75008b7abd67e1d7286bafc42167e132f1fac445ac45c63ebf4b3965c612eaf0178259ca22ce9511674aafad5bd5e1f5f8044c4fd62007eb11f5f85c602373be5000))) (br 132 (blk
    0xedfaad5bd4aceb770b9dcdea70752aefad8cfc6ee17319f87ce0ee773b9dbc3e047003000f9a5cae000006b3171b8059f8ddbc000ede000) (br 147 (blk
    0x176f6afad45cb7e2261f025f8887c0ce5f5b09f911901840dc080ed5f5ab25321f9087cc00c2ce5f5a00030f80757ca7e103f082b9bdabeb5172d3588b852cfc844ce5f5b09f907c08c2e141f00325a00f9801187c363abe500d5f2838fc8007e1f088358f84c5c3ebf2f8c4757c623abea00d5f29fac7c28047eb302)
    (blk
    0x1bf0f9ad7db4ce770b82380b97db4885e3f5afb69bc88de44705f503b7801c00bea0d5f5379c89acdc8200c6eb5f339dc88e036be30076f1023b7b47c4beb62f1110f819c5e061f06afacc0001dabea00061f5a0b902d7c622beda00))))
    (br 159 (br 135 (blk
    0x1676f003802e75dcce8f2b8117db1e673790460505d3aee674795c08bed8f2b8115c08ae09da67478363c07eb9d7733a3ce0de57022b8057db1e706737a3c0e404706f2b81375d1e0076f00382768027685cce8f2b8019d1e0573780363c13b1e67479dbc00e00b6f2b80001dbc00e2d5f5006afa9bc40de20)
    (blk
    0x765bd56eea5f37aaddce0e2aa6f392b8ad9045c1c4c00d62006e6b96737a3ce86e8702be673790445e0005d2ce8f224b3a3c00ede80207404b388024fc8007eb967479bc80de409674780259cee006b98367379c9c66702be2703c04b39bc40002e9673b8001e1bc80e406f3388019d2ee11))
    (br 134 (blk 0x2de1f322bc0fc01b316c29550c88beb62f222432233a6d89c88890d6280ed9b5a5f5a001f8136557c7e1003f0830f926c9c89b2ee072fad000259c0eb40000) (blk
    0x2d709f15708cebb87c863e4d5f37904445d3a3e6f53ba87cce6f208b39bc8003e570a6af9bc8001b34ae415720ecdbba97cde57459f9105c8167e400b3f0f90512cfc3e07208a03795d680212ceb3f0f9bcae440720b795c822de57420223795d02e40040b3f37900015cdeb4001))))
  let t6 := (br 137 (blk 0x11f3907895c531eaf13178bc1e3714d67897d4e546e729f12b8a63c5ecf4f89ca63cae22f4fa69c97d447f9a725f513c6493ac426d0026d8bc44536d04e272c7ad7d1e22) (br 132 (br 139
    (blk 0x61d5957ea7f573a9e2d05c816c5e2f17ad87c84eaa) (br 148 (blk 0x11f47a7d46e8f67a3d6ce4e57138de1495e309c851e) (br 150 (blk
    0x6fd951ec8ef55b0f9d15c8fe1178127409bc29f87c05e53f0f95c8aaaf0fea17200b98bc5e2f0b987cae4aaaa) (blk
    0x178b61c271f91fc4e0c17139865c4e01730a3005b0f911c86e42f1f87c08e42f23b0cbc5e4760b89c3e02f0b9910bc2e62f178bd6c3e57257930455d024e3740999f87cae4c3af21aba109caae855557460b89d2e270f80bc2e613f217990bc2e61f21b909c7e1f2178bc8ec1f178bc5e2f0b987d5e4bf4784dd5e45271f87d5e812f2aab4b87d5e4aaaa))))
    (br 134 (blk
    0x23e62f4388fc5ebf15b90bc6e8713178fc5e8c0f2f94000bd0ecf1078a327c4be270afad1117d6c8e271111462facc3dde2707acf5c2e111b115f5b0bf89c8fe1722230a2fad91c4ec7138bc8ec33f211fb1c4e2247607bbc2e2720b991105cc5e2247607b5d662e34b6144b2725eb9911135d6c5e222)
    (br 143 (br 148 (blk 0x87a87d1e3747adb3d1e8357238c8d5d186451e57464f885c22451e) (br 130 (blk
    0x587cae481af262384efd1e18272b8dc8f4713b3d8e42f19b91c35ebf1790d1c66ae8c271f91fcb6e4e7281f87c88e271b8bd48ec37f297adc3e4aa3f0fb2051c38e13af243f8463d1824e47619d461bf96bd6e1f2111e2db87d1e22)
    (blk
    0x1574607bbc2e274fa5c4ebf10cb841fc2e613f0a87bbd2e612f00b984fc85e642f0b987c88e271b8bd48ec0f1938fc85e3f0f90bc5e47607bbc3e2f179fd2e612f178bcc3e2f178bc2e61f579320c3c68e11bf47a0462bc386fe11375791c355518b5e7f29f901fca5e3f0fb11c751eaaaf4607bbd3e972d0f8bc2fe0f534b8401a5c2008ec0f50f8bc2d2e1f090054607947cd3ea12f0b0fa3c65ea)))
    (br 145 (blk
    0x1870f88dc41e28cb12228cb61270785cc3ae31d75f8a5c237e21170eba7d7e21007f5b0eb89c7e110f6b85cac24c242e10b613f22321791d97ae27309f84bc1ed70b8efc45e61f0090b984bc5eb64d71f90bc8c2e142f5b0f935c6e4cf1788bdae3f0f90bc5e2f30f90bc5e)
    (br 148 (blk 0x35e1f11b8a303c56256c245aeb6cf111116b87d1eb63747a04e3d1e1f35b3e3c25eb3f1788a32c43c636236c6e1111) (blk
    0x3aeb61f40d79304604dc8e1af2099f87d9028e1af20c0d79060d1c65186fe30c52af460785c77ea5170cfa5c2002e617f1f8401fc1e697080000b987c88e11c4729062383cc3e2f080000b987d9028e118118118c3118c0f28897abd19621e170b080db09f841842d87c287e1f088b0b9002d87c23023181e3111)))))))
  let t7 := (br 135 (blk 0x5a013c08e08702278fc0ce2b704001fa021c08e04875b819c416e8047005fa002019c5e0) (br 136 (blk
    0x163705a0b933c12e443f1b82d33c02e4c0f2799d402286e4f05b821c18ce927000659383c9e6756fa819d2abe2701399d22e271397c4e02733a6dfcb6e4e7283f85c6f0f500bb9c1e50007f0793c4be505f5a002fad001fc1e4f5c938037d2a01368013beb4000)
    (br 142 (br 146 (blk 0x29e262f4388fc5e9bb717b0c8bc5e) (br 157 (blk 0x14f132390bd367e4721791d86fe27061923b05c4e0f100b9005d8a448ec0f43817ca0beb4005f5a002facfc5e222) (blk
    0xcdb2389d878e273f8cf151c7e273f89cee3f3f8ddca8ec171383d52e2750b989cfe271f901fc1ea9713819005cd81e39f193b1c4e0f1162bf94b03d552e60f111123b03c9ea5f2c381e8beb31713a7d4164e4f102fad89cfe271f901fc1ea17200b901fc1e4f12222fadb1c4e4f0788b0cb31c74fec71388b03d58e17138885cc1e2422c0f278b1d0e242bd7638c912f5cc9e24244)))
    (br 147 (blk
    0x137301f813c181e87000060793d726be3d71e78137d522e3971867805c81367be5171a43b7cbeab30b305f18cd98b89dbe9713802d7c64e9f27b3c02e4040cf3027826d0026d89dbe3f139fc604edf0b991fc4e07f07a8005c80fe0f27ad7c682e40444)
    (br 146 (blk 0x77c9e262f4d9f8bd8645e2f639813c00d724f2f22278013d81e2009b300) (br 153 (blk
    0xcdb6389d869e0f199e29f9fc78e2713f9405cd8e276078cc3cfe344c0f1abfb1c1e5020c0f563a5d3e5002c73f83d40058ec0f27a97d662e30875eb8c0017d662e2705a7a7dae300005f5b139fc4e01732005b2002fad93c1ec32c34c34c771607a91303c9e2444)
    (blk 0x71d81e4f5c9af8d90245c6ee172f8c024d7c613662e30b309b63270b99002d7c4e009b6331761a160793d6ee4444)))))))
  let t8 := (br 132 (br 137 (blk 0x23e8f1ba3d9e0f47a7d1e62f4783d94feab6e71939dc2e6574095115b61c1389d867e8271a8b997eae2f47a09d8658b0ae270964faa15c4e128573fa5c4e0012) (br 130 (blk
    0xe0796151cac6ac3e57243a3d5e47f1a2ba10dc8f471389c6e8747a04e0ccfc3e57243a3cfe3af25fa3c2ae84372390bc8e2719babd090e2387478e09c6ae87f2db907d0e0051f5b921c05e473f89d6e372102bf947d0e8f5babd084655e8522)
    (br 141 (blk
    0xb0fa1d1e5726078e7c75e11bf47abc2fe1157421b91c30e2c344713b0f3c5e23743a3d5e81c34c37f18c57930cf0ebc8e2711aba309cfe3f087947c04e3f20f839ca07e1f223b0cdc84e37179711c4e51f1791cfe502c0f2c28f8fd0e2f1a99f87d0e8f57a11fca0fe353743a3d5e81318521f43a3cfe50852)
    (blk
    0xaba303d43e8705f825c213ea9709b801fc1ea97308f809c3e0370034b907c003e0971f90007d0e262f62383ca05e047607aa5cc4e371788dc04fe0f54b984018bc181ea3717898bc03e8747afd1ec0f2c57a5c2222d2e7f078c444703d515e9f51ba1c0233e51373438bc245e9731ba1d1eaf40978e2bc4e328af3f9408a2bcfea022))))
    (br 137 (blk 0x23e57157883c45e372b883c4c5e9f116783c4ae262f5afa3c441eca7f55b2fa04888b27d50ae2713ad7c6236be68138272408c2b9fc4e011) (br 145 (br 136 (blk
    0x1cb5f139849c1e870f80dc0be51708afbbc2e1bf0f80457c2e274fa1d43e011f008b861c00feb615f29f875c4e00f4387c0bea25f0b89d7ea117082f85c4e8700438017d6c27e487120b984fc80c80c967e400) (blk
    0x11f4389ad0bd7e2b3f22fb0c00bcbeb63723d1c4ecf4388cd1d867e47f1380fc6e2f61961923b03d0ea517138dc022e647f079401fc1ea001731b8bd81e344cc7290607a8011d81e871b82ccaccdc237ae3117085b09f901902d8dc9aecf178870dc44190e210))
    (br 143 (blk
    0xdb0fa1dfec814708d784609c6e8707a3d8628e1347199f87d0e8f61bf8d23049c6e87478cf20d61fcb0e8f00fa1c4442e61f43a3d81e3811af0bf844dd0e0f47a04bd0386318638627e1f43a3d9026fe81008c3af13870cb21561fca015e8c0f77a1c3e037008fafc022fe0f438987c2210e0087000fa1c18c5e00c0f509607a87d0e2f088fa1c5e12)
    (blk
    0xd7a32c9c1e870f80dc462e11f5f80445c30e00b613f0bf89c0fe0f43885c202e1087004387c46e2b6470888db0f8507c7e111c470787cc2020010e1f35ebbfc25ec80f589178bc5eb6813708c18e4078c446d87c23023901e3111)))))
  let t9 := (br 145 (br 136 (blk
    0x2d682e41f04b90dc181e4f67828453c01967e19271383c9e1f01b805c7beacf004387c1be9537009b8077d2abe5117088ba49c4e4f0f80dc13edf49380007c1be927000f93c10e03f23fac9c00feb3f0c9393c1e3701818793c6e0df4d0b89c02e30871b837d24e009270278dc02e27049382cfc93be4f1b82dc816e404f00278013c6e01749f8000277c2e4000)
    (br 135 (blk 0x14f306f8821cc07e0df1035a0b925c817e3f06238002cfc9261922e4000) (br 147 (blk
    0xe0793c6e0b935f198ba4d7c67beacf01cd98b8f7ca70e370598b8c6ccdc23726be33708efa45c4e37278025c4e04f1b827c2e3001708278dc02e3017085b4939277c7e273f89c6e023f23f8c0fc89e370106fa45cc4e7f1f89ca6e007f0793d46e0137001b8013c6e07f0785cc200002e4037278005d24e00)
    (blk
    0x3be9b637278a1c5e4c327629f8dc5e337110b98dc9e2871261e793c48781e353711607a8dc446e2237278ad917d86005e5f5b2783d8666786581ea44c4f07a8444dc9ec705b49a115b249848b9900026d8cc5d86876bec3114))))
    (br 153 (br 132 (br 130 (blk 0x161f278bd0eff61d7844dc9eff61c3abc86704ec33c0f1a9f87c9e2f43a3cfe3437278bd0e7f1938dfc64e1f278a1d1e7f183f953d1e2) (blk
    0x22e61f278bd0eff6078cebc2fe1137278bd0e0f47b0ebc23875e11c0f19c5784d3d9e8f18e07962bc4e51f2788cc7c9e23f438bcfe3087101f8dc9e2873f8c062bc4e224f47887c9e2f43a3d81ea6974f8c001a5d7eaf00880607aa2bc9e3704fa827d2e1004f1b88c4dc9e212372789a5d0e8af0190804579fc1ea0022))
    (br 137 (blk 0x8fabc4c5e23707898bd67e2f116783d94fe8b3222b6815f18c08c64f85c2000381eab31b6311) (blk
    0xafad87d0e0f47abc03823026e87618899f87d0ec32f608c19e18fa1c4022e61f4383d1e2f6078c463044dd0ec3111c831f4388047d0e200c0f457a1d4663e871008fa1c0003e870005b0fa04604dc231827e101f1fa1c4003901eaf4387c02262e101f4388047d0e000)))
    (br 135 (blk 0x29eaf301f801ae49e5ec102f1783d91664447e2f043abcc10167e0006b9c111174e1878c0703d0600167e931c30c0f1805b4089fa4c70c05cd3862386181e83000) (blk
    0xdb457849d38666e4f2fb0c444e70cfc6e4f3f8c9c66fe30c83383f080607a13d5e3700b8ccdcc6662e334f1b91cc2e397181b0b8c085c6726315e170a78dc0002e304f1b85cd26000229e3730ba43cfe380080080080087f07abc000002e68111017349ba1c1e3011000))))
  let t10 := (br 138 (blk 0xc319f8c3c7aa4e47078d8e7c67e32707b571c69e771e3a7c6c7aa73ed56333fea9b0f93da5e013d53) (br 133 (blk
    0xc3f8dc9cae27738ebc4e27239fc6e4ee718f93da0e0111273fb1c61e31f27b41c5e77338bc1a0e70434d0739b8bc66663e4f6838bc1e77538bc5e6707bdc5e0f6f81c0001a0e708717921d4e2f3b919d0e0722226839cdc5ecf1789c6e4f17a1c5e4771b93c1e773ba1cee4771b93cce0f7b81c5e40f6f81c4888ce073a2223381ce4e333)
    (br 131 (blk
    0x2fe0f2c2cf951ca7e1f2781c5e55550f279ddce5873b81cf07e45773b9dc0e783f25b913d3e21f0129f87c08e779b8bca8eb70f80dc0a3e4f0028f8bca7e1f278bd0eff2b909cae84371789c6e4f1789c4e5742787d1e55b70f8bcaa3e4f3b954fc3e4f538bd1ce17017743a9ce0ae0273c00139d09c6e4f439389ceea73a1389cf04e2713a9cf1ce54f0fa7c40aa8eb70f81556dc3e4f3b95553cee5)
    (br 144 (blk
    0xbfa0d1c61e31f27a7c6ce07000198f93c1e677b81ce1be20df738e9c01ce3067038bd3ea717b9c614e000704fb7dce3000674381ce0ae08f07bdd4e70270839c15c84e74274383dbe07479c0dc0c1c00e84e67039e10dc5e47139dc6e4f0788bcae4272ba109c4e372783dee82713a1d4e70271389cf04e27138dc9e0f6f81c5ce3273c001839c09c4e70702139e109c4e)
    (br 142 (blk
    0x2fe0f2c2a39541cf16e44f0f883c46e00e728f8007d6e04f1438011d6e3703b9dcee1f27a3d6e874795c830e771395d09e3712abb9dd6e1f2783dee9f53a3cee82704383cee7a70003d38044dc9e0f3ba09c0f4e80311770f93c1e7743cf94081e1489cee)
    (blk
    0x2feb7418f93c1e39f1819efa1561c9c63e4f0788002dc3e4f0781c5bee73ba3ce000e09f6fa9c00010e07386f95c0001e7a700003806f81cf086e004f1ba3c609e37079e09c02000e0e400df039e13c3e037000f8007c003e4f1000f93c1e8f0010f93c1e2000))))))
  let t11 := (br 136 (blk 0x171f0e09b849d8ae15f18ab87c2fe117f57846bc23e11) (br 135 (blk
    0x5d1c20e4c70d39111cae1c17f08a783d8be776b9dc0e215f6bb99d1e7f083fb5da5e112f2fb41c5e9f3b8bcce07178bd821a5e2f2fb61c0eff079dd4e41072b92fc1ea11bf079dc230e0f61b381c820ce072083381c8230e0f66bb5dc23aed0720806eb81c8200ae11)
    (br 143 (blk
    0x14761b939fc7a6e4f0390449c4e376a783cee0717a9c5e9f3b841ce5e8707a8bcae4387079dd4e74317a7209a783d8ee670389dcfe3467038bd3ec341c9f18a4399c1ec30717901c5e10f61a0b381ce8823a0e7cf1793c1e29f113b1c61e324f678bc1e235767a1c5e3334f079dd9e9f3b89c74e7c71878cccd9c0e7cf278bd8e10f1a2783d4669ecf0788ccd3c1e7719a7b3c1ec33333)
    (br 146 (blk 0x28e71c114f07b35ceed071538871c20e40dd73b81c48fed7339dc229a0e2f6ba9c5e119f663841c80830e0f66bb5dd8e10720683884775c0e2444d071784775c0e744111) (blk
    0x51daec372713b3c38e23a0e400d76839f3c5e4f078883d0e2444f078a3d0ecf07a84853c1e7767a9d3e8f009e7a1c1e77089a7b3c1ec773381c400ce07178003d86899e67039d044133c9e0f66838a81cce200d20d071006839d04413c1ed2444)))))
  let t12 := (br 143 (br 138 (blk
    0x307e3b71878c9c8e0f19f8f549d8e0f19f8f55c9c61e4f3ba1ceed0739f87c06a6669e9f3b87c7ed2f00388341d1e2f00f8fd0ed0717a9c5e02f68390001dae5e000d0739f8bc445e0) (br 131 (br 140 (blk
    0x1787f29f913c1e29f15b8039cb6e087001f87c88e3703f8d3c486e2f278b1c4e2473f96dc3e04f12278a1c403eb72278893c56e3717888fc3e4f17a1cae00f5409795c9037e8f0aba10dc9e24721791c4ea4f1b8bd1e8271ba1d4269e0f50fa3d0ae7f1389495d0fe5b70f921d1e18712a39fcb6e1f0100fa3c50fe58747847d1e2)
    (blk
    0x27e1f2783cee87f0f3869c013e7753811c010e0f3ba9ce1025e8147083d392046069cae41187f1b9393c6e0f3b849c26e4f079dd4e72f2389c48e1387079dd4e70107270a783cee471389c9c30fe5e72a783cee1f5ba9c0000f4e87078800013c1e770fadd3e77239fc2013e770239dfc4e022a73a39fcb6e1f0110fadc5e221f5ba1cee1331f5ba1cee133))
    (br 144 (blk
    0x11f2783cfe81470b39dc0e00677b81c1ce810067038bd3e7f3ba0420401c0fe1087079fd02ce771b381c5ea747841c00ce07179fc200e0067039c15c82e82e830fe37273381cae427089b93c1e7f339dc6ce8f038019c0e2f238401c00ce073a4395c8230e0f3b801d019c0e7471393c1e2444f67a3c429e0f3b8053cfe300)
    (blk
    0x167039e1fca9e0f10f802dc10e00473f83ca3e0270f813c403e4f10278815d0fe54f0f80a1c3e0001f278adc5e04f112787d1e8f0fa1d1e11b70f93c1ef73fa051c211ce10087079fc6f0000fe107f0843f853ce4e104f079dc069e0f3ba1fc4e0087f13809fd16e37271393c3e0f5b91c6456e000f3b807d0e0f5b8c00007c9e0f5b81c11ce10020700039c0013d00e700000))))
    (br 144 (br 135 (blk
    0x3182fe1744f07b9c20e00070043b9c2029e0f623841c5ae7763849fc8e10716bb5dc000e2dd73b8001c5ec470cfb1c25e0d76d3811c00010e0f623841ce0ae02f63875cee07f23841c5ed76bb8001c5edd7538000311c20e2f0838bdbaea70000383811c2988e1076ab8440775c0e4000)
    (br 136 (blk 0x71c45fce22e0e4a720f3853da0e4000) (blk
    0x4dc9e0f623841da4ce22d73bb1c25a0e2d73b89fc8e10710238027d88e1076916384b41c5ae470802380341c5e4708238035da0e72f4395c5e8f238461c1ec77238411c208e11c470c383c0e701000072023b0441da5e004766b8dc1da1e4f108889e839f5cfe3444f10a783dae27000a783cfe3000d76839d3c58ec3424f112783d4469e0f63b91113c1ed2444)))
    (br 154 (br 131 (blk
    0x839e309cfe37a783c456e0870023b09cfe0f2a78adc009e2b7002783c443eb70166394813c1ea1f5b8bd1e8c3228c3573f89d0e207f182b91d86fe871000fadc5e22c528c273f953c1e773d3a7c4000f4ee75b8000013c1e770fadd88e19f3b827d4e000c4719023b0c091d86f4e7f0fadc0440223eb74383cee0022)
    (blk
    0xe41391c1e3272783cee1f4f81c00003e87079c1c000000ce073c3f83ca4e4f0788007c9e00473f93c40009e1f143f8c021fc6009e0f0fadcfe771143f8c021fc2010fe1004f0f83d6e7f40801038021fc6010fe100))
    (blk
    0x632dc2e4e0f18bfadce22e0ed4f10788013c1e1f10802783c4000e7d4f100278813c1e1f10002783c3ecb723841c448e722207116238dce0e2a710938388481c45a403eb7038311c2000e20c47039f480000311ce0ed0f43887c003e001f000f8447d0e0f5b8400041ce3e0000073ea39fc1e2000000))))
  let t13 := (br 134 (blk 0x300e0170a78041c8e04f0438111d4e017085393c18e00c7278013c02e40) (br 137 (blk
    0x2ae0704053811c02e9d0f3b800001da5eaf0338bc1ec81718178bc5e0f640b8e5c7b4e095001749a38bebe77023a5d26be309d2f004bb805d3aee677b9fc60fe815f3b817da5e007f46cc78025d2ee009d2f000ba767cee8af06081799d3ec37f18640006182fb63040bd3ec300c80009f645783669c00008e97498004ba74bc001a5e0)
    (br 141 (blk
    0x55d028e10724ed3921c1e501449d0743bfc1ec3bf52dfabc93e51af08c383ceea74f9dd5e019f2887969d7e9f2888c399c1ec37f1c781dfe9f618887b0dfc63862ce075f83d1ec31c310f18e18c383d906be772384bcbed0753b9fc62fe81115f683bfd022ce9f61888e4088afb41d7e0f557847204443d862381e311c8111)
    (br 148 (blk
    0x55c0e080470007b225c7b340e2f2f942bc12a132e3da6717811d2e5f1978bc5e9d8f4b99d1e7f18338bc0fe8d5f500178bd2e9d077fa9d3e8f17a0419c0e2f64f8c0327c600bed0717a04327d000005e9d0717a329c0001900005e)
    (blk
    0x55d2e819d0725390512fd00118213a0e2f0004ba741c1eabf578bd1ec510f2dfa9d3e50116707b0efcfe3010764f8c0030c2fc1ec835f186afa3c01abe07640800006078c46fc1ec8d955f284a84a84ed004e83a3c0013a0ea111)))))
  let t14 := (br 137 (br 139 (br 140 (blk 0x3a4ce272571645788fc2e30222) (br 151 (blk 0xec799d1ec870fab8fc047e17081a39c8fc047e17498011f9c1fd0000fe872222) (blk
    0xe439f8645c72e1d51b708b844fcae178b8e5c6aae171dba5c2aa2e353f239c45c6ae17a8ba4d7ceec7084bb9c011cf22e35b70af9445cab2eec73af94888fc2e9d773f8d9dee07f40a3857cee05f6bb801fd0e2ae17c791ce11e8f4cbb5dc000fe879d5171399ca16e1d8f0ab85d2baa31e5473c8b9557cee0773ba75dc2e673b80239cfb1e0200)))
    (br 144 (blk
    0x839c15c1a5e67178bd4e70d2f2b805d2ce2f0000ba76305c5fc2ae009f3bb11c2ae019033e31673fa05c00032051c33e5f3b8017db0fe104700006438ab867d2e30047384f95c00132e9f28004383f95c00132ed700000)
    (br 140 (blk 0x33ed272c8571578888adce1a5e2f3c61fc803483663c590ae0000) (br 150 (blk
    0xe43db8645c7b2e111d5f138455c2e275ba9c032a22e3b757a5c20648e79171cb89d4e00b70af85c4e001749db97c604ae99728010ba557cee097c74b940002dcfe871174a8aba763c0002e9772f91ce00008e7000174ebb99d0e0000bed8f004ec7801fd0f3a2e58f0b89c1abe8f000b94a45ca013b1e00)
    (blk 0x6dc2e9d8c177f083f841d1d8218a18a19024e7f13832051c210fe100c8715708239c0021c00321e49c2ae270a39e49c064e87f3ce8b89c0004e00))))) (br 144 (br 134 (blk
    0x20e808702380bd4e8047069782305fc3ce104760bf84245da1e55c10c0f280607a1d8e00000) (br 148 (br 139 (blk
    0x390ae178b8ebc0e0970aecaa9a385d26ae13570382542541c5e2f0ba4d7cee07104cb8e97d402e9d773381d1e773f8d5c00fe85709afb699cee047082fb63cce8f04003fa15c0e09d500d95a9672804ed4b9dc0ae009d8f33a3c1a5e0)
    (blk
    0x22e9d077fa9cae09f2ac608ab381cae0c52f62bf84327c62fe105f68395c11825e2f4608e2384032067c600e00c8147084000395c1b31e2f644fa59c5e00000c8570cfb65400265daae4700178002765cae00000))
    (blk
    0x22e9d072ba111c98a81e5c550f2aba05559c0e57261bf8c70d5c2386ae115f68395c990270fe1118c11c30c8135708e40a38420415c0ebf06ccba056a04304320643ca013b2e0f280004e83a5c1e5c51a0f28e078c4703d0a5e11)))
    (br 148 (br 139 (blk
    0xe43838a45c7aa34ed2115703b499c52a02e395517183b69551ce0e29171ad3b497ca0be5157038a557ca32a0ea3917283a95c1c58e5f2800388dfd0e0e29d56728d3b48055c0e29d55d5f2806cad4a8239c1c53aaabed5009d550712ced3b81c400e72d8f4c782763cf0ce8f00043f3b57d1e00000)
    (blk
    0x1073db82327c401b31e00575b82327da44e276c78263c13b1ec17180644f85c6005e0b70ba75e305fc208ec1558c155c813673c0000640a38421fc20190e2ae11747082bc000643cfa49c22ae270a39e49c2673a2e5000))
    (br 138 (blk
    0x30f6e10f03b6557c4e09270493841db24e0010f0b8d5c0ed955555570b841db33e500011718ba381c1ebf6904a86c8b89c00122e27079403cbe500074e8b94bc1e502f4a8487945ca08e0f2b81daa02605e) (blk
    0x33a2e073db921fca0b6e5743f8555543caa0e787f07940029e1fc1e5000170733a1fc1e500007f40803385c0e574280880383a1fdabe0f28000043f840357c0e5743f85c4e0001100)))))
  let t15 := (br 134 (br 133 (blk 0x45c6e1c17f0a1ba5c20e009760e78473d821820e40) (br 138 (blk
    0x8b8fc324e5f1389c7e9709b841db21ea1111076c87aa7d44e0f27897ca2be9f5000793c6e0fb3a859d24e11674938003c9e3753b499c43b24e11da1da749384469db24e111) (blk
    0x41c7e3700b93665c8fe0f500226cbf85c6f0f54ba7ca002e0f573adc8a01ea07f0793c4be525f0b89c00be0f2788801fc1e4f33a8dc04e674aaf89c04e6748b89c000ce9177383ca00000fe3f0b84dc221e4f6d38a557c4e1375399c44e2713b6569cbe270093b669c2e274b89c04ea72f89c024e3f53b645c92e4044e70ec8b89c001b34e1707979ca11e17295383c9e2001e70793cce9500000)))
    (br 138 (br 139 (blk
    0x8ba4d7c6c69e371f84ccd3cae373003b499c407e17d3b49541da4ceacf3029e7985fb4bb466e6d07153aa5c6b5e0971b3940fd5e0706d1ed183a9741d559e6971b394d4d5c0ed9a5f77a1c430e3730338819d42ce9511871b9829db423b4ea11d9511871b9b41d52a72e367285781da4aaba0ea33d9553)
    (br 145 (blk 0x22e619271381db33ea971393c6e08f30827a7c46e015f4fa1d4222ce99f27aa5c26e004f1b80453d3e370080a78dc0232e6127278dcc13e3f0086d3a7d4001b4e9610000) (blk
    0x8ba7d26c675e274ea9b08cf93c6e6d071538bd2e10af03381c5e1007695799c4047eda7508983b699d43ad9ea750888d781db350ea1674a806ca88e83a846bc0ed9637278053d1e14f47853c5e04f1b80413c6e601114f1b9b4bc045e1)))
    (br 145 (br 133 (blk 0x1173f84dc24e971b8649c26e4f04380741d21ea8f278013c1ea004f079fd9e00000) (blk
    0x17f03b645c6f0f54b8fc3541e4f12f961c40be171393c409e200f278dc7e026750b8c19d2b0e37008438dc020ce9171393c6e0004f4f88013c6e0000f278dc7e170ec78363c2e2716d38959ca3b2abe5092706c8b89d4e97138013c7e1104f1f84401db22e3f1b913d1e40f2c783d51e5f0b8fc91e8f278819d22e3f2278813c409e204f1b8003645d4e3f278dc04e272a87a813c1e8f001f93c6e0102))
    (br 149 (blk
    0x43c9e3730b8f41c51e9749b3a3c0cea03f0b8f699d41b42e52d0750b95585c79e675088b8cb6557cac2e10117319c398dcce95001511735786754476553c0e8f08a78dc7e12114f1b9a7da0e298f03381c001a5e007479741d423a0e9af34b840bc5e010)
    (blk 0x1d9070b9abc89e8f2d78fc9e8f2aa87aa3c2e6372783ca224e564f1ba3c2249e07078a3cc6e170808b0b840585c9e3707a59d1e111270a78dc1e6747800413c6e0f1f85d31e002021)))))
  let t16 := (br 132 (br 140 (blk
    0x43c9eaca87538b991c94b542e67371791c4ecf17b1c4ea37278bcae47097a1d1e5572389d9e4f179553d9e2f2aba3b09c7e370139fcb1e3f1b8bd8ec2747ab31c4e58f1f95c6e4f1791c85e471394dc9e2f2aab91d84e55574764b89cc6e0cf054fa8dc00d2e437003fa5c7e27554798dc5e97678bd45ec764fa8dc051ea5723b25cc4e9f29b8bc4c6e0aa6971b823c5e8f31b8bd54d2e37278bd1eaaa)
    (br 141 (blk 0x10f62a79dcee63727a9c5e74706381dd3e547083d3911c030ea72b8bcaaae8e2753b1c4e7713b3c9e9f2a384d54fc6e4f539cbd3e547138bce8e1557a7238149cae8e272abd391d84e5555) (blk
    0x87a5d8a9e773ba9d49ecaa747280539d1d92e2731b804dc7e000637021fa5c6e000063717a5d8ecf21904b8fc6e2f11034b8dc9e2f2b91c222ae47138ccdc9e2f02cb8fc6e4f4784c825cc6e4f3a38011cae010700747088ba3b09c0a2c6e70000)))
    (br 140 (br 134 (blk
    0x28ec0f27897c2e387130ac389875ca0be1713a7c9e261a6137004f93c4c30e20614f002f85cc4e7f0794fc89e203f2131b825c80fe0f51f80098dc19e047f0793c449e0025f0b98dc5e0f278a1c559e2f6389c47e371783d58ec271107ab31d3e20206371783d45e0f5663a7c40009e0f11b8898dc5e0f6438840331c1e2000)
    (blk
    0x29e0f2fa8a7c6e2a6371785cbecf178400dc5e15f0b98dcae8717921d1e0f18ab91c4e0f51791c66ae476138fc6e4223f1b8bc458a4ae47607a98dc020d2e40063717889a1d424ae47607a1c4c22c20c80c6e2f114398dc5e111))
    (br 143 (blk
    0x45cc6e4f079dc8e705700d38bd3e7703a3869c830e0f3b91c221e31a73a389c1e4f156389c49e0f56791c2628e334f079dc8e114708d39d1d84e3f3f89c81ea03f1b93c5e0f5007a883d449e0f51f8dc8ec1021247298793cee5473938443c9ea756239cdcc0aab51e747653a1d422c00c6ea7000831ba1d42234e747630cf93c400c00c6e000637278bc020c6e70000)
    (blk 0x58dc9ea71783c2ec470e3840711c0008e00747020ba1c1ec100104f07b3d88e70aa8f5239c441d1c2229e0f538b11ce6e111104763cfa9c4000008e7c0f53a1c6e11000010))))
  let t17 := (br 133 (br 146 (br 137 (br 141 (blk
    0x321ec3670389fc6e0ee7f1b86fa3c0ce0717a7d86e0ee7047084fb0dc1fc60e18201ec47382f8c57ceec7083881fc8e15f339dce00ce205f33a3c00be67038bc8e19f63b8011c393ec70000238727d8e0000) (blk
    0x21ec47382b825c6cea09749e39c17c60e00f8e009a07f239c15c12e9300974b39dce00e00e00e131e07470638025d2ce0717a7d860193e300c9f238000327c8e0000)) (blk
    0x5d1c2e10c70b84245cce07179dc8ce2f0039005d2ce87079dc0e572618ab8441cae4338707b0cf040e1c1ec470af8c17cce071780017cce071780017d82010e0f62395c12632a12ce8f004cb99c0e2f00004cb99c1e50000))
    (br 141 (blk
    0x659c0e7471383d86fe3776389d9e2f1ab91c4e0f3bb3c9e2f19879dc9ecf4f8c4c5d1c4e0f3b89c1e7727b3d3e3111c0f1a38cdd1c4e0f279fc60009ecf078c0457d9e4f07b1dcce7f3ba3c8e1067039cbc8e12470823841d1c2ce0707b0c00403c628e72718793cee33473e78053c1ec30014f07b33d8e70222000)
    (blk
    0x1cf2783d88e70574b841c072e329971d3e38089fc8e705733a80a65cee00700473864f95d32e1003009973381c5e00007470cb381d81e50010090f61888ba3b03c9e0733aa4c24c24c249c12ce074b9000003d92a4461ec4f2395c0ea332323)))
    (br 138 (br 139 (blk
    0x53c8e7071b99c47e09506754ae7804dc7e195a710cad399d4026e3f0b8d5c0e093007112b81c4aaae0733a8cccdc7e1749af9dd8e7000c7383825425426825dce452ee7c703a888a45c6e8e07339555551ce0e871b819d40ce5f180438dc2210e57038dcce2011117c703a1c6e020002)
    (blk
    0xa39c1cce91713a7c9ea37001b8017c2e274f93c0009e00917138dc009e00917138dc9e3f000027a7c6e1000570399d22e271b93c0049e9f100278dc0202e2700ba4c4a45d3e570733b1c4e000070733b1c6e0200004f1ba7c0e20020))
    (blk
    0x2e8e0733a45c7e7f1391fca1e207f07a8dc001e207f0793c4be17138017c2e270027801fc1e4f1b8245c6013be500917138024fc000fe0f278dc7e195095095091713800fd22e270000399d22e3f1b8bc1ea2371107880dc446e9171f80000a45cce3f1b93cee022000917338fc6e4f079dc0e2f00395d0e2f0988395c8e271118393cee223f1b93c1e7f1800183381c1ea0004f078dc7e7f0b91cbe300000200)))
  have done : (∀ i : Fin 11,1≤x i) → (∀ i,x i≤12) → (∃ m : ℕ,cost x m≤16) := by
    refine split_box x _ _ _ 0 1 ?_ ?_
    · refine split_box x _ _ _ 9 1 ?_ ?_
      · refine split_box x _ _ _ 3 1 ?_ ?_
        · intro low high
          apply search_boxes x _ leaf valid t0 _ _ low high
          decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid t1 _ _ low high
          decide +kernel
      · refine split_box x _ _ _ 10 1 ?_ ?_
        · intro low high
          apply search_boxes x _ leaf valid t2 _ _ low high
          decide +kernel
        · refine split_box x _ _ _ 10 2 ?_ ?_
          · intro low high
            apply search_boxes x _ leaf valid t3 _ _ low high
            decide +kernel
          · refine split_box x _ _ _ 9 2 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t4 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t5 _ _ low high
              decide +kernel
    · refine split_box x _ _ _ 1 1 ?_ ?_
      · refine split_box x _ _ _ 3 1 ?_ ?_
        · intro low high
          apply search_boxes x _ leaf valid t6 _ _ low high
          decide +kernel
        · refine split_box x _ _ _ 6 1 ?_ ?_
          · intro low high
            apply search_boxes x _ leaf valid t7 _ _ low high
            decide +kernel
          · refine split_box x _ _ _ 3 2 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t8 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t9 _ _ low high
              decide +kernel
      · refine split_box x _ _ _ 2 1 ?_ ?_
        · refine split_box x _ _ _ 4 1 ?_ ?_
          · intro low high
            apply search_boxes x _ leaf valid t10 _ _ low high
            decide +kernel
          · refine split_box x _ _ _ 5 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t11 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t12 _ _ low high
              decide +kernel
        · refine split_box x _ _ _ 7 1 ?_ ?_
          · refine split_box x _ _ _ 5 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t13 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t14 _ _ low high
              decide +kernel
          · refine split_box x _ _ _ 8 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t15 _ _ low high
              decide +kernel
            · refine split_box x _ _ _ 3 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t16 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t17 _ _ low high
                decide +kernel
  exact done positive cap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Weighted cuts for eleven nonempty classes on representative 4. -/
lemma weights_3 :
  let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(2,6),(2,8),(3,7),(3,9),(4,8),(4,10),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,9)}
  let cost (x : Fin 11 → ℕ) (m : ℕ) := ∑ e∈E,
    if m.testBit e.1.val=m.testBit e.2.val then x e.1*x e.2 else 0
  let shapes : Fin 11 → ℕ := ![0x33333111112,0x13311113314,0x31131131134,0x12321123214,0x21231132124,0x11331133114,0x31113311134,0x31122221134,0x13113311314,0x13212212314,0x22113311224]
  let shape (r) (i : Fin 11) := ((shapes r) >>> (4*i.val))%16
  ∀ x : Fin 11 → ℕ,(∀ i,1≤x i) → (∑ i,x i)=22 →
  (∃ m : ℕ,cost x m≤16) ∨ ∃ r,∀ i,x i=shape r i := by
  intro E cost shapes shape x positive mass
  let mask : Fin 48 → ℕ := ![62,120,122,124,126,180,182,188,190,240,241,244,248,252,254,298,302,318,360,361,362,376,378,382,449,481,489,497,504,505,534,542,574,660,661,662,692,694,702,705,721,725,753,756,757,961,977,1009]
  let missed : Fin 48 → Finset (Fin 11 × Fin 11) := ![{(6,9),(6,10),(7,8),(7,10),(8,9)},{(0,1),(0,2),(1,7),(2,8),(7,8),(7,10),(8,9)},{(0,2),(1,6),(2,8),(7,8),(7,10),(8,9)},{(0,1),(1,7),(2,6),(7,8),(7,10),(8,9)},{(1,6),(2,6),(7,8),(7,10),(8,9)},{(0,1),(0,3),(1,6),(3,9),(6,9),(6,10),(8,9)},{(0,3),(1,7),(3,9),(6,9),(6,10),(8,9)},{(0,1),(1,6),(3,7),(6,9),(6,10),(8,9)},{(1,7),(3,7),(6,9),(6,10),(8,9)},{(0,1),(0,2),(0,3),(2,8),(3,9),(8,9)},{(0,4),(0,5),(2,8),(3,9),(8,9)},{(0,1),(0,3),(2,6),(3,9),(8,9)},{(0,1),(0,2),(2,8),(3,7),(8,9)},{(0,1),(2,6),(3,7),(8,9)},{(1,6),(1,7),(2,6),(3,7),(8,9)},{(0,2),(0,4),(2,6),(4,10),(6,9),(6,10),(7,10)},{(0,4),(2,8),(4,10),(6,9),(6,10),(7,10)},{(2,8),(4,8),(6,9),(6,10),(7,10)},{(0,1),(0,2),(0,4),(1,7),(4,10),(7,10)},{(0,3),(0,5),(1,7),(4,10),(7,10)},{(0,2),(0,4),(1,6),(4,10),(7,10)},{(0,1),(0,2),(1,7),(4,8),(7,10)},{(0,2),(1,6),(4,8),(7,10)},{(1,6),(2,6),(2,8),(4,8),(7,10)},{(3,9),(4,10),(5,9),(5,10),(7,8)},{(0,5),(3,9),(4,10),(7,8)},{(0,3),(0,5),(3,7),(4,10),(7,8)},{(0,4),(0,5),(3,9),(4,8),(7,8)},{(0,1),(0,2),(3,7),(4,8),(7,8)},{(0,3),(0,4),(0,5),(3,7),(4,8),(7,8)},{(0,3),(0,5),(3,7),(5,10),(6,10),(7,8),(7,10)},{(0,5),(3,9),(5,10),(6,10),(7,8),(7,10)},{(3,9),(5,9),(6,10),(7,8),(7,10)},{(0,1),(0,3),(0,5),(1,6),(5,10),(6,10)},{(0,2),(0,4),(1,6),(5,10),(6,10)},{(0,3),(0,5),(1,7),(5,10),(6,10)},{(0,1),(0,3),(1,6),(5,9),(6,10)},{(0,3),(1,7),(5,9),(6,10)},{(1,7),(3,7),(3,9),(5,9),(6,10)},{(2,8),(4,8),(4,10),(5,10),(6,9)},{(0,4),(2,8),(5,10),(6,9)},{(0,2),(0,4),(2,6),(5,10),(6,9)},{(0,4),(0,5),(2,8),(5,9),(6,9)},{(0,1),(0,3),(2,6),(5,9),(6,9)},{(0,2),(0,4),(0,5),(2,6),(5,9),(6,9)},{(4,10),(5,10),(6,9),(7,8),(8,9)},{(0,4),(4,8),(5,10),(6,9),(7,8),(8,9)},{(0,4),(0,5),(4,8),(5,9),(6,9),(7,8),(8,9)}]
  have correct : ∀ r,missed r=E.filter (fun e => (mask r).testBit e.1.val=(mask r).testBit e.2.val) := by decide +kernel
  let leaf (s : ℕ) (lo hi : Fin 11 → ℕ) (a : ℕ) :=
    let h (i : Fin 11) := min (hi i) (22+lo i-a)
    if s<48 then decide ((∑ e∈missed (Fin.ofNat 48 s),h e.1*h e.2)≤16)
    else let l (i : Fin 11) := max (lo i) (22+hi i-(∑ j,hi j))
      decide (∀ i,l i=shape (Fin.ofNat 11 (s-48)) i ∧ h i=shape (Fin.ofNat 11 (s-48)) i)
  have valid s lo hi (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (check : leaf s lo hi (∑ j,lo j)=true) :
      (∃ m : ℕ,cost x m≤16) ∨ ∃ r,∀ i,x i=shape r i := by
    have force := tighten x lo hi mass low high
    by_cases cut : s<48
    · left; let r := Fin.ofNat 48 s
      refine ⟨mask r,?_⟩
      change (∑ e∈E,if (mask r).testBit e.1.val=(mask r).testBit e.2.val then x e.1*x e.2 else 0)≤16
      rw [←sum_filter,←correct]
      apply le_trans _ (of_decide_eq_true (by simpa only [leaf,cut,if_true] using check))
      exact sum_le_sum (fun e _ => Nat.mul_le_mul (force e.1).2 (force e.2).2)
    · right
      let r := Fin.ofNat 11 (s-48)
      have point := of_decide_eq_true (by simpa only [leaf,cut,if_false] using check)
      exact ⟨r,fun i => le_antisymm ((force i).2.trans (point i).2.le) ((point i).1.ge.trans (force i).1)⟩
  have cap (i : Fin 11) : x i≤12 := by
    have hx := sum_erase_add univ x (mem_univ i)
    have low := sum_le_sum (s:=univ.erase i) (f:=fun _ => 1) (g:=x) (fun a _ => positive a)
    have size : (univ.erase i).card=10 := by simp
    simp only [sum_const,size,smul_eq_mul,mul_one] at low
    omega
  let tip (s : ℕ) := BinaryTree.node s .nil .nil
  let br := @BinaryTree.node ℕ
  let blk (code : ℕ) := Nat.rec (motive := fun _ => ℕ → List (BinaryTree ℕ) → BinaryTree ℕ)
    (fun _ stk => stk.headD .nil)
    (fun _ go a stk => if a≤1 then stk.headD .nil else
      let b := a%16
      let index := if b<13 then b else 13+(b-13)*32+((a >>> 4)%32)
      let s := ((0x801f032e028bb6b5b2b3b43096a13132333435363738393aac071006051e0f2f012c122d0921869b9a1d98979920aba8a7aa87a92611172708890e2a880423158a24291b1a180c0b1c142b2291139493920a959c9ea09d9f008d908e8f8c2825818385848219160d : ℕ) >>> (8*index))%256
      let rest := a >>> (if b<13 then 4 else 9)
      if s<128 then go rest (tip s :: stk) else match stk with
        | l :: r :: tail => go rest (br s l r :: tail)
        | _ => .nil) 201 code []
  let t0 := (br 135 (blk
    0x7dbad16a345a5d16b983060074019c2d6a00305fe86b57a2d368b59e162a01b107e16ae443c1e3611abd169b45aad190f107e16836123b0bd2e8b4dc2818019c2d0e825f40da5d169b83003385a81d0be81755a1e20fc2d406c4760fc6e008b7d0e8033a014f1b0870d80)
    (br 129 (blk
    0xb7b67ab9dd6e74e7a8dceaf67b3dcd6e77db3d5ceab57a08d886af67b9d776b73bed9eae755abd086c375bed568b49a2d39ceae757aad169cbf55a6d16c3f51bed568b5649a2dceae757aad16e773bed2eab45ab24d06c0e757faad670b7fbfd586ab57a5d16c361b0d)
    (br 146 (blk
    0x3edd68b51a2d2e8b5a81fc00ce16e02a753bad5e8b4da2d3f0b69a20f1afe8c6af51a2d2e8b59c8a40d230053986b0435812fb0d469b45a7e431520e8c74d661ac10da8438ec761a6d2ea291883483a016b8d3fec35821a8b7d34ec34e1b0d2e9f90ffaa50d386c350e3b0d86a1c361b0d)
    (br 136 (blk 0xeb49a2d4593995f0b564e651a4d16aa4c8352657c2d64ea7553fbfd69e9749a80d2be83667a0d94e937013a9d) (blk
    0x1d6af49a2d34990ea4caf85b0e9ce9a6371a6d26a07461c3424d413d0ece743b8d5f34f5fafd26d674fc91dc6bf69fafd26af51a8a4620d20e893504f6ce5483a24b0d869751481a469d9eb02ff61ac0bfd86a34da865e0ee3549804d661ac10d3f21c8763b9d3c6e74f1b9d369750ffab8d86b0435821ab0d86af51abe459390ecb0134f5661a6b33d586cf54e61ad3d86a34d661a6d5f207673b9dcee74e1b0d)))))
  let t1 := (br 136 (blk
    0x28e668b47a2d37141a1b114f0b503a22e2bcd156b345a3d16b9887450453c2da16b68b349a2d549b93995f0b41b2d3d9268f45ae628229e16b50db447aa92732be16b03667b2be731165b6d08a7a455dfb2cefd91) (br
    147 (blk
    0x1473345a3d16a1887461c229e16d988af365c3cd66ab45a4d169a4dccaf99c14a827aeb0fd417e87659e7b3d7eab47a2d4310e88a79949c01a56d5787e9cbf6c596db6d7e9347ace2e52a00691801a0ce2e75dfafd417ea79973ef5e417ea0abf5fa82cb6d7ebf47abe670fad78c1fa72efd7e9cb3cf5fafd577ebf5dfafd)
    (br 135 (blk 0xab735f9b9cd66bba0da2d8e6b34da2d3f0b41ad1091d9f44750e3b1d1e9b581a53e2b103b1c6d8f341bcd3f1c75badd36dc753cd6d7eb76dbadd) (blk
    0x175af036bc91d9f3f4dacd56b0475fb1d8e9b59aad65206950208218c74e714a809fa4d6a0fa9c9182081ca0bf4e57cd53d7ebf5faad1eb29034904c0904e5fa829e6527ebf5fa3d26b2d78e5fa72fd397e93505fafd66ab4fccade06d41209801ca0bf56a1fa91d7e9e349a7e6a87ebf5fafd568f4fc91d57ebf55fb1d48ebf55fafd))))
  let t2 := (br 133 (br 148 (blk
    0x2698dbc6cbb1af0dcf07533d79ef6ff51cbd60fec361a8ef6a345a5d16b5f52fbfd46b42f45b0bd4df1761800bb086dbec47b51a92ad169345b2ad670be9745bfd679ea77faad5ea345a5d4bf30425f61a8d7836b4441b518a1b10f9d5ea349ad9d7ebf61b0d)
    (br 149 (blk 0x2f5ea6af23b9b5ef6a387a2d4b6b5b79aad6ef0f650447b2c4db6cca397a8636d1e8b79a871d6ef357aad1eb379065adafd26b213f6655a6d47ebf5fafd) (br 135 (blk
    0x3ed1eb3817623c5d16e18027f7fa5d4718f5b88b7379ad1e48f27b00057a3d62ec1821021c97463c5db311830842e988c793cc5d882ec588597445a047a6d462312e88b4176210bb19e2ec42175c5ba6d8f1889779a6db68188)
    (blk
    0x7daad2ea0f65c58859e07a11e1ee3804b8cb0f5c023cce41ecc8f6700707a009205d26b3c210f401247b32c3d9af0f66587a609d26c79c007bfd26e2484cab57a3d67042869750c5fb7309fd869751c5fadcd7eb25b53c108ce19b901e9b50e58b3cd0d86a67a1a85d7e9b5adafd836975fb10bd2e9359e10abc8fd7eb579fac3d869352fb9d9268f7fb32e5d7ee74da4d41ee365fb2fd))))
    (br 135 (br 136 (blk 0x2cd468b4ba2d6700670b70011a3d16a188a785b6223d2e8b5819c2d02ea0a785a2c92d0410) (br 147 (blk
    0x166a345a5d16a35f4c01ace10030670b407a8d169750c441ad16216208d7d30106b00023506c53c0de6b004b8450ba32db2e88a78ba0d600001) (blk
    0x1669b51a2d2ea188358846cc41b000d8043600601b300046835a123b07e41b8e98024767d1087e32e8897441b000d2ec4188834bb107e2ed9800042234e3b1d368f4c4ba225d112ec747a0d31111469b47a0d68b18b1971800588379b2e101e8362e3b3e80b6ebf4da3d2ed83588441b0160d60000b2e88834bbcd001e834bb1165d8e805834badd118)))
    (br 136 (br 146 (blk 0x146b345a3d16b25b5c01a9e000714f0b44bacd168f59c001a93803802c96d70006a088b3583019c0dfea083b80187a12dc1e803387a0d410010) (blk
    0xa349acd168f59c01a84018e00d9006c8b3a0820863888b341a92d3d95f3064f5c45a7b3e9965f38f4007a00d90068f665c001a3d995f0f71c0046599af3d9e934bae03d001e800f67a5d06b80003349a5d06a4e04e03b9c007001bfd77001741b393d9f486277fa5d268f41b8e01380380d41001068f66707b3d0126e0f4001a3dfe8060347a9d009))
    (br 148 (br 146 (blk
    0x2bd468b4ba80d31620e88b00b0036cc70061b800c0ce40698e0088361a0980006d46a1883588459c01b0d0b3106c083600ba8620d621106b04358011801b0d0600469f90c63a0d6886038e824741b1085d069cc4741b0d868361b0d)
    (blk
    0x2bd469359c01a84008620d7e8e38036401b22be6709e83526505e7a0d3d06cc934bace000d431c2186a600e00300361b800d3d2e8361abec010869351a6d43167006900b380035fa7207e4318eb3803f523b06d2eb3802035fa39d60868361b0d469b57cce13d43117eb4f641afd7e8361b0d))
    (br 149 (blk
    0x15eab47ac0d7042a004104106e385883f6c41053cc0d70b10006bf45ac4449a3d67006a10003505fa822c820d7e8a08b0f41af133d06bf5fa0d7ebf55a6d1ea1888359c2c81fad621620820d7ed8824747a0d7e9fac405fa6d268f50c4581afd07ea0bf41afd7e835fafd)
    (blk
    0x15eab47a5d64204106e00830203700400ba82c0db100164968208134ba3d606b800035265041901b6d106bf401afd061e824b401a3d868030f67a0d2ebf4001a5d900569b47a5d4069888835a21801181b7d006c3401b0d042e8b4b441a5d7e8021763a0d1ec34401a3d81006974da4d1eb675fafd7ebf47b0d81e934da5d4100101))))))
  let t3 := (br 137 (blk
    0xfb5da2d3e8b55890b0ac895c2d60691213ef49dabd169b45aed190b107e16d41e3617a7d16a2903498895c2db23a691b4fa2d452622570b4eca9a47d7685883f0b4ea31b0ae768834c6d411f8891dba46edd22) (br
    148 (blk
    0xfb5da2d3e8b59481a53e22570b71489f7aee2debb57a2d368b55a3220fc692e1738d4716eb13741b068dd6eb757a7d16b29034895c6e093414d7416eac37708de9b4d6e9f4da6fdd49a0b960065220ea6f5dbadd586e9f8d01ef8e586eac2375bab068dd6eb74daae37c7a63981bac4edd6eb11bd35badd746eb751badd)
    (br 136 (blk 0x2e7bd4de8777aed8708f45a3bd768f45a9e16d188b5b5fc36d65b6db4fa3d5c277150c9d053686db5bd4f2db6dadd1ee5b55c74d6eb771badd) (blk
    0x28f8eac735b5fcdd1ebb57a72dd6eb75ba3d76af4dc2e68160194adab01d70a096e9b4ec1eeb00b0c12b0c4dd583f1db75badd6eaf4fa6e140c0b00c4b0dd62571b8375badd3e9b4df1cb0dd586eac374dac4dd6ebb57a9e37eed588312c0ac31375ec5baadd6eaf34da9e3b16eb75badd5e9f53cd6d76eb75dbadd66eb75dbadd))))
  let t4 := (br 136 (br 145 (blk
    0x8791a2d2e8b4dc281fc00ce16875c012fb0e0beb351a2d2e8b4dc28019ca92d173fd46296b8cb43a0a97dbecb51a3d16b98874453cad09391cd64296984b6855adb6d968f4baacde49c8b9700730106a5b5afb2d3096b39523cd1e30969824b65a60a97d96cb4ba9e568f2479c65ae2d2d96b8ab5b65b2d64b6cb525b2d)
    (br 137 (blk 0x28b7d6be836fa8d9f11f45a57d469f45aae16da911d365c54d37a6d34fa5d5b297107421c3a1bdb2a68769ace5bedf53a5dbbeab9e9a9d4e8753a9d) (blk
    0x28d1ec8f3ef5dd2d3eb351ab3bd96ef77a7d66a355a2e721c65cc37a600d62c29969756efec61060e3260e32d30672ddf69b4da6a347aad190e2610e2612d714f2b14b65b2d1e9755a3ce32d3096984b4bae32d96b351aae566f5e14983891838cb5aca9a74dde9d34baae5b2a6d369b4d468f55cfbd696cb5a9b4d7decb5a5b2d)))
    (br 132 (br 149 (blk 0x17c751ef43bbd0f3b54a3add6e8797aa4ed1693b4f9c6d252236919f71a44cd76af45a6d32f2911e35babd623ea9111f4d65ba44d6d76af47aaddb6b75badd) (br 147 (blk
    0x2d1ec8f079da6e1fd2e8b6fa6f4d4edf5dacd2eadf8c057fb2d1ea9ccb4459a7d396cb77bbd) (blk
    0x10f3b4baa6d278392371368678da1d7002782336b806799ca6d22369074083a6d005202e9f4dc548da00a46d223369638da4466d604e9f73ce006dbe9f43aa4044ed669b4dc1665a5d5626e834856fb2d2eabc374e3add35c69f80559d040d20368f5588e63c72d96ac7a5aa5d6e8f4f1add11e975ba22cd2e9f4dc5671cadd6e9e39ba66d969f57fbbd23e9b6fa44c6db6db4fa3d32eb745ba2dd)))
    (br 137 (br 145 (blk 0xa357a2d368b4d71ae167e000783f0b60babd169b4dc02d483a041d0835c6b805ac442f4c03a0cebbeac043800cda10d0e9b4019c6db520080) (blk
    0x28d3eaf45a6d370b52000eb85905941bac02c0075e2217b6a474d257180769af0474d97111ab9cda006d0b20b369138059b4895c6d0eb801411af5e9b4d3e975c0da006d0036d34bb6e0000bd2e9f43ae1641650e7008b20ed365c407d0e85df61c001d4edf4fa5d36d875c0083a101db520080e9b402cdb7d002ed9b4883a6da6815874da9d020))
    (br 147 (br 145 (blk
    0x59a8d169756d88e70a0c20c2c1ac41d019687400c19cb6c41d018b96828740007a8d568b3988370b968035a2c62c40baad1663116612d300530b9681802353cad1cdb3113066e82f36c454bb6c43cdb96cb6e5b2d)
    (blk
    0x166a34fa6e16b200ad16dd80eb85905942b8dc29b6a44b0f4d03a6d911f4ba6e016ac41d9296a874203a006172d0e801d34bb72d570740425a7d468f4dc1582e40158a2dbae209e568e69b8037579a23d2e9b802db7637a612db96cb51a3d571b853558a1ba74d2b6eb76e5b2d))
    (br 149 (blk
    0x59aed369db82cd002c02c5875c01a40dd06c02c1f8edc01a4016dd8306c441f4da6e16a4016a4dd588358b6ec2c419b6dc4a9b6dd6edb75baed1e9b55a22cdc01b20dd306c00360162dba0d805e69b6dba9e06c00b747a7d36ab441db741bab0ddb6eb76dbadd)
    (blk
    0xbb59a6d2e9ac82c5874080c16c3a10005d583b06c0041ac3416007a6d2eadb144598898029dcb42e5a172d052ec1c346cbadd0052ef36cdb2d10b36888334fa5d369db8005a912c01adb762dba16dd033682c342cdb2d00336d36cbadd00b2e90059747a7d369ef5badd6eb74db2d1369f47a5d5800108))))))
  let t5 := (br 137 (br 138 (blk 0x2ed568b49a2d349b95995f0b43b2f9d9569f45aca40d2422570b709f7a44d3e8b59490895c2d7c2de91f4d256657c2d70ece7655c6932ed9d0ec92f8898d3a4e69d22) (br 149
    (blk
    0x176ab45a4d16aa4dccaf9da0c7233ac609d424e8365d93a9d4eab4fa2d45206912b9cc5a03a3bd3604eaca76c9cd3a9d4e9f49ae7dd680e8e4208a29153534d3a9d594eaf9dbfc76e584eacb2753ab2ec9d4ea749aae73b7b5b9053a8469d4ea139a753a9d364ea7593a9d)
    (blk
    0x2c76e0edb92fb0e4e975daad784ea753a9d2ebb55ae621d1c8418452beacd18074213a4d7cff1ac8ac20c2ca1275657cf89d4ea753aad3eb9887450560509653a84ae7304ea753a7d26b9db9093ab29d594e935093a9d76ab59ce7dd0ee00a12c02ca1274f013aa9d4eaff49ace7c04ea753a9d569f59c97d34ea74d3a9d44ea74d3a9d)))
    (br 131 (br 148 (blk 0x13b7075e9b54dd6bb54a7a9d4eeb55aa4ed1693b5fdc4d252226939f73a448d76ab45a4d7172913e753aad423ea9111f5d613a4497d76ab4baa9dbea753a9d) (br 146 (blk
    0x291eb8f6b5dae61cd1e8b6daeadd6edb5da8d1eab79c0179b2d2eabc4b4011a7d796cb69b4d) (blk
    0x1d6bb47aa4d239782730268d789b46024724e4d301af27949a444d2a12a2688a908f4faeb0604d115226913934adc4d22726a0b74fb5e31126db4fb4a42448d76935cc1625a3d5424e834816db2d1ea9ca75e7a9d577ea7a49d7c200d201e9f5cc162dca9d4ebdb93ae4d969f579b4d23e936da44ed26975509e23cf2d96ac7a5aa3d4e975f3a9d02e8f53a0063d4ed34ba7d526df493a49d)))
    (br 138 (br 145 (blk 0xb355a2d268b5d73a638be111395f0b647aad16935cc4714a84a865d5fa6238b332ad71a14f65b5645fc22e4d17ed134453c4dc521191) (blk
    0xb34faad16935cc7148468c70870a5cd6456468e6655b8a4fbd25738d6f4e49f7aee227571934449a384384d22311c26912b89b4622524ead3deef4fa3d312688934449bbd1ee18888ab47a7da31c21c27f188ce156f5dc427da1cb6bf8469bb6d3e8f49b94a42543394a425344d11c26db4447b84d22a26ef44b289add121))
    (br 146 (br 145 (blk
    0x51acd168f57109e2ca5c65c701a854012da11714f2e215004e4b4568444bacd549c7899731c968835270270047aa938e1338e12d711571c968b88b359ca93fdc7007144e82ff700147b8841fdc96cb725b2d) (blk
    0x51acd3eb98e2c08aa4e27668c70870a55ce63bdc5225934e8bef7088fa3d7311c542a8296ad0cd0838e4b6841f7a3dc96aba84025a7d66975cc5507204550a713a600ce549feb980a757fa05d1eb988ae27669ae32dc96cb59a5d57398ef550a53afbd2c4ea7725b2d))
    (br 148 (blk
    0x51aed26be182c074056056728c01a409d06c8acaf9f0c01a42389d9706ccc9f49ae638a4238a49d599759c4ecaccb9370c0b7b89d4ee2753aed2e93552671cc01b009d706c8836416713a0d915fe93713ace06c80274ba7d26aa4cbe27453ab29dc4ea7713a9d)
    (blk
    0x28d769347aeb02b394242e2b9432223d597c06c88cbabf45640fa3d26be1808e2912c8bae276713a389d17268abf4309b2d11726ef707a9d11c1e900bb4ba4d1eae214ce3803882be4b4725a392d051ecbbf4307a9d0151eff709b2d00c2680060f4ba7d26bd353a9d4ea749b2d01e974fa4d7129101))))))
  let t6 := (br 129 (br 146 (blk 0x14c759c743b1d0f2f58b7add6e879dad0bd16c2f4f5c7d86223ec19b69b10cd5ebb45a7d3eeb141d35baed5836b4441b4d81bb10bcd5ebb47acdd7eb75badd) (br 145 (blk
    0x56bc0daf0797a6833d268b73a6d3d7ee757acd26b0b8c45a7afd1eb183f4459a6d37ebf63b1d) (blk
    0x43cbd26b1f6108c08d04fb36e3e87506210a0cfa8336e5f31f620fb01d920e9f665a209a6d360413ec4341f620cfb18e3ec419f565fa6db73441f73a6d0eb44443357a7d341607e935949bb902d9d7e935909ba7bd6eb1a757c506ae91c81269b4d05831ccdd6e9e39ba67d7e9b5a7b1d8369f5fb10bd3e8f5960c2bc6fd7eb579fac4d6e8f4e9add11e935ba2284d6ec747a6d63ebf61bb0dd)))
    (br 137 (br 147 (blk 0xab5da2d3e8b4da9a854ae92242570b489aed169f4d2669a03b241d92364ea14d31113b4e43b2beaceb1143a64cfb29d0e9f6657c7da622229) (blk
    0x1569b5da2d3e9a4d304487526a0aa08d18898a43a8444eda683c6c1f8e43b8d4223c6bfa20cfc87d993ecd4151f6212628fb107e3e8750888a0dda98dc69b49a927d993ecc9f71a4da49899769b49b4d01d980ecbf988883b359d8749136a03b8d7f4153f71a4d369f43b4831350541d42222a3ec4074fb8d2236874fb3347dce915074fafd889))
    (br 145 (br 147 (blk
    0x2cd568b49ad4a4600d2230239ac520e80bf43b2472be6a520e80953f6583b3323d56b29518111a4d3f6714a84a8649aca546045462fd399639a7ec9ccab53cca56da3113956e8b5b684589b4b036da7ebf69fafd) (blk
    0x166ab4da6934c132ca54dd20ea4d44d411f8d271b4d10c48dd23c6d441b49a69334ca41d027eb076483b22734fd0ec89e349b4fd3f076445fa6d568f4d2594a80a5948a9ba8229e652b69a0cb75ada23d269a4cb5374a3a72fda7ebf55a3d3f1a4e359489ba78d8a6eb769fafd))
    (br 146 (blk
    0x2cd5e9f4e90582c658258a83a83802ddc2262571d20e044d3748f0888da7d349a6099a626eb111b153749888cfb48318da6eb769badd5e8f4faca454683802dd3c29c2162a6ee1135b4fb4dd4f6108b747a6d3eb2911d3765bac4dda6eb769badd)
    (blk
    0x59abd3e934d8258a83b24472d41d922926b11d614911b2765884da4d3e9d20ccd3443111b5534a9ba54dd233ecb27468fafd2233ee3689add82a26c092f47a7d26b5291151889c8b1d4f669fa54fd162691a74689add12626db68fafd11a3e888d1f4da3d269c75bafd8ec749add13e9b47a4d3929182)))))
  let t7 := (br 130 (blk
    0x2ed5cf0373cad46af45a6d42f38024761abd602eb8001751c61a00d3d46af49af3d4ea761b0d5eb5b91aad3ebf7526e6513af4d4e935d06dc89d4ebdba713aad2ea2753a9d4ea355a7d76041869b51493b41298d869b51893af4d4ea3b74fc52eae80b9036935d8106dc89d4ebdb93ae7d8693523b3d9269f71b32ad3e975165c73cf0d86a67a1a86d4e975f7a9d02e9b53a00c6d4ecf4ba4d43eff653b29d)
    (br 147 (br 149 (blk
    0x156bb45a7d70eb020e0420c21076982c413b64484ae70eb058c40753a4f64444d76bb407506211483a9d2a680ecc07648faed01d41880ea1275089d083a9d242276af9da33a1d4994264e93e743b32e7d0eb04e743a9d4e8753a9d)
    (blk
    0x2ad769751483ae244ed01d86c5a9074083a10ce452be875c01e153a097d0e80174fa8a441d760b104ebd94590210753b64497d3e8753aceb2004e975da4d7684520e89422910753ac00be768cea291275f3b24d3ea29138753b09d424e8753a9d769359c8a57d76084ea5f403a9d4e8753a9d))
    (br 145 (blk
    0x2ad469b503aa4e20d22712780eda9500436a09e0fc81d52a0020ec3612a220ba6d4520eb811075c21af108f01d86c3c421b43ab217d0ec361a1d86c351a4d36bb4407514a84a1a9505500f01d86d403e74da1d86afaa0021a4d2e9b5da2103a9d29ebc4343b0d868761b0d)
    (blk
    0x146ab4fa6d4712780ed4113c2076a08a0da84e1db2822746ec210134da7d70eb044075265089d03a9d20ea7483a9d273ec237403a7d869139f73a1d36a76083a6d90256974fa6d40ea911075c01e011c3b1d80ec3483b0d043693b7403a6d4e8121b6fa1d3ec34003a7d0000e9b4ba4d3ebcf53a9d4ea74fb0d0369749a7d7822808))))
  let t8 := (br 148 (br 146 (br 149 (blk
    0x15eb38b95bc84600d20432f2df9c41a426fdd59b90578c887c81ca000369a2cb8d0cacbb0588304a38ab107649885d61a215a21ac800fc68e38d597608c6a38ab14475e211dba71d835888) (blk
    0x57a5d453962c296237106c838929cb3c5903c4b183801b803d88033950e6fa72ce01fd4623700beb00235f56fa0a60006d2ea1acb8b00ab13893891acb002bc45bc00229cb107644d8018014ffb0d02ea1acb8836415e21c40d71b0d8435c6c3561a10d))
    (br 149 (blk
    0x2bd26bb2c180742160d070050618c150aa09080d652655265308417cec619d583419ceb182a14cf4e658d3af3d975999269b5d960c2160d0620d2566596a0908116460fc698d59c6bc20771b10f18d36af9db3ab0fd396acecc1ce74f1b9d)
    (blk
    0x57a4d2eaa1cb149cb3804b3818039e00a0821c8033953fa73fd60406ff40183fa5d5f33cf4c13ab2f93d90599eb4f7fa4d3697514e5e03b246c00d9067001359058053986980174d661ab010d53c6c34ba70d00))) (br
    149 (br 147 (blk
    0x55a3d657842b284273006c01812bc21ce109cc238988b98898364013cac85cd784311e6b213980db5c455dfad6d164111268f59d60c1041508c08c09d610454e671040595e10aa01d0450415dfafd11eb3ac18036014e64c01d5fafd96757ebf55fa0fd)
    (blk 0x2ad1e9b50dc5645c5588455a1e20dec418059e044fc871d716eac1dc7605623a6d4f2b735e1fa82c0de688a0f3523bcd369347acaf073504e820d804311057897115787eb888f5d61fab22fd757ebf49aafd18))
    (br 146 (blk
    0x57a3d2eab213c18421cb8cbc4b211802388835c4015188e70858c00c011afb2d02eab213c5902388b88325b65a2ac96d96a4b425a6d1e97514e58858854e60d800150e5884ffa08d7d00546b697444bbcd846b688aa175e0f1a23d3c688976210bb1d18)
    (blk 0x2bd2e9347acaf0840840af12e8200caf084096d0577e88b2be747b203d9e82bbf665947a6097d026a5b4007a00a3dfec82934da3d2e9cbc121cc01759e2460baf1103d39882e8f49a6d64710011010))))
  let t9 := (br 146 (br 149 (br 148 (blk
    0x2bd3eb9a0b0600a0b2c07409604d8116684964118948994896a0815ce6c1bd416522de9b02291535888d93af4d2742223e9b4dd05816011658258251c5889d6203ac44468e2b3420eb10b008edd6ec1b4dd0582c411889801d1badd23746eb751ba0dd)
    (blk 0xaf4fa3d6542782427301273141134a19590542114f32db50adae2b96d1171b68f55ce7bd416eb11d6f4858b7ad6dde8f4fa6d374158b10462a125628074184224716ebc11b5d05ba844dd746eb74fa8dd21)) (br
    147 (blk
    0x1669f4ba8ac4724c46e0046e0c00ad650f00ec000ce45beb15f4c16efa00617d2eab8de9ac09d4270ed34810a9a74dbe9f47a5d564230b20471c2173010462160046296b0017590a5a8212d64b6cb47a92d01) (blk
    0x2cd3e974da68b2e00b208e24af00068b2e20b8d0476e9421aff4da006dbe91aff4010cdac4fbd02ebb7400da4266da68121f47a6d2eb1388ab108174dc4844bae2226d62112e9b4fa3d53601201080))) (br 147 (br
    148 (blk
    0x28d3e935cd8105605961061604d81665908a96449d8c1603a026b32b02c69d4ec935cd81070059089044d93a9d27364ea7593a29d2e9f49ae6c0b3802c841d025428136096226304e9c9134d813ac449d364ea74fac9d20)
    (blk 0x28d3e8f49aec60a42b02c604a7222ecb0602afd1634e94b3af349a204db693abf4459c9a8474d11e9a74449a40e4dde893174fa4d1ea11802a1000f5cc08009a84003d30001e934ba7d57410201091)) (blk
    0xb351a6d269f4dd81061825d06190889cd058211ba46c9d227369e9f644fb9d8364eccb99f56123a04d46e841f604cfb8d98326974fa6d605904590036bb04801b58000fab2007d36934bae8c500411048d7368f49a7d41580341813eb2c0889350444fab0227d269b47ac68504231247d1e9b49a5d53642012009812)))
  let t10 := (br 134 (br 137 (blk 0x3ad16a345a5d16b9830074019c2da600a78b57fa97d0) (blk
    0x75acd168f45a682e34229e168750467e2d5e6b5b459a8d169745ae60c00ce16b502a1002a4dc82036fa008d1e8b4dc50453c2d40e8ab108ab4640b036da003d2e8b5cc0153fad411720d4097d0406e0000174dc455b9a81d19c8040e8b5b4181b62000a8d6d31cb683385df432e3c00e6008d1e00))
    (br 145 (br 137 (blk 0xeb45a8d169745ace16b9807421c097d03a07f0227412fab69d00) (br 138 (blk 0x2cd168f45a9e169b8d0bf85ada2e1d1870b3745adab8dd11) (br 148 (blk
    0x1468b4ba2d672a4db14b418039807421c0074080d2004069001b8502ff4152fb77d0700) (blk
    0x1468f45a9e568c42849711370a07f00b874181a402c0d2117310e8af3455adb96d13111e97559bc939650602e601d06003a041006b210208300398074152fa00a8c5fd6b4e801825f41cc43a2ad1e115462cb68b5db4325a07402d2d0))))
    (br 156 (br 138 (blk 0x21e16b345a3d562c2772141b8504b8df8dc281fc0c45e70e83034a1c030e1160694f8883b43843842e621d1870b10a799481a4604740fe1b6ae1376845adb436d) (br 137 (blk
    0x28d16975cc03a10e601542b2842172a1594b88c1bc74080d27f003f80101a53e22a0e85905901b8503f810819c8a40d271270e84382fab649d0e8025f43a17d) (br 148 (blk
    0x28d566f24e37ae5c4c01cc03a10e106b113108352fccde3a00b203a07f021050741885080baa97eb62c2967830830700370a0406900387421c08420d42b20420370a05420054beddf5c01c3a12d420) (blk
    0xa347aacdec42b28439719713007300e83034844e81fc0c400d62c206207310e8ab108ab5b72da6227412d62073968765aad1e96cb5518b2db2d6bb6cb4c00e825a92d0)))) (br 137 (blk
    0x3ad54262c22570b41ac452f169d35f7a48d570b550aca5c474d240694f88e9a474d70ed3488ba8a40d29f11812b8dc2816416ca5c54d70e84b6c80e9b654d370a04204be8769b7d) (br 138 (blk
    0x166ab85aac584ee27de93034a7c4f4d27de9d534887aca40d29f13892b9cc03a2b02b84ee2de9d04b7085f7b85bd7310e8b10b5b6b7b6d) (blk
    0x2ae66a3552fccdecb27823a6b889b8502034801c3a0c0d21106a1156f48baa856c460460f4d0370a6b87437a8406e14d4becb51a3d562c42712713a68b986f4e829ac42e63bd6b6cb5cc03a32d568f4b65acd46ab12161534dc29afbd245be9d348e9b2d73a68769bbd46b5b65b2d))))))
  let t11 := (br 138 (blk
    0xd395a2d268b5164e43b32be16d9ccc7c5ad3d7cecbb55a2d268b5164e657c2d3b976019768c896a9e912b4fa2d542622570b581a4e6044e621d123aa691134fa2d542273deb034a03a24c0d23a691d611111f51665db3a7623904772d3d26a0ec9113b1cf5483b4d2349c9e8e076dc448a52c76e22)
    (br 149 (br 134 (blk 0x2ad169345abe16a2c83667d2d3d95b9974b4f65a7af93d99) (br 146 (blk 0x2ed169f45aae7310eb00b42112a1594b88901a474044740448a40d27de939d343b4d2522) (blk
    0xbb49a2d5f3b4618418acca29034a7c52b64d4052d4132a9372f9d9769ee4f65264fa4d73eeb40770054891481a4724b64c4546c12c44c408b20d9769eccbb18674f27b32b2c9d045206939db889d8c03b4d23c9ec8753a4b64469d0)))
    (br 160 (br 134 (blk 0xab45a4d760c0771842290348567ba8a40d29f130179a816ca5c40fe005b2974cd8367003001526e65d2c12be670a042040694fa67af810d06c834f41b33d) (br 145 (blk
    0x156bb0b8c43bddc8425904520694f8a8c00c02985c7dd5b290e802d94b89802c1a4600c004d761761807420d056456508150ac9a802501a53e2600a60c00600549b976099769ee4f526501a49d600) (blk
    0x2ad3eb9f743ac1802cb085084a408a40d23a0025b297118051807400c011481a4e6044e74d0ed354896c93a6008a9d06a75cedc9d4ebb180767a9d3c9ea756416c93ac9d0))) (br 134 (blk
    0x55ace16bb0603b817fa0d40fe054e82ff501a9d0026b38503f816419ca8572f12f80ee0fea03493b800bfdc0feb38502c82ff727bfd) (blk
    0x1673b55aec2e3eee07416012fab208a40d23a0025b26a009a300b4e8135d830c16016513a0a85fd4069275801527fad3d4eab4fae601d604104254e82295f56c93a6008a57d3a6a751481a49d73b72753aed56b98306027514afabfd0679eaa74153a9d454e8353a9d569d353a9d)))))
  let t12 := (br 134 (blk
    0xb355a2d268b50e56657c2d5b967029670a097c9e88ab47a2d3417114f0b5c3a2ca402ca40d215cb6889347a2d341165b6b874001a42e1d15e68ae508888f50e659e7ab645402b72f9d17c06c888b3af34c41bcd0549ace8d036bc028632eb5e11)
    (br 148 (blk
    0x5daad169345abe16b3fb94aa7a4e6399d193eab45a4d731652069074071483a021d1165206951811518e14a94bb182907408c71484594a8c088e655aca40d27300e891d3495ce621d1c21c52a30223a122731c21c22652739e8769a5473d2273cb70e29107447148a8c9aae11112)
    (br 145 (blk
    0x11eab45a4d6527300e8034828c01a400d227310e8e2908e2950c98cb3ac18034814a8c089cc7160456655ae621d16520690af3453cca40d2a01a31c52115c211652a11a1173165e68379a38bcd1165aaf15188834828c47149a9e21111)
    (blk
    0xb3aab5ba7de693488d5a23d9e8874fa23da688348fa22aad226911f68d5a023d069110f41a445474d2273568934447b8aad223e874444fa1d111c5e6888f4faadc52a3012a311391ac3121c21c56a9112b6b7a427da569888ab72da2358aad21012))))
  let t13 := (br 134 (br 146 (blk
    0xa359a2d1e8b53c2d65ef38036da0a939cd112eb345a3d549670a0b20c70b20b91670a006a10003527005c055909c2c81271c0459c01a8400822cd670a0542b904be8339526e70031c01a840080d900549c00c0067054b6ddf401a96d0054c8f4e3805c8638003507ace10000)
    (br 149 (blk
    0x9359a2d1eb382a1595000350a802801526e71c2471c01b22822caf085404e00d4200549c781171166aa4dcb38504be7657cce1400d2006a4e384cbe00cb38036401b32a92cfcdacece3f36659c1b5e006a4cd000352671c7abe00001)
    (blk
    0x2ac8cd4e936fa3d9976681779a144d02ee742e49a008cd91ecc9371d9a005db9992edccce3e76659d9a03d002e83519a524da00026d0000352fa005d26b341a938e0138e00e2180d709006c80359a9332cdc9e8813719ae000cd06ff4001b8ecd00090)))
    (br 131 (br 145 (br 149 (blk
    0xaab59a2d4278a8b6bd7919a444d66d95015734a99b3d3002766982b45a0d89e9ab4007aad0e8034801b9d006ab6da8400cd568b68c01a84000d42226a1002b41a854600546003d3000a068f4c089a0000d20) (blk
    0xab5cc03a0a5d84202eb3400152da5db2a066805df40bacda006a100035080101a400a8cd4e936db7d72eb360c00c00bb6cd22a004ebb367a5d30002e8350a8028001a9d0)) (blk
    0xa359aa8564e7d83023eab4889ce7a7d0e803495a401da691f55a0d2a3022a30223a0227356d347b3da6a9f55b08448447d0eab4001a412d556db4fa84447da30069003482a5a05d3ebb34c15083a041d00690182a12b65a12d54256d95002755acda302296b353a0e74d542b2096aa12759a9d037a6a29002295f4faae1d00000))
    (br 149 (br 145 (blk
    0xab59a2d1eb988745708455272ca80268c441b20e62b9022b896da101166935526e5f0065cc703a00d20106a4cd082a4be44cbe1cf41b21324d1eb98e2c08aa4ce5088b988ae508882be57a65f07a0d90011) (blk
    0x59a7d56b988745708b08550b0a68c70841a404d731c520e80ac8aa14d18913e1cf5486655aae7310e892a111d0013989139e5b89a238438447d568f5cc43a2b8422b85423420e2b96d107c531ea0808f484c454c447147a4202ead31dee18f69a022adc52012))
    (br 145 (blk
    0x55a5d66aa4dcbe00600398600835270028007aa938e1640e20e6020d49005c4b6b8008b359ca93720e60080d2005490054c8f0f643003000bacd26aa4dcbe0003e0036401b20b2f93d905c7426981493401241d24071c9a0000acd49fee2136fa000cdc70000)
    (blk 0x2ad3eb34baa92e6181d020b207300e80a03480152fae00e005d7315c96882e210002e4b4019a5d73a6a902901d341e5a0cd2e9f5525f13a00f860000f89d1054e8639754fa864d002000001)))))
  let t14 := (br 137 (blk
    0x34e5e8b4da2d65878a883f0b71e221e2d48e9e3617aed169f45aac4844ae16a0348dc088dc2809c3b4d22769b45acb0f107e16be41a0841a4dcc20763a446d3e8b55888de9a80d29a0240693ef49c3b644447d658834c6be005c93e42474903b5044468f1d52ade93b45c742af1c04ca508f8e22)
    (br 148 (br 134 (blk 0x2bd169b45a7e16b2c03627d091d85c87742476123a771d88) (br 147 (blk 0x2ed169f45aae370a41049622562c2771130349c3a044e1d1226520691d348de9b54d2522) (blk
    0xbb4da2d3f1a4db8cb82c4329034a7c50b8481d12840e8c42b4641e360d23b71d86883e9b4dfba935620a44ac584844c0d27820eba0c211210b2c0360d23b1068e38d7b8ec42c237459481a46f8e223471ade93dc7629ba4b844edd1)))
    (br 159 (br 134 (blk 0x2bd169b4d06c65ce32ca40d2058eeb29034a7c4822e40e8ae1438461c22b84ee88c06c5885882b4643ba1060fc8621d162160694fa23a762fd06c0a4741b11d) (br 147 (blk
    0x2ed342f385776e5896019481a53e20eb80b888750bcfdd5c28b105c2771208e0349c45044fa6fdda41b10459629625216520693874049709dc4e221d71a117116520691b8111bef6b7aa44b84dd711) (blk
    0xbb4da685eb71a1976058058621562c240e88c3034a7c48201d41b11411568c834188348edc75a2181a4dd411656e835ba6f8e6eb74d1c6a3add7b8eb75605709baedd1))) (br 134 (blk
    0x15ea785a683632e15e68a07461c2add15e6b035ba226d4310e8c3856053cac5907307632e1e6b0349bb622bcdb1e6ab46420c2476e3bcd) (blk
    0x29e5ebb4d0bcfddab16015e6b10b290349c3a024b8481d1180ea08e3744fa6e3482c02c4add1652b6ae1375c4594adafbd6ebb4da6836e2b02b0cdd1562e6b0349ba822ad1cd48eb759481a4dd37c7375baed5e9b8a0d0b7594adabcd1438eab7455badd656e835badd5ebef5badd)))))
  let t15 := (br 134 (blk
    0x2bd468b4ba2d760300670b4e81148011481a40b77d00469b45acf0b107e16ae42189421887460ee3a006d2e8b5d80116fa74020d203a05fe82d8740000bacf10871d5c220e882e41e340ec1b00008a78d680ee340dc01bfd00e8373c00ec00a79e00)
    (br 145 (blk
    0x51abd169b45a7e169a739c2f1a08a41d8e941757a2d36a291b850034803ae00d2006911b8505a9005a907421c210d65c01a40a41d7022370b59005885e9b850229034817fa0ce452069074003ae16a400b64008a41d000e801b822e341bfd0b5c680228773c41d7000690075c02d4dace20000)
    (br 149 (blk
    0x9f57a2d369b8229034a802d4a8028011481a41d70220eb85942941a38a9501385a900229075c489e217a8a40d2370a027de92b8dc282c82d483ae044e1d022370b20b22452378ed6f483af1d2237bc705a915005a91075cdaae00002)
    (blk
    0xa1baf69a5dde9b40157a47dc6951f40bbbd00691748157a46d223e875d7a005d069111741a4441d7de911baf40da005db55e911f68000fb40016bfd002e9f57a1d70b5200b5227800edb8105905af548897a1da6901f43abd70005eddf402c3aabd20020))))
  let t16 := (br 134 (br 148 (blk
    0x57a8d169745ace16a2ef8c41b7d0568bfe801b51a2d2ea18ab161074441ac41d110e882b464598c05988360180114e5883a24620d6200568b390030046ab46421887460f1b07e4310e8834841ad166310762108620d8106c42b421e343b8d8b3c6c4218373c20d6880e88035a22ccba7e00000)
    (br 147 (blk
    0x8f51a2d2eab42188747086cc70872010c43a20d621006b45881802a3118e10b45988021883588018011a8621d1562c816b68a795a322c46cc41ac422c0d801568b11b1143156b6e5b441ad6d1156b8f45988e4059888358ba9e00000)
    (blk
    0x154346c747b8d2e88b2360db6d80e9b447b8d1c81ec0b2360bb106db346888f722207b9111678d8843468974447a0d646941b43a2226d0e888835ada223d36a36cc41ac4220d68860006d98c45880351ad1108db8e801b6d1a62228d06f34001b6c8d81181)))
    (br 132 (br 148 (br 145 (blk
    0x4d1abd16b8ac83663ab9e75e809757b400d2006e3441abdbeb1002af5891a2d0ecdf591a446d46e1074483bfd20ea363ae2248d5e8b43ae20d621106b111b588057a0d620eb809075c00bae0001d06975c48da0020d20)
    (blk 0xa3558b08cfb2e247d5e9111bc74fb420d25e9056f48fabd069075c0883ae244e1d122375ed34bb1ddea9f57b2c44c447da5e80834825aabdbe9f58888fa1d710690034803b2d1)) (blk
    0x176af4dc68547b2c423d46888ab5b47b841d14688e5b447a8d0e883588441ac422c0d2115646b74db6db698f51b2e22e223dc469107445ba68d8e8f5c4447a0d620e88874441add13e8f4d1ae2ac5425420d20715625ecb465aac4bdc20e88b757a8d06b108cb51add156b69b8d08b74dc65abd968b2db5cc489cc77a3d35c21011))
    (br 145 (br 148 (blk
    0xaf51a2d2e9b8502d9002b45e10740203ae000d803705b9005b6be87400011a6d568c83b108370ba006900035a203a00ad07731076f1d06c0441b4ba6e16b200ad1160d80037005b0e800029de7a20ecba0d80000) (blk
    0xaf47a8d568c83b10b10370b1006b458807400baad16638406006e000d68005b6be980002353cad19026e02c0d2005681156b8f17602c42c407a8d36ab4641d8809d8836001b00b0771d815b3636b8141b445a04da002ccda2200a8d68e6db1b6da2228db31111))
    (br 148 (blk
    0xa34fabd370a05b22b20562b280eb859003480da6e16a5400b00ac501d70223b78ea90442f55c6e1404ac44e1d0123702237bc71b402c82c88fabd2e9b8502d9002d9074003a0060b77d003b572eb00017481c015c002d4ba40006bd70a6db9777a000bdb52002)
    (blk 0xaf4fa8d1e9b82b15e1005002b1610b8740455ada6226223d3705b96802db10002dcb4011a3d37a6a90290bef44e5a28d1e9f55a0edba0276e220276dd0156e8da9f4c7aec6d010211000)))))
  let t17 := (br 146 (br 138 (blk 0x2bd169b45a7e16b3c543fa0f1b0f90ee838ec1e3503b1d88) (br 149 (blk 0xaf45a6d169f90c43ab22a4f10ce140fe087c03b1083b988768c848ec21c743b1d8688) (blk
    0x15e9745ace452069c918b003b0603b801a816c8016e4019c2812fa08b7d06df41c00da5d45bf188741b22c10ec180600d40b0166b20b00600ec1808bfd004539be98353a00c0bfd0768c843cf44229c8771b060dc680761a0d41070d0)))
    (br 157 (br 138 (blk 0x57a2d36b38503f96010c43a2472de4310e8c385e2fcf80762ee0877441d8cba672a03b241d92768c87741cc1f8d06e5825a81fd18d40e8bf6a20f1b518d) (br 147 (blk
    0x146a2df8c41b7e0e8b03c0338503f82d4a5642ccbcb7e7c0806c83e03b80e63281640e60ba8b7e069c87648dc580581c019c2816c801f01dc0b236b20d90590670a04520045fe837fae00f810d590) (blk
    0x1469b50cbc1d5906c8ab13c13c3003b0601d8c43503f80e42ce43b20720ed19086310878d0ee35a21a821a720ed0dc86a1e7a1b0d45390ee361a60dc6c35801a821a70d0))) (br 138 (blk
    0x15eaf85a8721d9874be764ee65d2f3d97ceb54f664da693732e97895f3b06420c207461d39d6a08687661f3a1d9cebb4641cc1e36b3b8d) (blk
    0xaf91abd45bf19783a0d971969ebc13b0601d8c43502d9005accd6764da8721d597197869ec3b0675a827a730ed19d3c6c357a5d459069cb04b03cf419c27af819d5906709eaff61aec1910d43cf4361abd46a1cac83667ace13d7cecaa7f5a7b2d3d86bb4f727b9d469e361b0d))))
  let t18 := (br 138 (br 146 (blk
    0xaf5da2d3e8b55c2d73d7340777a469354d2236bb45a7d349760c0b10a60b10b92768c80ea0c107526a09888dd0582c412698089da03a8244844ed768c8341b9848ec1f8d26e68229a03a831081d928349a88a88768348edc7603a91d8834ac74d3445c853440750fa7e22222)
    (br 147 (blk
    0x935da2d3ebb41a0d8e0087507007208d26e69824a9a03b24844e6c083802d01d4122349a6022622769a4dcbb0644b4f657ced1901d180ea4d304cb5414bb4076603b32692ed3dc9ecd34f665d83b6e80ea4ce4087526698fabe22222)
    (blk
    0x26e8ed8e9363a7d99676c1b67b184d836cf62e49b108ed93ecc93699da106db99936dcccd34f665d9db07d88368751da324dc88826e44407523b106d26bb43a934c1134d10c4541d68980ec9075da9332edace911369dad110ed0ee348a83aced88189)))
    (br 130 (br 149 (br 146 (blk
    0x51dabd16acb8d0e35f1cabd293eaf41a540551d9a5ed358009d7ac0ed16d8d359da006d76e05885ef42ddb1d59005ebb45b4c16a4016a447d520076dacd3004d3001b58002acfab206d000b90) (blk
    0x57a8b20d97268b04935db332ed3d26e058bb64327b24d76dcd304cd304cb504cbb3b67a6d9ecf509aed159159926e3b402e421a8edc693566649b4c172172150d0)) (blk
    0x156bb5d83010ba2b205d5e80022e34ba0d9a05e80037fa05d5ed05a9005ac802dc8022af53a7dc6ff5cbabd16006002e8357a534009d75ed34bac0005db59a00a00b4e81749aebd60452c01c0b906045976c3421a8b2ed06cd00275dabdb590086af53a0ed3d45906c84351653abd4e833cf552401527fa4d47c00000))
    (br 146 (br 149 (blk
    0xaf5da2d3ea290349c3a044ed01dc0b108b522a8045270e8913875a9b64044ed36bb46420744a11483a0d2a002a688b2076840e8c4207571b501106d3ebb4075062114883b50448a44e1db2022740ee3a2103a7da82220)
    (blk
    0x2ed2eaf51481a4e1d000e803b007422d483a014006d4520eb803481e01d822d480103ab8d700885eb391481a40ec00b64008a4008a1dcf1b4803a001d002eaf4fa8a40d270e80038742c82c8109c3b4d2040eba9f58088fa00a40ea4041d73e800022f54afa1d53eff40017a1d70000))
    (br 149 (blk
    0x2bd26bb5da32103a241d924520ec95340764ac80faed01d41c024224522a682270eb53508889dabe768c8945296a00276899760edb8fb041d920ec9135da6d768c840e89420766a0aa01e103b8d8070ea31b54820db30d108d0441d436cc013bb5a33a1d636cf4221da1d49089)
    (blk 0x15e975da4d4527600e8348001a40ec1810b6400ed3d49049026a2938753a00e1d6000070ea7481da4d45beb8038034f4113a0ed26975da103b0d2040eac80020761a00f0d00eb97509aac7d002000002)))))
  let t19 := (br 138 (br 147 (br 146 (blk 0x2cd168f45a9e65206bc1382089a0d8cb84503a2b8422b90228621d16b68b2db41b6d1311) (blk
    0xb349a2d5f33852c0291cca1887461c32762f8032f913269372d3d9679ed4f652647a4d671729036a08c44d06c5c4503a2b238eb02b22b228721d967ceccb3ac4f56b3b3272efd14310e8b2d78459d601bcd15ae6c835fa07622afd1))
    (br 158 (br 146 (blk
    0x59ace2e52a170348e50410c43a30e1c528581c7172b78ec641b007632e17880ed8bc42c08f595bc0d78a82730410413114310e8ae1089d8cb856031601b02b028621d16521165e68379a622762fd581) (blk
    0xb349ace2ea5806c02a11c91ca089a0d8be044a07461c2f038f1502f0269372ce132cf9dacea4ca0745faf0268fdb7eb3d79fafd6578ae6bf5c1bcd7ea08a0745faefd1)) (blk
    0x9f99aad656f38ba81b061091d3924310e8ae1089d8be044e3c4075fb04d678a583083948ec1a0e3503a31d788349c6be75faad1eb2c035e106104e3a28631d3b17eac0a18c7579afd341b97eb3d79fafd56b35961e2a23a6838d48ec2b73523b091d7e9a476e3afd66be75fafd)))
    (br 133 (br 146 (br 147 (blk
    0x519a8d169cb1617f5a3c68d191ea343a384397d9c46db5e04591af0cd16d9735d9a105d66d05905db62d9b7d390046b345b8f16631166223d310166d9ce3844e380175c0032c7a7305d108b90) (blk
    0x166b3c5421b48e60da8d88843c69b43b3848d810ee360da8dc8b3188b39883b9884346c747b8dc6b1b51a4f04f106d0ea3467205fac8de69b5e220db6739039036fd8)) (blk
    0x57a8d4390ecb1349e249acd99967e6936a2c99b2159d926b36e71c2671e265f22659d9b3d2ef373a84d6691c91cc93699a117210d466ff49a73324dc78b90b90c86c134dac8d78431a82a8b907843966c3621a872cd0ece40bf59a8db398886a35fb0878d678a887eb3c4359b0d834c6bb44cbb4674dac81d98088))
    (br 146 (br 147 (blk
    0xb351a2d2eb385020348010c41a1d1c001c700b106704069002034ffb800008d1ea18874581a402ce00da0b100b311c00431606908b035f9b620225d1eb3803508010c441b62008622c0db10006406c780101a3dc00000)
    (blk
    0x2cd36a350c43a2c0d2006c033803602cc41b018005d43106b1074418019c02cc40101a7fd60000469f90c43a30ce107620086310860dcf174401b000d8036a347a8621d1606900b0362c42c410581bcd11406b18f5c0447b02622c62000d61ec0802234c63a0d31ee344451a0d68118))
    (br 147 (blk
    0x28d26b359c28101a420d9043106c8e3803642c407ace00d42a004104311c7011606bf35040459abe670a0943197c011670996706d787a000d9006c89359a5d670a0406900203670030018101bfd00606a3974c000bb20e008e0000d42ec8003335c27a0d72ee740019a0d49009)
    (blk 0xb349a8d36b3821883680428010c43a2276200871d68168836b3820361a0080d39000406c34011a6d679ea4824c3e745a1b08d369350c581afd01606bc080b035fa028fd806b1b509ae63d010100110)))))
  let t20 := (br 129 (br 147 (br 148 (blk
    0x59daad16ac1807433a76e556941f55a0d20e810767b01d56d350448d5a82ed16e06f51da224d76d8e00e53471db3d581176ab45b8b01d41180ea0893504455a1d41c5211c5223ea90887709a8307d111c81) (blk
    0x2ed341b161e82c08f55a222cbcd1e83603a0ad1106f3447aad0e8e2908e2c08ae408b2ab5ba7de6f34c7aad04104111e8355a501d116e9ab77a3d41111ee2c074443a238dd1)) (blk
    0x59aad65806c19b41060daed888348e9b6c701db0371d836bb7203a83101d418840e8c41a3b63a4d8ec758daed058058836dbb447205facedce9b56220da1d41c81c810ebf44da3d676ac1a0836001b01d115834156b745ba682adb1c817ebb55a1d41887eab5ba2cbcd341b116e9a0bf5dafd156e6a18c4218c747a6c0d81111))
    (br 147 (br 148 (blk
    0x176ab45a4d349b96a029652a0690740483a933842692d4132d4b9d0ec8ccab4faca40d23a022349ab1c019c5220ec8b291d0111d26f7084889a7d349a60996522a0ec9132911d610911b55ba65a8fa1d92221) (blk
    0x5da3d56b290348e806844d0686714a8443a224d652a3006909c89a0ce2908b52e74c46655a9e65206909a08ae108b2908b2d5789a434234223d569f59481a474022743843842c475bd216a353ea0911f445484d484a8cfa2222cad52b6d29f79a222ada31111))
    (br 148 (blk
    0x55a6d769a4dcb50154132954107526a0b084fa6934c1624c44ca441d49223a4deb11113b4fc693730ca5081d1123498834ac71f64aa0aa08daed269a4dcb5014354076483b2272d59d913a6426a90c936212619248a989b10246ed49c6d21363a310eda68188)
    (blk 0x1769b55a3d652341a0690883484d06c617084596da6226223d3496a7e90b52c088b53f4455a3d348eb40b40a4744dfa2ad1e9b5948e9ba22748222274dd2166e8d18f58daa87d112111112))))
  let t21 := (br 149 (br 147 (br 145 (br 146 (blk
    0x166b9f7585c1d41c015841045bf19781a4c40cadea03003b95905c2101eab213c594218e10e3c1c8988b398036001a846006006822e22ca85cd7411410547117111) (blk
    0x59a4d76305806c01a0e00e2c208208b2a154151821021021ccac83b2c4f4d66564594e64e4259d79a3d3006c0035040149a85505472444d06a10001347aa92f02e22ae222eafd11)) (br 148 (blk
    0x55a7d736041c016520e8107505601484d14a84a9816414815889081cd837ac84484268c44c404e6d3d26a0e00e2c88b1f5603a041d42223ee2c0889f49a692c04c44c72446c9d22) (blk
    0x27d568f5cd0580594904150445948d0804d16444596dae22e22cea68fd8831e800ad1a101103a9a08888bb1ab77a3da68a90ab77a2cad221))) (br 148 (br 146 (blk
    0x2ed369a2cb883645d82c42d6580180115883b241d7162162167887823471c6bac42c022bc43c0c1ba474dac16216b00087d59a12a62223edac8001f4da8a4e24f048f044e8dd22) (blk
    0x24d769b5d960c20d0560116060d2596421158a220d31af10f106e8cadd116368042532c84903a32c08c139b3b73a6d9ec24c3b73b06ed998)) (blk
    0x5da6d568f50dc5645589c459c4455a0de044dd804455b9a822822ceb03d341011526a1c9448babf4455aadcd48e8a4745d60455a3d34713eab108939b59600609d1ba448e222e684d11812))) (br 146 (br 145 (br
    147 (blk 0x1669755188e70a59c2c82ce5e01c010dc01b200d6271070076006004539be9b003002b18018002b25b4baf16416600083d39c21c71111ed9c8000f4ba862c40c008c000c92d00) (blk
    0xb3514f1a6d620ec9075e088cbae20d9006b0001b41ac40006d2e9b82c82c0298001ac340114c7acf0d996711163690898f41ace222022ac6db378880810)) (blk
    0x2cd3eaf4ba6ec08208a4c00ac0008a4ec400ecb00008b7d3003004357686ccb97440143aec424406aec0000068ebda69777a0a40bda6822f48817a7d56422eb9800020f4dc444411a5a00c84008ac6d21100)) (blk
    0x176af4bacd26b3982c02a1180218002a4b9c8039a080033cf564164195d0dfb1084d200706a1800002ba1cc0482b23353a4dbe8380337fa0ccd000669350d64baec0000a6d67828803586801ac802a18f6460017acd2ebb181f5508008c9a8b201246c9d22360006731e80100b34dd8da01204ff)))
  let t22 := (br 137 (blk
    0xfb75a2d468b4ba2d760073385b40e45206a745ab69d168b75abd169b45acf06e3f0b70dc8621d8e8b4ee3a2d16af51a2d2e8b5c1cce16a2df41c0e469b45ac6e3f0b50e3a6e37174da2d68438ea90b94dc0ec18008a78d622306e7805cd02e)
    (br 136 (blk 0x75acd168f45a6e24e4f0b43a4e65206b745ab8dd168b51acd168f45a64e4f0b55ada4e27334ba2d7073385aa97d070387a5d16b82a7f5a3bac0e1371a11564b6b84264787bae1dd) (br 147 (blk
    0x59bad16a345a5d16b83914e6fa622e568eef747bad16a345aa8c463852d16620eeea18835881c0e30703b5a9e169a0d8cb84503a2ac4dd66e8ab173581add0143156b687472043a20d62005646c598c4598e40640234c581b76d000b10)
    (br 148 (blk 0x26dd68b51a2d4539620ec918835881c2e568b390703981c0ed69f85acb00d89f442e4218c74dfa48631d3b8e842b421e37203a239167200868d106b408835a03a201d1046b41d8371a0000d80) (br
    158 (blk
    0x47bad341b165206c7765c3dd6520694fa05c81d15c27710c3849709dd021db10846a18ab161087441b00ad191620c0d8071882a18b107445a2cc4010c41ac4000d680043156b687472043a20d621156d6c4598e40e40eb4ec581b022c0d811b3111)
    (blk 0x156d6c21a3462210f5a2383d880e88e6b622cdfa3087ad110eeb4441ad0223dd6b0360ec604ec6041ad023ad3b1811))))))
  let t23 := (br 138 (blk 0x21e568b49a2d4391f2f85b63e760c9e8b5aa7a2d16ab59a2d1e8b4c9c9e16b2db49c4e669345a83e5f0b59e7a3e1f0f49a2d49679ea917947c2683622cafcd422706d780bc925e) (br 146
    (blk
    0xa343c2d668b47a2d32732a1735c0bca93ddee9743c2d668b55909c2ca1271c09ddd67006a11389ce4e270799c2d760c077003502a127513a0a85fd406a74019c152fb41721400d42005466ce384ce385c85c8335c101b97d000c00)
    (br 149 (blk 0x24d0f0b59a2d657842a827006a1138bca938f04e2721389c1e5f0b51641b33e995b96709ebe7499c27af93d1954967cedcd005ce3c08b3b3401a92000d49a00a0066a4be0373a0220d90) (br 160
    (blk
    0x126879d83011481b3dd7707751481a53e92f3502d93f809fc04b652e90b06c803359c150ac82801b20a9373800f804e490567042a0049c700067006a10003524015259f3b73401738f012ce1e0006a4d0050007901b2f8120f81200d4900)
    (blk 0x59c3c0a8cd0000540f4cd13402e4283c000d44e802a07a66c3d338e0004d0f3e0203640101b2018e0001e7c0900)))))
  let t24 := (br 147 (br 138 (blk
    0x43cad169345abe16a1c87661d32772ec19d69e8bb0675aa7a52cd568b49a2d4390ecb3c4cb3cf6973a600724762f9022f9022ad1e8b4d06c59604596da0d76ea08a08207457204572044d1c46dc459d6016a041c4595e2abc842e0daf074401a922281d1591c758111)
    (br 146 (br 137 (blk 0xa345a5d16bb06022c8022df41a69d6006006a05b9005b900) (blk
    0x166a345a5d45bf188358b1c0018019c1628016cc7203001c019c150a101a60000a9fdbc0004069b800002347acade7006a159880208218ac8744171c2e46c40c410c558a581ae2202adcdcb101606b9800802b21bcb65e09e2ce4010e71e046f1e040181a8e600620e008e00080d31000))
    (br 149 (blk
    0x43c4d432f29036fcec1800d4000ce140adeb3900b32f2df9f0001f01dc0358132be4593976099670a0b907c0b98b99439599760c896a09926b359c150a82ca2812450c5641b20b73902f8022caf0855020d7431804907004315915c78110657cea4d6765d9a00d4900490549b90490)
    (blk
    0x49a1e2ea2df81a72c52ec006c000ec1816b200d40b64016b200ce14089d045906ff41c0159d9a10872551287338f132cecd0006a1c80020359a720000a81efeb3e76659f3b50d0b90670f0007a80003c80d9000))))
    (br 137 (br 146 (blk
    0xeb4da2d3f0b59e2a1fd10f90682fd48e81a0e3503b1d28469b45acf15087310871d0eabf5c01e09f00ee400ee401d8c030c010d64143b2006008a721dcf31018373d4000d68006a0580b359000) (br 157 (blk
    0x1d69b59c2a10c43b35d7f43790c43a30e9bf1d8be03b8065d20f80ee81b0ec943b4641a0bf51fb07e4310ecb443501cc1cc1a4e35a051a6d432f07565c659c215e0819c282ce601f00ec422ce601da3211fb08721dc683443b064350e60114e43b2060d9006a000)
    (blk 0xeb4da69372ec19d686c2f99c2a126503a2f10f10ed19d490768c87e9a4e3503b300ed9dc86a1cc421aca36403ab200d53d99))) (br 138 (br 158 (blk
    0x156b359c5ca542e4310e891d8c121887456fd8f0238e2e56f1d8889d8cb8403b63103d656f035e10a0d045d0404d06c71604503a2b84238b0228621d166e8b2c0379a2622cd26b38ba960c210c654e4850c43a38f102762f80318f10269372d9d8678ace8a4c218875facb022ceb00d805a8113b111)
    (blk 0x13f2b59acf0b0683108621d1c813b1c88c881eb2c0360c450c43a2276310862b02dcd1349b7eb3c4433ac336056a04503a310cd56b3c2c41a0dcc2074620d25e21a050e3aafd165811)) (br 146 (blk
    0x2cd36a350c55883a38501d16806705806c02e45c81d880229cb1076401a6ce122d00620ce0b00b6720008a78d680ee360d1a20d6800681568c81680567843c6c421e343a6d918b346c8c421a3441ace22200d636bc08881b581a8d7810011)
    (blk 0xab3b3633a6d43926d41452360210e6210e43a4d66c8c463c40a34dacd26b38218c02188833808a188821bf4019acf0d000)))))
  let t25 := (br 135 (blk 0x7daed169f45aac55d570b41b5d7300ed345a754d168b5dabd169b45ac6e3f0b4d23a6e372f4fa2d5aeab85a6f4daed74fa6d16b41a635c2bae6e2562c223748eb0025638abad15d) (br 136
    (blk 0xbb55a2d268b507cbe16bb4f47c3e569f45ab5d570b5ce9b5dae9f49a2d4976ce98d74c7c4a85644e6d3d41160edb8aba935d) (br 146 (blk
    0x57aed169f45ab5d7360deb4574d26bb5d36bb45a6e82c1620934c15daebb407506bb5d6aed75da0d23b91721901d41223476cd344cd345c85c93b5a103b51d222a82) (blk
    0xaf49aed16b9b020e00b407506bb5d349a60aed752bb5d349769edce40dcd30113b3b603a93101d49c81c8276a4b50767a4441d927676e74d160da0110684d8ecd9b6672203a84d368c767223208d1db334c6d2684f62e62e489a6d76b545752483a92454d1101d4988))))
  let t26 := (br 135 (br 149 (blk
    0x5dbed16af45a6d16b1b8d1c71ae0de452170b8fbed16af45a68e2a5432e16a46e6f229075c4dc6e5371bbdaae16aa1594b88901a46e14d7de91b8535c3b4d2245237de834a8001a41d7122375e85a9005a95005002f549c3b7bd022b20)
    (br 145 (blk 0x25df68b57a2d43597006c8a9075c0dc2e370b59371b9cdc6ef6b385ae601d087001d022927553a08a57d5b4e801b822ff6801a41416b2008abd20eb811075c01a400d205eb82d877fa0001d00) (br
    156 (blk
    0x4bbed7300e82a1590ba1c02e542b2971378e8101a4fe027f012034a7c4141d0225e9b82295015059022903483a00e1d03729021b82950029075c000dc2d48003ae0006e08bfda00690505ac8022fb4883ae00d2006907b5c3a0b6400b64001d7000)
    (blk 0x28bed2375e81111bfb4001a5d22a0006fb4883afbd0237f68057b402d4800bbed5b270e8103874082d4803dae1d0200)))) (br 149 (br 136 (blk
    0x2ad768b4fa2d542b27302273a6875a9a82084480d23a0023a002769345a8b20d976099769ee1cf54816456c9a8009a800950e4ad889d8c08f0001881cd832dc820c1db7034803a920480d2390a360000) (br 146 (blk
    0x176af45a6d432f29075c298089e09d80c3000ed4a802801a09da0d04103ab0040698dba82040eab110102f4fae7dd680ea0da9002112291c83480e982e42c81481148dc65c3ac42446f4dab20270eb2901111a3ab37658056698009d82d6402ad80009c3a8ac44d00d008a44481d52222)
    (blk
    0x15e935daed068381621909248a4721d923b9a006a822736041c010eb229002493412291c91d3011139b4f52727b2ced80ea48124c1a4dc82481a2cbb4f665da7b84d009a676804cbb3b603a8b00041d426ac840113503aed5902208)))
    (br 136 (br 160 (blk
    0x2ed56b9f75a03bdd542b204069002290348cbd4c0014c2e3eead9002d94b882c1a4004d76176182c022949ac81229034a980016c9a800298001526e5e7a0ec193d2490569f5cfba1d60410542264202542b2a300040691d000518002290349e9a0e601da692902a15a75d8001cd8300183a00080d200)
    (blk 0x1672b5dae60c08a4008a40d2a005b2a00a003eb9807414811481a40b64008a4600f4d0549b4ebb0003b183b400f000101a400ad76b98300229034816e401148c01c01513ac9d076000)) (br 146 (blk
    0x2ed2eaf5148dc01a54000d2700760300e801d05c82d90021acb8036403aaec124e00a40ec060076b200086bfd7006ff4157a41d7000700370a00700376045fe8022ff41a5d900b55ec80022af483aec40441d72eb00000175c3abd6000000)
    (blk 0x9bb3b427a5d45926e00062f4001164011641a4d76c800530003b49abd2ebb02290022900229003b0003b4f4817a8a9d000)))))
  let t27 := (br 136 (br 145 (blk
    0x59a8e16ab45a4d16a0f99cc33aa45e7311f1787a8e16ab45aceb0600d8052a301f179cc71607c3e31f0f91c9e169b8d0bf845c3a2ca4dd56e83295b571ba22e62cbcd0e8834803a38b022caad2a3122a310690034855a62b95cd111a11)
    (br 148 (blk 0x4fa8e16ab45aec60a41d0831c521f0f994a8c07c3e51f0f91cae16ab1613b88981a4e61bd3a693986f4ea9a44ca4e74d069074441a546044e6ad1c5211c520e88874455aa47594d122c21) (br 156
    (blk
    0x11ea3958b08dc284bcee2bf1b8503f84bce1d060694380a1c24c0d29f1007684895ae62ca41d020e8e10b29034a844e847ca42cea4601d0152a3011731c5211a311173165e687441a421d1c5811654711518834841a428e3a15c2115c211a3111)
    (blk 0xb2a389cd5a2444e68e11068f4883a220d471151d3449cd1c221d4708e29088f51cb8474242742438a4228e3a1211)))) (br 148 (br 135 (blk
    0xaf5da2d3e8b558b08dc488de9b49bd60062260693874449c3a224ed368b59601b068310691db78ea90ac02e1207444903a224acf05884468e24f62028426e8378e6004ac7034869a04981a4f021d471111) (br 147
    (blk
    0x156bb45a7d37eea4d3062908b113293c03485c3a83903842a42ca4e6107484044e7bd0ee1091d22909113b49ace2e52a300ea0911c91a0b8d88be29074443a22924692ec02d4b2042ed9dc0ec90b52a11090b9b2a276104107160059603a82041dc411123a65422490491649226a52222)
    (blk
    0x55a6d769a4bb058e00dcb413293c5413e40744503b2446e82c162148ca422d04924ca4f04e1d412223748eb45c7611db34d024d10ed1902d02ecb0691d88348ed9b44603a8ed11883476cd32c889531b5606048dad4ed5812218)))
    (br 135 (br 159 (blk
    0x2ed5e9bf7526bbaac5842c0d21165206938b83a82221d42f3f7570845709dc4380d211369a17adc564594a1d60099481a41d41115c240e88887504455a320e3a268371d26815e9f4dfbb482c02ac448c424ac5841d7111606938740443ae222ca40d23de89b8d6f4948558b1ba682226e8362094222c0d211)
    (blk 0x53ced5e9b8a0b2908ab1610744581a41d110e889b4d06c5a0558b08581a422ac482271d165206b74dc444dd057a2294222b8422bd769b8a08b290348572045949c44c4559ba8dd134111)) (br 147 (blk
    0x5da3d56b2939803483a020d231134171a1170e8e40ae108b3ac180360294d0608c45484d05c45f1604459d79a620de68aab4a8c444c45cc43a22622e682cbcd1165e68347b0238aad81116556951a1091518f50444447a74ad4111111)
    (blk 0x1734768c747acb06db101b56888b2c08b2c034daed81110ea088bb4daad1eb291a0889a088b29089a0889a474855acadd111)))))
  let t28 := (br 145 (br 135 (blk
    0x59a8d169745ae601d05420054bedb274c00c00e8101a40080d200468f45a6e342ac422ad6dc46eb80388b874181a400c0d200736000eb002b210261003002a316478c41ae3d401662007408200d462000) (br 149
    (blk
    0x166ab45a4d761718e2903508016455098ac81a8c01a400d2049054967827c39212679ed036409f0d0408455a3d566f24e3851808b88b98300740181a85401400622e62cb00b882020cb6d06d0882e218880832b9a3f410a10a8c009cc01a840140d300017c53411490310549115c49111)
    (blk
    0x55a5d66aa4b38595005cb80398306003500348101b200ac84e164188e6044e00920e60c00c0d42000564beb85df4119b38e000e00ce1400e00ce60a97d0054bed9748001a8cd20005466ce39c810e3974c00000baf8cd3000000)))
    (br 135 (br 156 (blk
    0x2cd46ab37926efce601d003a0007300e830b81a84000d4bf3378e8000e81fc0541d0222eaa5fad88e49cc018c001cc03a00d42003a04069000350800dc28153a0a8577d0700468f559bd884f046e028e2206e1400d621070e830348041ac420e621d156e8ab165b40c45cc03b2d562105462c206b2003a000)
    (blk 0x55ccd46aa1313981139807401a427400d20069117550ac9c00dc2801c3a0446e0840b7d07310ecb55884559091a409840074044cd46ab121139807448e8088dc1081481ce9ad2d156200)) (br 149 (blk
    0x59a7d56b98b2907401a401d152254262c2160695001d0913b18290740b0d50801484c45509889a8c0885d8e9aa41da691ab47148054859481a40a40ca84e74d2273a6874fa00546ad002273568e2a0800e29f5080404fab8ad4201101)
    (blk 0xb39ab429a5d5423ed9000759a000a8400a8567d56900051800334baad3eb982a1002a100398102a1002a274015ae72d000))))
  let t29 := (br 135 (br 145 (br 148 (blk
    0xaf51a2d2eaa5f9a2cc43ae0006006e08340080d620e8807401c00dc116456d8000116fa0d0e8002db380000234da685e70b5206b1002c02b1216102075c01a420d2068056843923b78202438e8741b00476ec0040086aed0d16297106b1002b1075c4483a0d711003b57600680700568005b68000)
    (blk
    0x2bd1ea355a10c7083a23906206e08362081d1069030360015188c7082d8dc088c41a00dc104101ac4000a8d6d31cb68b2362cc400c450c43a2262086e2ad6d1156b6e0f48441ac8d21115646c59bc090598f5c444407a768d7110011))
    (br 148 (blk
    0x28d3eaf4dc114a801a4340a44ac48564080d20e88b874088d1c54a84add58841481c0158908903ae244068fbd52ade93af42d48014811481a40a408ac46fbd2237ded1f44083aebd1022375e85ab00005a9f5880000fab6bd6200000)
    (blk 0xa1baf477a3d5623ee108d2344055884558b0fabd21110eb888a347abd3eab11b8089b8001b810ab1082b374017a6f2d000))) (br 147 (br 145 (br 146 (blk
    0xb351acade7170350a808e8040d0bcfddb9045bf0744972040ba8ac526e00d906700076030056b200045392300700468f595e09cc01b0086220682e22a984222caf04e22622ac8e72d22730004371110643700000) (blk
    0x51acd26bb1841a0e00aa4c0a2c9c932d4104bb1841cc24833a9a3f620d040150e4885d50c44445950d9b2e3d0027668740009cc001d9a000a8cd9100)) (blk
    0x51acd569f5cd0419483a048a424a84c446942404e6c02c42a40ec68a9d0054200345900236452002276545691934408d5b62004682026ad11165569108b355a8ac46f800446e0006e0006ce0000ca8ad20000)) (br
    148 (blk
    0x2ad76a34da68e32ec1620ad100cb0f048a1d9218347197886814356786ccbb0002b3c1101abb00000234dd195ba22cb0008ac4224e8ca4224486eac6d000022046b9b2bb610fb0008ed06c00022c8c33b60a0d1db250468aed90000)
    (blk 0x5daad456746c1974408d1b422246e22268d1015646c0082b3a36204455a86e8d111111))))
  let t30 := (br 135 (br 136 (blk 0x87b5a2d468b4ba2d7073385b5dd542168b75acd168f45a64e4f0b43bdd652168b51acd168f45a62adcdeef759a5d16b82a7f7bbdd730707401ca8d6d2735974a23ba63dd) (br
    137 (blk 0x3ad5e8b4da2d6371f85b82e341168b57a8d169745ae08b7d170b91a6d16b421c745c2e76076003914f1a6e3069744445cd02e) (br 148 (blk
    0xaf75a2d468b4ba2d7045312eef74dbad16a345a8a72c40e31172b40385dad65806c4fa05c7e16a189b8dcad08726e3721835a0441a6e0680) (blk
    0x57a3dd68b51a2d54623107347750c41dddd69a0d8cb87ba9e16ab11389c862ac44e272b598c459380c40da3dd69a0d8b2947759481b02e40e8ae133e17084514c5883a24620d6810568b31803070218ab1074483a24ad1966222276222adad88431c81c814310e835a04487ac0d8111))))
    (br 136 (br 138 (blk 0x21e568b49a2d41f2f85b65e760168b55acd168f45a62cb6d2f1799a4d16a4b3cf4bc5e34275893995f9a3e7068f4000bc925e) (br 149 (blk
    0xab43c2d668b47a2d3156428eef749a1e16b345acaf0844e702f2a4938bc1e45906ccfa4bcbe16b380f87ca92cf03e1f3383524001a3e0490) (blk
    0x2ad2e8785acd16ab213813927bace04eee879d8301dc1dd670b55081c0e67054207039531c26701c0e004d2e879d830114a7ba8a40d92f3502d92fe56c80195c10a809c01a9200a938e120e4e1670542a02a02549bc700007c000540f4cb385c85c8338503524008ba80d9000)))
    (br 146 (br 137 (blk 0xeb57a2d368b59e2a1fd0de3f0b4d04dc6e5ea345a5d16bb003917fa0d3070030b811a6d16b3c1b90f1a1d5370038ba1d83010c1c008a72d0460d68000680) (br 147 (blk
    0x1d6b345a3d169a0939979a0d72708217859a8d16b382a142034e400114e64c416ce4001591cc9d0724f168d211439c70ec908e598800a350c581af0200ce020c80d701000) (blk
    0x59bad36b38b948d06c6103a3108621d15aec1d8bf7631e095ecf0b0682226836efd1840eabf462114f1ad01d36cc11a3441ad000c0d8006785815b37c811000567843d68cc421eb4443a6d918c36eb5e044450f5a221dd688c6b4dac0d7810110)))
    (br 147 (br 138 (blk 0x8789a2d4390ecc3a47cbe16bb00f87ccd268b50e47ccf9da51f08997a0d06c59c9c22caf0924e0d49001491) (blk
    0x1468789a865e52760c096a099670a05aecbe01f766ce493e872b2ec000ec1870d096a58684cb2be752689b104ecd006a48020364010e564171cee40044150e59c3c1132ce1e00a26c04d9343c720000ce1e00a0f0048789a80d3900000))
    (blk
    0x10f1375a6d670a843196f2188766fcf807628f93b188678a843188341b907c818678a46c421c9421aca344143b200f8133ad36a1c87659c221d83204ee420d25e21e21db3a8730087301ad36a1c8759b32cf050ceb0cd015a8113b188347eb3c40b3c40aa1a36659e2219e2210d1a0d90000)))))
  let t31 := (br 138 (br 136 (blk 0x51ced169f45ab5d570b41b5d730168b5daad169345a92ed9d1f0f95a7d16a939ef6bb5d45ae83647cec73dae9e134046baa55d) (blk
    0x51ced5e8b4da2d6834c6b79bcbd3e8b548de9b5daeb2d741b06e3478ed75ecda0015d52aeab57aed169f45aa46e8215dae9b5da2d374160aea4d75da2bb5d768341371b8d29a2668dc4d04bd26bb45ae6c0835d68ae9a4d76ba692ec03e1f3b07526203a3e24927634582680441a4e593604043a984d88182349a6b36cc0491b49ad5d288))
    (br 135 (br 149 (blk 0x176fb45abd169b45ad068a422e171f7da2d5e8b4d1c548dce0de4523737bdaa85652e2aeab85a6e15daea291b8d76ba6f6a40175d0520) (blk
    0x5da5df68b57a2d43597037290b8dc0dc2ef6b9807421c02e670b51481c0e37045907039143ae0441d0703801f4bbed7300e82a110b950ac9bc74080d23f92034800d1c1481a40e16a4008a41d702053701b82295015012290343ae0000e1d00045f6911b8034801a406e156a40045d5b2000))
    (br 149 (br 136 (blk 0xab5da2d3e8b550abae74d0eb574892ba0ed268b51647ced3dc31f10ad74150ac9daba00e6c0920c1d49022490) (blk
    0x2ad76af45aed0682081d59020435995283b59002374656e82c8b05af4001166981b202556a4004bd45270eb00113b40123875a088817ae6d3d49c26800b3b603a920481d9204593983a65b9002223476590997600076882))
    (br 146 (blk
    0x5dbed2eb9f75a11481a40b64008a40d232f02d9337828c00dee60c0a84008a40d34e802db2740010d7fae00d2ec802af483ae040e1d0007603003b56a020000376045f6948022fb4881a5d900a2efb580000917da440df69007b4bae1d6000200)
    (blk 0x3ed2ea2c835db32ec000ec60ed003c0005b200544ebb0003b0001bb3b4011640116401157a1d90000)))))
  let t32 := (br 138 (br 136 (br 145 (blk 0x166a385aad169345a92eca405e2f0f51c2d568b59d60c07ca45e7311f1791c6e342fe12f2785aca44e27398b2c1389ccb4624544e1311) (blk
    0xb34fa8e16ab45aec60a43e311f3290f87c8e562c27715755c2d730aed75949cc2bb5d73c5211cae8a909f47a8e370a156222f2b1615f9c3a0c0d22f930348459cc1483a04a546242e638a422a3e17316520e89074499481b46222074222ca8e22731069003481cc43b8a42243d5c2111))
    (br 148 (br 135 (blk 0x2bd768b4fa2d562ae9bef692ba44d5d1769b45acb06e348edb9b8816ba2ac584695d0137416804a68122681) (blk
    0xaf5daad169a4bb00b52c090b3ac42943e2c08939b22a7456010715a022cb01d406c0010771484495aca47482244692246d4924424ad3748eb459b44411db34d024d5042cb0f10e1d45c8112227634581883411134982))
    (br 147 (blk
    0x5da8e1e9bf75259481a42b8422ac58483e1606938b843a8204f371416521165206bb7445711ba222cebcd31068f604155a54624274222682e22f8a81d121111734165471408b2a38881a3d8110e8f51c822224ca8e2206a388451c3d3a4111211)
    (blk 0x1470f59601aed883410134717688bd888ae108ab374d0444d0445cd1da22cb022cb022caada81111)))) (br 135 (br 145 (br 136 (blk
    0x59a8d169745ae600e54bedb03800fba08d1e8b4dc49cad6dc427003f745cc03a0ac0e0054623116b31000310) (blk
    0x59abd468b4dc116456d8800151889a0101ac400086aec6e16297106a344455883af842441d06b40012355a0edc4400dc040d6dc080017aa8d6d31c1e908b2362cc400ec400dc504501ace1d1210004356712115621156810))
    (br 148 (blk
    0x146fb4faa83e68370a0270e811398074185c474085e206a110fd50988dc001cc03ad2d023a4968111a3ef54a8fa224ebd0b52005b20056242040ebb0348008811588dfda02446fed00a3e881034fbed62000037f68057b400bda7d5b6200000)
    (blk 0x1f69f4dc691a22ac422ac848d204c20070e81139ef558841588411591a446e2226e222ac8db20000))) (br 136 (br 145 (blk
    0xa355acd16b98b2c02e210082b211248b035080059d4d1fa0850600d668002a151d90115035240099aa92f860022e6202eb8624202ad564beb8597480119b38e020f8000e60c00c0d43a0200006754302005420054900)
    (blk 0x28d66bb1d35483a7d0023568e2900ae1082a1310b51a03480088595cd08089cc001cc4459cd5a00a8400a8400a8cdc20000)) (blk
    0x2bd76ab59a8d432f29338103b018032900a29c91b8003802b2398913c0a18881b8882359d4d2420c01524850e48159d0c0008011acd73645200410652025422176354100211654376680100002b59a8d34756811591768026580243576c800021bab3b44444485d91aa68cd81080018))))
  let t33 := (br 135 (br 137 (blk
    0x1a77b75a2d468b4ba2d70670b7bbad5e8b4da2d683f0b45cbd468b4ba2d7017234da2d6817383914dc2e176b7daed169f45aa4ae16d75dabd169b45ad0de5e9f45aa55d6371a576bb5d46bb7da2d5e8b58dc68a422d169f7da2d5e8b4d1c25bd5d452371aed74dfda015daebb4bbed16af45a86a422e171b822c8381c8bed2207038dfda08ac00008a540d3e83800aad4ba400048a40d0eb9f400800fae1d0020)
    (br 134 (blk
    0xfb75acd168f45a629e16f759a8d169745ae1dd468f45a63dd7072a13bbbdd5eb375a2d468b5c1ca86242d168f75a2d468b5518a7bbdd431562271395b5b104e27334dbad16a345a8a6242e172b421c9b8dc87ad11371b90f5a2ace2222ad181d369384843a0d61ec088c2b46599b4448447ac0d8011)
    (br 145 (blk
    0x7dbad668b47a2d3273291389ccd468b5cc01ca8c44c0e03ee91b8d093959091a4098fdd2007ee93375abd16b2c1b8d1c45c1c2b5d143576070b14b8a34455897a441d707102f51a2d0729b817bad1e9b8a0b40b290360170844d0459484559091b0086220620adad84214311134111)
    (blk
    0x2cdd6fb4fa2d5aeb98576baac5855d37415e80253574485aba28df69f558909c05cc03a0474244ac446e0206e82bd004521252037f68208229002a1007b4fbad1e9b85097958abae1d02237127329009b82b108ab1006b5949cc045cc445cc0875a3d5623711137111652115462000))))
    (br 138 (br 136 (blk
    0x1a70795a2d268b5257c2d2f2b59a2d1e8b4c4bccd268b524bc83e672717bba1e76ab45a4d16a48f95a7d16a957507ced5daed75dacd568b507cec6102d16b98b2c1389ccaad22a2708f99aca4e615daeb9ab4472ba23e7365410016520165211)
    (br 137 (blk
    0x2ad5ed385aed16ad75cd8045a2d36d385aed169ba08576baed06826e371a53a64dc6e5e9369c2d768b5cd806bb5d3497601f0f9da9d103e1f3b53a0d160020d272c9a6e101c0ea1b660224d26e989b103104d6a8298)
    (blk
    0x57b4e56b345a6824e657827070a17a10e43b23e675866802d1978844cbd0cd76354aec2082c3b620d055a238b5d1176ab45a3e6ae8b9a0b2c00b2c08b2bb55a42222cd56d38dacf0a463068362081d928658843181347176c8bb4093411a53a5c45da0459e2229c6d3416581165811431813741112)))
    (br 134 (br 136 (blk
    0x55a8d0f0b59a2d3272b2140b45a5d0f0b59a2d56428eef759c15081c0e540f4c8381c8d268785acd16b2b81178bca92cf03e1f33878007c3e670f02a180002a4d59341c00540d42ec8004aa4de393400800ba80d9000)
    (blk
    0x2ad0f2f51a2d76007229c91838185d2cf1506e435946882875c5c400e2e95eab23983a0e49e11b10872cd99c707083351a2d072138159e10e4a10e6010d9a8d101005ea343c4d43952708760c016a829439976008675866802a4c0a4833878160152401164003c4d6704398843900760984539000))
    (br 137 (blk
    0x51bed56bb45aa855d736006ae8257411641b23e763076801e2d740416ba0ad34765ae82c8acbb665d817a016b5d0076af45a6e4ae81a2cbb004bb0013b2f5db00044ad76fb4bae60c0a408a40d905b20073004520045395e901b80038022fb48e40dc001cc003da5d4527600076000542007360002)
    (blk
    0x7daed46b2b9a13810a1095a44e60cd00a32710ab59a2d2728f819cc15080150801515acd9000046b2a13980139800b9b355a20042ac840008d5eb35cd952ba00820cb0048b5d126573410210134766b2c008881229b3bb55abd000020000)))))
  let t34 := (br 134 (br 135 (blk
    0x43dadf68b57a2d368b585c2df6a345a5d16bf745a8d5e8b4da2d17383985c2df6eb59a2d1e8b4fba2d66a345a5d16f74c9cfdd16af59bad16a345a0e1eeb45a8ac0eeef77ba8624e27334dbad16aa18385dddeeab41b8dc86ace4e1115682856811)
    (blk
    0x7dbad0f2b45a4d16a1785aad668b47a2deea0f8cbc2d56a343c2d668b49c5d0f0b59509dddeef759c01c0e469343c2d5671717bbbdd5491f0f99d50c1c000a9252a9200ad0f6b57a2d368b585c6e671750b8dc86a8d99072d741c5c2bdd6b345a65e658095647075741c84e060703359cdc6e432f48a1938857bad0f1345a85e1f20f99d600451a863e1f338ba019c1c40ce1e268ba16010c7d10863e90))
    (br 137 (blk
    0x1d6a3bdaed169f45ab5d16af5da2d3e8b6bac6e5ae8b7daed568b49a2d2f2d752ba2d56af5da2daebb1b8dd5d5e9a0f87d5d34900473b51bed16af45a6e2efb45a68b5deef745c6e00e07234fbed16a1bf76ba2e17229576ba8a6ec0e022370103702046fb552bb75daeb9b2b403bac2e04ae8ab4d1d81c4eaeb8389cdc4ec683e000245f6976bb5d376002073600097360002)
    (br 136 (blk
    0x1d6bb59a8e16ab45a3e1ea385aecb5deef74bce624e27334fa8e16b39f76ba5e2f329576bae6ca84e111652026521176a38dfbb5dd272b2234881c83e07eec23595cc1d5daeb8385c9c2a8ce0e200073471f7ba0e654200056420005642111)
    (blk 0x28e66eb55abb95dae9ba2f447ba85e16ae83b50d5c1d5d072d740c1c06e8b5d001256d68f6bb5d437112034711023471108d6b357ae6c84e07139aba463e2347637088132b9a081080b3a9a2357a4e0000010))))
  have done : (∀ i : Fin 11,1≤x i) → (∀ i,x i≤12) → (∃ m : ℕ,cost x m≤16) ∨ ∃ r,∀ i,x i=shape r i := by
    refine split_box x _ _ _ 0 1 ?_ ?_
    · refine split_box x _ _ _ 6 1 ?_ ?_
      · refine split_box x _ _ _ 9 1 ?_ ?_
        · intro low high
          apply search_boxes x _ leaf valid t0 _ _ low high
          decide +kernel
        · refine split_box x _ _ _ 10 1 ?_ ?_
          · intro low high
            apply search_boxes x _ leaf valid t1 _ _ low high
            decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t2 _ _ low high
            decide +kernel
      · refine split_box x _ _ _ 7 1 ?_ ?_
        · refine split_box x _ _ _ 10 1 ?_ ?_
          · intro low high
            apply search_boxes x _ leaf valid t3 _ _ low high
            decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid t4 _ _ low high
            decide +kernel
        · refine split_box x _ _ _ 8 1 ?_ ?_
          · intro low high
            apply search_boxes x _ leaf valid t5 _ _ low high
            decide +kernel
          · refine split_box x _ _ _ 10 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t6 _ _ low high
              decide +kernel
            · refine split_box x _ _ _ 9 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t7 _ _ low high
                decide +kernel
              · refine split_box x _ _ _ 6 2 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t8 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t9 _ _ low high
                  decide +kernel
    · refine split_box x _ _ _ 0 2 ?_ ?_
      · refine split_box x _ _ _ 8 1 ?_ ?_
        · refine split_box x _ _ _ 7 1 ?_ ?_
          · intro low high
            apply search_boxes x _ leaf valid t10 _ _ low high
            decide +kernel
          · refine split_box x _ _ _ 9 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t11 _ _ low high
              decide +kernel
            · refine split_box x _ _ _ 10 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t12 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t13 _ _ low high
                decide +kernel
        · refine split_box x _ _ _ 7 1 ?_ ?_
          · refine split_box x _ _ _ 10 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t14 _ _ low high
              decide +kernel
            · refine split_box x _ _ _ 9 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t15 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t16 _ _ low high
                decide +kernel
          · refine split_box x _ _ _ 9 1 ?_ ?_
            · refine split_box x _ _ _ 6 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t17 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t18 _ _ low high
                decide +kernel
            · refine split_box x _ _ _ 6 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t19 _ _ low high
                decide +kernel
              · refine split_box x _ _ _ 10 1 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t20 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t21 _ _ low high
                  decide +kernel
      · refine split_box x _ _ _ 0 3 ?_ ?_
        · refine split_box x _ _ _ 6 1 ?_ ?_
          · refine split_box x _ _ _ 7 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t22 _ _ low high
              decide +kernel
            · refine split_box x _ _ _ 8 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t23 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t24 _ _ low high
                decide +kernel
          · refine split_box x _ _ _ 9 1 ?_ ?_
            · refine split_box x _ _ _ 10 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t25 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t26 _ _ low high
                decide +kernel
            · refine split_box x _ _ _ 10 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t27 _ _ low high
                decide +kernel
              · refine split_box x _ _ _ 8 1 ?_ ?_
                · intro low high
                  apply search_boxes x _ leaf valid t28 _ _ low high
                  decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid t29 _ _ low high
                  decide +kernel
        · refine split_box x _ _ _ 0 4 ?_ ?_
          · refine split_box x _ _ _ 6 1 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t30 _ _ low high
              decide +kernel
            · refine split_box x _ _ _ 9 1 ?_ ?_
              · intro low high
                apply search_boxes x _ leaf valid t31 _ _ low high
                decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid t32 _ _ low high
                decide +kernel
          · refine split_box x _ _ _ 0 5 ?_ ?_
            · intro low high
              apply search_boxes x _ leaf valid t33 _ _ low high
              decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid t34 _ _ low high
              decide +kernel
  exact done positive cap

/-- A cut constant on the fibers charges at most the product of the two
fiber sizes for each monochromatic template edge, in each orientation. -/
private lemma fiber_cut {V : Type*} [DecidableEq V] (W : Finset V) (G : SimpleGraph V)
    (f : V → Fin 11) (E : Finset (Fin 11 × Fin 11))
    (hom : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → (f i,f j)∈E ∨ (f j,f i)∈E)
    (m : ℕ) :
    let w (a : Fin 11) := (W.filter (fun i => f i=a)).card
    (∑ i∈W,∑ j∈W,if G.Adj i j ∧ m.testBit (f i).val=m.testBit (f j).val then (1:ℕ) else 0)
      ≤ 2*(∑ e ∈ E, if m.testBit e.1.val=m.testBit e.2.val then w e.1*w e.2 else 0) := by
  classical
  intro w
  let rect (e : Fin 11 × Fin 11) (i j : V) := if f i=e.1 ∧ f j=e.2 then (1:ℕ) else 0
  let M := E.filter (fun e => m.testBit e.1.val=m.testBit e.2.val)
  have side (e) : (∑ i∈W, ∑ j∈W,rect e i j)=w e.1*w e.2 := by
    have row (i) : (∑ j∈W,rect e i j)=if f i=e.1 then w e.2 else 0 := by
      by_cases h : f i=e.1 <;> simp only [rect,h,true_and,false_and,if_true,if_false,sum_const_zero,w,card_filter]
    simp_rw [row]
    rw [←sum_filter]
    simp [w]
  have point (i) (hi : i∈W) (j) (hj : j∈W) :
      (if G.Adj i j ∧ m.testBit (f i).val=m.testBit (f j).val then 1 else 0) ≤
        ∑ e∈M,(rect e i j+rect e j i) := by
    split
    · rename_i h
      rcases hom i hi j hj h.1 with hE|hE
      · have he : (f i,f j)∈M := mem_filter.mpr ⟨hE,h.2⟩
        apply le_trans _ (single_le_sum (f:=fun e => rect e i j+rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
      · have he : (f j,f i)∈M := mem_filter.mpr ⟨hE,h.2.symm⟩
        apply le_trans _ (single_le_sum (f:=fun e => rect e i j+rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
    · exact Nat.zero_le _
  calc
    _ ≤ ∑ i∈W, ∑ j∈W, ∑ e∈M,(rect e i j+rect e j i) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => point i hi j hj
    _ = ∑ e∈M, ∑ i∈W, ∑ j∈W,(rect e i j+rect e j i) := by
      calc
        _ = ∑ i∈W, ∑ e∈M, ∑ j∈W,(rect e i j+rect e j i) := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = ∑ e∈M, 2*(w e.1*w e.2) := by
      apply sum_congr rfl; intro e _
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => rect e j i),side]; omega
    _ = _ := by rw [←mul_sum]; simp only [M,sum_filter]

private lemma fiber_mass {V : Type*} (W : Finset V) (f : V → Fin 11) :
    (∑ a,(W.filter (fun i => f i=a)).card)=W.card :=
  (card_eq_sum_card_fiberwise (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- The eleven-class alternative. A cut loses at most sixteen edges, or
the graph is isomorphic to record 181, 235, or 297 in minbip22_17.g6 (one-based). -/
lemma eleven_alternative (G : SimpleGraph (Fin 22)) (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    (size : (univ.image (fun i => G.neighborFinset i)).card=11) :
  let rows : Fin 3 → ℕ := ![0x941d3a2a26188520d00a806800525495294a56a52b01ff003fe003fe00,0x941d3a2a26188520d00a406800a5294a50952e4a9701ff003fe003fe00,0x941d3a2a2618814925429212a007c113511350a53c0d156529e01a2ac0]
  let bit (word : ℕ) (i j : Fin 22) :=
    let hi := max i.val j.val
    let pos := hi*(hi-1)/2+min i.val j.val
    decide (i≠j) && word.testBit (233-pos)
  (∃ c : Fin 22 → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤32) ∨ ∃ k : Fin 3,∃ e : Equiv.Perm (Fin 22),∀ i j,G.Adj (e i) (e j) ↔ bit (rows k) i j=true := by
  intro rows bit
  let model (t : Fin 4) (i j : Fin 11) := (0x1e05a14a50ac0d80680a812823041f03c0b42d0a52a4a85c0740d415420781e0521144d1164c2d0350660b2103c0e02a08c22482a03681a82c847081e : ℕ).testBit (121*t.val+11*i.val+j.val)
  obtain ⟨t,f,onto,refl⟩ := four_templates G sat size
  let x (a : Fin 11) := (univ.filter (fun i => f i=a)).card
  have positive (a) : 1≤x a := by
    obtain ⟨i,hi⟩ := onto a
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have mass : ∑ a,x a=22 := (fiber_mass univ f).trans (by simp)
  fin_cases t
  · let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,8),(2,9),(3,6),(3,8),(3,10),(4,7),(4,9),(4,10),(5,10),(6,9),(7,8)}
    have decode : ∀ a b : Fin 11,model 0 a b=true → (a,b)∈E ∨ (b,a)∈E := by decide +kernel
    have hom (i j) (h : G.Adj i j) := decode (f i) (f j) ((refl i j).1 h)
    obtain ⟨m,hm⟩ := weights_0 x positive mass
    left
    have bound := fiber_cut univ G f E (fun i _ j _ => hom i j) m
    exact ⟨fun i => m.testBit (f i).val,bound.trans (Nat.mul_le_mul_left 2 hm)⟩
  · let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(1,5),(1,8),(1,9),(2,6),(2,7),(2,10),(3,6),(3,8),(3,10),(4,7),(4,9),(4,10),(5,6),(5,7),(5,10),(6,9),(7,8)}
    have decode : ∀ a b : Fin 11,model 1 a b=true → (a,b)∈E ∨ (b,a)∈E := by decide +kernel
    have hom (i j) (h : G.Adj i j) := decode (f i) (f j) ((refl i j).1 h)
    obtain ⟨m,hm⟩ := weights_1 x positive mass
    left
    have bound := fiber_cut univ G f E (fun i _ j _ => hom i j) m
    exact ⟨fun i => m.testBit (f i).val,bound.trans (Nat.mul_le_mul_left 2 hm)⟩
  · let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(1,5),(1,7),(1,9),(2,6),(2,8),(2,10),(3,7),(3,9),(3,10),(4,8),(4,9),(4,10),(5,6),(5,8),(5,10),(6,7),(6,9),(7,8)}
    have decode : ∀ a b : Fin 11,model 2 a b=true → (a,b)∈E ∨ (b,a)∈E := by decide +kernel
    have hom (i j) (h : G.Adj i j) := decode (f i) (f j) ((refl i j).1 h)
    obtain ⟨m,hm⟩ := weights_2 x positive mass
    left
    have bound := fiber_cut univ G f E (fun i _ j _ => hom i j) m
    exact ⟨fun i => m.testBit (f i).val,bound.trans (Nat.mul_le_mul_left 2 hm)⟩
  · let E : Finset (Fin 11 × Fin 11) := {(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(2,6),(2,8),(3,7),(3,9),(4,8),(4,10),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,9)}
    have decode : ∀ a b : Fin 11,model 3 a b=true → (a,b)∈E ∨ (b,a)∈E := by decide +kernel
    have hom (i j) (h : G.Adj i j) := decode (f i) (f j) ((refl i j).1 h)
    let shapes : Fin 11 → ℕ := ![0x33333111112,0x13311113314,0x31131131134,0x12321123214,0x21231132124,0x11331133114,0x31113311134,0x31122221134,0x13113311314,0x13212212314,0x22113311224]
    let shape (r) (i : Fin 11) := ((shapes r) >>> (4*i.val))%16
    rcases weights_3 x positive mass with ⟨m,hm⟩|⟨r,hr⟩
    · left
      have bound := fiber_cut univ G f E (fun i _ j _ => hom i j) m
      exact ⟨fun i => m.testBit (f i).val,bound.trans (Nat.mul_le_mul_left 2 hm)⟩
    · right
      let labels : Fin 11 → ℕ := ![0x7979aa08686145237a8960,0x99883232154326a9870,0xaa7741412534169a780,0x88973432154326a9870,0x77a843412534169a780,0x88774343521439687a0,0xaa6651513425178a690,0xaa76151423514897a60,0x99665252431528796a0,0x99862523145237a8960,0x66a952513425178a690]
      let tag (s : Fin 11) (i : Fin 22) := Fin.ofNat 11 (((labels s) >>> (4*i.val))%16)
      let record : Fin 11 → Fin 3 := ![2,1,1,0,0,1,1,0,1,0,0]
      have count : ∀ s a,(univ.filter (fun i : Fin 22 => tag s i=a)).card=shape s a := by decide +kernel
      have raw : ∀ s i j,model 3 (tag s i) (tag s j)=bit (rows (record s)) i j := by decide +kernel
      have same (a) : Fintype.card {i : Fin 22 // tag r i=a}=Fintype.card {i : Fin 22 // f i=a} := by
        simpa only [Fintype.card_subtype,x] using (count r a).trans (hr a).symm
      let g (a) := Fintype.equivOfCardEq (same a)
      let e := Equiv.ofFiberEquiv g
      have tracks (i) : f (e i)=tag r i := Equiv.ofFiberEquiv_map g i
      refine ⟨record r,e,fun i j => ?_⟩
      have ir : G.Adj (e i) (e j) ↔ model 3 (f (e i)) (f (e j))=true := refl _ _
      rw [tracks,tracks,raw] at ir
      exact ir

open OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1 (witness_minimum witness_maximal)

private lemma twice_loss {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Bool) :
    (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) =
    2*(∑ i,∑ j,if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0) := by
  let h (i j : Fin n) := if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0
  have split (i j) : (if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) = h i j+h j i := by
    rcases lt_trichotomy i j with l|rfl|l
    · simp [h,l,not_lt_of_gt l]
    · simp [h]
    · simp [h,l,not_lt_of_gt l,G.adj_comm i j,eq_comm (a:=c i) (b:=c j)]
  calc
    _ = ∑ i, ∑ j, (h i j+h j i) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => split i j
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => h j i)]
      change _ + _ = 2*(∑ i,∑ j,h i j)
      omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- All maximal triangle-free global extremizers with eleven classes occur
in the three specified graph6 records. -/
lemma mckay_eleven_coverage (G : SimpleGraph (Fin 22)) (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G) :
  let rows : Fin 3 → ℕ := ![0x941d3a2a26188520d00a806800525495294a56a52b01ff003fe003fe00,0x941d3a2a26188520d00a406800a5294a50952e4a9701ff003fe003fe00,0x941d3a2a2618814925429212a007c113511350a53c0d156529e01a2ac0]
  let bit (word : ℕ) (i j : Fin 22) :=
    let hi := max i.val j.val
    let pos := hi*(hi-1)/2+min i.val j.val
    decide (i≠j) && word.testBit (233-pos)
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  (univ.image (fun i => G.neighborFinset i)).card=11 →
  ∃ k : Fin 3,∃ e : Equiv.Perm (Fin 22),∀ i j,G.Adj (e i) (e j) ↔ bit (rows k) i j=true := by
  intro rows bit loss best extreme size
  rcases eleven_alternative G sat size with ⟨c,hc⟩|covered
  · exfalso
    obtain ⟨B,decodeB,maxB⟩ := witness_maximal 0
    have attained : ∃ c,loss B c=best B := by
      simpa only [mem_image,mem_univ,true_and] using (min'_mem (univ.image (loss B)) (univ_nonempty.image _))
    obtain ⟨b,hb⟩ := attained
    have floor : 34 ≤ best B := by
      rw [←hb]
      have low := (witness_minimum 0).2 (Set.mem_range_self b)
      have dbl := twice_loss B b
      have lb : 17 ≤ ∑ i,∑ j,if i<j ∧ B.Adj i j ∧ b i=b j then (1:ℕ) else 0 := by
        simpa only [decodeB] using low
      change 34 ≤ ∑ i,∑ j,if B.Adj i j ∧ b i=b j then (1:ℕ) else 0
      omega
    have high : 34 ≤ loss G c :=
      (floor.trans (extreme B maxB.1)).trans (min'_le _ _ (mem_image_of_mem _ (mem_univ c)))
    change loss G c ≤ 32 at hc
    omega
  · exact covered

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Each of the three raw records has an explicit cut losing seventeen edges. -/
lemma eleven_cut (G : SimpleGraph (Fin 22)) (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G) :
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  (univ.image (fun i => G.neighborFinset i)).card=11 →
  ∃ c : Fin 22 → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤34 := by
  intro loss best extreme size
  let rows : Fin 3 → ℕ := ![0x941d3a2a26188520d00a806800525495294a56a52b01ff003fe003fe00,0x941d3a2a26188520d00a406800a5294a50952e4a9701ff003fe003fe00,0x941d3a2a2618814925429212a007c113511350a53c0d156529e01a2ac0]
  let bit (word : ℕ) (i j : Fin 22) :=
    let hi := max i.val j.val
    let pos := hi*(hi-1)/2+min i.val j.val
    decide (i≠j) && word.testBit (233-pos)
  obtain ⟨k,e,he⟩ := mckay_eleven_coverage G sat extreme size
  let masks : Fin 3 → ℕ := ![0x39801b,0x3e001b,0x3f85b]
  let col (k : Fin 3) (i : Fin 22) := (masks k).testBit i.val
  have counts : ∀ k : Fin 3,(∑ i : Fin 22,∑ j : Fin 22,if bit (rows k) i j=true ∧ col k i=col k j then (1:ℕ) else 0)≤34 := by decide +kernel
  let c (i : Fin 22) := col k (e.symm i)
  refine ⟨c,?_⟩
  let pay (i j : Fin 22) := if G.Adj i j ∧ c i=c j then (1:ℕ) else 0
  change ∀ i j,G.Adj (e i) (e j) ↔ bit (rows k) i j=true at he
  have trans (i j : Fin 22) : pay (e i) (e j)=(if bit (rows k) i j=true ∧ col k i=col k j then 1 else 0) := by
    simp only [pay,he,c,Equiv.symm_apply_apply]
  change (∑ i,∑ j,pay i j)≤34
  calc
    _ = ∑ i,∑ j,pay (e i) (e j) := by
      have row (i) : (∑ j,pay (e i) (e j))=∑ j,pay (e i) j := Equiv.sum_comp e (fun j => pay (e i) j)
      simp_rw [row]
      exact (Equiv.sum_comp e (fun i => ∑ j,pay i j)).symm
    _ ≤ 34 := by simpa only [trans] using counts k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- Inclusion in the same 338-entry table as the order-23 reduction. The
three entries retain their graph6 payloads and auxiliary cut data. -/
lemma mckay338_eleven_coverage (G : SimpleGraph (Fin 22)) (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G) :
  let records : List (ℕ × ℕ × Fin 22) := [
    (0x9c183202d4849510806181a28344041544ac2000e4a84c8a084ad020c0,0x24b9a6,1),
    (0x8c193a00c03a404b524a49d2203106c100e1000833a102e08aa8256100,0x2c591d,0),
    (0x941d2a0a26007624a50406894330400c5420e842a62231442c90a50448,0x1346a7,0),
    (0x941d3a2a261882160b212a68053020a4ca90704a8e2264c2547003e340,0x2868b5,1),
    (0x941d2a0a26007624a504068943a040016ea08834281489805c161a1808,0x1128dd,16),
    (0x141c3a22188a572029201d4c2004198206109204350c20b25830013290,0x268b9c,0),
    (0x141c3a22188a572029201d4c20041d820610924b020c203021a9013290,0x19a4b5,0),
    (0x9c183a02c4948d10095d20d2440169010d01482161124261a20c2b0160,0x291d4b,0),
    (0x100d322a2608482dd40e40216052552c00806a0348802ac5a10214a050,0x32b3c0,0),
    (0x141d3a0a2608482dd08e40085285802c3260444a50b2216281b0425220,0x3ca519,0),
    (0x941d380a2608482dd0819202e148080973400a858808d0c52130281a30,0x22abca,17),
    (0x9c181202d4949d104514704904a1231800248f4198806b425430182c88,0x1db458,2),
    (0x941d380a2608482dd0819202e016100f006c00842c4250ba017c281a90,0xbfa26,0),
    (0x941d2a0a26007624a50406d411a100150c485800f20d0a405862035300,0x331c1d,17),
    (0x941d2a0a26007624a50406c843504310801614a4108d0a4404b12152a0,0x2ade4a,4),
    (0x41c3a2a188a57202b0984780110c3102084920ac40c2841291a058710,0x9e5e4,12),
    (0x94193202c13a404ba49c2454208a0440390d02301ac520c90914a490a0,0x78d25,10),
    (0x94192a0a26007e24a50d08081c068e2c0a68014842101a640c8e1a1820,0xf1b4a,1),
    (0x941d2a0a26007624a50406d411a100150c4a1800f28d0a403170a50420,0x21f858,1),
    (0x941d2a0a26007624a5024614885061130f120ca51e0d0e6528f01a1cc0,0x3d0cb5,0),
    (0x141d3a0a2608482dd08e4000d35040429312005250f009402c53025bc0,0xab7e0,3),
    (0x141d3a0a2608482dd08e4000d35040429312000b82149420a1ae425390,0xfea4a,2),
    (0x140d3a2a2608482dd40e4008520b80a42aa084242b70098425240a1d00,0x34d495,3),
    (0x141d3a0a2608482dd08e400c12a42242800f100b86050e5092d0425288,0x28a5b9,2),
    (0x9c181202d4949d1045147049045600215840b4892650660c480c294060,0x2bc9a2,3),
    (0x941d2a0a26007624a504068943a040016c170588445402629130183840,0x25c1f,6),
    (0x94183a02c922404ba49d24550180c0402c8845148114924c4a0c012e60,0x2b0b6b,1),
    (0x94183a02e93a45400350492807540400b6a81002e4d241452508002d18,0xabe8a,1),
    (0x94183a02e93a45400350492807540400b6a8100a64a9284a4828092418,0x23496b,1),
    (0x941d3a0a26007a24d082150417402490a11304141a01a941a0589012e0,0x29a15b,0),
    (0x941d3a0a26007e20d081830949480c0d30a4295045058c8254e044c470,0x1e236b,1),
    (0x9c181202d4949d1045147049045600215840d5419822498d0818182c10,0x20eb27,17),
    (0x9c181202d4949d1045147049045600215840d5419822498d0818a4c040,0x3d0cda,4),
    (0x941d2a0a26007624a50406d411a100150c01e4342942c2203170528a00,0x8de5a,2),
    (0x941d2a0a26007624a50406d411a100150c01e4342942c220317042ca00,0x33243d,2),
    (0x941d2a0a26007624a50406d41000f085400d483051d482812878c481c0,0x342eb5,1),
    (0x9c183a02d4949910095920924500a5009740484411a242984d08095290,0x34954b,2),
    (0x9c183202d4801d10413a4cd21144434200682852810c0b80551c449160,0x3c154d,10),
    (0x9c183202d4801d10413a4cd2114443420068288a6095904084ba0551c0,0x1a8ba3,1),
    (0x9c181202d4949d104514704904a12318009c0434500491ca04d000d6e0,0xf3b09,2),
    (0x9c192202893a404ba41d2462802114a0171402212485a0901a881a4248,0x1a691c,0),
    (0x140d3a2a2608482dd40e4008525214095409680348cc00564421252050,0xc5ae6,1),
    (0x941d2a0a26007624a50406d411a10028649184062e02c3442ca0980448,0x3d0627,3),
    (0x941d2a0a26007624a5040689420782a0174084143090a92083b04462a0,0xdd42b,0),
    (0x941d3a2a2608582198142482c242a2a049082c204b1294000d071084d0,0x3cc85b,0),
    (0x141d3a0a2608482dd08e4008520694287380485250090a1a821105c0c8,0x298c1f,1),
    (0x94183a02e93a45400350492807540400b6603002ca292840b4280492e0,0x21aada,2),
    (0x941d2a0a26007624a50406d41000f0854048588980cc10503161528380,0x85b4a,15),
    (0x941d380a2608482dd0819252035020152409718900a909411a3444c500,0x1aa327,18),
    (0x9c181202d4949d104514704904560000df120252848816a44930a0cc00,0x127694,3),
    (0x9c181202d4949d104514704904560000df120252848816904d30a0cc00,0x3a4cda,1),
    (0x9c181202d4949d104514704904560000df1202528482698102c3a0cc00,0x2d145b,1),
    (0x9c183202d4801d10413a4cd21144434200602c3414611022b2080551b0,0x18fb18,11),
    (0x94193a02e93a4540020017a24d3012a0214160525001a1c9a0600485e0,0x3a14b5,1),
    (0x94193a02e93a4540020017a24d3012a021416052500181e0485ea80640,0x185695,1),
    (0x941d2a0a26007624a50406894330434202a4115044018ad007ac254380,0x7dea4,1),
    (0x941d2a0a26007624a50406894330434202a4115044018ad007ac215380,0x7dac4,5),
    (0x9c182202d4949d10451920e2805600215840cc54144844c00d70a0c840,0x2ceb22,1),
    (0x941d3a0a26007e24d00054101e0518240c2c098806148882428c02c8b0,0x19436b,3),
    (0x941d3a0a26007e20d081830949890aa0884846521602e2403598254e40,0x166727,1),
    (0x141d2a0a26007c24a50428cc1242ab120580c0c0a401a16858061a08e0,0x316aa6,1),
    (0x141d2a0a26007c24a50428cc1242ab120580c0c0a401a16850461a08e0,0x38c527,1),
    (0x941d2a0a26007624a5040681e040e00d406814a11342c28183a1a422c0,0x34a3e1,0),
    (0x9c183a02d48494108062b0803aa132900c9261088a690122b030097090,0x754da,18),
    (0x8c183a02d08495108061819c20a062c30308985612224d0a4c50050780,0x3e0e98,3),
    (0x94193a02c13a4540c48017a1295080402c6029148101a86a484c053160,0x131ed0,1),
    (0x941d2a0826007e24898d02548024351308807217081220998805a82180,0xb859d,1),
    (0x941d2a0826007e24098d025480243513088073885002e281a007005e08,0x291c5d,0),
    (0x941d380a2608482dd0819209c0a420131612855045102f2c0160034868,0x3885b9,2),
    (0x9c180a02d4949d00095d20d18089241c41184144120d108a0c0d0826e0,0x2819e7,3),
    (0x9c183a02d084951080650988680a302196900b488805851d2210095048,0x2e854b,1),
    (0x94193a02e93a45400355094d00485ea0334221501805a220172e4492b0,0x30b25b,5),
    (0x94193a02e93a4540035509001750049408019730110581204b13449260,0xe592f,0),
    (0x941d2a0a26007e24a50d08541014380d58170c3430e840c528a0a820c8,0x17841f,5),
    (0x941d280a26007e24a50428cc1242aa46004e001431222160838cc42160,0x1ca5ab,2),
    (0x941d2a0a26007624a5040681e000f310894a05500e10a861a0581a1880,0x3c552b,0),
    (0x941d2a0a26007624a5040681e000f310894a05500e10a861a058183a00,0x165e26,0),
    (0x141d3a0a2608482dd08e400c12a50005350b0840b64c08605a03e40280,0x32bc1d,2),
    (0x941d2a0a26007624a5040681e000f310882c5230744c0380385ac48160,0x391e58,2),
    (0x941d2a0a2608482dd082820260061b004e041834019028a001e285a018,0x1387a5,0),
    (0x941d380a2608482dd0819202e1480a42810b05a0242109c201ec0b09a0,0x38272b,2),
    (0x941d380a2608482dd0819202e1480a42810b058908120660a1bac01600,0x3716b4,7),
    (0x9c183202d4949d1045100cd20324102128ac10a1249282d4491c093300,0x1a5f18,0),
    (0x941d380a2608482dd0819202e148088172a08989010c909025965281c0,0x2e7a44,14),
    (0x9c182202d4949d10451920e28056028c034204826852a000856c00cba0,0x15d325,19),
    (0x84193a00c138404ba49d24542031408505484a71405208800a69010f20,0xef6d0,0),
    (0x941d3a0a26007e24c0025494142510005f1082341102e4401536121650,0x25c3a7,0),
    (0x941d3a0a26007a24d082150417402490a31208085a058871a05c5282a0,0x154bca,9),
    (0x141d3a0a2608482dd08e4000d389009129484807880c10d025d0282960,0x6b6b4,0),
    (0x941d3a0a06007e240359824220850c803a4202881880a8d25414282a50,0x358ad8,0),
    (0x941d380a2608482dd0819201e109404e00604c858892941205d8c01690,0x1a2b4b,0),
    (0x94191a02c13a404ba49d245420014c1c0661020612d2088420a55082b0,0x2a74e0,2),
    (0x941d3a0a26007e24c0025494142510005c60a2242c01e4421514c480a8,0x15153b,0),
    (0x941d2a0826007e24898d0254803501130848681708102e81038ac42160,0x6fe26,2),
    (0x941d3a2a261882160b221612a0899290600f8252620d11c5286a981740,0x7e05b,12),
    (0x941d380a2608482dd081925408a42312104689504202d18034aa244d40,0x1aaa27,6),
    (0x941d380a2608482dd081925408a42312104689504202a58a40540258e0,0x155aca,6),
    (0x941d380a2608482dd081925408a42312104689504202a58205c4034aa0,0x30c5ab,5),
    (0x941d380a2608482dd081925408a423121046880a965202a2818c034a90,0x9d6b4,6),
    (0x9c181a02d4949d1004da600c0402ad0888a4232103230132b082270220,0xc74d4,11),
    (0x94193800a9304540035980a84889289418660000c68cd004028c820038,0x21d6d8,10),
    (0x941d3a0a26007e24d0005414160518404c287002a62942103c88a420d0,0x17252f,0),
    (0x941d3a0a26007e24d0005414160518404c287002a602e4452842a420e0,0x119eb4,0),
    (0x941d2a0a26007624a50406c843a040918aa41030700160b0b1300385a0,0x2a5c5a,1),
    (0x140d3a2a2600482d940e402128125d02a01701280514152601161a14c0,0x2c87a6,1),
    (0x94193202c13a404ba49d0454208a000855042a041e4d20a2960aa49060,0x22b6d4,1),
    (0x9c181202d4949d104514704904a123480028a44e02506600836a254380,0x3e092b,17),
    (0x9c181202d4949d104514704904a123480028a44e02506600836a2542c0,0x24b459,4),
    (0x141d3a0a2608482dd08e400c12a42042902862078814149025a805c340,0x1aa5a9,0),
    (0x941d380a2608482dd0819202e1480a42804e04842d12a44a82240a1b80,0x19c85a,1),
    (0x941d380a2608482dd0819202e1480a42804e044a91541120a1b8c01660,0x299ad8,1),
    (0x8c192202c93a404ba01d24628089128404422a602605a4104aca292540,0x297d2c,0),
    (0x94183a02c908404ba49d2455002146a081092621c40283490a05a21130,0xe2d25,1),
    (0x94193a02e93a45400350492807500400b405953018292840b4284490e0,0x28b694,0),
    (0x9c183a02d48495108060b0803ba404126681134904281a12b029097120,0x296327,12),
    (0x9c183a02d48495108060b0803ba40412668112560504b8850306248a18,0x31ae94,0),
    (0x9c181202d4949d1045147049045603180040d609a65066029428c48108,0x1e00e7,3),
    (0x9c181202d4949d1045147049045603180040d609a65066029428449300,0x10eb2b,3),
    (0x941d3a2a261882160b212a480ca11060c00f88526222645a41c4254780,0x73a27,13),
    (0x940d3a2a2608480dd400a182d34822a080680c214a6a08042c184450e0,0x72a27,7),
    (0x94193a02c132404ba49d0454208054085408588941d240a9a4120968c0,0x1375a6,1),
    (0x94193a02e93a4540035980a8480968a40e680402e8a92840b430a48838,0xcd4b5,1),
    (0x9c182a02d4949d10095d20d18089269503122146020d10e0836e04d630,0x23a4d4,3),
    (0x9c181202d4949d10451a60042609a042324824892494a0543238093440,0x1a3f18,0),
    (0x940d2a0a26007624a504068d0b0304501491851201803c452803408ac0,0x1b61a5,0),
    (0x941d3a0a2608482dd080b0922350408162a040124502526521310383c0,0x3e5ca,18),
    (0x9c181a02d4949d1004da600c0402ad08880c8852110c066a481c509460,0xe4b27,0),
    (0x9c183a02d4949d10095c00026a441842504231890252206c20a80923c0,0x12abb4,18),
    (0x94183a02e93a45400350496806105a8804ac104906001470070e525110,0x1c305f,0),
    (0x94183a2a06085929c05038d21354028900602a07840294c5015a44c140,0x2d2c1b,0),
    (0x941d1a2a06085929c051a0e2020f108508014d408a42126982185280e0,0x7ac1b,4),
    (0x94193a02c03a400ba49d2454218882a040a055890082b0604a68120ba0,0x230727,3),
    (0x94152a0a26007624a104460d0e185342040d43520800e180468aac2050,0x6c727,1),
    (0x94193a2a261882160b2d200c184a2b002e9060038c8d10940cb003e0c0,0x28d323,2),
    (0x141d3a0a2608482dd08e0000d21438912817115040a840d64430425220,0x7c94b,0),
    (0x141d3a0a2608482dd08e0000d2143891281710a501012d0a8207444308,0x16da27,0),
    (0x141d3a0a2608482dd08e400c12078894a312093023140ca42528e40300,0x3c37e0,6),
    (0x9c183202d4849510806181a2838448a82a931020239584105518908218,0x239cda,1),
    (0x9c181202d4949d10451a60042609a0423024c324129580c44923522300,0x2e5325,0),
    (0x94192a00c138404ba49d2454203140141e0d055101280931828cd09080,0x3cf4e0,2),
    (0x941d3a0a26007a24d082150417402410b41708a04ad408552828054918,0x2b614b,6),
    (0x941d2a0a26007624a5040681e121081700a4444846541141a14a502ac0,0x2caad4,0),
    (0x94193a2a261882160b2d2002e3403491300f8430652940cc4086293418,0x27514b,0),
    (0x94183a2a06085929c05038d21354028900604a07842222a052985015a0,0x2959d8,0),
    (0x141d3a0a2608482dd08e40102c030c68466084858085860644112528a0,0x3a6b4a,14),
    (0x941d380a2608482dd0819202e1480a428024a4858229092a01660a1b80,0x276a27,16),
    (0x94193a02e92a4540017d205010892420381238128c4900fa4a0a0170c0,0x2c3527,1),
    (0x141d2a0a26007e24850428cc1242a980a02c43210302e14604a6a42440,0x31c9d8,1),
    (0x141d3a0a0608402dd08e40102c078a608e1380304c100cb42c09252808,0xd13e6,0),
    (0x9c181202d4949d10451a6004260aa0134104d04e0468418432282a08d0,0x25ed0b,3),
    (0x94182202c93a404ba49d2455008a0694004846105b20a5250928aa0118,0x1c8a5d,0),
    (0x94192a02c83a4540c48017e22152029403490088a20059e1a06a121b80,0x1fa5a,4),
    (0x941d2a0a26007a20d08035941d21229400150c14132003c08258129058,0x3463a3,0),
    (0x941d2a0a26007624a5040490388840681e061d504810a8803c12182858,0x258bc4,0),
    (0x941d3a2a06085928c051a0c01a0b1660c54a40341414942a424644c4b0,0xd2b23,9),
    (0x941c3a0a2608482dd080b0922350400e0c89613021222245213001a078,0x13252b,0),
    (0x941c3a0a2608482dd080b0922350400e0c89600344cc08544452521300,0x15585d,0),
    (0x141d3a0a2608482dd08e40012c5250421c1700524460087182640a18c0,0x28e5a9,0),
    (0x141d3a0a2608482dd08e40012c5250421c1700124c541120a1c4e010e0,0xeab4a,1),
    (0x141d3a0a2608482dd08e40012c5250421c1700304cf0085521142818c0,0x38e529,0),
    (0x141c3a2a188a5443231c4082c9c004a490158421930d03203950096500,0x3b192b,0),
    (0x41c3a2a188a5443231c4088634846e000144a56083908001c59508960,0x16542f,4),
    (0x9c183202d4949d104519208062826494082153a1010424c2a0a2a48050,0xe40e7,1),
    (0x94183a02e93a404003504b5406a4a6884020a7440882991a49045042a8,0x1562da,1),
    (0x941d2a0a26007e24a50d085410143895040d580b86141a103560528a90,0x1b852b,0),
    (0x141d3a0a2608482dd08e40102ca4200f10609850534251805c146010d0,0xe2bca,0),
    (0x941d380a2608482dd0819202e1480a4280a0a8270292a440a1b84254c0,0x57a54,0),
    (0x41c3a2a188a572029210dd800160d101a0186740100b91428a4844920,0x1d932b,2),
    (0x9c183202d4949d104519208062826494082127a101041a42a0a2d20250,0x1a44cb,2),
    (0x9c183202d4949d104519208062826494082127a100918122a0a20834b0,0x1d2e92,0),
    (0x941d2a0a26007624a50406c84350400c54150c10742231405c12d080e0,0x38f8d4,6),
    (0x941d2a0a26007624a50406c84350400c54150c10742231418384d080e0,0x2ab9d8,6),
    (0x941d2a0a26007624a5040681e000f091834089500e6840c183a00b14c0,0x13a1d5,5),
    (0x941d2a0a26007624a5040681e000f091834089500e6840c181a80b14c0,0x3e0ea4,5),
    (0x941d2a0a26007624a5040681e000f091834089500e2940c183a00b14c0,0x739d8,0),
    (0x94193a2a061882160b2d20128a03cb012a604434414d018a419242c248,0xe33a6,2),
    (0x9c181202d4949d10451a6000660aa1124024c8528163011108d61a2380,0x263b23,0),
    (0x941d2a0a26007624a50406c8435040854868500b0a21648c020e0a1a20,0x23a1ab,3),
    (0x941d2a0a26007624a50406c8435040854868500b0a21648c020e007a20,0x55e5a,3),
    (0x941d2a0a26007624a50406c8435040854868500b0a2025ac020e0a1a20,0x19b9d8,3),
    (0x941d3a2a26188520d00a806800525495294a56a52b01ff003fe003fe00,0x7fc4,4),
    (0x901d222a2608482d03c2922263a03b2400484a4851620620b033c90060,0x317c2d,2),
    (0x141d3a0a2608482dd08e40102ca42191014a08161900d3c2529484a320,0x11e5d9,4),
    (0x941d2a0a26007624a50406d410062d4226161040e1a2610980431a1850,0x3187a7,6),
    (0x941d2a0a26007624a50406d41042a212146851a0420943805c26025aa0,0x32a52b,1),
    (0x941d2a0a26007624a50406d41042a212146850a051094380b14205c260,0x12d72b,0),
    (0x941d3a0a2608482dd080b09223504081601704124529098a014684a490,0x26d85a,1),
    (0x141c3a2a188a572029201d4024a40c1608681212643201284496886190,0x3661e6,2),
    (0x8c193a02c03a4043524a49d2207081020c0c4270808055a0510b030720,0xdaae3,0),
    (0x941d3a0a26007e24d08183002748440e0881620b08a90090b1205001a8,0x17841b,19),
    (0x941d2a0a26007624a5040681e048c3408a0615500c102860b158183a40,0x1ad41b,18),
    (0x941d2a0a26007624a5040681e048c3408a0614502c058ac183a4528920,0x15a1e3,0),
    (0x41c3a2a188a5443231a4208677000251210a2e4211581201c56449190,0xd9723,1),
    (0x94181a02e93a45400359808298810f180041465600a30a01a42000a8b8,0xd8e98,2),
    (0x941d2a0a26007624a50406d41042a212140c593042890d4128704068c8,0x155ac2,1),
    (0x941d2a0a26007624a5040681e040e091802c52a112c2c28183a1980780,0x2e5e14,0),
    (0x94193a02e93a45400355090217500668094949a1102248c0171a0b4430,0x31992b,2),
    (0x941d3a2a00e0701c5285282941a0e341c341c0521fd23f0290fca47e00,0x2bf0d4,4),
    (0x941d3a2a00e0701c5285282941a0e341c341c0521fd23f0250fca47e00,0x7e35,4),
    (0x941d3a2a00e0701c5285282941a0e341c341c0521fd23f0250fca87e00,0x3f81ca,4),
    (0x941d3a2a00e0701c5285282941a0e341c341c0521fd43f0290fca87e00,0x3c074b,5),
    (0x941d2a0a26007624a50406c843504340804a15520802a1c03158007a60,0x38252f,1),
    (0x141c3a2a18801443252529a911a0419040ac813091284c20593200cbc0,0x38045f,0),
    (0x941d2a0a26007624a5040689420b8242102c5052250c1c8d0216406ac0,0x3039d8,0),
    (0x141d3a2a260859299810248293c0051210a482090a81a4c604a21a1188,0x3824b5,0),
    (0x140d3a2a2608482dd40e4008520b800968a4a0242ad410ce01300a1d00,0x23c82f,1),
    (0x140d3a2a2608482dd40e4008520b800968a4a0c8842a40612156425240,0x7a85b,4),
    (0x140d3a2a2608482dd40e4008520b800968a4a0c884140d812156425240,0x4fad4,16),
    (0x941d2a0a0608482dd08a8101e2085a0605094200554c00ba540210a448,0x6a7a5,0),
    (0x141c3a2a18801443252529a911a0419040ac045640621029860800cbb0,0x1d994a,14),
    (0x141c3a2a188a5443211c400d0489100658a49430981500ce400a01c618,0x2f196a,0),
    (0x140d3a2a2608482dd40e4008520b800968a428a4228c12ce0121a420a0,0x2ac85b,4),
    (0x941d2a0a26007624a50446484210742c510b212041d082a25422038520,0x1c39d8,1),
    (0x941d3a0a2608482dd080b0922285808150170004b0500aad082a092b80,0x323a46,10),
    (0x94193a02c112404ba49d245420805483821046021d207039a412520a80,0x1b74a2,2),
    (0x941d2a0a26007624a50406d41000f00c586815a1032065285850254060,0x171e14,3),
    (0x941d2a0a26007624a50406d41000f00c586815a10302a1385850291420,0x2b852b,1),
    (0x941d2a0a26007624a5040681e1210801e710881628d4034183a0254108,0x1323e5,1),
    (0x941d2a0a26007624a50406903988410b20854430704c03603872291580,0x26616b,0),
    (0x94193a2a261882160b2d204d0148300f84a4d0526800f38241e844ca60,0xf582f,3),
    (0x941d380a2608482dd081925203a022128009360786290942818a192240,0x38b3e4,2),
    (0x9c182202d4949d10451920e28056030c02422541900819d2846c04d580,0x7ee18,1),
    (0x9c181202d4949d104514704904a12020d828a4508e1380c908c1a4c0c0,0x7116f,1),
    (0x941d2a0a26007624a50406c843a04020e89188859012a0c0b154980470,0x20ded4,6),
    (0x140d3a2a2608482dd40e40085285800d286851c0241094a281b01825a0,0x2a4a27,5),
    (0x141d3a0a2608482dd08e400852858028682c304a524c08103c41644250,0x243bd8,15),
    (0x941d380a2608482dd081925203a02212800b14270404856a8106204da0,0x5fad4,1),
    (0x141c3a2a188a5443231c4082c8a406a08461180b8220047039412a0620,0xd694e,0),
    (0x8c183a02d08495108061819c20a060142ec303844c224d003055a4c500,0x2e90d4,2),
    (0x9c181202d4949d104514704905a100134860d0460384a98a0cc0284d00,0x3c4d2a,1),
    (0x9c181202d4949d104514704904a12020b49c05419802a9408364d080c0,0x36b2b,2),
    (0x9c181202d4949d104514704904a12020b49c0409a5041b2a0cc0284700,0x6f315,0),
    (0x941d2a0a26007e24850d020166122480a7120234212944820296254430,0xe44b5,0),
    (0x941d3a2a06085929c051a081c407110b43404d504712946a4278c05710,0x1e627,3),
    (0x941d3a2a26188520d00a406800a5294a50952e4a9701ff003fe003fe00,0x1dfa4,4),
    (0x94193202c03a404ba49d2454208a81140a9100005ecd00c20a58521248,0x1e52ca,4),
    (0x94193202c03a404ba49d2454208a81140a9100012bcd204410a5082dc0,0x2652da,2),
    (0x94193202c03a404ba49d2454208a81140a91002123a18529a408082dc0,0x1674a2,2),
    (0x941d2a0a26007624a50406d41000f00c581709a003a94181a144a50500,0xba0b5,4),
    (0x941d2a0a26007624a50406d41000f00c58170806a4294181a144d081a0,0x286ae4,0),
    (0x941d2a0a26007624a5040681e1210aa0189184162881a8c28330502a30,0x1c552b,0),
    (0x941d3a0a2608482dd0884a54113023120148584a52940e444c31034f80,0x13b6d4,6),
    (0x941d3a0a2608482dd080b0922203450b002864888a4c08c90a26a424c0,0x35d858,2),
    (0x941d3a0a2608482dd080b0922203450b002864888a4c08c2128390a260,0x31e85b,16),
    (0x94181a02d0949d1004da606904126e610108260925284a003289a84070,0x1ec335,2),
    (0x941d2a0a26007624a5040681e048c2608b4205500c02c240b150007870,0x21a9d9,1),
    (0x941d380a2608482dd0819202e1480a128340488582100f50b09c244c40,0x147c35,3),
    (0x941d380a2608482dd0819202e1480a128340488582100f50b09c521380,0x3e05b5,2),
    (0x140d3a2a2608482d940e40012a0359802b804404b8149501a1181480f0,0x1f452b,1),
    (0x941d2a0a26007624a5040681e040e3108a16143074d211029148980700,0x3b1e4a,6),
    (0x941d2a0a26007624a5040681e040e3108a16143074cc03829148528908,0x25a1b5,6),
    (0x141d3a0a2608482dd08e4000d321400f1094a040b6012aa9812c128460,0xf485b,1),
    (0x941d380a2608482dd0819201e12143101894a01433120789812444c428,0x2b095b,2),
    (0x941d380a2608482dd0819201e12143101894a004b3100f89812442c018,0xe452b,2),
    (0x9c183202d4949d10451920e84054168320a518826b12a30c4814a4c020,0x316cd4,11),
    (0x941d380a26007e24d00054141e0518440d0a1348410d88125484982140,0xbbc35,1),
    (0x941d380a2608482dd0819202e016108172a088a42082629a017005a0a8,0x17a3a2,0),
    (0x941d3a2a261882160b25284c08344340200f8a526912a3c44cb2a41d40,0x6f227,2),
    (0x941d3a2a04001929c050b429115084162468a148482048b0852ad02480,0x3874b5,5),
    (0x941d380a2608482dd0819202e109406c050b10403d210b8c48482428d0,0xf05ab,0),
    (0x94193a00e93a454003504b60063104a41084153110e204c1a4254251a0,0x30b4b5,10),
    (0x141d3a0a2608482dd08e4000d3504312009128143501e28521300924c8,0x13bad0,2),
    (0x9c181202d4949d104514704905a10020b49c0410ae2049625428a0cc00,0x3cb458,3),
    (0x9c181202d4949d104514704905a10020b49c0410ac82694a0cc0503048,0x20ebb4,2),
    (0x141c3a2a188a5443211c40886284149444ac08308962043882a8528880,0x38a694,15),
    (0x9c182202d4949d10451920e280560000de4224508cd064400d701a2a00,0x22eb24,1),
    (0x941d2a0a26007624a5040689420780605740850b0810293c422842c880,0x5d627,4),
    (0x9c181202d4949d10451a6004260aa140c89c0901138d14840945d20300,0x3b1325,2),
    (0x41c3a2a188a5443231c4088624a46e000e811c80400b074089c984900,0x27a9c2,11),
    (0x140d3a2a2608482dd40e4008535040150c06b0a902012d11a148212828,0x32ca27,17),
    (0x9c183202d4949d1045192004a8804d120a812610591047005513920130,0xc8ba7,1),
    (0x9c181202d4949d10451a6021900aa04258a12210ac0c0782a098d08160,0x1f04e3,0),
    (0x9c181202d4949d10451a6021900aa04258a12210ac0514c180f0d08160,0x7945b,0),
    (0x94193202e93a454002504b6806821aa0044244148604b120528e4344c0,0x38b11d,0),
    (0x941d2a0a26007624a50406c843a0400b24918830705482421530038560,0x285e5a,1),
    (0x941d2a0a26007624a5040681e1210b108aa0181076058a40351c446150,0x2528dd,3),
    (0x94193a02c03a4540017a48a92b508111429100014785826509119a0880,0x3b94a,5),
    (0x94193a02c03a4540017a48a92b508111429100014785826509118a0828,0x162ada,3),
    (0x141c3a2a188a572029201d42240b804a6024c90881a906928272e005c0,0x2c4f90,3),
    (0x9c183202d4949d104519209202126403482129a104209262a08ad201c0,0x3d54b,2),
    (0x9c181202d4949d1045147049045600a11840d4892650660c600c254240,0x126bb4,3),
    (0x9c181202d4949d1045147049045600a11840d4892650660c600c9208a0,0x16331d,4),
    (0x94193a02c028404ba49d2454218880029e428088218185a2940c986030,0x6d6d8,2),
    (0x941d2a0a26007624a50406d411a100150c286448c240c230317042ca00,0x663e3,3),
    (0x941d2a0a26007624a5040681e040e310882c530b0a0c1d152890980700,0x2d52b,2),
    (0x94193a2a261882160b2d200c1948300f84951803ca120e444ca0293408,0x27582b,0),
    (0x901d220a26007e24a50d02058a85912c00911383008025518382291510,0x32534a,0),
    (0x941d2a0a26007624a504068943a0434202a088342802e0b291380259c0,0x344727,5),
    (0x941d2a0a26007624a504068943a0434202a08834280025d05c160b1580,0x3c442f,2),
    (0x941d3a2a261882160b212a148a88980f80951052624c08e9811cd00ae0,0x238c9d,5),
    (0x941d3a0a26007a24d08215041740264048681448518584c4485844c250,0x331cd4,0),
    (0x94193a02e93a4540035980a8480a6a82266804524405a145250a449470,0x30d4b5,5),
    (0x941d3a0a2608482dd080b092220346a08280542144a909405c0c0259a0,0x2a27a4,0),
    (0x941d380a2608482dd08192520321428052a0800b81a9091205d00b0b80,0x3dad8,17),
    (0x941d380a2608482dd0819201e10940604c6c0440ba21624a4225244cc0,0x2e4c1d,0),
    (0x9c183202c4149d10451d2002aa509b090060c28a808248ca08a40b4018,0x2e514d,18),
    (0x941d3a2a2618814925429212a007c113511350a53c0d156529e01a2ac0,0x3f80b5,0),
    (0x941d380a2608482dd0819201e1880c09649482403c684039812444c408,0x1505ab,2),
    (0x9c181202c0949d10451470490412a6833143405204d300a5221a182c10,0x187b1c,9),
    (0x94181202c93a404ba49d2455008a049c000297348220a5250928a61040,0x31f690,4),
    (0x941d3a0a26007e20d081830949480d0b10246607a26810342c44254e10,0x8bbe2,2),
    (0x9c183202c4149d10451d2002aa509b09010d000923d045252211182ac0,0x392ba4,2),
    (0x941d2a0a26007e24a50c420c1c85908550a454343829446c482ea50330,0xfc427,9),
    (0x941d3a0a2608482dd080b0922203440e08170014349224c90a43d015c0,0x3516b4,0),
    (0x941d2a0a26007624a504068943a04020eaa410058390a98446241a1808,0x2b072b,0),
    (0x94193a2a261882160b2d204d014830249417188582520c52934244ca88,0x3a805b,3),
    (0x941d2a0a26007624a5040681e040e3400f10882512c2c28183a1980700,0x3523a5,16),
    (0x41c3a2a188a5443231c408c224a26e0000712a1121582172104a42260,0x749e6,16),
    (0x94183202c93a404ba41d2455008a044226a802882520a522424900ad60,0x16f780,0),
    (0x94193a2a261882160b2d20520c07c4688a60445268149a02544c44c8f0,0x1e534a,8),
    (0x941d3a0a2608482dd080b09222070612910154a425140cc98224d01500,0x359ad4,2),
    (0x94181a2a06085929c051a0e2220f12a8001492204713841128a4c25060,0x1eaa03,0),
    (0x9c181202d4949d10451a6004260aa142150c885412284a1d2030180d40,0x254cea,16),
    (0x9c181202d4949d104514704904508d124860d04601e8409a0cc000d620,0x3b42f4,4),
    (0x941d3a0a26006e24c0003c141e095042a09520343052025c005e520350,0x18dad8,4),
    (0x941d3a0a26007e24d0818300264a040e0a9088a003840ce244c80b1228,0x1c4cb5,0),
    (0x101c3a2a188a5443292441ad000709904760044608806558062aa42110,0xae6a5,3),
    (0x9c181202d4949d104514704904560040b71202806614a12a0cc200d700,0x394ce2,3),
    (0x941d2a0a26007e24a50d0854100b84855060e406ac52101c480e528a90,0xb43e3,4),
    (0x101c3a2a188a5443292441ad00070990464123d002422580592610c8a0,0x1d3348,13),
    (0x9c183202d4849510806181a2824a1025c142604415604298203c087300,0x23a167,0),
    (0x9c181202d4949d10451a6000672410423102545281e30141a284093380,0x13cab4,1),
    (0x9c181202d4949d10451a60006724104231025452818d112c6022413380,0x13ceb4,2),
    (0x94193a02e93a454002504b280750040434290aa1216806203452252860,0x29aa5a,0),
    (0x94193a02e93a454002504b280750040434290aa1216806203452052960,0x6b2db,0),
    (0x941d380a2608482dd0819252032142805094a0143608d14254904243c0,0xeaa27,1),
    (0x41c3a2a188a5443231a4208667401104c0712524402e08c4096886880,0x5b32b,3),
    (0x141d2a0a26007c24a50d02216442a980c191001438a94489803c0906d0,0xf60b5,0),
    (0x941d2a0a26007624a5040681e040e3400c6814859042c28c4224183a10,0x191e5a,16),
    (0x941d2a0a26007624a5040681e040e3400c6814859042829c4224183a10,0xb5e26,16),
    (0x941d3a0a06007e240359825220481b0304003b504088055d08140b1150,0xa8ed5,1),
    (0x941d2a0a26007624a5040681e040e3400c2c530b0a0c1d152890a42248,0x116cb5,4),
    (0x941d2a0a26007624a5040689420b80a44b1083500a01e03502991a1940,0x7934a,14),
    (0x941d3a0a2608482dd0884a54113022428148584a52a2618281c9034f80,0x32852b,6),
    (0x941d380a2608482dd0819252032142805113024a92216140a1b41a1260,0x1e2c1d,7),
    (0x941d380a2608482dd0819252032142805113024a5002a4c0a1b442c2a0,0xe694b,3),
    (0x141c3a2a188a5443231c4082c9c00548086114540c1290610c93096580,0x136cd4,0),
    (0x141c3a2a188a5443231c4082c9c00548086114524902649a420c059180,0x3e484f,3)]
  let bit (word : ℕ) (i j : Fin 22) :=
    let hi := max i.val j.val
    let pos := hi*(hi-1)/2+min i.val j.val
    decide (i≠j) && word.testBit (233-pos)
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  (univ.image (fun i => G.neighborFinset i)).card=11 →
  ∃ r∈records,∃ e : Equiv.Perm (Fin 22),∀ i j,G.Adj (e i) (e j) ↔ bit r.1 i j=true := by
  intro records bit loss best extreme size
  let rows : Fin 3 → ℕ := ![0x941d3a2a26188520d00a806800525495294a56a52b01ff003fe003fe00,0x941d3a2a26188520d00a406800a5294a50952e4a9701ff003fe003fe00,0x941d3a2a2618814925429212a007c113511350a53c0d156529e01a2ac0]
  let entry : Fin 3 → ℕ × ℕ × Fin 22 := ![(0x941d3a2a26188520d00a806800525495294a56a52b01ff003fe003fe00,0x7fc4,4),(0x941d3a2a26188520d00a406800a5294a50952e4a9701ff003fe003fe00,0x1dfa4,4),(0x941d3a2a2618814925429212a007c113511350a53c0d156529e01a2ac0,0x3f80b5,0)]
  have present : ∀ k,entry k∈records ∧ (entry k).1=rows k := by decide +kernel
  obtain ⟨k,e,he⟩ := mckay_eleven_coverage G sat extreme size
  exact ⟨entry k,(present k).1,e,fun i j => (he i j).trans (by rw [(present k).2])⟩

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1.H2 := by
  intro ten large G sat loss best extreme size outside
  by_cases h : (univ.image (fun i => G.neighborFinset i)).card=11
  · exact eleven_cut G sat extreme h
  by_cases small : (univ.image (fun i => G.neighborFinset i)).card=10
  · exact ten G sat extreme small outside
  · exact large G sat extreme (by omega) outside

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1_H2_R1
