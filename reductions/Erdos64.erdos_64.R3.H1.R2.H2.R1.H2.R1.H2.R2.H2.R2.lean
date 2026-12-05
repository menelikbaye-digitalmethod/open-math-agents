import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Degree-constrained factors in the balanced case of Erdős 64

A spanning cycle is a connected spanning two-factor. We characterize bipartite
factors with arbitrary prescribed degrees from Hall's theorem (the classical
Ore–Ryser theorem). For sets of required and forbidden edges, each cut must
have room for both the forbidden outgoing edges and the required incoming
edges. Equality in the ordinary cut gives exact tests for individually
usable and omittable edges. These tests apply to an arbitrary finite
bipartite incidence relation, allowing empty parts and zero demands.

For the balanced 32-by-32 coloring of the auxiliary graph, take the union C
of all spanning two-factors. Every spanning cycle survives in C, so deleting
any vertex of C must preserve connectivity if a 64-cycle exists. Any
component of a two-factor of order 32 or 64 already supplies the desired
cycle. If alternate edges of the marked hexagon lie in three distinct components,
each edge can independently be kept or replaced by its complementary arc.
A component of order twelve would give a forbidden 16-cycle. Under the
small-cycle exclusions, the exchange produces a 32-cycle exactly when
there is a component of order 28, a pair (6,24) or (10,20), or three
components of orders (6,6,20), among these three marked components. The residuals describe precisely the graphs still needing a 32-cycle.
A feasible degree prescription alone does not imply a Hamiltonian cycle.

For the classical degree criterion see Amin Bahmanian, J. Combin. Des. 34
(2026), DOI 10.1002/jcd.22008. For the Erdős–Gyárfás conjecture see
Ducoffe and Dumitru, arXiv:2609.28594.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H2_R2

namespace Factors
open Finset
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Count the two directed boundary rectangles of a finite incidence relation. -/
theorem rectangleBalance (E : Finset (A × B)) (X : Finset A) (Y : Finset B) :
    (E.filter (fun e => e.1 ∈ X)).card + (E.filter (fun e => e.2 ∈ Y ∧ e.1 ∉ X)).card =
    (E.filter (fun e => e.2 ∈ Y)).card + (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card := by
  have left := (E.filter (fun e => e.1 ∈ X)).card_filter_add_card_filter_not (fun e => e.2 ∈ Y)
  have right := (E.filter (fun e => e.2 ∈ Y)).card_filter_add_card_filter_not (fun e => e.1 ∈ X)
  simp only [filter_filter] at left right
  have mid : E.filter (fun e => e.2 ∈ Y ∧ e.1 ∈ X) = E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
    ext e
    simp only [mem_filter]
    tauto
  rw [mid] at right
  omega

/-- A factor with prescribed left and right degrees satisfies all cut inequalities.
At equality, all available outgoing edges are used and all incoming edges are absent. -/
theorem cutOfFactor {E F : Finset (A × B)} (sub : F ⊆ E) {f : A → ℕ} {g : B → ℕ}
    (rows : ∀ a, (F.filter (fun e => e.1 = a)).card = f a)
    (cols : ∀ b, (F.filter (fun e => e.2 = b)).card = g b) (X : Finset A) (Y : Finset B) :
    let out := fun S : Finset (A × B) => S.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)
    (∑ a ∈ X, f a) ≤ (∑ b ∈ Y, g b) + (out E).card ∧
    ((∑ a ∈ X, f a) = (∑ b ∈ Y, g b) + (out E).card →
      out E ⊆ F ∧ ∀ e ∈ F, e.2 ∈ Y → e.1 ∈ X) := by
  dsimp only
  have bal := rectangleBalance F X Y
  have a := sum_card_fiberwise_eq_card_filter F X Prod.fst
  have b := sum_card_fiberwise_eq_card_filter F Y Prod.snd
  simp only [rows] at a
  simp only [cols] at b
  have ss : F.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y) ⊆ E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y) :=
    filter_subset_filter _ sub
  have le := card_le_card ss
  constructor
  · omega
  intro tight
  have eq := eq_of_subset_of_card_le ss (by omega)
  have empty : F.filter (fun e => e.2 ∈ Y ∧ e.1 ∉ X) = ∅ := card_eq_zero.mp (by omega)
  refine ⟨eq ▸ filter_subset _ _, ?_⟩
  intro e he hy
  by_contra hx
  have h : e ∈ F.filter (fun e => e.2 ∈ Y ∧ e.1 ∉ X) := mem_filter.mpr ⟨he,hy,hx⟩
  rw [empty] at h
  exact notMem_empty _ h

/-- Distinct slots attached to one vertex give exactly its prescribed fiber. -/
private theorem slotFiber {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    (n : I → ℕ) (assign : (Σ i, Fin (n i)) → W) (inj : Function.Injective assign)
    (tag : W → I) (fit : ∀ z, tag (assign z) = z.1) (i : I) :
    ((univ.image assign).filter (fun w => tag w = i)).card = n i := by
  classical
  let one (j : Fin (n i)) := assign ⟨i,j⟩
  have eq : (univ.image assign).filter (fun w => tag w = i) = univ.image one := by
    ext w
    constructor
    · intro h
      obtain ⟨⟨k,j⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
      have ki : k = i := (fit ⟨k,j⟩).symm.trans (mem_filter.mp h).2
      subst k
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i,j⟩,mem_univ _,rfl⟩,fit ⟨i,j⟩⟩
  have oi : Function.Injective one := by
    intro j k h
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using inj h
  rw [eq,card_image_of_injective _ oi,card_univ,Fintype.card_fin]

/-- Allocate the real left slots and unused right slots to different edges.
The cut inequalities are precisely the Hall inequalities for this auxiliary matching. -/
private theorem allocateSlots [Fintype A] [Fintype B] (E : Finset (A × B))
    (f : A → ℕ) (g : B → ℕ) (total : ∑ a, f a = ∑ b, g b)
    (cuts : ∀ (X : Finset A) (Y : Finset B),
      (∑ a ∈ X, f a) ≤ (∑ b ∈ Y, g b) + (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card) :
    let gap := fun b : B => (E.filter (fun e => e.2 = b)).card - g b
    (∀ b, g b ≤ (E.filter (fun e => e.2 = b)).card) ∧
    ∃ pick : ((Σ a, Fin (f a)) ⊕ (Σ b, Fin (gap b))) → A × B,
      Function.Injective pick ∧ (∀ i, pick i ∈ E) ∧
      (∀ i, (pick (.inl i)).1 = i.1) ∧ (∀ j, (pick (.inr j)).2 = j.1) := by
  classical
  let deg (b : B) := (E.filter (fun e => e.2 = b)).card
  let gap (b : B) := deg b - g b
  have cap (b : B) : g b ≤ deg b := by
    have h := cuts univ (univ.erase b)
    have sum := sum_erase_add univ g (mem_univ b)
    have eq : E.filter (fun e => e.1 ∈ (univ : Finset A) ∧ e.2 ∉ univ.erase b) =
        E.filter (fun e => e.2 = b) := by ext e; simp
    rw [eq,total] at h
    dsimp only [deg]
    omega
  refine ⟨cap, ?_⟩
  let avail : ((Σ a, Fin (f a)) ⊕ (Σ b, Fin (gap b))) → Finset (A × B)
    | .inl i => E.filter (fun e => e.1 = i.1)
    | .inr j => E.filter (fun e => e.2 = j.1)
  have hall (T : Finset ((Σ a, Fin (f a)) ⊕ (Σ b, Fin (gap b)))) : T.card ≤ (T.biUnion avail).card := by
    let X := T.toLeft.image Sigma.fst
    let Y := T.toRight.image Sigma.fst
    have capacity : T.card ≤ (∑ a ∈ X, f a) + (∑ b ∈ Y, gap b) := by
      let L := X.sigma (fun a => (univ : Finset (Fin (f a))))
      let R := Y.sigma (fun b => (univ : Finset (Fin (gap b))))
      have sub : T ⊆ L.disjSum R := by
        intro i hi
        cases i with
        | inl i => exact inl_mem_disjSum.mpr (mem_sigma.mpr ⟨mem_image_of_mem _ (mem_toLeft.mpr hi),mem_univ _⟩)
        | inr j => exact inr_mem_disjSum.mpr (mem_sigma.mpr ⟨mem_image_of_mem _ (mem_toRight.mpr hi),mem_univ _⟩)
      simpa only [card_disjSum,L,R,card_sigma,card_univ,Fintype.card_fin] using card_le_card sub
    let left := E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)
    let right := E.filter (fun e => e.2 ∈ Y)
    have split : Disjoint left right := by
      apply disjoint_left.mpr
      intro e h k
      exact (mem_filter.mp h).2.2 (mem_filter.mp k).2
    have cover : left ∪ right ⊆ T.biUnion avail := by
      intro e he
      rcases mem_union.mp he with l | r
      · obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_filter.mp l).2.1
        exact mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp hi,mem_filter.mpr ⟨(mem_filter.mp l).1,eq.symm⟩⟩
      · obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_filter.mp r).2
        exact mem_biUnion.mpr ⟨.inr j,mem_toRight.mp hj,mem_filter.mpr ⟨(mem_filter.mp r).1,eq.symm⟩⟩
    have availLe := card_le_card cover
    rw [card_union_of_disjoint split] at availLe
    have rightCount : (∑ b ∈ Y, g b) + (∑ b ∈ Y, gap b) = right.card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ b ∈ Y, deg b := sum_congr rfl (fun b _ => by dsimp only [gap]; have := cap b; omega)
        _ = _ := sum_card_fiberwise_eq_card_filter E Y Prod.snd
    have needed : (∑ a ∈ X, f a) ≤ (∑ b ∈ Y, g b) + left.card := cuts X Y
    omega
  obtain ⟨pick,inj,hit⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hall
  refine ⟨pick,inj,?_,fun i => (mem_filter.mp (hit (.inl i))).2,fun j => (mem_filter.mp (hit (.inr j))).2⟩
  rintro (i | j)
  · exact (mem_filter.mp (hit (.inl i))).1
  · exact (mem_filter.mp (hit (.inr j))).1
/-- Bipartite prescribed-degree factors, with capacity one on every available edge.
The two sets in the cut test may be arbitrary, including empty or full sets. -/
theorem prescribedDegreesIff [Fintype A] [Fintype B] (E : Finset (A × B)) (f : A → ℕ) (g : B → ℕ) :
    (∃ F ⊆ E, (∀ a, (F.filter (fun e => e.1 = a)).card = f a) ∧
      ∀ b, (F.filter (fun e => e.2 = b)).card = g b) ↔
    (∑ a, f a) = (∑ b, g b) ∧ ∀ (X : Finset A) (Y : Finset B),
      (∑ a ∈ X, f a) ≤ (∑ b ∈ Y, g b) + (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card := by
  classical
  constructor
  · rintro ⟨F,sub,rows,cols⟩
    have ra := sum_card_fiberwise_eq_card_filter F univ Prod.fst
    have rb := sum_card_fiberwise_eq_card_filter F univ Prod.snd
    simp only [rows,cols,mem_univ] at ra rb
    exact ⟨ra.trans rb.symm,fun X Y => (cutOfFactor sub rows cols X Y).1⟩
  rintro ⟨total,cuts⟩
  let deg (b : B) := (E.filter (fun e => e.2 = b)).card
  let gap (b : B) := deg b - g b
  obtain ⟨cap,pick,inj,sub,fitL,fitR⟩ := allocateSlots E f g total cuts
  let left := fun i : (Σ a, Fin (f a)) => pick (.inl i)
  let right := fun j : (Σ b, Fin (gap b)) => pick (.inr j)
  let F := univ.image left
  let D := univ.image right
  have li : Function.Injective left := inj.comp Sum.inl_injective
  have ri : Function.Injective right := inj.comp Sum.inr_injective
  have fs : F ⊆ E := by rintro e he; obtain ⟨i,_,rfl⟩ := mem_image.mp he; exact sub (.inl i)
  have ds : D ⊆ E := by rintro e he; obtain ⟨j,_,rfl⟩ := mem_image.mp he; exact sub (.inr j)
  have sep : Disjoint F D := by
    apply disjoint_left.mpr
    intro e he hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,eq⟩ := mem_image.mp hd
    cases inj eq
  have sumGap : (∑ b, g b) + (∑ b, gap b) = E.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ b, deg b := sum_congr rfl (fun b _ => by have h : g b ≤ deg b := cap b; dsimp only [gap]; omega)
      _ = _ := by simpa [deg] using sum_card_fiberwise_eq_card_filter E univ Prod.snd
  have fc : F.card = ∑ a, f a := by simp [F,card_image_of_injective _ li]
  have dc : D.card = ∑ b, gap b := by simp [D,card_image_of_injective _ ri]
  have all : F ∪ D = E := eq_of_subset_of_card_le (union_subset fs ds)
    (by rw [card_union_of_disjoint sep,fc,dc,total,sumGap])
  refine ⟨F,fs,slotFiber f left li Prod.fst fitL,?_⟩
  intro b
  have partition : E.filter (fun e => e.2 = b) =
      F.filter (fun e => e.2 = b) ∪ D.filter (fun e => e.2 = b) := by rw [← all,filter_union]
  have apart := sep.mono (filter_subset (fun e : A × B => e.2 = b) F) (filter_subset (fun e : A × B => e.2 = b) D)
  have unused := slotFiber gap right ri Prod.snd fitR b
  change (D.filter (fun e => e.2 = b)).card = deg b - g b at unused
  have size : deg b = (F.filter (fun e => e.2 = b)).card + (D.filter (fun e => e.2 = b)).card := by
    dsimp only [deg]
    rw [partition,card_union_of_disjoint apart]
  have h : g b ≤ deg b := cap b
  omega

/-- Minimize the rectangular cut over its right vertex set. Each right vertex
contributes its prescribed degree or the number of edges from X, whichever is smaller. -/
theorem oreRyser [Fintype A] [Fintype B] (E : Finset (A × B)) (f : A → ℕ) (g : B → ℕ) :
    (∃ F ⊆ E, (∀ a, (F.filter (fun e => e.1 = a)).card = f a) ∧
      ∀ b, (F.filter (fun e => e.2 = b)).card = g b) ↔
    (∑ a, f a) = (∑ b, g b) ∧ ∀ X : Finset A,
      (∑ a ∈ X, f a) ≤ ∑ b, min (g b) ((E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card) := by
  classical
  rw [prescribedDegreesIff]
  apply and_congr_right
  intro _
  have split (X : Finset A) (Y : Finset B) :
      (∑ b ∈ Y, g b) + (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card =
      ∑ b, if b ∈ Y then g b else (E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card := by
    let left := E.filter (fun e => e.1 ∈ X)
    have count := sum_card_fiberwise_eq_card_filter left (univ \ Y) Prod.snd
    simp only [left,filter_filter,mem_sdiff,mem_univ,true_and] at count
    rw [← count]
    rw [← sum_add_sum_compl Y (fun b => if b ∈ Y then g b else (E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card)]
    congr 1
    · exact sum_congr rfl (fun b hb => (if_pos hb).symm)
    · apply sum_congr (by ext b; simp)
      intro b hb
      exact (if_neg (mem_sdiff.mp hb).2).symm
  constructor
  · intro cuts X
    let Y := univ.filter (fun b => g b ≤ (E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card)
    have h := cuts X Y
    rw [split X Y] at h
    convert h using 1
    apply sum_congr rfl
    intro b _
    simp only [Y,mem_filter,mem_univ,true_and]
    rw [min_def]
  · intro bound X Y
    rw [split X Y]
    apply (bound X).trans
    apply sum_le_sum
    intro b _
    split_ifs
    · exact min_le_left ..
    · exact min_le_right ..

end Factors

namespace Factors
open Finset
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

private theorem filterUnionCard {I : Type*} [DecidableEq I] {P Q : Finset I} (dis : Disjoint P Q)
    (r : I → Prop) [DecidablePred r] :
    ((P ∪ Q).filter r).card = (P.filter r).card + (Q.filter r).card := by
  rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]

private theorem filterDiffCard {I : Type*} [DecidableEq I] {P Q : Finset I} (sub : Q ⊆ P)
    (r : I → Prop) [DecidablePred r] :
    ((P \ Q).filter r).card + (Q.filter r).card = (P.filter r).card := by
  rw [← filterUnionCard disjoint_sdiff_self_left,sdiff_union_of_subset sub]

/-- Prescribing some edges and excluding others consumes exactly the slack of
the cuts they cross, with opposite orientations for the two requirements. -/
theorem pinnedCutsIff [Fintype A] [Fintype B] {E R D : Finset (A × B)}
    (rs : R ⊆ E) (ds : D ⊆ E) (dis : Disjoint R D) (f : A → ℕ) (g : B → ℕ) :
    let row := fun a : A => (R.filter (fun e => e.1 = a)).card
    let col := fun b : B => (R.filter (fun e => e.2 = b)).card
    (∃ F ⊆ E, R ⊆ F ∧ Disjoint F D ∧
      (∀ a, (F.filter (fun e => e.1 = a)).card = f a) ∧
      ∀ b, (F.filter (fun e => e.2 = b)).card = g b) ↔
    (∀ a, row a ≤ f a) ∧ (∀ b, col b ≤ g b) ∧
    (∑ a, f a) = (∑ b, g b) ∧ ∀ (X : Finset A) (Y : Finset B),
      (∑ a ∈ X, f a) + (D.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card +
          (R.filter (fun e => e.2 ∈ Y ∧ e.1 ∉ X)).card ≤
        (∑ b ∈ Y, g b) + (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card := by
  classical
  let row (a : A) := (R.filter (fun e => e.1 = a)).card
  let col (b : B) := (R.filter (fun e => e.2 = b)).card
  let M := E \ (R ∪ D)
  let l (a : A) := f a - row a
  let r (b : B) := g b - col b
  have bridge (lc : ∀ a, row a ≤ f a) (rc : ∀ b, col b ≤ g b) :
      ((∑ a, l a) = (∑ b, r b) ∧ ∀ (X : Finset A) (Y : Finset B),
        (∑ a ∈ X, l a) ≤ (∑ b ∈ Y, r b) + (M.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card) ↔
      ((∑ a, f a) = (∑ b, g b) ∧ ∀ (X : Finset A) (Y : Finset B),
        (∑ a ∈ X, f a) + (D.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card +
          (R.filter (fun e => e.2 ∈ Y ∧ e.1 ∉ X)).card ≤
          (∑ b ∈ Y, g b) + (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card) := by
    have rowSum (X : Finset A) : (∑ a ∈ X, l a) + (R.filter (fun e => e.1 ∈ X)).card = ∑ a ∈ X, f a := by
      rw [← sum_card_fiberwise_eq_card_filter R X Prod.fst, ← sum_add_distrib]
      exact sum_congr rfl (fun a _ => Nat.sub_add_cancel (lc a))
    have colSum (Y : Finset B) : (∑ b ∈ Y, r b) + (R.filter (fun e => e.2 ∈ Y)).card = ∑ b ∈ Y, g b := by
      rw [← sum_card_fiberwise_eq_card_filter R Y Prod.snd, ← sum_add_distrib]
      exact sum_congr rfl (fun b _ => Nat.sub_add_cancel (rc b))
    have allL : (∑ a, l a) + R.card = ∑ a, f a := by simpa using rowSum univ
    have allR : (∑ b, r b) + R.card = ∑ b, g b := by simpa using colSum univ
    apply and_congr
    · omega
    apply forall_congr'
    intro X
    apply forall_congr'
    intro Y
    have a := rowSum X
    have b := colSum Y
    have balance := rectangleBalance R X Y
    let outgoing (e : A × B) := e.1 ∈ X ∧ e.2 ∉ Y
    have parts : (M.filter outgoing).card + (R.filter outgoing).card + (D.filter outgoing).card =
        (E.filter outgoing).card := by
      have h := filterDiffCard (union_subset rs ds) outgoing
      rw [filterUnionCard dis] at h
      simpa only [M,add_assoc] using h
    dsimp only [outgoing] at parts
    omega
  constructor
  · rintro ⟨F,sub,contains,excludes,fr,fc⟩
    have lc (a : A) : row a ≤ f a := (card_le_card (filter_subset_filter _ contains)).trans_eq (fr a)
    have rc (b : B) : col b ≤ g b := (card_le_card (filter_subset_filter _ contains)).trans_eq (fc b)
    refine ⟨lc,rc,(bridge lc rc).mp ((prescribedDegreesIff M l r).mp ?_)⟩
    refine ⟨F \ R,?_,?_,?_⟩
    · intro e he
      obtain ⟨he,hr⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨sub he,fun h => (mem_union.mp h).elim hr (disjoint_left.mp excludes he)⟩
    · intro a
      have n := filterDiffCard contains (fun e : A × B => e.1 = a)
      rw [fr] at n
      change _ = f a - (R.filter (fun e => e.1 = a)).card
      omega
    · intro b
      have n := filterDiffCard contains (fun e : A × B => e.2 = b)
      rw [fc] at n
      change _ = g b - (R.filter (fun e => e.2 = b)).card
      omega
  · rintro ⟨lc,rc,total,cuts⟩
    obtain ⟨F,sub,fr,fc⟩ := (prescribedDegreesIff M l r).mpr ((bridge lc rc).mpr ⟨total,cuts⟩)
    have away (e : A × B) (h : e ∈ F) : e ∉ R ∪ D := (mem_sdiff.mp (sub h)).2
    have dr : Disjoint F R := disjoint_left.mpr (fun e h hr => away e h (mem_union_left _ hr))
    have dd : Disjoint F D := disjoint_left.mpr (fun e h hd => away e h (mem_union_right _ hd))
    refine ⟨F ∪ R,union_subset (fun _ h => (mem_sdiff.mp (sub h)).1) rs,subset_union_right,disjoint_union_left.mpr ⟨dd,dis⟩,?_,?_⟩
    · intro a
      rw [filterUnionCard dr,fr]
      exact Nat.sub_add_cancel (lc a)
    · intro b
      rw [filterUnionCard dr,fc]
      exact Nat.sub_add_cancel (rc b)

end Factors

namespace Factors
open Finset
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {E : Finset (A × B)} {f : A → ℕ} {g : B → ℕ}

/-- An available edge belongs to some feasible factor exactly when no tight
cut forbids it. This also handles zero vertex demands. -/
theorem usableEdgeIff (feasible : ∃ F ⊆ E, (∀ a, (F.filter (fun e => e.1 = a)).card = f a) ∧
    ∀ b, (F.filter (fun e => e.2 = b)).card = g b) {e : A × B} (he : e ∈ E) :
    (∃ F ⊆ E, (∀ a, (F.filter (fun z => z.1 = a)).card = f a) ∧
      (∀ b, (F.filter (fun z => z.2 = b)).card = g b) ∧ e ∈ F) ↔
    ∀ (X : Finset A) (Y : Finset B),
      (∑ a ∈ X, f a) = (∑ b ∈ Y, g b) + (E.filter (fun z => z.1 ∈ X ∧ z.2 ∉ Y)).card →
      e.2 ∈ Y → e.1 ∈ X := by
  classical
  obtain ⟨total,cuts⟩ := (prescribedDegreesIff E f g).mp feasible
  have pin := pinnedCutsIff (R := {e}) (D := ∅) (singleton_subset_iff.mpr he) (empty_subset E)
    (disjoint_empty_right _) f g
  constructor
  · rintro ⟨F,sub,rows,cols,use⟩ X Y eq hy
    exact (cutOfFactor sub rows cols X Y).2 eq |>.2 e use hy
  intro safe
  have posL : 0 < f e.1 := by
    by_contra! zero
    have erase := sum_erase_add univ f (mem_univ e.1)
    have h := safe (univ.erase e.1) univ (by simp; omega) (mem_univ _)
    simp at h
  have posR : 0 < g e.2 := by
    by_contra! zero
    have h := safe ∅ {e.2} (by simp; omega) (mem_singleton_self _)
    simp at h
  have lc (a : A) : (({e} : Finset (A × B)).filter (fun z => z.1 = a)).card ≤ f a := by
    by_cases h : e.1 = a
    · subst a; simpa [filter_singleton] using (Nat.succ_le_of_lt posL)
    · simp [filter_singleton,h]
  have rc (b : B) : (({e} : Finset (A × B)).filter (fun z => z.2 = b)).card ≤ g b := by
    by_cases h : e.2 = b
    · subst b; simpa [filter_singleton] using (Nat.succ_le_of_lt posR)
    · simp [filter_singleton,h]
  obtain ⟨F,sub,yes,_,rows,cols⟩ := pin.mpr ⟨lc,rc,total,by
    intro X Y
    have le := cuts X Y
    by_cases hit : e.2 ∈ Y ∧ e.1 ∉ X
    · have ne : (∑ a ∈ X, f a) ≠ (∑ b ∈ Y, g b) + (E.filter (fun z => z.1 ∈ X ∧ z.2 ∉ Y)).card :=
        fun eq => hit.2 (safe X Y eq hit.1)
      simp [filter_singleton,hit]
      omega
    · simpa [filter_singleton,hit] using le⟩
  exact ⟨F,sub,rows,cols,yes (mem_singleton_self _)⟩

/-- Dually an available edge can be omitted exactly when no tight cut forces it. -/
theorem omittableEdgeIff (feasible : ∃ F ⊆ E, (∀ a, (F.filter (fun e => e.1 = a)).card = f a) ∧
    ∀ b, (F.filter (fun e => e.2 = b)).card = g b) {e : A × B} (he : e ∈ E) :
    (∃ F ⊆ E, (∀ a, (F.filter (fun z => z.1 = a)).card = f a) ∧
      (∀ b, (F.filter (fun z => z.2 = b)).card = g b) ∧ e ∉ F) ↔
    ∀ (X : Finset A) (Y : Finset B),
      (∑ a ∈ X, f a) = (∑ b ∈ Y, g b) + (E.filter (fun z => z.1 ∈ X ∧ z.2 ∉ Y)).card →
      e.1 ∈ X → e.2 ∈ Y := by
  classical
  obtain ⟨total,cuts⟩ := (prescribedDegreesIff E f g).mp feasible
  have pin := pinnedCutsIff (R := ∅) (D := {e}) (empty_subset E) (singleton_subset_iff.mpr he)
    (disjoint_empty_left _) f g
  constructor
  · rintro ⟨F,sub,rows,cols,skip⟩ X Y eq hx
    by_contra hy
    exact skip ((cutOfFactor sub rows cols X Y).2 eq |>.1 (mem_filter.mpr ⟨he,hx,hy⟩))
  intro safe
  obtain ⟨F,sub,_,avoid,rows,cols⟩ := pin.mpr ⟨by simp,by simp,total,by
    intro X Y
    have le := cuts X Y
    by_cases hit : e.1 ∈ X ∧ e.2 ∉ Y
    · have ne : (∑ a ∈ X, f a) ≠ (∑ b ∈ Y, g b) + (E.filter (fun z => z.1 ∈ X ∧ z.2 ∉ Y)).card :=
        fun eq => hit.2 (safe X Y eq hit.1)
      simp [filter_singleton,hit]
      omega
    · simpa [filter_singleton,hit] using le⟩
  exact ⟨F,sub,rows,cols,fun h => disjoint_left.mp avoid h (mem_singleton_self _)⟩

end Factors

namespace Factors
open Finset SimpleGraph
open scoped Classical

/-- Row fibers can be counted on the right vertex set. -/
theorem rowCount {V : Type*} [Fintype V] (F : Finset (V × V)) (a : V) :
    (F.filter (fun e => e.1 = a)).card = (univ.filter (fun b => (a,b) ∈ F)).card := by
  classical
  let T := univ.filter (fun b => (a,b) ∈ F)
  have eq : F.filter (fun e => e.1 = a) = T.image (Prod.mk a) := by
    ext e
    rcases e with ⟨x,y⟩
    simp [T]
    grind
  rw [eq, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

/-- Column fibers can be counted on the left vertex set. -/
theorem colCount {V : Type*} [Fintype V] (F : Finset (V × V)) (b : V) :
    (F.filter (fun e => e.2 = b)).card = (univ.filter (fun a => (a,b) ∈ F)).card := by
  classical
  let T := univ.filter (fun a => (a,b) ∈ F)
  have eq : F.filter (fun e => e.2 = b) = T.image (fun a => (a,b)) := by
    ext e
    rcases e with ⟨x,y⟩
    simp [T]
    grind
  rw [eq, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

private theorem incidenceDegrees {V : Type*} [Fintype V] (c : V → Bool)
    (H : SimpleGraph V) (F : Finset (V × V))
    (color : ∀ {a b}, H.Adj a b → c a ≠ c b)
    (repr : ∀ a b, (a,b) ∈ F ↔ c a = false ∧ c b = true ∧ H.Adj a b) :
    (∀ a, (F.filter (fun e => e.1 = a)).card = if c a = false then H.degree a else 0) ∧
      ∀ b, (F.filter (fun e => e.2 = b)).card = if c b = true then H.degree b else 0 := by
  classical
  constructor
  · intro a
    rw [rowCount]
    cases ca : c a
    · simp only [if_true]
      apply congrArg Finset.card
      ext b
      simp only [mem_filter,mem_univ,true_and,repr,ca,mem_neighborFinset]
      exact ⟨And.right,fun h => ⟨by have ne := color h; cases cb : c b <;> simp_all,h⟩⟩
    · simp [repr,ca]
  · intro b
    rw [colCount]
    cases cb : c b
    · simp [repr,cb]
    · simp only [if_true]
      apply congrArg Finset.card
      ext a
      simp only [mem_filter,mem_univ,true_and,repr,cb,mem_neighborFinset]
      exact ⟨fun h => h.2.symm,fun h => ⟨by have ne := color h; cases ca : c a <;> simp_all,h.symm⟩⟩

/-- Oriented edge sets of a bipartite graph represent its spanning factors.
The equivalence also preserves any required and forbidden oriented edges. -/
theorem graphFactorWithPins {V : Type*} [Fintype V] (G : SimpleGraph V) (c : G.Coloring Bool)
    (d : V → ℕ) (R D : Finset (V × V)) :
    let E := (univ : Finset (V × V)).filter (fun e => c e.1 = false ∧ c e.2 = true ∧ G.Adj e.1 e.2)
    let l := fun a : V => if c a = false then d a else 0
    let r := fun b : V => if c b = true then d b else 0
    (∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, H.degree v = d v) ∧
      (∀ e ∈ R, c e.1 = false ∧ c e.2 = true ∧ H.Adj e.1 e.2) ∧
      ∀ e ∈ D, ¬ (c e.1 = false ∧ c e.2 = true ∧ H.Adj e.1 e.2)) ↔
    ∃ F ⊆ E, R ⊆ F ∧ Disjoint F D ∧ (∀ a, (F.filter (fun e => e.1 = a)).card = l a) ∧
      ∀ b, (F.filter (fun e => e.2 = b)).card = r b := by
  classical
  dsimp only
  constructor
  · rintro ⟨H,le,deg,required,excluded⟩
    let F := (univ : Finset (V × V)).filter (fun e => c e.1 = false ∧ c e.2 = true ∧ H.Adj e.1 e.2)
    have rep (a b : V) : (a,b) ∈ F ↔ c a = false ∧ c b = true ∧ H.Adj a b := by simp [F]
    have counts := incidenceDegrees c H F (fun h => c.valid (le h)) rep
    refine ⟨F,?_,fun e he => (rep e.1 e.2).mpr (required e he),?_,?_,?_⟩
    · intro e he
      obtain ⟨ca,cb,h⟩ := (rep e.1 e.2).mp he
      exact mem_filter.mpr ⟨mem_univ _,ca,cb,le h⟩
    · exact disjoint_left.mpr (fun e he hd => excluded e hd ((rep e.1 e.2).mp he))
    · intro a; simpa only [deg] using counts.1 a
    · intro b; simpa only [deg] using counts.2 b
  · rintro ⟨F,sub,required,excluded,fr,fc⟩
    let H := SimpleGraph.fromRel (fun a b => (a,b) ∈ F)
    have orient {a b : V} (e : (a,b) ∈ F) : c a = false ∧ c b = true ∧ G.Adj a b :=
      (mem_filter.mp (sub e)).2
    have le : H ≤ G := by
      intro a b h
      rcases h.2 with e | e
      · exact (orient e).2.2
      · exact (orient e).2.2.symm
    have rep (a b : V) : (a,b) ∈ F ↔ c a = false ∧ c b = true ∧ H.Adj a b := by
      constructor
      · intro h
        obtain ⟨ca,cb,ab⟩ := orient h
        exact ⟨ca,cb,ab.ne,Or.inl h⟩
      · rintro ⟨ca,cb,_,h | h⟩
        · exact h
        · have h' := (orient h).1; simp_all
    have counts := incidenceDegrees c H F (fun h => c.valid (le h)) rep
    refine ⟨H,le,?_,fun e he => (rep e.1 e.2).mp (required he),
      fun e hd h => disjoint_left.mp excluded ((rep e.1 e.2).mpr h) hd⟩
    intro v
    cases h : c v
    · simpa only [h,if_true] using (counts.1 v).symm.trans (fr v)
    · simpa only [h,if_true] using (counts.2 v).symm.trans (fc v)

end Factors

namespace Factors
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Ore's one-sided test for a spanning factor of a two-colored simple graph
with an arbitrary vertex-dependent degree prescription. -/
theorem graphOreRyser (G : SimpleGraph V) (c : G.Coloring Bool) (d : V → ℕ) :
    let E := (univ : Finset (V × V)).filter (fun e => c e.1 = false ∧ c e.2 = true ∧ G.Adj e.1 e.2)
    let l := fun a : V => if c a = false then d a else 0
    let r := fun b : V => if c b = true then d b else 0
    (∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, H.degree v = d v) ↔
    (∑ a, l a) = (∑ b, r b) ∧ ∀ X : Finset V,
      (∑ a ∈ X, l a) ≤ ∑ b, min (r b) ((E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card) := by
  classical
  dsimp only
  rw [← oreRyser]
  simpa using graphFactorWithPins G c d ∅ ∅

/-- For equal color classes, a spanning d-factor exists precisely when every
subset of one color has sufficient degree capacity in the other. -/
private theorem regularFactorClassical (G : SimpleGraph V) (c : G.Coloring Bool) (d : ℕ)
    (balanced : (univ.filter (fun a => c a = false)).card = (univ.filter (fun b => c b = true)).card) :
    (∃ H : SimpleGraph V, H ≤ G ∧ H.IsRegularOfDegree d) ↔
    ∀ X : Finset V, (∀ a ∈ X, c a = false) →
      d * X.card ≤ ∑ b ∈ univ.filter (fun b => c b = true), min d ((X.filter (fun a => G.Adj a b)).card) := by
  classical
  let E := (univ : Finset (V × V)).filter (fun e => c e.1 = false ∧ c e.2 = true ∧ G.Adj e.1 e.2)
  let L := fun a : V => if c a = false then d else 0
  let R := fun b : V => if c b = true then d else 0
  let A (X : Finset V) := X.filter (fun a => c a = false)
  have ls (X : Finset V) : (∑ a ∈ X, L a) = d * (A X).card := by
    dsimp only [L,A]
    rw [← sum_filter]
    simp [Nat.mul_comm]
  have rs : (∑ b, R b) = d * (univ.filter (fun b => c b = true)).card := by
    dsimp only [R]
    rw [← sum_filter]
    simp [Nat.mul_comm]
  have both : (∑ a, L a) = ∑ b, R b := (ls univ).trans ((congrArg (d * ·) balanced).trans rs.symm)
  have nbs (X : Finset V) (b : V) (cb : c b = true) :
      (E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card = ((A X).filter (fun a => G.Adj a b)).card := by
    have h := colCount (E.filter (fun e => e.1 ∈ X)) b
    rw [filter_filter] at h
    rw [h]
    apply congrArg Finset.card
    ext a
    simp [A,E,cb,and_left_comm,and_comm]
  have rhs (X : Finset V) :
      (∑ b, min (R b) ((E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card)) =
      ∑ b ∈ univ.filter (fun b => c b = true), min d (((A X).filter (fun a => G.Adj a b)).card) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    by_cases cb : c b = true
    · simp [R,cb,nbs X b cb]
    · simp [R,cb]
  have base := graphOreRyser G c (fun _ => d)
  change (∃ H : SimpleGraph V, H ≤ G ∧ H.IsRegularOfDegree d) ↔
    (∑ a, L a) = (∑ b, R b) ∧ ∀ X : Finset V, (∑ a ∈ X,L a) ≤
      ∑ b, min (R b) ((E.filter (fun e => e.1 ∈ X ∧ e.2 = b)).card) at base
  rw [base]
  constructor
  · rintro ⟨_,bound⟩ X mono
    have h := bound X
    rw [ls,rhs] at h
    have eq : A X = X := filter_true_of_mem mono
    rwa [eq] at h
  · intro h
    refine ⟨both,fun X => ?_⟩
    rw [ls,rhs]
    exact h (A X) (fun _ ha => (mem_filter.mp ha).2)

/-- For equal color classes, a spanning d-factor exists precisely when every
subset of one color has sufficient degree capacity in the other. -/
theorem regularFactorTest (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (d : ℕ)
    (balanced : (univ.filter (fun a => c a = false)).card = (univ.filter (fun b => c b = true)).card) :
    (∃ H : SimpleGraph V, H ≤ G ∧ H.IsRegularOfDegree d) ↔
    ∀ X : Finset V, (∀ a ∈ X, c a = false) →
      d * X.card ≤ ∑ b ∈ univ.filter (fun b => c b = true), min d ((X.filter (fun a => G.Adj a b)).card) := by
  classical
  convert! regularFactorClassical G c d balanced using 12

/-- A cut-only test for membership of an edge in the union of the d-factors.
Orient the queried edge from the false class to the true class. -/
theorem supportedEdgeTest (G : SimpleGraph V) (c : G.Coloring Bool) (d : ℕ)
    (feasible : ∃ H : SimpleGraph V, H ≤ G ∧ H.IsRegularOfDegree d)
    {a b : V} (ca : c a = false) (ab : G.Adj a b) :
    let E := (univ : Finset (V × V)).filter (fun e => c e.1 = false ∧ c e.2 = true ∧ G.Adj e.1 e.2)
    let l := fun x : V => if c x = false then d else 0
    let r := fun y : V => if c y = true then d else 0
    let C := sSup {H : SimpleGraph V | H ≤ G ∧ H.IsRegularOfDegree d}
    C.Adj a b ↔ ∀ (X Y : Finset V),
      (∑ x ∈ X, l x) = (∑ y ∈ Y, r y) + (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ Y)).card →
      b ∈ Y → a ∈ X := by
  classical
  let E := (univ : Finset (V × V)).filter (fun e => c e.1 = false ∧ c e.2 = true ∧ G.Adj e.1 e.2)
  let l := fun x : V => if c x = false then d else 0
  let r := fun y : V => if c y = true then d else 0
  have cb : c b = true := by have ne := c.valid ab; cases h : c b <;> simp_all
  have he : (a,b) ∈ E := mem_filter.mpr ⟨mem_univ _,ca,cb,ab⟩
  have existsF : ∃ F ⊆ E, (∀ x, (F.filter (fun e => e.1 = x)).card = l x) ∧
      ∀ y, (F.filter (fun e => e.2 = y)).card = r y := by
    have h := graphFactorWithPins G c (fun _ => d) ∅ ∅
    simpa [E,l,r] using h.mp (by simpa [IsRegularOfDegree] using feasible)
  dsimp only
  rw [← usableEdgeIff existsF he,sSup_adj]
  have h := graphFactorWithPins G c (fun _ => d) {(a,b)} ∅
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨H,⟨le,reg⟩,edge⟩
    obtain ⟨F,sub,pin,_,rows,cols⟩ := h.mp ⟨H,le,reg,by simpa [ca,cb] using edge,by simp⟩
    exact ⟨F,sub,rows,cols,pin (mem_singleton_self _)⟩
  · rintro ⟨F,sub,rows,cols,use⟩
    obtain ⟨H,le,reg,pin,_⟩ := h.mpr ⟨F,sub,singleton_subset_iff.mpr use,disjoint_empty_right _,rows,cols⟩
    exact ⟨H,⟨le,reg⟩,(pin (a,b) (mem_singleton_self _)).2.2⟩

end Factors

namespace Factors
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- The edges of a spanning cycle themselves constitute a connected two-factor. -/
theorem spanningFactor {n : ℕ} (large : 2 < n) (order : Fintype.card V = n) (span : cycleGraph n ⊑ G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsRegularOfDegree 2 ∧ H.Connected ∧ cycleGraph n ⊑ H := by
  classical
  obtain ⟨p⟩ := span
  let e : Fin n ≃ V := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨p.injective,by simpa only [Fintype.card_fin] using order.symm⟩)
  let H := (cycleGraph n).map e
  let iso : cycleGraph n ≃g H := Iso.map e (cycleGraph n)
  have le : H ≤ G := by
    intro x y h
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    exact p.toHom.map_adj (iso.map_rel_iff.mp h)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n from large)
  have reg : (cycleGraph (3+k)).IsRegularOfDegree 2 := by
    rw [Nat.add_comm]
    exact fun _ => cycleGraph_degree_three_le
  have conn : (cycleGraph (3+k)).Connected := by rw [Nat.add_comm]; exact cycleGraph_connected
  refine ⟨H,le,?_,iso.connected_iff.mp conn,⟨iso.toCopy⟩⟩
  intro v
  obtain ⟨i,hi⟩ := iso.toEquiv.surjective v
  change iso i = v at hi
  rw [← hi]
  convert! (iso.degree_eq i).trans (reg i) using 2

/-- Every component of a spanning two-factor provides a cycle of exactly
its order, even when the ambient graph is disconnected. -/
theorem componentCycleAndOrder (le : H ≤ G) (reg : H.IsRegularOfDegree 2) (W : H.ConnectedComponent) :
    3 ≤ W.supp.ncard ∧ cycleGraph W.supp.ncard ⊑ G := by
  classical
  obtain ⟨v,hv⟩ := W.nonempty_supp
  have ncard (x : V) : (H.neighborSet x).ncard = 2 := by
    rw [← H.coe_neighborFinset x,Set.ncard_coe_finset,H.card_neighborFinset_eq_degree,reg x]
  have cycles : H.IsCycles := fun {x} _ => ncard x
  obtain ⟨p,hp,supp⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv
    (Set.nonempty_of_ncard_ne_zero (by rw [ncard]; decide))
  have eq : W.supp = (↑p.support.tail.toFinset : Set V) := by
    ext x
    rw [← supp,Walk.mem_verts_toSubgraph,mem_coe,List.mem_toFinset]
    constructor
    · intro hx
      rw [← p.cons_tail_support,List.mem_cons] at hx
      exact hx.elim (fun eq => eq ▸ p.end_mem_tail_support hp.not_nil) id
    · intro hx
      rw [← p.cons_tail_support]
      exact List.mem_cons_of_mem _ hx
  have order : W.supp.ncard = p.length := by
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup hp.support_nodup,List.length_tail,p.length_support]
    omega
  have cyc : cycleGraph W.supp.ncard ⊑ H := (cycleGraph_isContained_iff
    (by rw [order]; exact hp.three_le_length)).mpr ⟨v,p,hp,order.symm⟩
  exact ⟨by rw [order]; exact hp.three_le_length,cyc.mono_right le⟩

/-- Keeping only edges used by some two-factor preserves every spanning cycle.
If it exists, the union of these edges must be connected. -/
theorem spanningInSupport {n : ℕ} (large : 2 < n) (order : Fintype.card V = n) :
    let C := sSup {H : SimpleGraph V | H ≤ G ∧ H.IsRegularOfDegree 2}
    (cycleGraph n ⊑ G ↔ cycleGraph n ⊑ C) ∧ (cycleGraph n ⊑ G → C.Connected) := by
  classical
  let C := sSup {H : SimpleGraph V | H ≤ G ∧ H.IsRegularOfDegree 2}
  have down : C ≤ G := sSup_le (fun _ h => h.1)
  have lift (h : cycleGraph n ⊑ G) : cycleGraph n ⊑ C ∧ C.Connected := by
    obtain ⟨H,le,reg,conn,cyc⟩ := spanningFactor large order h
    have into : H ≤ C := le_sSup (show H ∈ {H : SimpleGraph V | H ≤ G ∧ H.IsRegularOfDegree 2} from ⟨le,reg⟩)
    exact ⟨cyc.mono_right into,conn.mono into⟩
  exact ⟨⟨fun h => (lift h).1,fun h => h.mono_right down⟩,fun h => (lift h).2⟩

/-- A simple path with as many vertices as the graph connects every pair. -/
theorem connectedOfCoveringPath {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (length : p.length + 1 = Fintype.card V) : G.Connected := by
  classical
  have eq : p.support.toFinset = univ := eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hp.support_nodup,p.length_support,length])
  have cover (x : V) : x ∈ p.support := List.mem_toFinset.mp (eq ▸ mem_univ x)
  exact G.connected_iff_exists_forall_reachable.mpr ⟨u, fun y => (p.takeUntil y (cover y)).reachable⟩

end Factors

namespace Factors
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G H : SimpleGraph V}

/-- Three disjoint paths can be joined cyclically by three connector edges.
There is no bipartiteness assumption and the paths may have length zero. -/
theorem threePathCycle {a b c d e f : V} (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) (pq : p.support.Disjoint q.support)
    (pr : p.support.Disjoint r.support) (qr : q.support.Disjoint r.support)
    (bc : G.Adj b c) (de : G.Adj d e) (fa : G.Adj f a) :
    cycleGraph (p.length+q.length+r.length+3) ⊑ G := by
  let t := p.append (.cons bc (q.append (.cons de r)))
  have sup : t.support = p.support ++ (q.support ++ r.support) := by
    simp [t,Walk.support_append,Walk.support_cons]
  have path : t.IsPath := by
    rw [Walk.isPath_def,sup]
    exact List.nodup_append'.mpr ⟨hp.support_nodup,List.nodup_append'.mpr
      ⟨hq.support_nodup,hr.support_nodup,qr⟩,by simpa using And.intro pq pr⟩
  let w := t.cons fa
  have len : w.length = p.length+q.length+r.length+3 := by
    simp only [w,t,Walk.length_cons,Walk.length_append]
    omega
  have cyc : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [w] using path,by omega⟩
  exact (cycleGraph_isContained_iff (by omega)).mpr ⟨f,w,cyc,len⟩

/-- The complementary arc of any designated edge in a two-factor visits
each vertex of its component exactly once. -/
theorem componentDetour [Fintype V] (le : H ≤ G) (reg : H.IsRegularOfDegree 2) {a b : V}
    (ab : H.Adj a b) : ∃ p : G.Walk a b, p.IsPath ∧
      (∀ x, x ∈ p.support ↔ x ∈ (H.connectedComponentMk a).supp) ∧
      p.length+1 = (H.connectedComponentMk a).supp.ncard := by
  classical
  have degree (v : V) : (H.neighborSet v).ncard = 2 := by
    rw [← H.coe_neighborFinset v,Set.ncard_coe_finset,H.card_neighborFinset_eq_degree,reg v]
  have cycles : H.IsCycles := fun {v} _ => degree v
  obtain ⟨u,avoid⟩ := reachable_deleteEdges_iff_exists_walk.mp (cycles.reachable_deleteEdges ab)
  let q : H.Walk a b := u.toPath
  let w := q.cons ab.symm
  have cyc : w.IsCycle := by
    apply Path.cons_isCycle
    rw [Sym2.eq_swap]
    intro h
    exact avoid (Walk.edges_toPath_subset_edges u h)
  obtain ⟨W,same⟩ := w.toSubgraph_connected.exists_verts_eq_connectedComponentSupp (by
    intro x hx y xy
    have eq : w.toSubgraph.neighborSet x = H.neighborSet x :=
      Set.eq_of_subset_of_ncard_le (w.toSubgraph.neighborSet_subset x) (by
        rw [degree,cyc.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp hx)])
    exact (show y ∈ w.toSubgraph.neighborSet x from eq ▸ xy))
  have vert (x : V) : x ∈ w.toSubgraph.verts ↔ x ∈ q.support := by
    rw [Walk.mem_verts_toSubgraph]
    simp only [w,Walk.support_cons,List.mem_cons]
    exact ⟨fun z => z.elim (fun e => e ▸ q.end_mem_support) id,Or.inr⟩
  have ident : H.connectedComponentMk a = W :=
    (W.mem_supp_iff a).mp (same ▸ (vert a).mpr q.start_mem_support)
  have sup (x : V) : x ∈ q.support ↔ x ∈ (H.connectedComponentMk a).supp := by
    rw [ident,← same]; exact (vert x).symm
  have eq : (H.connectedComponentMk a).supp = (↑q.support.toFinset : Set V) := by
    ext x
    simpa using (sup x).symm
  have len : q.length+1 = (H.connectedComponentMk a).supp.ncard := by
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup u.toPath.property.support_nodup,q.length_support]
  exact ⟨q.mapLe le,u.toPath.property.mapLe le,by simpa only [Walk.support_mapLe_eq_support] using sup,
    (by simpa only [Walk.length_mapLe] using len)⟩

end Factors

namespace Factors
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- Use either the given edge itself or the complementary arc through its component. -/
private theorem chooseArc (le : H ≤ G) (reg : H.IsRegularOfDegree 2) {a b : V} (ab : H.Adj a b)
    (long : Bool) : ∃ p : G.Walk a b, p.IsPath ∧
      (∀ x ∈ p.support, x ∈ (H.connectedComponentMk a).supp) ∧
      p.length+1 = (if long then (H.connectedComponentMk a).supp.ncard else 2) := by
  cases long
  · refine ⟨(le ab).toWalk,(le ab).isPath_toWalk,?_,rfl⟩
    intro x hx
    rcases (show x = a ∨ x = b by simpa [Adj.toWalk] using hx) with rfl | rfl
    · exact ConnectedComponent.sound (Reachable.refl _)
    · exact ConnectedComponent.sound ab.reachable.symm
  · obtain ⟨p,hp,hv,len⟩ := componentDetour le reg ab
    exact ⟨p,hp,fun x hx => (hv x).mp hx,len⟩

/-- A hexagon with alternate edges in three different components of a
spanning two-factor supplies all eight sums of component orders or twos. The
two-factor may have arbitrarily many other components. -/
theorem hexagonArcChoices (le : H ≤ G) (reg : H.IsRegularOfDegree 2) (f : cycleGraph 6 ↪g G)
    (e01 : H.Adj (f 0) (f 1)) (e23 : H.Adj (f 2) (f 3)) (e45 : H.Adj (f 4) (f 5))
    (sep02 : ¬ H.Reachable (f 0) (f 2)) (sep04 : ¬ H.Reachable (f 0) (f 4))
    (sep24 : ¬ H.Reachable (f 2) (f 4)) (u v w : Bool) :
    let weight := fun (i : Fin 6) (long : Bool) => if long then (H.connectedComponentMk (f i)).supp.ncard else 2
    cycleGraph (weight 0 u + weight 2 v + weight 4 w) ⊑ G := by
  obtain ⟨p,hp,ps,lp⟩ := chooseArc le reg e01 u
  obtain ⟨q,hq,qs,lq⟩ := chooseArc le reg e23 v
  obtain ⟨r,hr,rs,lr⟩ := chooseArc le reg e45 w
  have dis {i j : Fin 6} {x y : List V}
      (hx : ∀ v ∈ x, v ∈ (H.connectedComponentMk (f i)).supp)
      (hy : ∀ v ∈ y, v ∈ (H.connectedComponentMk (f j)).supp)
      (separate : ¬ H.Reachable (f i) (f j)) : x.Disjoint y := by
    intro v hv hw
    have one := ((H.connectedComponentMk (f i)).mem_supp_iff v).mp (hx v hv)
    have two := ((H.connectedComponentMk (f j)).mem_supp_iff v).mp (hy v hw)
    exact separate (ConnectedComponent.exact (one.symm.trans two))
  have cycle := threePathCycle p q r hp hq hr (dis ps qs sep02) (dis ps rs sep04) (dis qs rs sep24)
    (f.toHom.map_adj (by decide : (cycleGraph 6).Adj 1 2))
    (f.toHom.map_adj (by decide : (cycleGraph 6).Adj 3 4))
    (f.toHom.map_adj (by decide : (cycleGraph 6).Adj 5 0))
  dsimp only
  rw [← lp,← lq,← lr,show p.length+1+(q.length+1)+(r.length+1) = p.length+q.length+r.length+3 by omega]
  exact cycle

end Factors

namespace Factors
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- In a bipartite graph avoiding the three small dyadic lengths, every
component of a two-factor has even order at least six, different from 8 and 16. -/
theorem componentOrderRestrictions (c : G.Coloring Bool) (le : H ≤ G) (reg : H.IsRegularOfDegree 2)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G)
    (W : H.ConnectedComponent) : Even W.supp.ncard ∧ 6 ≤ W.supp.ncard ∧
      W.supp.ncard ≠ 8 ∧ W.supp.ncard ≠ 16 := by
  obtain ⟨large,cycle⟩ := componentCycleAndOrder le reg W
  obtain ⟨v,p,_,len⟩ := (cycleGraph_isContained_iff large).mp cycle
  have even : Even W.supp.ncard := len ▸ (c.even_length_iff_congr p).mpr Iff.rfl
  have ne (k : ℕ) (no : ¬ cycleGraph k ⊑ G) : W.supp.ncard ≠ k := fun h => no (h ▸ cycle)
  refine ⟨even,?_,ne 8 no8,ne 16 no16⟩
  obtain ⟨i,hi⟩ := even
  have := ne 4 no4
  omega

/-- Without attachment information, the restrictions on individual components
leave three sorted triples totalling 32. -/
theorem factorOrdersSummingTo32 (c : G.Coloring Bool) (le : H ≤ G) (reg : H.IsRegularOfDegree 2)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G)
    (U W Z : H.ConnectedComponent) :
    let a := U.supp.ncard
    let b := W.supp.ncard
    let d := Z.supp.ncard
    a ≤ b → b ≤ d → a+b+d=32 →
      (a=6 ∧ b=6 ∧ d=20) ∨ (a=6 ∧ b=12 ∧ d=14) ∨ (a=10 ∧ b=10 ∧ d=12) := by
  dsimp only
  intro sorted₁ sorted₂ sum
  obtain ⟨⟨i,hi⟩,small₁,eight₁,sixteen₁⟩ := componentOrderRestrictions c le reg no4 no8 no16 U
  obtain ⟨⟨j,hj⟩,small₂,eight₂,sixteen₂⟩ := componentOrderRestrictions c le reg no4 no8 no16 W
  obtain ⟨⟨k,hk⟩,small₃,eight₃,sixteen₃⟩ := componentOrderRestrictions c le reg no4 no8 no16 Z
  omega

end Factors

namespace Factors
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- A complementary arc on just one of the three edges would turn a component
of order twelve into a forbidden 16-cycle. -/
theorem hexagonExcludesTwelve (no16 : ¬ cycleGraph 16 ⊑ G) (le : H ≤ G)
    (reg : H.IsRegularOfDegree 2) (f : cycleGraph 6 ↪g G)
    (e01 : H.Adj (f 0) (f 1)) (e23 : H.Adj (f 2) (f 3)) (e45 : H.Adj (f 4) (f 5))
    (sep02 : ¬ H.Reachable (f 0) (f 2)) (sep04 : ¬ H.Reachable (f 0) (f 4))
    (sep24 : ¬ H.Reachable (f 2) (f 4)) :
    let order := fun i : Fin 6 => (H.connectedComponentMk (f i)).supp.ncard
    order 0 ≠ 12 ∧ order 2 ≠ 12 ∧ order 4 ≠ 12 := by
  have cert := hexagonArcChoices le reg f e01 e23 e45 sep02 sep04 sep24
  dsimp only
  refine ⟨fun e => no16 ?_,fun e => no16 ?_,fun e => no16 ?_⟩
  · have h : cycleGraph ((H.connectedComponentMk (f 0)).supp.ncard + 2 + 2) ⊑ G := cert true false false
    change (H.connectedComponentMk (f 0)).supp.ncard = 12 at e
    rw [e] at h
    exact h
  · have h : cycleGraph (2 + (H.connectedComponentMk (f 2)).supp.ncard + 2) ⊑ G := cert false true false
    change (H.connectedComponentMk (f 2)).supp.ncard = 12 at e
    rw [e] at h
    exact h
  · have h : cycleGraph (2 + 2 + (H.connectedComponentMk (f 4)).supp.ncard) ⊑ G := cert false false true
    change (H.connectedComponentMk (f 4)).supp.ncard = 12 at e
    rw [e] at h
    exact h

set_option maxHeartbeats 600000 in
/-- For sorted admissible component orders, one of the eight choices has
length 32 exactly when there is a 28, a pair (6,24) or (10,20), or the
triple (6,6,20). This classifies the exchange, without making an existence
assumption about such marked two-factors in the remaining graphs. -/
theorem hexagon32Patterns {a b d : ℕ} (ab : a ≤ b) (bd : b ≤ d)
    (order : ∀ n ∈ [a,b,d], Even n ∧ 6 ≤ n ∧ n ≠ 8 ∧ n ≠ 12 ∧ n ≠ 16) :
    (∃ x y z : Bool, (if x then a else 2)+(if y then b else 2)+(if z then d else 2)=32) ↔
    28 ∈ [a,b,d] ∨
      ((6,24) ∈ [(a,b),(a,d),(b,d)] ∨ (10,20) ∈ [(a,b),(a,d),(b,d)]) ∨
      (a=6 ∧ b=6 ∧ d=20) := by
  obtain ⟨⟨i,hi⟩,low₁,e₁,t₁,s₁⟩ := order a (by simp)
  obtain ⟨⟨j,hj⟩,low₂,e₂,t₂,s₂⟩ := order b (by simp)
  obtain ⟨⟨k,hk⟩,low₃,e₃,t₃,s₃⟩ := order d (by simp)
  have pair (x y : ℕ) (hx : x ∈ [a,b,d]) (hy : y ∈ [a,b,d]) (xy : x ≤ y) :
      x+y=30 ↔ (x=6 ∧ y=24) ∨ (x=10 ∧ y=20) := by
    obtain ⟨⟨s,hs⟩,xl,x8,x12,x16⟩ := order x hx
    obtain ⟨⟨t,ht⟩,yl,y8,y12,y16⟩ := order y hy
    clear hi hj hk low₁ low₂ low₃ e₁ e₂ e₃ s₁ s₂ s₃ t₁ t₂ t₃ ab bd
    omega
  have triple : a+b+d=32 ↔ a=6 ∧ b=6 ∧ d=20 := by omega
  have ab' := pair a b (by simp) (by simp) ab
  have ad' := pair a d (by simp) (by simp) (le_trans ab bd)
  have bd' := pair b d (by simp) (by simp) bd
  simp [Bool.exists_bool, Prod.ext_iff]
  rw [show (4+d=32) ↔ d=28 by omega,show (2+b=30) ↔ b=28 by omega,
    show (2+b+d=32) ↔ b+d=30 by omega,show (a+2+d=32) ↔ a+d=30 by omega,
    ab',ad',bd',triple]
  simp only [eq_comm (a := (28:ℕ)),eq_comm (a := (6:ℕ)),eq_comm (a := (24:ℕ)),
    eq_comm (a := (10:ℕ)),eq_comm (a := (20:ℕ))]
  simp only [or_assoc,or_left_comm,or_comm]

end Factors

namespace Factors
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Removing any vertex of the union of all two-factors preserves connectivity
when the ambient graph has a spanning cycle. -/
theorem supportAfterDeletion {k : ℕ} (positive : 0 < k) (order : Fintype.card V = k+2)
    (span : cycleGraph (k+2) ⊑ G) (v : V) :
    ((sSup {H : SimpleGraph V | H ≤ G ∧ H.IsRegularOfDegree 2}).induce {x | x ≠ v}).Connected := by
  classical
  let C := sSup {H : SimpleGraph V | H ≤ G ∧ H.IsRegularOfDegree 2}
  have lifts : cycleGraph (k+2) ⊑ C := (spanningInSupport (G := G) (by omega) order).1.mp span
  obtain ⟨a,b,_,_,p,hp,len⟩ := (HexagonNeighborhood.spanningCycleIffDeletedPath v positive order).mp lifts
  apply connectedOfCoveringPath p hp
  change p.length + 1 = Fintype.card {x : V // x ≠ v}
  rw [Fintype.card_subtype_compl (fun x : V => x = v), order, len]
  simp

/-- A connected factor has a component whose order is the whole vertex count. -/
theorem fullComponent {H : SimpleGraph V} (h : H.Connected) (v : V) :
    (H.connectedComponentMk v).supp.ncard = Fintype.card V := by
  have full : (H.connectedComponentMk v).supp = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact ConnectedComponent.sound (h.preconnected x v)
  simp [full]

end Factors

namespace Factors
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2
variable {V : Type*} {G : SimpleGraph V}

/-- A Boolean partition with k vertices on either side has order 2k. -/
theorem cardOfEqualParts [Fintype V] (c : G.Coloring Bool) {k : ℕ}
    (sizes : ∀ b : Bool, (univ.filter (fun z => c z = b)).card = k) : Fintype.card V = 2*k := by
  classical
  let A := univ.filter (fun z => c z = true)
  have comp : Aᶜ = univ.filter (fun z => c z = false) := by ext x; cases h : c x <;> simp [A,h]
  have count := card_compl_add_card A
  rw [comp,sizes false,show A.card = k from sizes true] at count
  omega

/-- The two color classes are determined by their sizes relative to one color. -/
theorem sizesOfRelative {V : Type*} [Fintype V] {G : SimpleGraph V} (c : G.Coloring Bool)
    (b : Bool) {k : ℕ} (same : (univ.filter (fun x => c x = b)).card = k)
    (diff : (univ.filter (fun x => c x ≠ b)).card = k) (a : Bool) :
    (univ.filter (fun x => c x = a)).card = k := by
  by_cases eq : a = b
  · simpa only [eq] using same
  · have e : univ.filter (fun x => c x = a) = univ.filter (fun x => c x ≠ b) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact (show ∀ i j z : Bool, i ≠ j → (z = i ↔ z ≠ j) by decide) a b (c x) eq
    rwa [e]

end Factors

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2

/-- Recover the geometric data in the balanced parent from the short-cycle and degree hypotheses. -/
theorem balancedParentIff : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.H2 ↔
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    s ≠ t → J.degree s = 2 → 2 ≤ J.degree t → (∀ x, x ≠ s → x ≠ t → 3 ≤ J.degree x) →
    (J.induce {x | x ≠ s}).Connected → c s = c t →
    (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) → (∀ b, (univ.filter (fun x => c x = b)).card = 32) →
    cycleGraph 32 ⊑ J ∨ cycleGraph 64 ⊑ J := by
  classical
  constructor
  · intro old V fin J dec s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
    have order : Fintype.card V = 64 := Factors.cardOfEqualParts c sizes
    by_cases has : cycleGraph 32 ⊑ J
    · exact Or.inl has
    have atS := HexagonNeighborhood.spanningCycleIffDeletedPath (G := J) s (by decide : 0 < 62) order
    have attach (y : V) (hy : y ∉ Set.range f) (i j : Fin 6) (yi : J.Adj y (f i))
        (yj : J.Adj y (f j)) : i = j := by
      have first (k : Fin 6) (e : J.Adj y (f k)) (z : V) (hz : z ∈ e.toWalk.support)
          (inHex : z ∈ Set.range f) : z = f k := by
        rcases (show z = y ∨ z = f k by simpa [Adj.toWalk] using hz) with rfl | eq
        · exact (hy inHex).elim
        · exact eq
      exact HexagonNeighborhood.sameShortAnchor c f no4 no8 yi.toWalk yj.toWalk
        (first i yi) (first j yj) (by change Even 2; decide) (by change 2 ≤ 6; decide)
    have right : (univ.filter (fun x => c x ≠ c s)).card = 32 := by
      have e : univ.filter (fun x => c x ≠ c s) = univ.filter (fun x => c x = !(c s)) := by
        ext x
        simp only [mem_filter,mem_univ,true_and]
        cases c x <;> cases c s <;> decide
      rw [e,sizes]
    have degree (x : V) (h : c x ≠ c s) : 3 ≤ J.degree x :=
      floor x (by rintro rfl; exact h rfl) (by rintro rfl; exact h color.symm)
    have excess := HexagonNeighborhood.excessOnDeficientSide J c s 3 (by omega) degree
      (show (univ.filter (fun x => c x = c s)).card ≤
        (univ.filter (fun x => c x ≠ c s)).card by rw [sizes,right])
    have gate (x : V) (d : ℕ) (lim : d ≤ 3) (mi : ∀ k (r : J.Walk x (f k)), d ≤ r.length)
        (i j : Fin 6) (p : J.Walk x (f i)) (q : J.Walk x (f j))
        (lp : p.length = d) (lq : q.length = d) : i = j :=
      HexagonNeighborhood.uniqueNearestThroughThree c f no4 no8 lim mi p q lp lq
    have ears (i j : Fin 6) (p : J.Walk (f i) (f j)) (hp : p.IsPath)
        (ext : ∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) :
        p.length+(j-i).val ≠ 32 := HexagonNeighborhood.forbidEar f p hp ext (Or.inl rfl) (by decide) has
    have found := old V J s t c f order.le st ds dt floor conn color no4 no8 no16 healthy attach
      (HexagonNeighborhood.globalHexagonRetract c f no4) (HexagonNeighborhood.radiusThreeRetract c f no4 no8)
      gate ears (sizes (c s)) right excess
    exact found.elim Or.inl (fun h => Or.inr (atS.mpr h))
  · intro solve V fin J dec s t c f cap st ds dt floor conn color no4 no8 no16 healthy attach globalFold localFold nearest ears left right excess
    have sizes := Factors.sizesOfRelative c (c s) left right
    have order : Fintype.card V = 64 := Factors.cardOfEqualParts c sizes
    have atS := HexagonNeighborhood.spanningCycleIffDeletedPath (G := J) s (by decide : 0 < 62) order
    exact (solve V J s t c f st ds dt floor conn color no4 no8 no16 healthy sizes).elim
      Or.inl (fun h => Or.inr (atS.mp h))

/-- Either a degree cut or a vertex deletion rules out a spanning cycle.
Find a 32-cycle in the original graph in this case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    s ≠ t → J.degree s = 2 → 2 ≤ J.degree t → (∀ x, x ≠ s → x ≠ t → 3 ≤ J.degree x) →
    (J.induce {x | x ≠ s}).Connected → c s = c t →
    (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) → (∀ b, (univ.filter (fun x => c x = b)).card = 32) →
    let C := sSup {L : SimpleGraph V | L ≤ J ∧ L.IsRegularOfDegree 2}
    let deficient := ∃ X : Finset V, (∀ a ∈ X, c a = false) ∧
      (∑ b ∈ univ.filter (fun b => c b = true), min 2 ((X.filter (fun a => J.Adj a b)).card)) < 2*X.card
    let unproductive := ∀ (L : SimpleGraph V), L ≤ J → L.IsRegularOfDegree 2 →
      L.Adj (f 0) (f 1) → L.Adj (f 2) (f 3) → L.Adj (f 4) (f 5) →
      ¬ L.Reachable (f 0) (f 2) → ¬ L.Reachable (f 0) (f 4) → ¬ L.Reachable (f 2) (f 4) →
      ∀ x y z : Bool, let m := fun (i : Fin 6) (b : Bool) => if b then (L.connectedComponentMk (f i)).supp.ncard else 2
      m 0 x + m 2 y + m 4 z ≠ 32 ∧ m 0 x + m 2 y + m 4 z ≠ 64
    (deficient ∨ ∃ z : V, ¬ (C.induce {x | x ≠ z}).Connected) → unproductive → cycleGraph 32 ⊑ J

/-- The two-factor support survives every single-vertex deletion. Find a
32-cycle when every two-factor avoids components of either desired order. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    s ≠ t → J.degree s = 2 → 2 ≤ J.degree t → (∀ x, x ≠ s → x ≠ t → 3 ≤ J.degree x) →
    (J.induce {x | x ≠ s}).Connected → c s = c t →
    (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) → (∀ b, (univ.filter (fun x => c x = b)).card = 32) →
    let C := sSup {L : SimpleGraph V | L ≤ J ∧ L.IsRegularOfDegree 2}
    let unproductive := ∀ (L : SimpleGraph V), L ≤ J → L.IsRegularOfDegree 2 →
      L.Adj (f 0) (f 1) → L.Adj (f 2) (f 3) → L.Adj (f 4) (f 5) →
      ¬ L.Reachable (f 0) (f 2) → ¬ L.Reachable (f 0) (f 4) → ¬ L.Reachable (f 2) (f 4) →
      ∀ x y z : Bool, let m := fun (i : Fin 6) (b : Bool) => if b then (L.connectedComponentMk (f i)).supp.ncard else 2
      m 0 x + m 2 y + m 4 z ≠ 32 ∧ m 0 x + m 2 y + m 4 z ≠ 64
    (∃ L : SimpleGraph V, L ≤ J ∧ L.IsRegularOfDegree 2) →
    (∀ z : V, (C.induce {x | x ≠ z}).Connected) →
    (∀ (L : SimpleGraph V), L ≤ J → L.IsRegularOfDegree 2 → ∀ W : L.ConnectedComponent,
      W.supp.ncard ≠ 32 ∧ W.supp.ncard ≠ 64) → unproductive → cycleGraph 32 ⊑ J

/-- Components of order 32 or 64 already settle the target. The two residuals
only ask for a 32-cycle after testing three-component hexagon exchanges. -/
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro first second
  apply balancedParentIff.mpr
  intro V fin J dec s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
  have firstCase := first V J s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
  have secondCase := second V J s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
  let C := sSup {L : SimpleGraph V | L ≤ J ∧ L.IsRegularOfDegree 2}
  by_cases hit : ∃ (L : SimpleGraph V), L ≤ J ∧ L.IsRegularOfDegree 2 ∧
      ∃ W : L.ConnectedComponent, W.supp.ncard = 32 ∨ W.supp.ncard = 64
  · obtain ⟨L,le,reg,W,len⟩ := hit
    have cycle := (Factors.componentCycleAndOrder le reg W).2
    exact len.elim (fun h => Or.inl (h ▸ cycle)) (fun h => Or.inr (h ▸ cycle))
  have miss (L : SimpleGraph V) (le : L ≤ J) (reg : L.IsRegularOfDegree 2) (W : L.ConnectedComponent) :
      W.supp.ncard ≠ 32 ∧ W.supp.ncard ≠ 64 :=
    ⟨fun h => hit ⟨L,le,reg,W,Or.inl h⟩,fun h => hit ⟨L,le,reg,W,Or.inr h⟩⟩
  let m (L : SimpleGraph V) (i : Fin 6) (b : Bool) := if b then (L.connectedComponentMk (f i)).supp.ncard else 2
  by_cases splice : ∃ (L : SimpleGraph V), L ≤ J ∧ L.IsRegularOfDegree 2 ∧
      L.Adj (f 0) (f 1) ∧ L.Adj (f 2) (f 3) ∧ L.Adj (f 4) (f 5) ∧
      ¬ L.Reachable (f 0) (f 2) ∧ ¬ L.Reachable (f 0) (f 4) ∧ ¬ L.Reachable (f 2) (f 4) ∧
      ∃ p q r : Bool, m L 0 p + m L 2 q + m L 4 r = 32 ∨ m L 0 p + m L 2 q + m L 4 r = 64
  · obtain ⟨L,le,reg,e₁,e₂,e₃,d₁,d₂,d₃,p,q,r,len⟩ := splice
    have cycle : cycleGraph (m L 0 p + m L 2 q + m L 4 r) ⊑ J :=
      Factors.hexagonArcChoices le reg f e₁ e₂ e₃ d₁ d₂ d₃ p q r
    exact len.elim (fun h => Or.inl (h ▸ cycle)) (fun h => Or.inr (h ▸ cycle))
  have locked (L : SimpleGraph V) (le : L ≤ J) (reg : L.IsRegularOfDegree 2)
      (a : L.Adj (f 0) (f 1)) (b : L.Adj (f 2) (f 3)) (e : L.Adj (f 4) (f 5))
      (x : ¬ L.Reachable (f 0) (f 2)) (y : ¬ L.Reachable (f 0) (f 4)) (z : ¬ L.Reachable (f 2) (f 4)) (p q r : Bool) :
      m L 0 p + m L 2 q + m L 4 r ≠ 32 ∧ m L 0 p + m L 2 q + m L 4 r ≠ 64 :=
    ⟨fun h => splice ⟨L,le,reg,a,b,e,x,y,z,p,q,r,Or.inl h⟩,
     fun h => splice ⟨L,le,reg,a,b,e,x,y,z,p,q,r,Or.inr h⟩⟩
  have test := Factors.regularFactorTest J c 2 ((sizes false).trans (sizes true).symm)
  by_cases has : ∃ L : SimpleGraph V, L ≤ J ∧ L.IsRegularOfDegree 2
  · by_cases robust : ∀ z : V, (C.induce {x | x ≠ z}).Connected
    · exact Or.inl (secondCase has robust miss locked)
    · push Not at robust
      exact Or.inl (firstCase (Or.inr robust) locked)
  · have failed := mt test.mpr has
    push Not at failed
    exact Or.inl (firstCase (Or.inl failed) locked)

/-- Both residuals follow from the parent. In either residual a 64-cycle is
impossible, by the support deletion test or the component of its own factor. -/
theorem residuals_iff : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.H2 ↔ H1 ∧ H2 := by
  classical
  refine ⟨?_,fun h => main h.1 h.2⟩
  intro old
  constructor <;> intro V fin J dec s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
  all_goals
    have order : Fintype.card V = 64 := Factors.cardOfEqualParts c sizes
    dsimp only
    rcases balancedParentIff.mp old V J s t c f st ds dt floor conn color no4 no8 no16 healthy sizes with short | span
    · exact fun _ => by simp [short]
    obtain ⟨L,le,reg,conn,_⟩ := Factors.spanningFactor (by decide : 2 < 64) order span
  · rintro (⟨X,mono,small⟩ | ⟨z,separates⟩) _
    · have test := Factors.regularFactorTest J c 2 ((sizes false).trans (sizes true).symm)
      exact (small.not_ge (test.mp ⟨L,le,reg⟩ X mono)).elim
    · exact (separates (Factors.supportAfterDeletion (G := J) (by decide : 0 < 62) order span z)).elim
  · intro _ _ miss _
    exact ((miss L le reg (L.connectedComponentMk s)).2 ((Factors.fullComponent conn s).trans order)).elim

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H2_R2
