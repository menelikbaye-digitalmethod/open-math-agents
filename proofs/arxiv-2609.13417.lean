import OMAStatements.S_arxiv_2609_13417


/-
The q = 17 counterexample and flag formulas are due to Cinna Davis and the
Solved Conjectures contributors, using the hyperplane-coalescence construction
of Bérczi, Coron, Eur, and Li.

https://itsdavis.com/solved-conjectures/results/caiolo-ferroni-hoster/first-index/

The matroid construction and flag enumeration below adapt the MIT-licensed
CaioloFerroniHoster formalization from the Solved Conjectures repository.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ‘Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ‘AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/-!
# Arithmetic for the Caiolo–Ferroni–Hoster counterexample

Ranks in a flag are listed from largest to smallest. The polynomial formulas
use the right-hand recurrences of CFH Propositions 4.6 and 4.7.
-/

namespace CaioloFerroniHoster

open Finset
open scoped BigOperators

/-- Gaussian binomial recurrence, with values in the coefficient ring. -/
def gaussian {A : Type*} [Semiring A] (q : A) : ℕ → ℕ → A
  | 0, i => if i = 0 then 1 else 0
  | _ + 1, 0 => 1
  | d + 1, i + 1 => gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

/-- Flag count in a product of a subspace lattice and a Boolean lattice. -/
def productFlag {A : Type*} [Semiring A] (q : A) (d t : ℕ) : List ℕ → A
  | [] => 1
  | r :: tail =>
    ∑ i ∈ range (r + 1),
      gaussian q d i * (Nat.choose t (r - i) : A) * productFlag q i (r - i) tail

/-- The falling-factorial polynomial `choose (q^4) i`. -/
def auxChoose {A : Type*} [Field A] (q : A) (i : ℕ) : A :=
  (∏ j ∈ range i, (q ^ 4 - (j : A))) / (i.factorial : A)

/-- Rank-flag counts predicted by the coalescence construction. -/
def coalescedFlag {A : Type*} [Field A] (q : A) : List ℕ → A
  | [] => 1
  | r :: tail =>
    if r = 4 then
      (gaussian q 8 4 - q ^ 16) * productFlag q 4 0 tail +
      q ^ 16 * productFlag q 4 1 tail +
      (gaussian q 8 3 * q ^ 4 - q ^ 16 * gaussian q 4 3) * productFlag q 3 1 tail +
      ∑ j ∈ range 3, gaussian q 8 (2 - j) * auxChoose q (j + 2) *
        productFlag q (2 - j) (j + 2) tail
    else
      ∑ i ∈ range (r + 1),
        gaussian q 8 i * auxChoose q (r - i) * productFlag q i (r - i) tail

end CaioloFerroniHoster


/-! Coalescing rank-five blocks in a projective geometry with free points. -/

namespace CaioloFerroniHoster

open Finset Submodule
open scoped Classical

noncomputable section

variable (F V X : Type*) [Field F] [AddCommGroup V] [Module F V]

/-- A geometric point is a one-dimensional subspace. The right summand is free. -/
abbrev Point := {L : Submodule F V // Module.finrank F L = 1} ⊕ X

/-- Untruncated flat of the direct sum of the geometry and a free matroid. -/
abbrev Frame := Submodule F V × Finset X

variable {F V X}

def pointFrame : Point F V X → Frame F V X
  | .inl L => (L, ∅)
  | .inr x => (⊥, {x})

def frameRank (A : Frame F V X) : ℕ := Module.finrank F A.1 + A.2.card

def carrier (A : Frame F V X) : Set (Point F V X) :=
  {e | pointFrame e ≤ A}

def spanPoints (I : Finset (Point F V X)) : Frame F V X :=
  I.sup pointFrame

@[simp] theorem spanPoints_le {I : Finset (Point F V X)} {A : Frame F V X} :
    spanPoints I ≤ A ↔ (I : Set (Point F V X)) ⊆ carrier A :=
  Finset.sup_le_iff

@[simp] theorem spanPoints_insert (e : Point F V X) (I : Finset (Point F V X)) :
    spanPoints (insert e I) = pointFrame e ⊔ spanPoints I :=
  Finset.sup_insert

theorem carrier_mono {A B : Frame F V X} (h : A ≤ B) : carrier A ⊆ carrier B :=
  fun _ he => le_trans he h

theorem carrier_le_iff {A B : Frame F V X} : carrier A ⊆ carrier B ↔ A ≤ B := by
  refine ⟨fun h => ⟨?_, ?_⟩, carrier_mono⟩
  · intro v hv
    by_cases hz : v = 0
    · simp [hz]
    have hm : pointFrame (Sum.inl ⟨F ∙ v, finrank_span_singleton hz⟩ :
        Point F V X) ≤ B :=
      h (show pointFrame (Sum.inl ⟨F ∙ v, finrank_span_singleton hz⟩ :
        Point F V X) ≤ A from ⟨(span_singleton_le_iff_mem v A.1).mpr hv, empty_subset _⟩)
    exact (span_singleton_le_iff_mem v B.1).mp hm.1
  · intro x hx
    have hm : pointFrame (Sum.inr x : Point F V X) ≤ B :=
      h (show pointFrame (Sum.inr x : Point F V X) ≤ A from
        ⟨bot_le, singleton_subset_iff.mpr hx⟩)
    exact singleton_subset_iff.mp hm.2

theorem carrier_injective : Function.Injective (carrier (F := F) (V := V) (X := X)) :=
  fun _ _ h => le_antisymm (carrier_le_iff.mp h.subset) (carrier_le_iff.mp h.symm.subset)

@[simp] theorem carrier_bot : carrier (⊥ : Frame F V X) = ∅ := by
  ext e
  constructor
  · intro he
    have h : pointFrame e ≤ ⊥ := he
    cases e with
    | inl L =>
      have heL : L.val = (⊥ : Submodule F V) := le_bot_iff.mp h.1
      have heR := L.property
      rw [heL, finrank_bot] at heR
      contradiction
    | inr x =>
      have hmem : x ∈ (⊥ : Frame F V X).2 := h.2 (mem_singleton_self x)
      simp at hmem
  · simp

theorem spanPoints_mono {I J : Finset (Point F V X)} (h : I ⊆ J) :
    spanPoints I ≤ spanPoints J :=
  Finset.sup_mono h

variable [Module.Finite F V]

theorem frameRank_mono {A B : Frame F V X} (h : A ≤ B) : frameRank A ≤ frameRank B :=
  Nat.add_le_add (Submodule.finrank_mono h.1) (Finset.card_le_card h.2)

theorem frameRank_strictMono : StrictMono (frameRank (F := F) (V := V) (X := X)) := by
  intro A B h
  have h₁ := Submodule.finrank_mono h.le.1
  have h₂ := Finset.card_le_card h.le.2
  by_contra! hr
  have hfst := Submodule.eq_of_le_of_finrank_le h.le.1 (show _ by
    dsimp [frameRank] at hr
    omega)
  have hsnd := Finset.eq_of_subset_of_card_le h.le.2 (show _ by
    dsimp [frameRank] at hr
    omega)
  exact h.ne (Prod.ext hfst hsnd)

omit [Module.Finite F V] in
@[simp] theorem frameRank_bot : frameRank (⊥ : Frame F V X) = 0 := by
  simp [frameRank]

omit [Module.Finite F V] in
@[simp] theorem pointFrame_rank (e : Point F V X) : frameRank (pointFrame e) = 1 := by
  cases e with
  | inl L =>
    change Module.finrank F L.val + (∅ : Finset X).card = 1
    simp [L.property]
  | inr x =>
    change Module.finrank F (⊥ : Submodule F V) + ({x} : Finset X).card = 1
    simp [finrank_bot]

theorem frameRank_sup_le (A B : Frame F V X) :
    frameRank (A ⊔ B) ≤ frameRank A + frameRank B := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq A.1 B.1
  have h₂ := Finset.card_union_le (s := A.2) (t := B.2)
  change Module.finrank F (A.1 ⊔ B.1 : Submodule F V) + (A.2 ∪ B.2).card ≤ _
  unfold frameRank
  omega

theorem span_insert_rank {I : Finset (Point F V X)} {e : Point F V X}
    (he : e ∉ carrier (spanPoints I)) :
    frameRank (spanPoints (insert e I)) = frameRank (spanPoints I) + 1 := by
  rw [spanPoints_insert]
  have hu := frameRank_sup_le (pointFrame e) (spanPoints I)
  rw [pointFrame_rank] at hu
  have hne : spanPoints I ≠ pointFrame e ⊔ spanPoints I := by
    intro h
    apply he
    change pointFrame e ≤ spanPoints I
    rw [h]
    exact le_sup_left
  have hl := frameRank_strictMono (lt_of_le_of_ne le_sup_right hne)
  omega

theorem span_rank_le_card (I : Finset (Point F V X)) : frameRank (spanPoints I) ≤ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [spanPoints]
  | @insert e I he ih =>
    rw [spanPoints_insert, Finset.card_insert_of_notMem he]
    have h := frameRank_sup_le (pointFrame e) (spanPoints I)
    rw [pointFrame_rank] at h
    omega

def freeIndependent (I : Finset (Point F V X)) : Prop :=
  frameRank (spanPoints I) = I.card

theorem freeIndependent_subset {I J : Finset (Point F V X)}
    (hJ : freeIndependent J) (hIJ : I ⊆ J) : freeIndependent I := by
  have he : (J \ I) ∪ I = J := sdiff_union_of_subset hIJ
  have hcard := Finset.card_sdiff_of_subset hIJ
  have hIJcard := Finset.card_le_card hIJ
  have hu := frameRank_sup_le (spanPoints (J \ I)) (spanPoints I)
  have hh := span_rank_le_card (J \ I)
  have hi := span_rank_le_card I
  unfold spanPoints at hu
  rw [← Finset.sup_union, he] at hu
  change frameRank (spanPoints J) ≤ frameRank (spanPoints (J \ I)) + frameRank (spanPoints I) at hu
  unfold freeIndependent at hJ ⊢
  omega

theorem freeIndependent_insert {I : Finset (Point F V X)} {e : Point F V X}
    (hI : freeIndependent I) :
    freeIndependent (insert e I) ↔ e ∈ I ∨ e ∉ carrier (spanPoints I) := by
  by_cases he : e ∈ I
  · simp [he, hI]
  simp only [he, false_or]
  by_cases hc : e ∈ carrier (spanPoints I)
  · have hu : spanPoints (insert e I) = spanPoints I := by
      rw [spanPoints_insert, sup_eq_right.mpr hc]
    simp only [hc, not_true_eq_false, iff_false]
    unfold freeIndependent at hI ⊢
    rw [hu, Finset.card_insert_of_notMem he, hI]
    omega
  · have hu := span_insert_rank hc
    unfold freeIndependent at hI ⊢
    rw [hu, Finset.card_insert_of_notMem he, hI]
    simp [hc]

theorem exists_outside {J : Finset (Point F V X)} {A : Frame F V X}
    (h : frameRank A < frameRank (spanPoints J)) :
    ∃ e ∈ J, e ∉ carrier A := by
  by_contra! hn
  exact (Nat.not_lt_of_ge (frameRank_mono (spanPoints_le.mpr hn))) h

theorem exists_free_basis (A : Frame F V X) :
    ∃ I : Finset (Point F V X), freeIndependent I ∧ spanPoints I = A := by
  have extension : ∀ I : Finset (Point F V X), freeIndependent I →
      spanPoints I ≤ A → ∃ J : Finset (Point F V X), freeIndependent J ∧ spanPoints J = A := by
    intro I
    induction h : frameRank A - frameRank (spanPoints I) using Nat.strong_induction_on
      generalizing I with
    | h n ih =>
      intro hI hIA
      by_cases he : spanPoints I = A
      · exact ⟨I, hI, he⟩
      obtain ⟨e, heA, heI⟩ : ∃ e, e ∈ carrier A ∧ e ∉ carrier (spanPoints I) := by
        by_contra! hn
        exact he (le_antisymm hIA (carrier_le_iff.mp hn))
      refine ih _ ?_ (insert e I) rfl ?_ ?_
      · rw [span_insert_rank heI]
        have := frameRank_strictMono (lt_of_le_of_ne hIA he)
        omega
      · exact (freeIndependent_insert hI).2 (Or.inr heI)
      · rw [spanPoints_insert]
        exact sup_le heA hIA
  exact extension ∅ (by simp [freeIndependent, spanPoints]) (by simp [spanPoints])

/-- Properties of the rank-five blocks needed for coalescence. -/
structure Blocks (B : Type*) where
  frame : B → Frame F V X
  rank_five : ∀ b, frameRank (frame b) = 5
  inf_rank_le : ∀ {a b}, a ≠ b → frameRank (frame a ⊓ frame b) ≤ 3

variable {B : Type*} (blocks : Blocks (F := F) (V := V) (X := X) B)

theorem Blocks.unique_above_four {A : Frame F V X} (hA : 4 ≤ frameRank A)
    {a b : B} (ha : A ≤ blocks.frame a) (hb : A ≤ blocks.frame b) : a = b := by
  by_contra hn
  have h := frameRank_mono (le_inf ha hb)
  have hb := blocks.inf_rank_le hn
  omega

def coalescedIndependent (I : Finset (Point F V X)) : Prop :=
  freeIndependent I ∧ I.card ≤ 5 ∧ ∀ b, spanPoints I ≤ blocks.frame b → I.card ≤ 4

private theorem coalesced_aug {I J : Finset (Point F V X)}
    (hI : coalescedIndependent blocks I) (hJ : coalescedIndependent blocks J)
    (hIJ : I.card < J.card) : ∃ e ∈ J, e ∉ I ∧ coalescedIndependent blocks (insert e I) := by
  obtain ⟨hi, hi5, _⟩ := hI
  obtain ⟨hj, hj5, hjB⟩ := hJ
  have hlt : frameRank (spanPoints I) < frameRank (spanPoints J) := by
    simpa [freeIndependent] using (hi.symm ▸ hj.symm ▸ hIJ)
  obtain ⟨e, heJ, he⟩ := exists_outside hlt
  have outside {x : Point F V X} (hx : x ∉ carrier (spanPoints I)) : x ∉ I := by
    intro hxI
    exact hx (spanPoints_le.mp (le_refl _) hxI)
  have insert_card {x : Point F V X} (hx : x ∉ carrier (spanPoints I)) :
      (insert x I).card = I.card + 1 := Finset.card_insert_of_notMem (outside hx)
  have insert_free {x : Point F V X} (hx : x ∉ carrier (spanPoints I)) :
      freeIndependent (insert x I) := (freeIndependent_insert hi).2 (Or.inr hx)
  by_cases hi4 : I.card < 4
  · exact ⟨e, heJ, outside he, insert_free he, (by rw [insert_card he]; omega),
      fun _ _ => by rw [insert_card he]; omega⟩
  have hi4' : I.card = 4 := by omega
  by_contra! hn
  have bad (x : Point F V X) (hxJ : x ∈ J) (hx : x ∉ carrier (spanPoints I)) :
      ∃ b, spanPoints (insert x I) ≤ blocks.frame b := by
    by_contra! hm
    apply hn x hxJ (outside hx)
    refine ⟨insert_free hx, by rw [insert_card hx, hi4'], ?_⟩
    exact fun b hb => (hm b hb).elim
  obtain ⟨b, hb⟩ := bad e heJ he
  have hIb : spanPoints I ≤ blocks.frame b :=
    (spanPoints_mono (Finset.subset_insert _ _)).trans hb
  have hjb : spanPoints J ≤ blocks.frame b := by
    rw [spanPoints_le]
    intro x hxJ
    by_cases hx : x ∈ carrier (spanPoints I)
    · exact carrier_mono hIb hx
    obtain ⟨c, hc⟩ := bad x hxJ hx
    have hIc := (spanPoints_mono (Finset.subset_insert _ _)).trans hc
    have heq := blocks.unique_above_four (show 4 ≤ frameRank (spanPoints I) by
      rw [hi, hi4']) hIc hIb
    subst c
    rw [spanPoints_insert] at hc
    exact le_sup_left.trans hc
  exact (show ¬ J.card ≤ 4 by omega) (hjB b hjb)

def coalescedMatroid : Matroid (Point F V X) :=
  (IndepMatroid.ofFinset Set.univ (coalescedIndependent blocks)
    (by simp [coalescedIndependent, freeIndependent, spanPoints])
    (fun _ _ hJ hIJ => ⟨freeIndependent_subset hJ.1 hIJ,
      (Finset.card_le_card hIJ).trans hJ.2.1,
      fun b hIb => by
        by_contra! hI
        have he : _ = _ := Finset.eq_of_subset_of_card_le hIJ (by
          have := hJ.2.1
          omega)
        subst_vars
        exact (Nat.not_le_of_gt hI) (hJ.2.2 b hIb)⟩)
    (fun _ _ => coalesced_aug blocks) (by simp)).matroid

@[simp] theorem coalescedMatroid_indep {I : Finset (Point F V X)} :
    (coalescedMatroid blocks).Indep (I : Set (Point F V X)) ↔ coalescedIndependent blocks I := by
  unfold coalescedMatroid
  exact IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep _ _ _ _ _ _)

@[simp] theorem coalescedMatroid_ground : (coalescedMatroid blocks).E = Set.univ := rfl

theorem indep_of_free_of_card_le_four {I : Finset (Point F V X)}
    (hI : freeIndependent I) (hcard : I.card ≤ 4) :
    (coalescedMatroid blocks).Indep (I : Set (Point F V X)) :=
  (coalescedMatroid_indep blocks).2 ⟨hI, hcard.trans (by decide), fun _ _ => hcard⟩

theorem closure_of_small_basis {I : Finset (Point F V X)} (hI : freeIndependent I)
    (hcard : I.card ≤ 4) :
    (coalescedMatroid blocks).closure (I : Set (Point F V X)) =
      {e | e ∈ carrier (spanPoints I) ∨
        (I.card = 4 ∧ ∃ b, spanPoints I ≤ blocks.frame b ∧ e ∈ carrier (blocks.frame b))} := by
  have hi := indep_of_free_of_card_le_four blocks hI hcard
  ext e
  by_cases he : e ∈ I
  · have hc := spanPoints_le.mp (le_refl (spanPoints I)) he
    exact iff_of_true ((coalescedMatroid blocks).subset_closure (I : Set _) hi.subset_ground he) (Or.inl hc)
  have hg : e ∈ (coalescedMatroid blocks).E := by simp
  have hinsert := hi.notMem_closure_iff_of_notMem (show e ∉ (I : Set _) from he) hg
  rw [← Finset.coe_insert, coalescedMatroid_indep] at hinsert
  change _ ↔ _ ∨ _
  rw [← not_iff_not, hinsert]
  simp only [coalescedIndependent, freeIndependent_insert hI, he, false_or, spanPoints_insert,
    Finset.card_insert_of_notMem he, sup_le_iff]
  constructor
  · rintro ⟨hc, _, hb⟩ (h | ⟨hr, b, hbI, hbe⟩)
    · exact hc h
    · have := hb b ⟨hbe, hbI⟩
      omega
  · intro hn
    refine ⟨fun h => hn (Or.inl h), by omega, ?_⟩
    intro b hb
    by_contra! hbad
    exact hn (Or.inr ⟨by omega, b, hb.2, hb.1⟩)

abbrev RankedFlat {E : Type*} (M : Matroid E) (r : ℕ) :=
  {S : Set E // M.IsFlat S ∧ M.eRk S = (r : ℕ∞)}

private theorem closure_rank {I : Finset (Point F V X)}
    (hI : (coalescedMatroid blocks).Indep (I : Set (Point F V X))) :
    (coalescedMatroid blocks).eRk ((coalescedMatroid blocks).closure I) = (I.card : ℕ∞) := by
  rw [← hI.isBasis_closure.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard]

theorem small_flat {A : Frame F V X} (hA : frameRank A ≤ 4)
    (hb : frameRank A = 4 → ∀ b, ¬ A ≤ blocks.frame b) :
    (coalescedMatroid blocks).IsFlat (carrier A) ∧
      (coalescedMatroid blocks).eRk (carrier A) = (frameRank A : ℕ∞) := by
  obtain ⟨I, hi, hiA⟩ := exists_free_basis A
  have hr : I.card = frameRank A := hi.symm.trans (congrArg frameRank hiA)
  have hc : (coalescedMatroid blocks).closure (I : Set (Point F V X)) = carrier A := by
    rw [closure_of_small_basis blocks hi (hr ▸ hA), hiA, hr]
    ext e
    exact ⟨fun h => h.elim id fun h' => by
      obtain ⟨hd, b, hbA, _⟩ := h'
      exact (hb hd b hbA).elim, Or.inl⟩
  rw [← hc, ← hr]
  exact ⟨(coalescedMatroid blocks).isFlat_closure _,
    closure_rank blocks (indep_of_free_of_card_le_four blocks hi (hr ▸ hA))⟩

theorem block_flat {A : Frame F V X} (hA : frameRank A = 4)
    {b : B} (hAb : A ≤ blocks.frame b) :
    (coalescedMatroid blocks).IsFlat (carrier (blocks.frame b)) ∧
      (coalescedMatroid blocks).eRk (carrier (blocks.frame b)) = 4 := by
  obtain ⟨I, hi, hiA⟩ := exists_free_basis A
  have hr : I.card = 4 := hi.symm.trans ((congrArg frameRank hiA).trans hA)
  have hc : (coalescedMatroid blocks).closure (I : Set (Point F V X)) =
      carrier (blocks.frame b) := by
    rw [closure_of_small_basis blocks hi (by omega), hiA, hr]
    ext e
    constructor
    · rintro (he | ⟨_, c, hc, he⟩)
      · exact carrier_mono hAb he
      · rwa [blocks.unique_above_four (by omega) hc hAb] at he
    · intro he
      exact Or.inr ⟨rfl, b, hAb, he⟩
  rw [← hc]
  exact ⟨(coalescedMatroid blocks).isFlat_closure _, by
    rw [closure_rank blocks (indep_of_free_of_card_le_four blocks hi (by omega)), hr]
    rfl⟩

variable [Finite (Point F V X)]

theorem rankedFlat_description {r : ℕ} (hr : r ≤ 4)
    (S : RankedFlat (coalescedMatroid blocks) r) :
    (∃ A : Frame F V X, frameRank A = r ∧
      (r = 4 → ∀ b, ¬ A ≤ blocks.frame b) ∧ S.val = carrier A) ∨
      (r = 4 ∧ ∃ b, S.val = carrier (blocks.frame b)) := by
  obtain ⟨J, hJ⟩ := (coalescedMatroid blocks).exists_isBasis S.val S.property.1.subset_ground
  let I := (Set.toFinite J).toFinset
  have hI : (I : Set (Point F V X)) = J := Set.Finite.coe_toFinset _
  have hcard : I.card = r := by
    have he := hJ.encard_eq_eRk.trans S.property.2
    rw [← hI, Set.encard_coe_eq_coe_finsetCard] at he
    exact_mod_cast he
  have hi : (coalescedMatroid blocks).Indep (I : Set (Point F V X)) := hI ▸ hJ.indep
  have hf := ((coalescedMatroid_indep blocks).mp hi).1
  have hc : (coalescedMatroid blocks).closure (I : Set (Point F V X)) = S.val := by
    rw [hI, hJ.closure_eq_closure, S.property.1.closure]
  rw [closure_of_small_basis blocks hf (hcard ▸ hr), hcard] at hc
  by_cases hh : r = 4 ∧ ∃ b, spanPoints I ≤ blocks.frame b
  · obtain ⟨h4, b, hb⟩ := hh
    refine Or.inr ⟨h4, b, hc.symm.trans ?_⟩
    ext e
    constructor
    · rintro (he | ⟨_, c, hc', he⟩)
      · exact carrier_mono hb he
      · have heq := blocks.unique_above_four (show 4 ≤ frameRank (spanPoints I) by
          rw [show frameRank (spanPoints I) = I.card from hf, hcard, h4]) hc' hb
        simpa only [heq] using he
    · intro he
      exact Or.inr ⟨h4, b, hb, he⟩
  · refine Or.inl ⟨spanPoints I, hf.trans hcard,
      fun h b hb => hh ⟨h, b, hb⟩, hc.symm.trans ?_⟩
    ext e
    exact ⟨fun h => h.elim id fun ⟨h4, b, hb, _⟩ => (hh ⟨h4, b, hb⟩).elim, Or.inl⟩

end
end CaioloFerroniHoster


/-! Counting subspaces by projection along one fixed line. -/

namespace CaioloFerroniHoster

open Submodule
open scoped Classical

noncomputable section

universe u

variable {F W : Type u} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
variable [Module.Finite F W]

abbrev SizedSubspace (F W : Type*) [Field F] [AddCommGroup W] [Module F W] (d : ℕ) :=
  {S : Submodule F W // Module.finrank F S = d}

instance [Finite W] : Finite (Submodule F W) :=
  Finite.of_injective (fun S : Submodule F W => (S : Set W)) SetLike.coe_injective

private def vertical : Submodule F (W × F) :=
  (⊥ : Submodule F W).prod ⊤

private def proj (S : Submodule F (W × F)) : Submodule F W :=
  S.map (LinearMap.fst F W F)

private def pull (T : Submodule F W) : Submodule F (W × F) :=
  T.prod ⊤

omit [Fintype F] [Module.Finite F W] in
private theorem mem_vertical {v : W × F} : v ∈ vertical (F := F) (W := W) ↔ v.1 = 0 := by
  simp [vertical]

omit [Fintype F] [Module.Finite F W] in
private theorem mem_pull {T : Submodule F W} {v : W × F} : v ∈ pull T ↔ v.1 ∈ T := by
  simp [pull]

omit [Fintype F] [Module.Finite F W] in
private theorem proj_pull (T : Submodule F W) : proj (pull T) = T := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_pull.mp hv
  · intro hx
    exact ⟨(x, 0), mem_pull.mpr hx, rfl⟩

omit [Fintype F] [Module.Finite F W] in
private theorem pull_proj {S : Submodule F (W × F)} (h : vertical ≤ S) :
    pull (proj S) = S := by
  ext v
  rw [mem_pull]
  constructor
  · rintro ⟨w, hw, hv⟩
    have hz : v - w ∈ vertical := mem_vertical.mpr (sub_eq_zero.mpr hv.symm)
    simpa using S.add_mem (h hz) hw
  · exact fun hv => ⟨v, hv, rfl⟩

private def pullEquiv (T : Submodule F W) : pull T ≃ₗ[F] T × F where
  toFun v := (⟨v.val.1, mem_pull.mp v.property⟩, v.val.2)
  invFun v := ⟨(v.1.val, v.2), mem_pull.mpr v.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] in
private theorem pull_rank (T : Submodule F W) :
    Module.finrank F (pull T) = Module.finrank F T + 1 := by
  rw [(pullEquiv T).finrank_eq, Module.finrank_prod, Module.finrank_self]

private def projMap (S : Submodule F (W × F)) : S →ₗ[F] proj S :=
  ((LinearMap.fst F W F).comp S.subtype).codRestrict (proj S) fun v => ⟨v, v.property, rfl⟩

omit [Fintype F] in
private theorem vertical_atom : IsAtom (vertical (F := F) (W := W)) := by
  rw [Submodule.isAtom_iff_finrank_eq_one]
  change Module.finrank F (pull (⊥ : Submodule F W)) = 1
  rw [pull_rank, finrank_bot]

omit [Fintype F] in
private theorem projMap_bijective {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    Function.Bijective (projMap S) := by
  have hbot : S ⊓ vertical = ⊥ :=
    (vertical_atom.le_iff.mp inf_le_right).resolve_right
      (fun he => h (he ▸ inf_le_left))
  refine ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro v hv
    change projMap S v = 0 at hv
    have hfst : v.val.1 = 0 := congrArg Subtype.val hv
    have hz : v.val ∈ S ⊓ vertical := ⟨v.property, mem_vertical.mpr hfst⟩
    rw [hbot, Submodule.mem_bot] at hz
    simpa only [Submodule.mem_bot] using (Subtype.ext hz : v = 0)
  · rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩

private def projectEquiv {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    S ≃ₗ[F] proj S :=
  LinearEquiv.ofBijective (projMap S) (projMap_bijective h)

private def graphOver (T : Submodule F W) (l : T →ₗ[F] F) : Submodule F (W × F) :=
  (T.subtype.prod l).range

omit [Fintype F] [Module.Finite F W] in
private theorem mem_graphOver {T : Submodule F W} {l : T →ₗ[F] F} {v : W × F} :
    v ∈ graphOver T l ↔ ∃ x : T, (x.val, l x) = v := Iff.rfl

omit [Fintype F] [Module.Finite F W] in
private theorem proj_graphOver (T : Submodule F W) (l : T →ₗ[F] F) :
    proj (graphOver T l) = T := by
  ext x
  constructor
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    exact w.property
  · intro hx
    exact ⟨(x, l ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, rfl⟩

omit [Fintype F] [Module.Finite F W] in
private theorem vertical_not_le_graphOver (T : Submodule F W) (l : T →ₗ[F] F) :
    ¬ vertical ≤ graphOver T l := by
  intro h
  obtain ⟨x, hx⟩ := mem_graphOver.mp (h (show (0, 1) ∈ vertical from mem_vertical.mpr rfl))
  have h0 : x = 0 := Subtype.ext (congrArg Prod.fst hx)
  have h1 := congrArg Prod.snd hx
  simp [h0] at h1

private def graphOverOf {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    proj S →ₗ[F] F :=
  (LinearMap.snd F W F).comp (S.subtype.comp (projectEquiv h).symm.toLinearMap)

omit [Fintype F] in
private theorem graphOver_eq {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    graphOver (proj S) (graphOverOf h) = S := by
  have hfst (x : proj S) : ((projectEquiv h).symm x).val.1 = x.val :=
    congrArg Subtype.val ((projectEquiv h).apply_symm_apply x)
  ext v
  rw [mem_graphOver]
  constructor
  · rintro ⟨x, rfl⟩
    have he : (x.val, graphOverOf h x) = ((projectEquiv h).symm x).val :=
      Prod.ext (hfst x).symm rfl
    rw [he]
    exact ((projectEquiv h).symm x).property
  · intro hv
    refine ⟨projectEquiv h ⟨v, hv⟩, Prod.ext rfl ?_⟩
    change ((projectEquiv h).symm (projectEquiv h ⟨v, hv⟩)).val.2 = v.2
    rw [LinearEquiv.symm_apply_apply]

omit [Fintype F] [Module.Finite F W] in
private theorem graphOver_inj (T : Submodule F W) {f g : T →ₗ[F] F}
    (he : graphOver T f = graphOver T g) : f = g := by
  ext x
  have hx : (x.val, f x) ∈ graphOver T g := he ▸ mem_graphOver.mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := mem_graphOver.mp hx
  have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
  exact (hyx ▸ congrArg Prod.snd hy).symm

private def containsEquiv (i : ℕ) :
    SizedSubspace F W i ≃ {S : SizedSubspace F (W × F) (i + 1) // vertical ≤ S.val} where
  toFun T := ⟨⟨pull T, by rw [pull_rank, T.property]⟩, fun _ hv =>
    mem_pull.mpr (by rw [mem_vertical.mp hv]; exact T.val.zero_mem)⟩
  invFun S := ⟨proj S.val.val, by
    have h := pull_rank (proj S.val.val)
    rw [pull_proj S.property, S.val.property] at h
    omega⟩
  left_inv T := Subtype.ext (proj_pull T.val)
  right_inv S := Subtype.ext (Subtype.ext (pull_proj S.property))

private def omitsEquiv (i : ℕ) :
    (Σ T : SizedSubspace F W i, T.val →ₗ[F] F) ≃
      {S : SizedSubspace F (W × F) i // ¬ vertical ≤ S.val} :=
  Equiv.ofBijective (fun ⟨T, l⟩ =>
    let h := vertical_not_le_graphOver T.val l
    ⟨⟨graphOver T.val l, by rw [(projectEquiv h).finrank_eq, proj_graphOver, T.property]⟩, h⟩)
    (by
      constructor
      · rintro ⟨T, f⟩ ⟨U, g⟩ he
        have he' : graphOver T.val f = graphOver U.val g := congrArg (fun S => S.val.val) he
        have hTU : T = U := Subtype.ext (by simpa only [proj_graphOver] using congrArg proj he')
        subst U
        rw [graphOver_inj T.val he']
      · intro S
        let h := S.property
        let T : SizedSubspace F W i := ⟨proj S.val.val,
          (projectEquiv h).finrank_eq.symm.trans S.val.property⟩
        exact ⟨⟨T, graphOverOf h⟩, Subtype.ext (Subtype.ext (graphOver_eq h))⟩)

private theorem sizedSpace_succ (i : ℕ) :
    Nat.card (SizedSubspace F (W × F) (i + 1)) =
      Nat.card (SizedSubspace F W i) +
        Fintype.card F ^ (i + 1) * Nat.card (SizedSubspace F W (i + 1)) := by
  have : Finite W := Module.finite_of_finite F
  rw [← Nat.card_congr (Equiv.sumCompl
    (fun S : SizedSubspace F (W × F) (i + 1) => vertical ≤ S.val)),
    Nat.card_sum, ← Nat.card_congr (containsEquiv i), ← Nat.card_congr (omitsEquiv (i + 1))]
  let _ : Fintype (SizedSubspace F W (i + 1)) := Fintype.ofFinite _
  let _ (T : SizedSubspace F W (i + 1)) : Finite (T.val →ₗ[F] F) :=
    Finite.of_injective (fun l : T.val →ₗ[F] F => (l : T.val → F)) DFunLike.coe_injective
  rw [Nat.card_sigma]
  congr 1
  have hc (T : SizedSubspace F W (i + 1)) :
      Nat.card (T.val →ₗ[F] F) = Fintype.card F ^ (i + 1) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    change _ ^ Module.finrank F (Module.Dual F T.val) = _
    rw [Subspace.dual_finrank_eq, T.property]
  simp_rw [hc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm, Nat.cast_id]

private def sizedSpaceCongr {V : Type*} [AddCommGroup V] [Module F V]
    (e : W ≃ₗ[F] V) (i : ℕ) : SizedSubspace F W i ≃ SizedSubspace F V i where
  toFun S := ⟨S.val.map e.toLinearMap, (e.submoduleMap S.val).finrank_eq.symm.trans S.property⟩
  invFun S := ⟨S.val.map e.symm.toLinearMap,
    (e.symm.submoduleMap S.val).finrank_eq.symm.trans S.property⟩
  left_inv S := Subtype.ext (by simp [← Submodule.map_comp])
  right_inv S := Subtype.ext (by simp [← Submodule.map_comp])


theorem card_sizedSubspace (i : ℕ) :
    Nat.card (SizedSubspace F W i) = gaussian (Fintype.card F) (Module.finrank F W) i := by
  generalize hn : Module.finrank F W = n
  induction n generalizing W i with
  | zero =>
    cases i with
    | zero =>
      simp only [gaussian, ite_true]
      have : Unique (SizedSubspace F W 0) :=
        ⟨⟨⟨⊥, finrank_bot _ _⟩⟩, fun T => Subtype.ext (finrank_eq_zero.mp T.property)⟩
      exact Nat.card_unique
    | succ i =>
      simp only [gaussian, Nat.succ_ne_zero, ite_false, Nat.card_eq_zero]
      exact Or.inl ⟨fun T => by
        have := Submodule.finrank_le T.val
        rw [T.property, hn] at this
        omega⟩
  | succ n ih =>
    cases i with
    | zero =>
      rw [gaussian]
      have : Unique (SizedSubspace F W 0) :=
        ⟨⟨⟨⊥, finrank_bot _ _⟩⟩, fun T => Subtype.ext (finrank_eq_zero.mp T.property)⟩
      exact Nat.card_unique
    | succ i =>
      let V := Fin n → F
      have hV : Module.finrank F V = n := by simp [V, Module.finrank_fintype_fun_eq_card]
      have hWV : Module.finrank F W = Module.finrank F (V × F) := by
        rw [hn, Module.finrank_prod, Module.finrank_self, hV]
      let e := LinearEquiv.ofFinrankEq W (V × F) hWV
      rw [Nat.card_congr (sizedSpaceCongr e _), sizedSpace_succ, ih _ hV, ih _ hV, gaussian]

end
end CaioloFerroniHoster


/-! Rank-selected flags of the product lattice and of the coalesced matroid. -/

namespace CaioloFerroniHoster

open Finset Submodule
open scoped Classical

noncomputable section

variable {F V X : Type u} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
variable [Module.Finite F V] [Finite V] [Finite X]

/-- Frames of rank `r` below a specified frame. -/
abbrev FrameLayer (A : Frame F V X) (r : ℕ) :=
  {B : Frame F V X // B ≤ A ∧ frameRank B = r}

private def subspaceBelowEquiv (A : Submodule F V) (r : ℕ) :
    {B : Submodule F V // B ≤ A ∧ Module.finrank F B = r} ≃ SizedSubspace F A r :=
  {
    toFun := fun B => ⟨B.val.comap A.subtype,
      (Submodule.comapSubtypeEquivOfLe B.property.1).finrank_eq.trans B.property.2⟩
    invFun := fun B => ⟨B.val.map A.subtype, Submodule.map_subtype_le _ _,
      (Submodule.finrank_map_subtype_eq A B.val).trans B.property⟩
    left_inv := fun B => Subtype.ext (by
      change Submodule.map A.subtype (Submodule.comap A.subtype B.val) = B.val
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr B.property.1])
    right_inv := fun B => Subtype.ext <| (Submodule.MapSubtype.orderIso A).left_inv B.val
  }

private abbrev subsetsOfSize (A : Finset X) (t : ℕ) :=
  {B : Finset X // B ⊆ A ∧ B.card = t}

omit [Finite X] in
private theorem card_subsetsOfSize (A : Finset X) (t : ℕ) :
    Nat.card (subsetsOfSize A t) = A.card.choose t := by
  have h : (subsetsOfSize A t) ≃ ↥(A.powersetCard t) :=
    Equiv.subtypeEquivProp (by ext B; exact Finset.mem_powersetCard.symm)
  rw [Nat.card_congr h, Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard]

/-- Below `A`, separate a rank layer according to its geometric dimension. -/
private def frameLayerEquiv (A : Frame F V X) (r : ℕ) :
    FrameLayer A r ≃
      Σ i : Fin (r + 1),
        {B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
          subsetsOfSize A.2 (r - i.val) where
  toFun B := by
    have hr := B.property.2
    unfold frameRank at hr
    exact ⟨⟨Module.finrank F B.val.1, by omega⟩, ⟨B.val.1, B.property.1.1, rfl⟩,
      ⟨B.val.2, B.property.1.2, by change _ = r - Module.finrank F B.val.1; omega⟩⟩
  invFun := fun ⟨i, U, S⟩ => ⟨(U.val, S.val), ⟨U.property.1, S.property.1⟩, by
    have hi := i.isLt
    change Module.finrank F U.val + S.val.card = r
    rw [U.property.2, S.property.2]
    omega⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨U, hU, hr⟩, S, hS, hs⟩
    dsimp at hr
    subst i
    rfl

/-- Strict rank flags are counted from their largest chosen flat down. -/
def FrameFlag (A : Frame F V X) : List ℕ → Type u
  | [] => PUnit
  | r :: s => Σ B : FrameLayer A r, FrameFlag B.val s

instance frameFlag_finite (A : Frame F V X) (s : List ℕ) : Finite (FrameFlag A s) := by
  induction s generalizing A with
  | nil => change Finite PUnit; infer_instance
  | cons r s ih =>
    change Finite (Σ B : FrameLayer A r, FrameFlag B.val s)
    let _ (B : FrameLayer A r) : Finite (FrameFlag B.val s) := ih B.val
    infer_instance

theorem card_sigma_by_layer {A : Frame F V X} {r : ℕ} (f : FrameLayer A r → ℕ)
    (v : ℕ → ℕ → ℕ) (hf : ∀ B, f B = v (Module.finrank F B.val.1) B.val.2.card) :
    let _ := Fintype.ofFinite (FrameLayer A r)
    ∑ B : FrameLayer A r, f B =
      ∑ i ∈ range (r + 1),
        gaussian (Fintype.card F) (Module.finrank F A.1) i *
          A.2.card.choose (r - i) * v i (r - i) := by
  classical
  let _ := Fintype.ofFinite (FrameLayer A r)
  let _ (i : Fin (r + 1)) :=
    Fintype.ofFinite ({B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
      subsetsOfSize A.2 (r - i.val))
  let e := frameLayerEquiv A r
  calc
    _ = ∑ p : Σ i : Fin (r + 1),
          {B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
            subsetsOfSize A.2 (r - i.val), f (e.symm p) := by
          exact Fintype.sum_equiv e _ _ (by simp)
    _ = _ := by
      rw [Fintype.sum_sigma]
      have hinner (i : Fin (r + 1)) : (∑ d, f (e.symm ⟨i, d⟩)) =
          gaussian (Fintype.card F) (Module.finrank F A.1) i.val *
            A.2.card.choose (r - i.val) * v i.val (r - i.val) := by
        simp_rw [hf]
        have hd (d : {B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
            subsetsOfSize A.2 (r - i.val)) :
            Module.finrank F (e.symm ⟨i, d⟩).val.1 = i.val ∧
              (e.symm ⟨i, d⟩).val.2.card = r - i.val :=
          ⟨d.1.property.2, d.2.property.2⟩
        simp only [(hd _).1, (hd _).2, sum_const, card_univ, nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_congr (subspaceBelowEquiv A.1 i.val),
          card_sizedSubspace, card_subsetsOfSize]
        rfl
      simp_rw [hinner]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        gaussian (Fintype.card F) (Module.finrank F A.1) i *
          A.2.card.choose (r - i) * v i (r - i)) (r + 1)

theorem card_frameFlag (A : Frame F V X) (s : List ℕ) :
    Nat.card (FrameFlag A s) =
      productFlag (Fintype.card F) (Module.finrank F A.1) A.2.card s := by
  induction s generalizing A with
  | nil => change Nat.card PUnit = 1; exact Nat.card_unique
  | cons r s ih =>
    let _ := Fintype.ofFinite (FrameLayer A r)
    change Nat.card (Σ B : FrameLayer A r, FrameFlag B.val s) = _
    rw [Nat.card_sigma, productFlag]
    exact card_sigma_by_layer (A := A) (fun B => Nat.card (FrameFlag B.val s))
      (fun d t => productFlag (Fintype.card F) d t s) (fun B => ih B.val)

/-- Rank flags of actual flats, with a specified inclusive upper bound. -/
def FlatFlag {E : Type u} (M : Matroid E) (A : Set E) : List ℕ → Type u
  | [] => PUnit
  | r :: s => Σ B : {B : RankedFlat M r // B.val ⊆ A}, FlatFlag M B.val.val s

instance flatFlag_finite {E : Type*} [Finite E] (M : Matroid E) (A : Set E) (s : List ℕ) :
    Finite (FlatFlag M A s) := by
  induction s generalizing A with
  | nil => change Finite PUnit; infer_instance
  | cons r s ih =>
    change Finite (Σ B : {B : RankedFlat M r // B.val ⊆ A}, FlatFlag M B.val.val s)
    let _ (B : {B : RankedFlat M r // B.val ⊆ A}) : Finite (FlatFlag M B.val.val s) := ih _
    infer_instance

variable {B : Type*} (blocks : Blocks (F := F) (V := V) (X := X) B)

private def lowLayerEquiv (A : Frame F V X) {r : ℕ} (hr : r ≤ 3) :
    FrameLayer A r ≃ {C : RankedFlat (coalescedMatroid blocks) r // C.val ⊆ carrier A} :=
  Equiv.ofBijective (fun C =>
    let h := small_flat blocks (A := C.val) (by rw [C.property.2]; omega)
      (by rw [C.property.2]; intro h; omega)
    ⟨⟨carrier C.val, h.1, h.2.trans (congrArg Nat.cast C.property.2)⟩,
      carrier_mono C.property.1⟩) (by
    constructor
    · intro C D h
      exact Subtype.ext <| carrier_injective <| congrArg (fun S => S.val.val) h
    · intro C
      obtain ⟨D, hd, _, hc⟩ | h :=
        rankedFlat_description blocks (by omega) C.val
      · exact ⟨⟨D, carrier_le_iff.mp (hc ▸ C.property), hd⟩,
          Subtype.ext (Subtype.ext hc.symm)⟩
      · omega)

private def lowFlagEquiv (A : Frame F V X) (s : List ℕ) (hs : ∀ r ∈ s, r ≤ 3) :
    FrameFlag A s ≃ FlatFlag (coalescedMatroid blocks) (carrier A) s := by
  induction s generalizing A with
  | nil => exact Equiv.refl _
  | cons r s ih =>
    exact Equiv.sigmaCongr (lowLayerEquiv blocks A (hs r (by simp))) fun C =>
      ih C.val (fun t ht => hs t (List.mem_cons_of_mem _ ht))

theorem card_lowFlatFlag (A : Frame F V X) (s : List ℕ) (hs : ∀ r ∈ s, r ≤ 3) :
    Nat.card (FlatFlag (coalescedMatroid blocks) (carrier A) s) =
      productFlag (Fintype.card F) (Module.finrank F A.1) A.2.card s :=
  (Nat.card_congr (lowFlagEquiv blocks A s hs).symm).trans (card_frameFlag A s)

variable [Fintype X] [Finite B]

def topFrame : Frame F V X := (⊤, univ)

omit [Fintype F] [Module.Finite F V] [Finite V] [Finite X] in
theorem le_topFrame (A : Frame F V X) : A ≤ topFrame := ⟨le_top, subset_univ _⟩

omit [Fintype F] [Module.Finite F V] [Finite V] [Finite X] in
@[simp] theorem carrier_topFrame :
    carrier (topFrame : Frame F V X) = Set.univ := by
  ext e
  exact iff_of_true (le_topFrame (pointFrame e)) (Set.mem_univ _)

private abbrev OldLayer :=
  {A : FrameLayer (topFrame : Frame F V X) 4 // ∀ b, ¬ A.val ≤ blocks.frame b}

private abbrev RemovedLayer :=
  {A : FrameLayer (topFrame : Frame F V X) 4 // ¬ ∀ b, ¬ A.val ≤ blocks.frame b}

private def removedEquiv :
    (Σ b : B, FrameLayer (blocks.frame b) 4) ≃ RemovedLayer blocks :=
  Equiv.ofBijective (fun ⟨b, A⟩ => ⟨⟨A.val, le_topFrame _, A.property.2⟩,
    fun h => h b A.property.1⟩) (by
    constructor
    · rintro ⟨b, A⟩ ⟨c, C⟩ he
      have he' : A.val = C.val := congrArg (fun (D : RemovedLayer blocks) => D.val.val) he
      have hbc := blocks.unique_above_four (show 4 ≤ frameRank A.val by rw [A.property.2])
        A.property.1 (he'.symm ▸ C.property.1)
      subst c
      rw [Subtype.ext he']
    · intro A
      obtain ⟨b, hb⟩ : ∃ b, A.val.val ≤ blocks.frame b := by
        simpa only [not_forall, not_not] using A.property
      exact ⟨⟨b, ⟨A.val.val, hb, A.val.property.2⟩⟩, rfl⟩)

private def hyperplaneEquiv
    (hblock : ∀ b, Nonempty (FrameLayer (blocks.frame b) 4)) :
    OldLayer blocks ⊕ B ≃
      {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)} :=
  let oldMap (A : OldLayer blocks) := by
    have h := small_flat blocks (A := A.val.val) (by rw [A.val.property.2]) (fun _ => A.property)
    refine (⟨⟨carrier A.val.val, h.1, ?_⟩, carrier_mono A.val.property.1⟩ :
      {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)})
    rw [h.2, A.val.property.2]
  let blockMap (b : B) := by
    let A := (hblock b).some
    have h := block_flat blocks A.property.2 A.property.1
    exact (⟨⟨carrier (blocks.frame b), h.1, h.2⟩, carrier_mono (le_topFrame _)⟩ :
      {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)})
  Equiv.ofBijective (Sum.elim oldMap blockMap) (by
    constructor
    · intro A C hAC
      have h := congrArg (fun S => S.val.val) hAC
      rcases A with A | b <;> rcases C with C | c
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (carrier_injective h)))
      · have hc := carrier_injective h
        have ha := A.val.property.2
        change A.val.val = blocks.frame c at hc
        rw [hc, blocks.rank_five] at ha
        omega
      · have hc := carrier_injective h.symm
        have ha := C.val.property.2
        change C.val.val = blocks.frame b at hc
        rw [hc, blocks.rank_five] at ha
        omega
      · have hc := carrier_injective h
        exact congrArg Sum.inr (blocks.unique_above_four (by rw [blocks.rank_five]; decide)
          (le_refl _) hc.le)
    · intro S
      rcases rankedFlat_description blocks (le_refl 4) S.val with ⟨A, hA, hgood, hS⟩ | ⟨_, b, hb⟩
      · exact ⟨.inl ⟨⟨A, le_topFrame _, hA⟩, hgood rfl⟩,
          Subtype.ext (Subtype.ext hS.symm)⟩
      · exact ⟨.inr b, Subtype.ext (Subtype.ext hb.symm)⟩)

set_option maxHeartbeats 1500000 in
omit [Fintype F] in
theorem hyperplane_replacement_count
    (hblock : ∀ b, Nonempty (FrameLayer (blocks.frame b) 4))
    (s : List ℕ) (hs : ∀ r ∈ s, r ≤ 3) :
    Nat.card (FlatFlag (coalescedMatroid blocks) (carrier (topFrame : Frame F V X)) (4 :: s)) +
      Nat.card (Σ b : B, FrameFlag (blocks.frame b) (4 :: s)) =
    Nat.card (FrameFlag (topFrame : Frame F V X) (4 :: s)) +
      Nat.card (Σ b : B, FrameFlag (blocks.frame b) s) := by
  let good := Σ A : OldLayer blocks, FrameFlag A.val.val s
  let bad := Σ A : RemovedLayer blocks, FrameFlag A.val.val s
  let new := Σ b : B, FrameFlag (blocks.frame b) s
  have hactual :
      Nat.card (FlatFlag (coalescedMatroid blocks) (carrier (topFrame : Frame F V X)) (4 :: s)) =
        Nat.card good + Nat.card new := by
    rw [← Nat.card_sum]
    let fibers : OldLayer blocks ⊕ B → Type _ :=
      Sum.elim (fun A => FrameFlag A.val.val s) (fun b => FrameFlag (blocks.frame b) s)
    let target (C : {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)}) := FlatFlag (coalescedMatroid blocks) C.val.val s
    have fiberEquiv (A : OldLayer blocks ⊕ B) :
        fibers A ≃ target (hyperplaneEquiv blocks hblock A) := by
      cases A with
      | inl A => exact lowFlagEquiv blocks A.val.val s hs
      | inr b => exact lowFlagEquiv blocks (blocks.frame b) s hs
    exact Nat.card_congr (((Equiv.sumSigmaDistrib fibers).symm.trans
      (Equiv.sigmaCongr (hyperplaneEquiv blocks hblock) fiberEquiv)).symm)
  have hbase : Nat.card (FrameFlag (topFrame : Frame F V X) (4 :: s)) =
      Nat.card good + Nat.card bad := by
    rw [← Nat.card_sum]
    let e := Equiv.sumCompl (fun A : FrameLayer (topFrame : Frame F V X) 4 =>
      ∀ b, ¬ A.val ≤ blocks.frame b)
    let fibers (A : OldLayer blocks ⊕ RemovedLayer blocks) := FrameFlag (e A).val s
    exact Nat.card_congr (((Equiv.sumSigmaDistrib fibers).symm.trans
      (Equiv.sigmaCongr e (fun A => Equiv.refl (fibers A)))).symm)
  have hbad : Nat.card (Σ b : B, FrameFlag (blocks.frame b) (4 :: s)) =
      Nat.card bad :=
    Nat.card_congr ((Equiv.sigmaAssoc _).symm.trans
      (Equiv.sigmaCongr (removedEquiv blocks) (fun _ => Equiv.refl _)))
  dsimp only [new] at hactual
  rw [hactual, hbase, hbad]
  ac_rfl

end
end CaioloFerroniHoster


/-! The finite-field graph subspaces in the rank-five counterexample. -/

namespace CaioloFerroniHoster

open Polynomial
open scoped BigOperators

section Graphs

variable {F K : Type*} [Field F] [Field K] [Fintype F]
variable [Finite K] [Algebra F K]

/-- The polynomial for the chosen linear combination of Frobenius powers. -/
noncomputable def graphPolynomial {n : ℕ} (a : Fin n → K) : K[X] :=
  ∑ i : Fin n, C (a i) * X ^ ((Fintype.card F) ^ (i : ℕ))

/-- The linear transformation defining each graph in the construction. -/
noncomputable def graphMap {n : ℕ} (a : Fin n → K) : K →ₗ[F] K :=
  ∑ i : Fin n, a i • ((FiniteField.frobeniusAlgHom F K) ^ (i : ℕ)).toLinearMap

omit [Finite K] in
theorem graphMap_apply {n : ℕ} (a : Fin n → K) (t : K) :
    graphMap (F := F) a t = (graphPolynomial (F := F) a).eval t := by
  simp [graphMap, graphPolynomial, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom,
    pow_iterate, Polynomial.eval_finsetSum]

omit [Finite K] [Algebra F K] in
theorem graphPolynomial_coeff {n : ℕ} (a : Fin n → K) (i : Fin n) :
    (graphPolynomial (F := F) a).coeff ((Fintype.card F) ^ (i : ℕ)) = a i := by
  classical
  simp only [graphPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hn : Fintype.card F ^ (i : ℕ) ≠ Fintype.card F ^ (j : ℕ) :=
      fun h => hji (Fin.ext (Nat.pow_right_injective Fintype.one_lt_card h).symm)
    simp [hn]
  · simp

omit [Finite K] [Algebra F K] in
theorem graphPolynomial_ne_zero {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) :
    graphPolynomial (F := F) a ≠ 0 := by
  intro h
  apply ha
  funext i
  rw [← graphPolynomial_coeff (F := F) a i, h]
  rfl

omit [Finite K] [Algebra F K] in
theorem graphPolynomial_degree_le {n d : ℕ} (a : Fin n → K)
    (ha : ∀ i : Fin n, d < i.val → a i = 0) :
    (graphPolynomial (F := F) a).natDegree ≤ (Fintype.card F) ^ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hi : i.val ≤ d
  · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right Fintype.card_pos hi)
  · simp [ha i (Nat.lt_of_not_ge hi)]

omit [Finite K] in
private theorem graphMap_sub {n : ℕ} (a b : Fin n → K) :
    graphMap (F := F) a - graphMap (F := F) b = graphMap (F := F) (a - b) := by
  unfold graphMap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext x
  simp [sub_mul]

theorem graphMap_ker_finrank_le {n d : ℕ} {a : Fin n → K}
    (ha : a ≠ 0) (hd : ∀ i : Fin n, d < i.val → a i = 0) :
    Module.finrank F (LinearMap.ker (graphMap (F := F) a)) ≤ d := by
  have : Module.Finite F K := .of_finite
  let p := graphPolynomial (F := F) a
  have hp : p ≠ 0 := graphPolynomial_ne_zero ha
  let i : LinearMap.ker (graphMap (F := F) a) → p.rootSet K :=
    fun t => ⟨t, (mem_rootSet_of_ne hp).2 (by
      simp [p, aeval_def, ← graphMap_apply])⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun v : p.rootSet K => (v : K)) h)
  have hcard := (Nat.card_le_card_of_injective i hi).trans (p.ncard_rootSet_le K)
  rw [Module.natCard_eq_pow_finrank (K := F), ← Fintype.card_eq_nat_card] at hcard
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).1
    (hcard.trans (graphPolynomial_degree_le a hd))

/-- The graph plane indexed by its four coefficients. -/
noncomputable def graphSpace (a : Fin 4 → K) : Submodule F (K × K) :=
  (graphMap (F := F) a).graph

private noncomputable def graphEquiv {V : Type*} [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) : V ≃ₗ[F] f.graph where
  toFun x := ⟨(x, f x), rfl⟩
  invFun v := v.val.1
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext rfl ((f.mem_graph_iff v.val).1 v.property).symm)
  map_add' x y := Subtype.ext (Prod.ext rfl (f.map_add x y))
  map_smul' c x := Subtype.ext (Prod.ext rfl (f.map_smul c x))

omit [Finite K] in
theorem graphSpace_finrank (hK : Module.finrank F K = 4) (a : Fin 4 → K) :
    Module.finrank F (graphSpace (F := F) a) = 4 :=
  (graphEquiv (graphMap (F := F) a)).finrank_eq.symm.trans hK

private noncomputable def graphInfEquiv (f g : K →ₗ[F] K) :
    (f - g).ker ≃ₗ[F] (f.graph ⊓ g.graph : Submodule F (K × K)) where
  toFun t := ⟨(t, f t), rfl, (sub_eq_zero.1 (LinearMap.mem_ker.1 t.property))⟩
  invFun z := ⟨z.val.1, LinearMap.mem_ker.2 <| sub_eq_zero.2 <|
    ((f.mem_graph_iff _).1 z.property.1).symm.trans ((g.mem_graph_iff _).1 z.property.2)⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl ((f.mem_graph_iff _).1 z.property.1).symm)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (f.map_add ..))
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (f.map_smul ..))

theorem graphSpace_inf_finrank {a b : Fin 4 → K} (hab : a ≠ b) (d : ℕ)
    (hd : ∀ i : Fin 4, d < i.val → a i = b i) :
    Module.finrank F (graphSpace (F := F) a ⊓ graphSpace (F := F) b :
      Submodule F (K × K)) ≤ d := by
  rw [graphSpace, graphSpace, ← (graphInfEquiv _ _).finrank_eq, graphMap_sub]
  exact graphMap_ker_finrank_le (sub_ne_zero.mpr hab) fun i hi => sub_eq_zero.2 (hd i hi)

theorem graphSpace_injective (hK : Module.finrank F K = 4) :
    Function.Injective (graphSpace (F := F) (K := K)) := by
  intro a b he
  by_contra hn
  have h := graphSpace_inf_finrank (F := F) hn 3 (fun i hi => by omega)
  rw [he, inf_idem, graphSpace_finrank hK] at h
  omega

theorem graphSpace_inf_same_label {a b : Fin 4 → K} (hab : a ≠ b) (hlabel : a 3 = b 3) :
    Module.finrank F (graphSpace (F := F) a ⊓ graphSpace (F := F) b :
      Submodule F (K × K)) ≤ 2 :=
  graphSpace_inf_finrank hab 2 fun i hi => by
    have he : i = 3 := Fin.ext (by have := i.isLt; omega)
    simpa only [he] using hlabel

end Graphs
end CaioloFerroniHoster


/-!
# The Caiolo–Ferroni–Hoster counterexample family

Theorem 4.9 and the recurrences of Propositions 4.6–4.7 refer to the
characteristic-kernel invariants of the lattice of flats (arXiv:2605.28474v1).
The construction follows the hyperplane-coalescence method of Bérczi, Coron,
Eur, and Li (arXiv:2610.17135v1), applied to the dual invariants.
-/

namespace CaioloFerroniHoster

open Finset Submodule Polynomial
open scoped Classical BigOperators

noncomputable section

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

private def geometryBlocks (hK : Module.finrank F K = 4) :
    Blocks (F := F) (V := K × K) (X := K) (Fin 4 → K) where
  frame a := (graphSpace a, {a 3})
  rank_five a := by
    change Module.finrank F (graphSpace a : Submodule F (K × K)) + ({a 3} : Finset K).card = 5
    rw [graphSpace_finrank hK, card_singleton]
  inf_rank_le {a b} hab := by
    change Module.finrank F (graphSpace a ⊓ graphSpace b : Submodule F (K × K)) +
      (({a 3} : Finset K) ∩ {b 3}).card ≤ 3
    by_cases he : a 3 = b 3
    · have hr := graphSpace_inf_same_label (F := F) hab he
      rw [he, inter_self, card_singleton]
      omega
    · have hr := graphSpace_inf_finrank (F := F) hab 3 (fun i hi => by omega)
      have hi : ({a 3} : Finset K) ∩ {b 3} = ∅ := by simp [he]
      rwa [hi, card_empty, add_zero]

private theorem geometryBlocks_cover_four (hK : Module.finrank F K = 4) (a : Fin 4 → K) :
    Nonempty (FrameLayer ((geometryBlocks hK).frame a) 4) := by
  refine ⟨⟨(graphSpace a, ∅), ⟨le_rfl, empty_subset _⟩, ?_⟩⟩
  change Module.finrank F (graphSpace a : Submodule F (K × K)) + (∅ : Finset K).card = 4
  rw [graphSpace_finrank hK, card_empty, add_zero]

/-- The actual simple rank-five matroid, built from its independent sets. -/
def witness (hK : Module.finrank F K = 4) : Matroid (Point F (K × K) K) :=
  coalescedMatroid (geometryBlocks hK)

/-- Simplicity expressed via independence of every set of at most two points. -/
def IsSimple {P : Type*} (M : Matroid P) : Prop :=
  ∀ (I : Finset P), I.card ≤ 2 → M.Indep (I : Set P)

theorem witness_simple (hK : Module.finrank F K = 4) : IsSimple (witness hK) := by
  intro I hI
  apply indep_of_free_of_card_le_four (geometryBlocks hK) _ (hI.trans (by decide))
  induction I using Finset.induction_on with
  | empty => simp [freeIndependent, spanPoints]
  | @insert e I he ih =>
    rw [Finset.card_insert_of_notMem he] at hI
    have hfree := ih (by omega)
    refine (freeIndependent_insert hfree).2 (Or.inr ?_)
    intro hc
    have hr : frameRank (spanPoints I) ≤ 1 := (span_rank_le_card I).trans (by omega)
    have hle : pointFrame e ≤ spanPoints I := hc
    have hEq : pointFrame e = spanPoints I := by
      by_contra hn
      have h := frameRank_strictMono (lt_of_le_of_ne hle hn)
      rw [pointFrame_rank] at h
      omega
    obtain hzero | hone : I.card = 0 ∨ I.card = 1 := by omega
    · have hh := congrArg frameRank hEq
      rw [pointFrame_rank, hfree, hzero] at hh
      contradiction
    · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hone
      subst I
      rw [show spanPoints {f} = pointFrame f by simp [spanPoints]] at hEq
      have hpoint : Function.Injective (pointFrame (F := F) (V := K × K) (X := K)) := by
        intro x y hh
        cases x <;> cases y
        · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst hh))
        · have hz := congrArg Prod.snd hh
          simp [pointFrame] at hz
        · have hz := congrArg Prod.snd hh
          simp [pointFrame] at hz
        · exact congrArg Sum.inr (Finset.singleton_injective (congrArg Prod.snd hh))
      exact he (hpoint hEq ▸ mem_singleton_self f)

private theorem witness_rank (hK : Module.finrank F K = 4) (hk : 5 ≤ Fintype.card K) :
    (witness hK).eRank = 5 := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset K)) (by simpa using hk)
  let J : Finset (Point F (K × K) K) := A.map ⟨Sum.inr, Sum.inr_injective⟩
  have hj : J.card = 5 := by simpa [J] using hA.2
  have hs : spanPoints J = (⊥, A) := by
    apply le_antisymm
    · rw [spanPoints_le]
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
      exact ⟨le_rfl, singleton_subset_iff.mpr hx⟩
    · refine ⟨bot_le, ?_⟩
      intro x hx
      have he : (Sum.inr x : Point F (K × K) K) ∈ J := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact (spanPoints_le.mp (le_refl (spanPoints J)) he).2 (mem_singleton_self x)
  have hbase : (witness hK).Indep (J : Set _) := by
    refine (coalescedMatroid_indep (geometryBlocks hK)).2 ⟨?_, hj.le, ?_⟩
    · rw [freeIndependent, hs, hj]
      change Module.finrank F (⊥ : Submodule F (K × K)) + A.card = 5
      rw [finrank_bot, zero_add, hA.2]
    · intro b hb
      rw [hs] at hb
      have h := Finset.card_le_card hb.2
      change A.card ≤ ({b 3} : Finset K).card at h
      rw [hA.2, card_singleton] at h
      omega
  have hcl := hbase.isBasis_closure
  have hu : (witness hK).closure J = (witness hK).E := by
    refine le_antisymm ((witness hK).closure_subset_ground _) ?_
    intro e he
    by_contra hnot
    have heJ : e ∉ J := fun h => hnot ((witness hK).subset_closure _ hbase.subset_ground h)
    have hi := (hbase.notMem_closure_iff_of_notMem heJ he).mp hnot
    have hcard := ((coalescedMatroid_indep (geometryBlocks hK)).mp
      (Finset.coe_insert e J ▸ hi)).2.1
    rw [Finset.card_insert_of_notMem heJ, hj] at hcard
    omega
  rw [hu] at hcl
  rw [Matroid.eRank_def, ← hcl.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard, hj]
  rfl

private theorem gaussian_rat (q : ℕ) (d i : ℕ) :
    ((gaussian q d i : ℕ) : ℚ) = gaussian (q : ℚ) d i := by
  induction d generalizing i with
  | zero => simp [gaussian]
  | succ d ih => cases i <;> simp [gaussian, ih]

private theorem productFlag_rat (q d t : ℕ) (s : List ℕ) :
    ((productFlag q d t s : ℕ) : ℚ) = productFlag (q : ℚ) d t s := by
  induction s generalizing d t with
  | nil => simp [productFlag]
  | cons r s ih => simp [productFlag, Nat.cast_sum, gaussian_rat, ih]

private theorem auxChoose_rat (q i : ℕ) (hi : i ≤ q ^ 4) :
    auxChoose (q : ℚ) i = (Nat.choose (q ^ 4) i : ℚ) := by
  have hn : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [auxChoose, div_eq_iff_mul_eq hn, ← Nat.cast_mul, Nat.mul_comm ((q ^ 4).choose i),
    ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Nat.cast_sub (show j ≤ q ^ 4 by grind), Nat.cast_pow]

private theorem flag_count (hK : Module.finrank F K = 4)
    (hq : 4 ≤ (Fintype.card F) ^ 4) (s : List ℕ)
    (hs : ∀ r ∈ s, r ≤ 4) (ht : ∀ r ∈ s.tail, r ≤ 3) :
    (Nat.card (FlatFlag (witness hK) Set.univ s) : ℚ) =
      coalescedFlag (Fintype.card F : ℚ) s := by
  let q := Fintype.card F
  have hdim : Module.finrank F (K × K) = 8 := by rw [Module.finrank_prod, hK]
  have hsize : Fintype.card K = q ^ 4 := by
    rw [Module.card_eq_pow_finrank (K := F), hK]
  have hcfg : Fintype.card (Fin 4 → K) = q ^ 16 := by
    rw [Fintype.card_fun, Fintype.card_fin, hsize, ← pow_mul]
  let g := geometryBlocks hK
  let A : Frame F (K × K) K := topFrame
  have hdimA : Module.finrank F A.1 = 8 := (finrank_top _ _).trans hdim
  have hcardA : A.2.card = q ^ 4 := (Finset.card_univ).trans hsize
  cases s with
  | nil => simp [FlatFlag, coalescedFlag]
  | cons r s =>
    have hr := hs r (by simp)
    by_cases h4 : r = 4
    · subst r
      have h := hyperplane_replacement_count g (geometryBlocks_cover_four hK) s ht
      have hsum (t : List ℕ) : Nat.card (Σ b : Fin 4 → K, FrameFlag (g.frame b) t) =
          q ^ 16 * productFlag q 4 1 t := by
        rw [Nat.card_sigma]
        simp only [card_frameFlag, show ∀ b, Module.finrank F (g.frame b).1 = 4 from
          graphSpace_finrank hK, show ∀ b, (g.frame b).2.card = 1 from fun _ => card_singleton _,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcfg, Nat.cast_id]
        rfl
      rw [hsum, hsum, card_frameFlag, hdimA, hcardA, carrier_topFrame] at h
      have hre := congrArg (fun n : ℕ => (n : ℚ)) h
      push_cast [productFlag_rat] at hre
      rw [coalescedFlag, witness]
      have hstep (d t : ℕ) : productFlag (q : ℚ) d t (4 :: s) =
          ∑ i ∈ range (4 + 1), gaussian (q : ℚ) d i * (Nat.choose t (4 - i) : ℚ) *
            productFlag (q : ℚ) i (4 - i) s := rfl
      rw [hstep 4 1, hstep 8 (q ^ 4)] at hre
      simp only [Finset.sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub] at hre ⊢
      have ha (i : ℕ) (hi : i ≤ 4) := auxChoose_rat q i (hi.trans hq)
      rw [ha 4 (by decide), ha 3 (by decide), ha 2 (by decide)]
      have hgg : gaussian (q : ℚ) 4 4 = 1 := by norm_num [gaussian]
      have hc0 : Nat.choose 1 4 = 0 := by decide
      have hc1 : Nat.choose 1 3 = 0 := by decide
      have hc2 : Nat.choose 1 2 = 0 := by decide
      simp only [hc0, hc1, hc2, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_one, Nat.cast_pow, mul_zero, zero_mul, mul_one, one_mul, zero_add, hgg] at hre
      split_ifs
      all_goals first | contradiction | linear_combination hre
    · have hu : ∀ i ∈ r :: s, i ≤ 3 := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact ht i hi
      rw [← carrier_topFrame (F := F) (V := K × K) (X := K), witness,
        card_lowFlatFlag g A _ hu, hdimA, hcardA, productFlag_rat, productFlag, coalescedFlag]
      simp only [h4, ite_false]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [auxChoose_rat q (r - i) (Nat.sub_le .. |>.trans (hr.trans hq))]

end


section ExplicitWitness

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev BaseField := GaloisField 17 1

private noncomputable local instance : Fintype BaseField := Fintype.ofFinite _

private abbrev ExtensionField := FiniteField.Extension BaseField 17 4

private noncomputable local instance : Fintype ExtensionField := Fintype.ofFinite _

abbrev WitnessGround := Point BaseField (ExtensionField × ExtensionField) ExtensionField

noncomputable def witness17 : Matroid WitnessGround :=
  witness (FiniteField.finrank_extension BaseField 17 4)

theorem witness17_spec :
    witness17.E = Set.univ ∧ witness17.Loopless ∧ witness17.eRank = 5 ∧
      ∀ s : List ℕ, (∀ r ∈ s, r ≤ 4) → (∀ r ∈ s.tail, r ≤ 3) →
        (Nat.card (FlatFlag witness17 Set.univ s) : ℚ) = coalescedFlag (17 : ℚ) s := by
  have hK : Module.finrank BaseField ExtensionField = 4 :=
    FiniteField.finrank_extension BaseField 17 4
  have hF : Fintype.card BaseField = 17 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 17 1 (by decide)]
    norm_num
  have hsize : Fintype.card ExtensionField = 17 ^ 4 := by
    rw [Module.card_eq_pow_finrank (K := BaseField), hK, hF]
  have hground : witness17.E = Set.univ := coalescedMatroid_ground _
  have hsimple : IsSimple witness17 := witness_simple hK
  refine ⟨hground, ?_, witness_rank hK (by rw [hsize]; decide), ?_⟩
  · exact Matroid.loopless_iff_forall_isNonloop.2 fun e _ =>
      Matroid.indep_singleton.1 (by
        simpa only [Finset.coe_singleton] using hsimple {e} (by simp))
  · intro s hs ht
    have h := flag_count hK (by rw [hF]; decide) s hs ht
    rw [hF] at h
    exact h

end ExplicitWitness

end CaioloFerroniHoster

namespace InverseKLTuran

open OMA.S_arxiv_2609_13417
open Finset Polynomial
open scoped Classical BigOperators

noncomputable section

abbrev Flat {E : Type*} (M : Matroid E) := {F : Set E // M.IsFlat F}

def rk {E : Type*} {M : Matroid E} (F : Flat M) : ℕ := (M.eRk F.val).toNat

theorem finite_eRk {E : Type*} [Finite E] (M : Matroid E) (X : Set E) :
    M.eRk X ≠ ⊤ :=
  ((M.eRk_le_encard X).trans_lt (Set.toFinite X).encard_lt_top).ne

theorem coe_rk {E : Type*} [Finite E] {M : Matroid E} (F : Flat M) :
    (rk F : ℕ∞) = M.eRk F.val := ENat.natCast_toNat (finite_eRk M F.val)

theorem rk_strictMono {E : Type*} [Finite E] {M : Matroid E} : StrictMono (rk (M := M)) := by
  intro F G hFG
  obtain ⟨x, hxG, hxF⟩ := Set.exists_of_ssubset (show F.val ⊂ G.val from hFG)
  have hx : x ∈ M.E \ M.closure F.val := ⟨G.property.subset_ground hxG, by simpa only [F.property.closure] using hxF⟩
  have h := M.eRk_mono (Set.insert_subset hxG hFG.le)
  rw [M.eRk_insert_eq_add_one hx, ← coe_rk F, ← coe_rk G, ← Nat.cast_one (R := ℕ∞),
    ← Nat.cast_add, ENat.natCast_le_natCast] at h
  omega

def below {E : Type*} [Finite E] {M : Matroid E} (Y : Flat M) : Finset (Flat M) :=
  letI := Fintype.ofFinite (Flat M)
  univ.filter (· ≤ Y)

@[simp] theorem mem_below {E : Type*} [Finite E] {M : Matroid E} {F Y : Flat M} :
    F ∈ below Y ↔ F ≤ Y := by simp [below]

def interval {E : Type*} [Finite E] {M : Matroid E} (F Y : Flat M) : Finset (Flat M) :=
  (below Y).filter (F ≤ ·)

@[simp] theorem mem_interval {E : Type*} [Finite E] {M : Matroid E} {F G Y : Flat M} :
    G ∈ interval F Y ↔ F ≤ G ∧ G ≤ Y := by simp [interval, and_comm]

theorem sum_triangle {E R : Type*} [Finite E] [AddCommMonoid R] {M : Matroid E}
    (Y : Flat M) (f : Flat M → Flat M → R) :
    (∑ G ∈ below Y, ∑ F ∈ below G, f F G) = ∑ F ∈ below Y, ∑ G ∈ interval F Y, f F G := by
  calc
    _ = ∑ G ∈ below Y, ∑ F ∈ below Y, if F ≤ G then f F G else 0 := by
      refine Finset.sum_congr rfl fun G hG => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext F
      simp only [mem_filter, mem_below]
      exact ⟨fun h => ⟨h.trans (mem_below.mp hG), h⟩, And.right⟩
    _ = _ := by rw [Finset.sum_comm]; simp only [interval, Finset.sum_filter]

theorem restrict_flat_iff {E : Type*} {M : Matroid E} (Y : Flat M) (F : Set E) :
    (M.restrict Y.val).IsFlat F ↔ M.IsFlat F ∧ F ⊆ Y.val := by
  have hc (h : F ⊆ Y.val) : (M.restrict Y.val).closure F = M.closure F := by
    rw [M.restrict_closure_eq h Y.property.subset_ground, Set.inter_eq_left.mpr]
    rw [← Y.property.closure]
    exact M.closure_mono h
  constructor
  · intro h
    exact ⟨Matroid.isFlat_iff_closure_eq.mpr ((hc h.subset_ground).symm.trans h.closure), h.subset_ground⟩
  · rintro ⟨h, hFY⟩
    exact Matroid.isFlat_iff_closure_eq.mpr ((hc hFY).trans h.closure)

theorem contract_rank_add {E : Type*} (M : Matroid E) {F X : Set E}
    (hF : F ⊆ M.E) (hX : X ⊆ M.E \ F) :
    (M.contract F).eRk X + M.eRk F = M.eRk (X ∪ F) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis F hF
  obtain ⟨J, hJ⟩ := (M.contract F).exists_isBasis X (by simpa using hX)
  have hJI := hI.contract_indep_iff.mp hJ.indep
  have hcl := hJ.subset_closure
  rw [Matroid.contract_closure_eq] at hcl
  have hJF : M.IsBasis (J ∪ I) (X ∪ F) := by
    refine hJI.1.isBasis_of_subset_of_subset_closure
      (Set.union_subset_union hJ.subset hI.subset) ?_
    rw [M.closure_union_congr_right hI.closure_eq_closure]
    exact Set.union_subset (hcl.trans Set.sdiff_subset)
      (M.subset_closure_of_subset Set.subset_union_right
        (Set.union_subset (hJ.subset.trans (hX.trans Set.sdiff_subset)) hF))
  rw [← hJF.encard_eq_eRk, ← hJ.encard_eq_eRk, ← hI.encard_eq_eRk,
    Set.encard_union_eq (hJI.2.symm.mono_right hI.subset)]

theorem contract_restrict_rank_add {E : Type*} [Finite E] {M : Matroid E}
    {F Y : Flat M} (hFY : F ≤ Y) {X : Set E} (hX : X ⊆ Y.val \ F.val) :
    (((M.restrict Y.val).contract F.val).eRk X).toNat + rk F = (M.eRk (X ∪ F.val)).toNat := by
  have h := contract_rank_add (M.restrict Y.val) hFY hX
  rw [M.restrict_eRk_eq hFY, M.restrict_eRk_eq (Set.union_subset (hX.trans Set.sdiff_subset) hFY)] at h
  have h' := congrArg ENat.toNat h
  rwa [ENat.toNat_add (finite_eRk _ _) (finite_eRk _ _)] at h'

def closeAbove {E : Type*} {M : Matroid E} (F : Flat M) (A : Finset E) : Flat M :=
  ⟨M.closure ((A : Set E) ∪ F.val), M.isFlat_closure _⟩

def subsets {E : Type*} [Fintype E] (X : Set E) : Finset (Finset E) := X.toFinset.powerset

@[simp] theorem mem_subsets {E : Type*} [Fintype E] {X : Set E} {A : Finset E} :
    A ∈ subsets X ↔ (A : Set E) ⊆ X := by simp [subsets, ← Finset.coe_subset]

def weight {E : Type*} [Fintype E] {M : Matroid E} (F G : Flat M) : ℤ :=
  ∑ A ∈ (subsets (G.val \ F.val)).filter (fun A => closeAbove F A = G), (-1 : ℤ) ^ A.card

theorem closeAbove_mem {E : Type*} [Fintype E] {M : Matroid E} {F Y : Flat M} (hFY : F ≤ Y)
    {A : Finset E} (hA : A ∈ subsets (Y.val \ F.val)) : closeAbove F A ∈ interval F Y := by
  have hAU := Set.union_subset ((mem_subsets.mp hA).trans Set.sdiff_subset) hFY
  apply mem_interval.mpr
  refine ⟨M.subset_closure_of_subset Set.subset_union_right (hAU.trans Y.property.subset_ground), ?_⟩
  exact (M.closure_mono hAU).trans Y.property.closure.subset

theorem weight_group {E R : Type*} [Fintype E] [Ring R] {M : Matroid E} {F Y : Flat M}
    (hFY : F ≤ Y) (f : Flat M → R) :
    (∑ A ∈ subsets (Y.val \ F.val), ((-1 : ℤ) ^ A.card : R) * f (closeAbove F A)) =
      ∑ G ∈ interval F Y, (weight F G : R) * f G := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := closeAbove F) (t := interval F Y)
    (fun _ hA => closeAbove_mem hFY hA)]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hGY := (mem_interval.mp hG).2
  have hsets : (subsets (Y.val \ F.val)).filter (fun A => closeAbove F A = G) =
      (subsets (G.val \ F.val)).filter (fun A => closeAbove F A = G) := by
    ext A
    simp only [mem_filter, mem_subsets]
    refine ⟨fun ⟨hA, hc⟩ => ⟨?_, hc⟩, fun ⟨hA, hc⟩ => ⟨?_, hc⟩⟩
    · have hAU := (Set.union_subset (hA.trans Set.sdiff_subset) (hFY : F.val ⊆ Y.val)).trans
        Y.property.subset_ground
      have hAG : (A : Set E) ⊆ (closeAbove F A).val := M.subset_closure_of_subset Set.subset_union_left hAU
      exact Set.subset_sdiff.mpr ⟨hc ▸ hAG, (Set.subset_sdiff.mp hA).2⟩
    · exact hA.trans (Set.sdiff_subset_sdiff_left hGY)
  rw [weight, Int.cast_sum, Finset.sum_mul, ← hsets]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [(Finset.mem_filter.mp hA).2, Int.cast_pow]

theorem sum_weight {E : Type*} [Fintype E] {M : Matroid E} {F Y : Flat M} (hFY : F ≤ Y) :
    (∑ G ∈ interval F Y, weight F G) = if F = Y then 1 else 0 := by
  have h := weight_group hFY (fun _ => (1 : ℤ))
  simp only [Int.cast_id, mul_one] at h
  have cancel (S : Set E) :
      (∑ A ∈ subsets S, (-1 : ℤ) ^ A.card) = if S = ∅ then 1 else 0 := by
    simp only [subsets, Finset.sum_powerset_neg_one_pow_card, Set.toFinset_eq_empty]
  rw [← h, cancel]
  apply if_congr _ rfl rfl
  rw [Set.sdiff_eq_empty]
  exact ⟨fun h => le_antisymm hFY h, fun h => h ▸ le_rfl⟩

theorem reverse_coeff (r : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    (reverseAt r p).coeff k = if k ≤ r then p.coeff (r - k) else 0 := by
  rw [reverseAt, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ r
  · rw [if_pos hk, Finset.sum_eq_single (r - k)]
    · rw [coeff_C_mul_X_pow, if_pos (by omega : k = r - (r - k))]
    · intro i hi hij
      rw [Finset.mem_range] at hi
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hk]
    exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow, if_neg (by omega)]

theorem reverse_sum {ι : Type*} (r : ℕ) (s : Finset ι) (p : ι → Polynomial ℤ) :
    reverseAt r (∑ i ∈ s, p i) = ∑ i ∈ s, reverseAt r (p i) := by
  ext k
  simp only [reverse_coeff, Polynomial.finsetSum_coeff]
  split_ifs <;> simp

theorem reverse_monomial {r j : ℕ} (a : ℤ) (hj : j ≤ r) :
    reverseAt r (C a * X ^ j) = C a * X ^ (r - j) := by
  ext k
  simp only [reverse_coeff, coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · simp only [if_pos hk, show (r - k = j) ↔ (k = r - j) by omega]
  · rw [if_neg hk, if_neg (by omega)]

theorem contract_rev_char {n : ℕ} {M : FiniteMatroid n} {F Y : Flat M} (hFY : F ≤ Y) :
    let N := (M.restrict Y.val).contract F.val
    reverseAt (rankNat N) (characteristic N) =
      ∑ G ∈ interval F Y, C (weight F G) * X ^ (rk G - rk F) := by
  dsimp only
  let N := (M.restrict Y.val).contract F.val
  have hE : N.E = Y.val \ F.val := rfl
  have hindex :
      ((univ : Finset (Fin n)).powerset.filter (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ N.E)) =
        subsets N.E := by ext; simp
  have hn : rankNat N + rk F = rk Y := by
    have h := contract_restrict_rank_add hFY (X := N.E) hE.le
    rwa [← Matroid.eRank_def, show N.E ∪ F.val = Y.val from hE ▸ Set.sdiff_union_of_subset hFY] at h
  change reverseAt (rankNat N) (characteristic N) = _
  rw [characteristic, hindex, hE, reverse_sum]
  calc
    _ = ∑ A ∈ subsets (Y.val \ F.val), C ((-1 : ℤ) ^ A.card) * X ^ (rk (closeAbove F A) - rk F) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hRank := contract_restrict_rank_add hFY (mem_subsets.mp hA)
      have hc : (N.eRk (A : Set (Fin n))).toNat + rk F = rk (closeAbove F A) := by
        change _ = (M.eRk (M.closure ((A : Set (Fin n)) ∪ F.val))).toNat
        rw [Matroid.eRk_closure_eq]
        exact hRank
      have hle := rk_strictMono.monotone (mem_interval.mp (closeAbove_mem hFY hA)).2
      have hsign : (-1 : Polynomial ℤ) ^ A.card = C ((-1 : ℤ) ^ A.card) := by simp
      rw [hsign, reverse_monomial _ (Nat.sub_le ..)]
      rw [show rankNat N - (rankNat N - (N.eRk (A : Set (Fin n))).toNat) =
        rk (closeAbove F A) - rk F by omega]
    _ = _ := by
      have hC (a : ℤ) : C a = (a : Polynomial ℤ) := by
        simpa only [Int.cast_id] using Polynomial.C_eq_intCast (R := ℤ) a
      simpa only [hC, Int.cast_pow] using
        (weight_group hFY (fun G => (X : Polynomial ℤ) ^ (rk G - rk F)))

theorem sum_flats_restrict {n : ℕ} {M : FiniteMatroid n} (Y : Flat M)
    (f : Set (Fin n) → Polynomial ℤ) :
    (∑ A ∈ flats (M.restrict Y.val), f (A : Set (Fin n))) = ∑ F ∈ below Y, f F.val := by
  have hflat (A : Finset (Fin n)) : A ∈ flats (M.restrict Y.val) ↔
      M.IsFlat (A : Set (Fin n)) ∧ (A : Set (Fin n)) ⊆ Y.val := by
    simp [flats, restrict_flat_iff]
  refine Finset.sum_bij' (fun A h => ⟨A, ((hflat A).mp h).1⟩) (fun F _ => F.val.toFinset)
    (fun A h => mem_below.mpr ((hflat A).mp h).2)
    (fun F h => (hflat _).mpr (by simpa using And.intro F.property (mem_below.mp h))) ?_ ?_ ?_
  · intro A h
    simp
  · intro F h
    exact Subtype.ext (Set.coe_toFinset _)
  · intros
    rfl

end

end InverseKLTuran

namespace InverseKLTuran

open OMA.S_arxiv_2609_13417
open Finset Polynomial
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ} {M : FiniteMatroid n}

def signedQ (Q : FiniteMatroid n → Polynomial ℤ) (Y : Flat M) : Polynomial ℤ :=
  C ((-1 : ℤ) ^ rk Y) * Q (M.restrict Y.val)

/-- The contribution from subsets whose closure is the given flat. -/
def middle (Q : FiniteMatroid n → Polynomial ℤ) (G : Flat M) : Polynomial ℤ :=
  ∑ F ∈ below G, signedQ Q F * (C (weight F G) * X ^ (rk G - rk F))

theorem middle_sum {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) :
    C ((-1 : ℤ) ^ rk Y) * reverseAt (rk Y) (Q (M.restrict Y.val)) =
      ∑ G ∈ below Y, middle Q G := by
  letI := hM
  have hY : (M.restrict Y.val).Loopless := (M.restrict_isRestriction Y.val Y.property.subset_ground).loopless
  have h := (hQ _ hY).2.2
  change (-1 : Polynomial ℤ) ^ rk Y * reverseAt (rk Y) (Q (M.restrict Y.val)) = _ at h
  rw [sum_flats_restrict Y (fun F =>
    (-1 : Polynomial ℤ) ^ rankNat ((M.restrict Y.val).restrict F) *
      Q ((M.restrict Y.val).restrict F) *
      reverseAt (rankNat ((M.restrict Y.val).contract F)) (characteristic ((M.restrict Y.val).contract F)))] at h
  simp only [middle, map_pow, map_neg, map_one]
  rw [sum_triangle, h]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFY := mem_below.mp hF
  rw [Matroid.restrict_restrict_eq _ hFY, contract_rev_char hFY, Finset.mul_sum]
  simp only [signedQ, map_pow, map_neg, map_one]
  rfl

/-- Summing the same contributions with a rank shift recovers the signed polynomial. -/
theorem weighted_middle_sum (Q : FiniteMatroid n → Polynomial ℤ) (Y : Flat M) :
    signedQ Q Y = ∑ G ∈ below Y, middle Q G * X ^ (rk Y - rk G) := by
  symm
  simp only [middle, Finset.sum_mul]
  rw [sum_triangle]
  calc
    _ = ∑ F ∈ below Y, (signedQ Q F * X ^ (rk Y - rk F)) *
        C (∑ G ∈ interval F Y, weight F G) := by
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G hG => ?_
      have ⟨hFG, hGY⟩ := mem_interval.mp hG
      have hF' := rk_strictMono.monotone hFG
      have hG' := rk_strictMono.monotone hGY
      have hadd : rk G - rk F + (rk Y - rk G) = rk Y - rk F := by omega
      rw [← hadd, pow_add]
      ring
    _ = _ := by
      rw [Finset.sum_eq_single Y]
      · simp [sum_weight (le_rfl : Y ≤ Y)]
      · intro F hF hne
        simp [sum_weight (mem_below.mp hF), hne]
      · simp

def proper (Y : Flat M) : Finset (Flat M) := (below Y).erase Y

@[simp] theorem mem_proper {G Y : Flat M} : G ∈ proper Y ↔ G < Y := by
  simp [proper, lt_iff_le_and_ne, and_comm]

theorem sum_below_split {R : Type*} [AddCommMonoid R] (Y : Flat M) (f : Flat M → R) :
    ∑ G ∈ below Y, f G = f Y + ∑ G ∈ proper Y, f G := by
  rw [add_comm]
  exact (Finset.sum_erase_add _ _ (mem_below.mpr le_rfl)).symm

theorem q_coeff_zero {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) {k : ℕ} (hk : 0 < k) (hr : rk Y ≤ 2 * k) :
    (Q (M.restrict Y.val)).coeff k = 0 := by
  letI := hM
  have h := hQ _ ((M.restrict_isRestriction Y.val Y.property.subset_ground).loopless)
  change (rk Y = 0 → _) ∧ (0 < rk Y → _) ∧ _ at h
  by_cases h0 : rk Y = 0
  · rw [h.1 h0, Polynomial.coeff_one, if_neg hk.ne']
  · have hd := h.2.1 (by omega)
    change 2 * (Q (M.restrict Y.val)).natDegree < rk Y at hd
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

abbrev b (Q : FiniteMatroid n → Polynomial ℤ) (Y : Flat M) (k : ℕ) : ℤ :=
  (middle Q Y).coeff k

theorem b_above {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) {k : ℕ} (hk : rk Y < k) : b Q Y k = 0 := by
  induction hr : rk Y using Nat.strong_induction_on generalizing Y with
  | h r ih =>
    have h := congrArg (fun p : Polynomial ℤ => p.coeff k) (middle_sum hQ hM Y)
    simp only [coeff_C_mul, reverse_coeff, if_neg (not_le.mpr hk), mul_zero,
      finsetSum_coeff, coeff_add, sum_below_split] at h
    have hs : ∑ G ∈ proper Y, b Q G k = 0 :=
      Finset.sum_eq_zero fun G hG => ih (rk G) (hr ▸ rk_strictMono (mem_proper.mp hG)) G
        ((rk_strictMono (mem_proper.mp hG)).trans hk) rfl
    simpa only [hs, add_zero] using h.symm

theorem b_reflect {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) {k : ℕ} (hk : k ≤ rk Y) : b Q Y (rk Y - k) = b Q Y k := by
  induction hr : rk Y using Nat.strong_induction_on generalizing Y k with
  | h r ih =>
    have hT := congrArg (fun p : Polynomial ℤ => p.coeff (rk Y - k)) (middle_sum hQ hM Y)
    have hA := congrArg (fun p : Polynomial ℤ => p.coeff k) (weighted_middle_sum Q Y)
    simp only [coeff_C_mul, reverse_coeff, if_pos (Nat.sub_le ..), Nat.sub_sub_self hk,
      finsetSum_coeff, coeff_add, sum_below_split] at hT
    simp only [signedQ, coeff_C_mul, finsetSum_coeff, coeff_add, sum_below_split, Nat.sub_self, pow_zero,
      mul_one] at hA
    rw [hT] at hA
    have hsum : (∑ G ∈ proper Y, (middle Q G * X ^ (rk Y - rk G)).coeff k) =
        ∑ G ∈ proper Y, b Q G (rk Y - k) := by
      refine Finset.sum_congr rfl fun G hG => ?_
      have hlt := rk_strictMono (mem_proper.mp hG)
      rw [Polynomial.coeff_mul_X_pow']
      by_cases hle : rk Y - k ≤ rk G
      · have hle' : rk Y - rk G ≤ k := by omega
        rw [if_pos hle', show k - (rk Y - rk G) = rk G - (rk Y - k) by omega]
        exact ih (rk G) (hr ▸ hlt) G hle rfl
      · rw [if_neg (by omega : ¬ rk Y - rk G ≤ k), b_above hQ hM G (by omega)]
    rw [hsum] at hA
    rw [← hr]
    exact add_right_cancel hA

def layer (Y : Flat M) (d : ℕ) : Finset (Flat M) := (below Y).filter (fun G => rk G = d)

@[simp] theorem mem_layer {G Y : Flat M} {d : ℕ} : G ∈ layer Y d ↔ G ≤ Y ∧ rk G = d := by
  simp [layer]

def levelSum (Y : Flat M) (d : ℕ) (f : Flat M → ℤ) : ℤ := ∑ G ∈ layer Y d, f G

theorem sum_proper_rank (Y : Flat M) (f : Flat M → ℤ) :
    (∑ G ∈ proper Y, f G) = ∑ d ∈ range (rk Y), levelSum Y d f := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun G hG => mem_range.mpr (rk_strictMono (mem_proper.mp hG)))]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  ext G
  have h := mem_range.mp hd
  simp only [mem_filter, mem_proper, mem_layer]
  constructor
  · exact fun ⟨hG, hr⟩ => ⟨hG.le, hr⟩
  · rintro ⟨hG, hr⟩
    exact ⟨lt_of_le_of_ne hG (fun he => h.ne (he ▸ hr.symm)), hr⟩

theorem b_base {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) (hr : rk Y = 0) : b Q Y 0 = 1 := by
  letI := hM
  have hY : (M.restrict Y.val).Loopless := (M.restrict_isRestriction Y.val Y.property.subset_ground).loopless
  have hq := (hQ _ hY).1 hr
  have h := congrArg (fun p : Polynomial ℤ => p.coeff 0) (middle_sum hQ hM Y)
  simp only [coeff_C_mul, reverse_coeff, finsetSum_coeff, coeff_add, sum_below_split, sum_proper_rank,
    hr, zero_le, if_true, tsub_zero, hq, coeff_one_zero, pow_zero, one_mul, range_zero,
    sum_empty, add_zero] at h
  exact h.symm

theorem b_low {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) {k : ℕ} (hr : 0 < rk Y) (hk : 2 * k ≤ rk Y) :
    b Q Y k = -∑ d ∈ range (rk Y), levelSum Y d (fun G => b Q G k) := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff k) (middle_sum hQ hM Y)
  simp only [coeff_C_mul, reverse_coeff, if_pos (by omega : k ≤ rk Y), finsetSum_coeff,
    coeff_add, sum_below_split, sum_proper_rank, q_coeff_zero hQ hM Y (by omega : 0 < rk Y - k)
      (by omega : rk Y ≤ 2 * (rk Y - k)), mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem q_formula {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) {j : ℕ} (hr : 0 < rk Y) (hj : 2 * j < rk Y) :
    (-1 : ℤ) ^ rk Y * (Q (M.restrict Y.val)).coeff j =
      (∑ d ∈ range (rk Y), levelSum Y d (fun G => b Q G (rk Y - j))) -
      (∑ d ∈ range (rk Y), levelSum Y d (fun G => b Q G j)) := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff (rk Y - j)) (middle_sum hQ hM Y)
  simp only [coeff_C_mul, reverse_coeff, if_pos (Nat.sub_le ..), Nat.sub_sub_self (by omega : j ≤ rk Y),
    finsetSum_coeff, coeff_add, sum_below_split, sum_proper_rank, b_reflect hQ hM Y (by omega : j ≤ rk Y),
    b_low hQ hM Y hr hj.le] at h
  linarith

end

end InverseKLTuran

namespace InverseKLTuran

open OMA.S_arxiv_2609_13417
open Finset Polynomial
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ} {M : FiniteMatroid n}

/-- Number of flags with the listed ranks, in descending order. -/
def countFlags (Y : Flat M) : List ℕ → ℤ
  | [] => 1
  | d :: s => levelSum Y d (fun G => countFlags G s)

theorem level_zero {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) (k : ℕ) :
    levelSum Y 0 (fun G => b Q G k) = if k = 0 then 1 else 0 := by
  let Z : Flat M := ⟨M.closure ∅, M.isFlat_closure _⟩
  have hZ (G : Flat M) : Z ≤ G := by
    change M.closure ∅ ⊆ G.val
    rw [← G.property.closure]
    exact M.closure_mono (Set.empty_subset _)
  have hz : rk Z = 0 := by simp [Z, rk]
  have hlay : layer Y 0 = {Z} := by
    ext G
    simp only [mem_layer, mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ ⟨hZ Y, hz⟩⟩
    apply le_antisymm _ (hZ G)
    by_contra hn
    have hh := rk_strictMono (lt_of_le_of_ne (hZ G) (fun he => hn (le_of_eq he.symm)))
    omega
  rw [levelSum, hlay, sum_singleton]
  split_ifs with hk
  · subst k
    exact b_base hQ hM Z hz
  · exact b_above hQ hM Z (by omega)

/-- Each term is an integer times the number of flags of the given ranks. -/
abbrev FlagTerms := List (ℤ × List ℕ)

def evalTerms (Y : Flat M) (terms : FlagTerms) : ℤ :=
  (terms.map (fun (a, s) => a * countFlags Y s)).sum

def extendTerms (sign : ℤ) (d : ℕ) (terms : FlagTerms) : FlagTerms :=
  terms.map (fun (a, s) => (sign * a, d :: s))

theorem eval_append (Y : Flat M) (s t : FlagTerms) :
    evalTerms Y (s ++ t) = evalTerms Y s + evalTerms Y t := by
  simp only [evalTerms, List.map_append, List.sum_append]

theorem eval_extend (Y : Flat M) (sign : ℤ) (d : ℕ) (t : FlagTerms) :
    evalTerms Y (extendTerms sign d t) = sign * levelSum Y d (fun G => evalTerms G t) := by
  induction t with
  | nil => simp [extendTerms, evalTerms, levelSum]
  | cons p t ih =>
    rcases p with ⟨a, s⟩
    simp only [extendTerms, evalTerms, List.map_cons, List.sum_cons,
      countFlags, levelSum, Finset.sum_add_distrib, ← Finset.mul_sum] at ih ⊢
    rw [mul_add, ← mul_assoc, ← ih]

theorem eval_flatten (Y : Flat M) (t : List FlagTerms) :
    evalTerms Y t.flatten = (t.map (evalTerms Y)).sum := by
  induction t with
  | nil => rfl
  | cons s t ih => simp only [List.flatten_cons, eval_append, List.map_cons, List.sum_cons, ih]

/-- Expand a coefficient of the intermediate polynomial by the lower-rank recurrence.
Rank zero contributes a constant, since every flat contains exactly one rank-zero flat. -/
def bTermsAux : (fuel r k : ℕ) → FlagTerms
  | 0, _, _ => []
  | _ + 1, 0, k => if k = 0 then [(1, [])] else []
  | fuel + 1, r + 1, k =>
    if r + 1 < k then [] else
      let l := min k (r + 1 - k)
      (if l = 0 then [(-1, [])] else []) ++
        (List.ofFn fun d : Fin r => extendTerms (-1) (d.val + 1) (bTermsAux fuel (d.val + 1) l)).flatten
termination_by structural fuel _ _ => fuel

def bTerms (r k : ℕ) : FlagTerms := bTermsAux (r + 1) r k

theorem b_eval_aux {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) (k fuel : ℕ) (hf : rk Y < fuel) :
    b Q Y k = evalTerms Y (bTermsAux fuel (rk Y) k) := by
  induction fuel generalizing Y k with
  | zero => omega
  | succ fuel ih =>
    by_cases hk : rk Y < k
    · rw [b_above hQ hM Y hk]
      cases hr : rk Y with
      | zero =>
        rw [hr] at hk
        simp [bTermsAux.eq_2, evalTerms, Nat.ne_of_gt hk]
      | succ r =>
        rw [hr] at hk
        rw [bTermsAux.eq_3, if_pos hk]
        rfl
    cases hr : rk Y with
    | zero =>
      have hk0 : k = 0 := by omega
      subst k
      rw [b_base hQ hM Y hr]
      simp [bTermsAux.eq_2, evalTerms, countFlags]
    | succ r =>
      let l := min k (r + 1 - k)
      have hl : 2 * l ≤ rk Y := by dsimp [l]; omega
      have hsym : b Q Y k = b Q Y l := by
        dsimp only [l]
        by_cases h : k ≤ r + 1 - k
        · rw [min_eq_left h]
        · rw [min_eq_right (by omega), ← hr, b_reflect hQ hM Y (by omega : k ≤ rk Y)]
      rw [hsym, b_low hQ hM Y (by omega) hl, hr, bTermsAux.eq_3, if_neg (by omega),
        eval_append, eval_flatten, List.map_ofFn, List.sum_ofFn, Finset.sum_range_succ',
        level_zero hQ hM, ← Fin.sum_univ_eq_sum_range]
      change -((∑ d : Fin r, levelSum Y (d.val + 1) (fun G => b Q G l)) +
        (if l = 0 then 1 else 0)) =
          evalTerms Y (if l = 0 then [(-1, [])] else []) +
            ∑ d : Fin r, evalTerms Y (extendTerms (-1) (d.val + 1) (bTermsAux fuel (d.val + 1) l))
      have h0 : evalTerms Y (if l = 0 then [(-1, [])] else []) = -(if l = 0 then 1 else 0) := by
        split_ifs <;> simp [evalTerms, countFlags]
      have hs :
          (∑ d : Fin r, levelSum Y (d.val + 1) (fun G => b Q G l)) =
          ∑ d : Fin r, levelSum Y (d.val + 1) (fun G => evalTerms G (bTermsAux fuel (d.val + 1) l)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun G hG => ?_
        have hd := (mem_layer.mp hG).2
        have hlt := d.isLt
        simpa only [hd] using ih G l (by omega)
      simp only [h0, eval_extend, neg_one_mul, Finset.sum_neg_distrib, neg_add_rev, hs]

theorem b_eval {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) (k : ℕ) : b Q Y k = evalTerms Y (bTerms (rk Y) k) :=
  b_eval_aux hQ hM Y k (rk Y + 1) (Nat.lt_succ_self _)

theorem level_b_eval {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) (d k : ℕ) :
    levelSum Y d (fun G => b Q G k) = evalTerms Y (extendTerms 1 d (bTerms d k)) := by
  rw [eval_extend, one_mul]
  refine Finset.sum_congr rfl fun G hG => ?_
  change b Q G k = _
  rw [b_eval hQ hM, (mem_layer.mp hG).2]

/-- The small coefficient table used in the rank-five expansion. -/
def smallTerms (r k : ℕ) : FlagTerms :=
  if r < k then [] else
  match r, min k (r - k) with
  | 0, 0 => [(1, [])]
  | 1, 0 => [(-1, [])]
  | 2, 0 => [(-1, []), (1, [1])]
  | 2, 1 => [(1, [1])]
  | 3, 0 => [(-1, []), (1, [1]), (1, [2]), (-1, [2, 1])]
  | 3, 1 => [(1, [1]), (-1, [2, 1])]
  | 4, 0 => [(-1, []), (1, [1]), (1, [2]), (-1, [2, 1]),
      (1, [3]), (-1, [3, 1]), (-1, [3, 2]), (1, [3, 2, 1])]
  | 4, 1 => [(1, [1]), (-1, [2, 1]), (-1, [3, 1]), (1, [3, 2, 1])]
  | 4, 2 => [(1, [2]), (-1, [2, 1]), (-1, [3, 1]), (1, [3, 2, 1])]
  | _, _ => []

theorem check_smallTerms : ∀ (r : Fin 5) (k : Fin 6), bTerms r k = smallTerms r k := by
  decide +kernel

theorem smallTerms_eq (r k : ℕ) (hr : r < 5) (hk : k < 6) :
    bTerms r k = smallTerms r k := check_smallTerms ⟨r, hr⟩ ⟨k, hk⟩

def firstCoeff0 {R : Type*} [Ring R] (A : List ℕ → R) : R :=
  1 - A [1] - A [2] - A [3] - A [4] +
    A [2, 1] + A [3, 1] + A [3, 2] + A [4, 1] + A [4, 2] + A [4, 3] -
    A [3, 2, 1] - A [4, 2, 1] - A [4, 3, 1] - A [4, 3, 2] + A [4, 3, 2, 1]

def firstCoeff1 {R : Type*} [Ring R] (A : List ℕ → R) : R :=
  -A [1] + A [2, 1] - A [3, 2, 1] + A [3, 1] + A [4, 3, 2] - A [4, 2] - A [4, 3] + A [4]

def firstCoeff2 {R : Type*} [Ring R] (A : List ℕ → R) : R :=
  A [2, 1] - A [4, 1] - A [2] - A [3, 2] + A [4, 2] + A [3]

theorem countFlags_nil (Y : Flat M) : countFlags Y [] = 1 := rfl

set_option maxHeartbeats 1000000 in
/-- Rank-five coefficients determined by the recurrence and the rank-selected flag counts. -/
theorem coefficients_five {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hM : M.Loopless) (Y : Flat M) (hr : rk Y = 5) :
    let A := countFlags Y
    let p := Q (M.restrict Y.val)
    p.coeff 0 = firstCoeff0 A ∧
    p.coeff 1 = firstCoeff1 A ∧ p.coeff 2 = firstCoeff2 A := by
  have h0 := q_formula hQ hM Y (j := 0) (by omega) (by omega)
  have h1 := q_formula hQ hM Y (j := 1) (by omega) (by omega)
  have h2 := q_formula hQ hM Y (j := 2) (by omega) (by omega)
  rw [hr] at h0 h1 h2
  simp only [Finset.sum_range_succ, range_zero, sum_empty, Nat.reduceSub, level_zero hQ hM] at h0 h1 h2
  simp (disch := decide) only [level_b_eval hQ hM, smallTerms_eq] at h0 h1 h2
  norm_num [smallTerms, min_def, extendTerms, evalTerms, countFlags_nil] at h0 h1 h2
  dsimp only [firstCoeff0, firstCoeff1, firstCoeff2]
  exact ⟨by linarith, by linarith, by linarith⟩

end

end InverseKLTuran

namespace InverseKLTuran

open OMA.S_arxiv_2609_13417
open CaioloFerroniHoster (FlatFlag RankedFlat)
open Finset Polynomial
open scoped Classical BigOperators

noncomputable section

theorem flag_card {n : ℕ} {M : FiniteMatroid n} (Y : Flat M) (s : List ℕ) :
    countFlags Y s = (Nat.card (FlatFlag M Y.val s) : ℤ) := by
  induction s generalizing Y with
  | nil => rw [countFlags, FlatFlag, Nat.card_unique, Nat.cast_one]
  | cons d s ih =>
    let L := {F : RankedFlat M d // F.val ⊆ Y.val}
    letI := Fintype.ofFinite L
    change levelSum Y d (fun G => countFlags G s) =
      (Nat.card (Σ F : L, FlatFlag M F.val.val s) : ℤ)
    rw [Nat.card_sigma, Nat.cast_sum, levelSum]
    refine Finset.sum_bij (fun G hG =>
      (⟨⟨G.val, G.property, (coe_rk G).symm.trans
        (congrArg (fun k : ℕ => (k : ℕ∞)) (mem_layer.mp hG).2)⟩, (mem_layer.mp hG).1⟩ : L))
      (fun _ _ => mem_univ _) ?_ ?_ (fun G _ => ih G)
    · intro F _ G _ h
      exact Subtype.ext (congrArg (fun H : L => H.val.val) h)
    · intro F _
      let G : Flat M := ⟨F.val.val, F.val.property.1⟩
      have hr : rk G = d := by
        have h := F.val.property.2
        change M.eRk G.val = (d : ℕ∞) at h
        rw [← coe_rk G, ENat.natCast_inj] at h
        exact h
      exact ⟨G, mem_layer.mpr ⟨F.property, hr⟩, rfl⟩

theorem comap_flat_equiv {E D : Type*} (M : Matroid D) (e : E ≃ D) (F : Set E) :
    (M.comap e).IsFlat F ↔ M.IsFlat (e '' F) := by
  simp only [Matroid.isFlat_iff_closure_eq, Matroid.comap_closure_eq]
  constructor
  · intro h
    exact (Set.preimage_eq_preimage e.surjective).mp
      (h.trans (Set.preimage_image_eq _ e.injective).symm)
  · intro h
    rw [h, Set.preimage_image_eq _ e.injective]

def rankedLayerEquiv {E D : Type*} (M : Matroid D) (e : E ≃ D) (A : Set E) (d : ℕ) :
    {F : RankedFlat (M.comap e) d // F.val ⊆ A} ≃ {F : RankedFlat M d // F.val ⊆ e '' A} where
  toFun F := ⟨⟨e '' F.val.val, (comap_flat_equiv M e _).mp F.val.property.1,
      (M.eRk_comap _).symm.trans F.val.property.2⟩, Set.image_mono F.property⟩
  invFun G := by
    have h : e '' (e ⁻¹' G.val.val) = G.val.val := Set.image_preimage_eq _ e.surjective
    refine ⟨⟨e ⁻¹' G.val.val, (comap_flat_equiv M e _).mpr (h.symm ▸ G.val.property.1), ?_⟩, ?_⟩
    · rw [Matroid.eRk_comap, h]
      exact G.val.property.2
    · exact (Set.image_subset_image_iff e.injective).mp (h.symm ▸ G.property)
  left_inv F := Subtype.ext (Subtype.ext (Set.preimage_image_eq _ e.injective))
  right_inv G := Subtype.ext (Subtype.ext (Set.image_preimage_eq _ e.surjective))

def flagComapEquiv {E D : Type*} (M : Matroid D) (e : E ≃ D) (A : Set E) (s : List ℕ) :
    FlatFlag (M.comap e) A s ≃ FlatFlag M (e '' A) s := by
  induction s generalizing A with
  | nil =>
    change PUnit ≃ PUnit
    exact Equiv.ofUnique _ _
  | cons d s ih => exact Equiv.sigmaCongr (rankedLayerEquiv M e A d) (fun F => ih _)

def flagsAt17 : List ℕ → ℚ := CaioloFerroniHoster.coalescedFlag 17

theorem arithmetic_at_17 :
    let c0 := firstCoeff0 flagsAt17
    let c1 := firstCoeff1 flagsAt17
    let c2 := firstCoeff2 flagsAt17
    c0 = 1367432169863264385040621589 ∧
      c1 = 236827334118626401257039561 ∧
      c2 = 43971319705548460332837139 ∧ c1 ^ 2 < c0 * c2 := by
  decide +kernel


set_option maxHeartbeats 1000000 in
theorem contradiction_of_witness {E : Type} [Finite E]
    (W : Matroid E) (hW : W.E = Set.univ) (hLoop : W.Loopless) (hRank : W.eRank = 5)
    (hFlags : ∀ s : List ℕ, (∀ r ∈ s, r ≤ 4) → (∀ r ∈ s.tail, r ≤ 3) →
      (Nat.card (FlatFlag W Set.univ s) : ℚ) = flagsAt17 s) :
    ¬ (type_of% @OMA.S_arxiv_2609_13417.main) := by
  classical
  intro h
  let n := Nat.card E
  let e := (Finite.equivFin E).symm
  let M : FiniteMatroid n := W.comap e
  have he : e '' (Set.univ : Set (Fin n)) = Set.univ := Set.image_univ_of_surjective e.surjective
  have hMground : M.E = Set.univ := by simp [M, show W.E = Set.univ from hW]
  have hM : M.Loopless := by
    apply Matroid.loopless_iff_forall_isNonloop.mpr
    intro x _
    rw [← Matroid.indep_singleton, Matroid.comap_indep_iff, Set.image_singleton]
    exact ⟨Matroid.indep_singleton.mpr (Matroid.loopless_iff_forall_isNonloop.mp hLoop _
      (by rw [hW]; exact Set.mem_univ _)), e.injective.injOn⟩
  let Y : Flat M := ⟨M.E, M.ground_isFlat⟩
  have hy : rk Y = 5 := by
    have hmy : (rk Y : ℕ∞) = 5 := by
      rw [coe_rk, show Y.val = (Set.univ : Set (Fin n)) from hMground, show M = W.comap e from rfl,
        Matroid.eRk_comap, he, Matroid.eRk_univ_eq]
      exact hRank
    exact_mod_cast hmy
  have hflags (s : List ℕ) (hs : ∀ r ∈ s, r ≤ 4) (ht : ∀ r ∈ s.tail, r ≤ 3) :
      (countFlags Y s : ℚ) = flagsAt17 s := by
    rw [flag_card, Int.cast_natCast]
    have hcard := Nat.card_congr (flagComapEquiv W e Y.val s)
    have heY : e '' Y.val = Set.univ := by rw [show Y.val = Set.univ from hMground, he]
    rw [heY] at hcard
    rw [hcard]
    exact hFlags s hs ht
  obtain ⟨Q, hQ, hBound⟩ := h n
  have hc := coefficients_five hQ hM Y hy
  dsimp only at hc
  rw [show Y.val = M.E from rfl, Matroid.restrict_ground_eq_self] at hc
  have h0 := congrArg (fun a : ℤ => (a : ℚ)) hc.1
  have h1 := congrArg (fun a : ℤ => (a : ℚ)) hc.2.1
  have h2 := congrArg (fun a : ℤ => (a : ℚ)) hc.2.2
  simp only [firstCoeff0, firstCoeff1, firstCoeff2, Int.cast_one, Int.cast_add, Int.cast_sub,
    Int.cast_neg] at h0 h1 h2
  have flagValue (s : List ℕ) (hs : s.all (fun r => decide (r ≤ 4)) = true)
      (ht : s.tail.all (fun r => decide (r ≤ 3)) = true) :
      (countFlags Y s : ℚ) = flagsAt17 s :=
    hflags s (by simpa only [List.all_eq_true, decide_eq_true_eq] using hs)
      (by simpa only [List.all_eq_true, decide_eq_true_eq] using ht)
  simp only [flagValue [1] rfl rfl, flagValue [2] rfl rfl, flagValue [3] rfl rfl,
    flagValue [4] rfl rfl, flagValue [2, 1] rfl rfl, flagValue [3, 1] rfl rfl,
    flagValue [3, 2] rfl rfl, flagValue [4, 1] rfl rfl, flagValue [4, 2] rfl rfl,
    flagValue [4, 3] rfl rfl, flagValue [3, 2, 1] rfl rfl, flagValue [4, 2, 1] rfl rfl,
    flagValue [4, 3, 1] rfl rfl, flagValue [4, 3, 2] rfl rfl,
    flagValue [4, 3, 2, 1] rfl rfl] at h0 h1 h2
  change ((Q M).coeff 0 : ℚ) = firstCoeff0 flagsAt17 at h0
  change ((Q M).coeff 1 : ℚ) = firstCoeff1 flagsAt17 at h1
  change ((Q M).coeff 2 : ℚ) = firstCoeff2 flagsAt17 at h2
  have hdeg : 2 ≤ (Q M).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro hz
    rw [hz, Int.cast_zero, arithmetic_at_17.2.2.1] at h2
    norm_num at h2
  have hvalid := hBound M
  rw [hM.loops_eq_empty, Matroid.delete_empty] at hvalid
  have hgood : ((Q M).coeff 0 : ℚ) * ((Q M).coeff 2 : ℚ) ≤ ((Q M).coeff 1 : ℚ) ^ 2 := by
    exact_mod_cast hvalid hdeg
  rw [h0, h1, h2] at hgood
  exact (not_lt_of_ge hgood) arithmetic_at_17.2.2.2


end

end InverseKLTuran

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_13417.main) := by
  obtain ⟨hGround, hLoopless, hRank, hFlags⟩ := CaioloFerroniHoster.witness17_spec
  exact InverseKLTuran.contradiction_of_witness CaioloFerroniHoster.witness17
    hGround hLoopless hRank hFlags
