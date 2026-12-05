import FormalConjectures.ErdosProblems.«597»
import Mathlib

/-!
# Baumgartner's ordinal graph relation on an interval array

Credit: @i-qedaudit. Erdős, Some problems on finite and infinite graphs
(1987), Problem 3, reports Baumgartner's negative relation. H1 isolates
the remaining construction on pairs of countable ordinals. H2 and H3
handle order type and disjoint selection respectively. The admissible
edges that hit an H1 array have four distinct endpoints; the two left
endpoints precede both right endpoints.
-/

namespace OMA.R_Erdos597_erdos_597_variants_baumgartner_R1
open Set Function Ordinal Cardinal
open scoped Ordinal Cardinal

/-- The interval-array construction. An infinite blue rectangle only needs
testing on sequences with constant or injective row labels on each side. -/
def H1 : Prop :=
  let W := (ω_ 1 : Ordinal.{0}).ToType
  ∃ G : SimpleGraph (W ×ₗ W),
    (∀ (l r : ℕ ↪ (W ×ₗ W)),
      ((∃ a, ∀ i, (ofLex (l i)).1 = a) ∨ Injective (fun i => (ofLex (l i)).1)) →
      ((∃ a, ∀ i, (ofLex (r i)).1 = a) ∨ Injective (fun i => (ofLex (r i)).1)) →
      ∃ i j, ¬ G.Adj (l i) (r j)) ∧
    ∀ (r : ℕ ↪ W) (c : (ℕ × W) ↪ W),
      (∀ i j x, r i < c (j,x)) →
      ∃ i j x y, i ≠ j ∧ G.Adj (toLex (r i,c (i,x))) (toLex (r j,c (j,y)))

/-- The order type of countably many consecutive uncountable blocks can be
recognized by the uncountable row slices of a subset of the lexicographic square. -/
def H2 : Prop :=
  let W := (ω_ 1 : Ordinal.{0}).ToType
  ∀ S : Set (W ×ₗ W),
    (∃ f : (ℕ ×ₗ W) ↪o (W ×ₗ W), ∀ z, f z ∈ S) ↔
    {a : W | ¬ {b : W | toLex (a,b) ∈ S}.Countable}.Infinite

/-- Choose uncountably many distinct representatives in each prescribed column
set, with every chosen column above all the labels of the rows. -/
def H3 : Prop :=
  let W := (ω_ 1 : Ordinal.{0}).ToType
  ∀ (r : ℕ ↪ W) (S : ℕ → Set W), (∀ i, ¬ (S i).Countable) →
    ∃ c : (ℕ × W) ↪ W, (∀ i x, c (i,x) ∈ S i) ∧ ∀ i j x, r i < c (j,x)

private theorem thin_sequence {D : Type} (f : ℕ → D) :
    ∃ e : ℕ ↪ ℕ, (∃ a, ∀ i, f (e i)=a) ∨ Injective (f ∘ e) := by
  classical
  by_cases large : (range f).Infinite
  · let r := large.natEmbedding (range f)
    choose idx heq using fun i => (r i).property
    have injval : Injective (fun i => f (idx i)) := by
      intro i j eq
      exact r.injective (Subtype.ext ((heq i).symm.trans (eq.trans (heq j))))
    exact ⟨⟨idx,fun _ _ h => injval (congrArg f h)⟩,Or.inr injval⟩
  · have fin : (range f).Finite := not_not.mp large
    have fiber : ∃ a, {i | f i=a}.Infinite := by
      by_contra! small
      apply infinite_univ (α:=ℕ)
      apply (fin.biUnion (fun a _ => small a)).subset
      exact fun i _ => mem_iUnion.mpr ⟨f i,mem_iUnion.mpr ⟨⟨i,rfl⟩,rfl⟩⟩
    obtain ⟨a,inf⟩ := fiber
    let e := inf.natEmbedding {i | f i=a}
    exact ⟨e.trans (Embedding.subtype _),Or.inl ⟨a,fun i => (e i).property⟩⟩


private theorem exists_orderIso {A B : Type} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT A] [WellFoundedLT B] (same : typeLT A = typeLT B) : Nonempty (A ≃o B) :=
  ⟨OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp same))⟩

theorem main : H1 → H2 → H3 → type_of% @Erdos597.erdos_597.variants.baumgartner := by
  classical
  intro construction criterion select ramsey
  let W := (ω_ 1 : Ordinal.{0}).ToType
  let X := ((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType
  have square : typeLT (W ×ₗ W) = (ω_ 1 : Ordinal.{0})^2 := by
    change type (Prod.Lex ((·<·) : W→W→Prop) ((·<·) : W→W→Prop)) = _
    rw [type_prod_lex,type_toType,pow_two]
  have block : typeLT (ℕ ×ₗ W) = (ω_ 1 : Ordinal.{0})*ω := by
    change type (Prod.Lex ((·<·) : ℕ→ℕ→Prop) ((·<·) : W→W→Prop)) = _
    rw [type_prod_lex,type_toType,type_nat_lt]
  obtain ⟨e⟩ : Nonempty (X ≃o (W ×ₗ W)) :=
    exists_orderIso ((type_toType _).trans square.symm)
  obtain ⟨G,avoid,hit⟩ := construction
  let H := G.comap e
  obtain red|blue := ramsey Hᶜ H isCompl_compl.symm
  · obtain ⟨S,cl,eq⟩ := red
    have ind : H.IsIndepSet S := by simpa using cl
    obtain ⟨i⟩ : Nonempty ((ℕ ×ₗ W) ≃o S) := exists_orderIso (block.trans eq.symm)
    let f := fun z : ℕ ×ₗ W => e (i z).val
    have mono : StrictMono f := fun _ _ h => e.strictMono (i.strictMono h)
    have independent : G.IsIndepSet (e '' S) := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ distinct
      exact ind hu hv (fun eq => distinct (congrArg e eq))
    let wide := {a : W | ¬ {b : W | toLex (a,b) ∈ e '' S}.Countable}
    have many : wide.Infinite := (criterion (e '' S)).mp
      ⟨OrderEmbedding.ofStrictMono f mono, fun z => ⟨_,(i z).property,rfl⟩⟩
    let selected : ℕ ↪ wide := many.natEmbedding wide
    let r := selected.trans (Embedding.subtype (·∈wide))
    let slice (a : ℕ) := {b : W | toLex (r a,b) ∈ e '' S}
    obtain ⟨c,inside,above⟩ := select r slice (fun a => (selected a).property)
    obtain ⟨a,b,x,y,apart,adj⟩ := hit r c above
    have diff : toLex (r a,c (a,x)) ≠ toLex (r b,c (b,y)) :=
      fun eq => apart (r.injective (congrArg Prod.fst (toLex.injective eq)))
    exact independent (inside a x) (inside b y) diff adj
  · obtain ⟨g,inj,adj⟩ := blue
    let l : ℕ ↪ (W ×ₗ W) := ⟨fun i => e (g (.inl i)),e.injective.comp (inj.comp Sum.inl_injective)⟩
    let r : ℕ ↪ (W ×ₗ W) := ⟨fun i => e (g (.inr i)),e.injective.comp (inj.comp Sum.inr_injective)⟩
    obtain ⟨a,ha⟩ := thin_sequence (fun i => (ofLex (l i)).1)
    obtain ⟨b,hb⟩ := thin_sequence (fun i => (ofLex (r i)).1)
    obtain ⟨u,v,gap⟩ := avoid (a.trans l) (b.trans r) ha hb
    exact gap (adj (.inl (a u)) (.inr (b v)) (by simp))

end OMA.R_Erdos597_erdos_597_variants_baumgartner_R1

