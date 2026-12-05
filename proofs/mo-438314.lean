import OMAStatements.S_mo_438314
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.List.OfFn
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

open OMA.S_mo_438314 Filter

namespace OMA.P438314

universe u v

variable {M : Type u} [AddMonoid M]

private def degree {A : Type v} (f : M →+ Multiset A) : M →+ ℕ where
  toFun x := (f x).card
  map_zero' := by simp
  map_add' x y := by simp

private def mapLabels {A B : Type*} (label : A → B) : Multiset A →+ Multiset B where
  toFun := Multiset.map label
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

private theorem submonoidTests_of_embedding (h : EmbedsInFree M) :
    ∃ d : M →+ ℕ, SubmonoidTests M d := by
  classical
  obtain ⟨A, f, hf⟩ := h
  refine ⟨degree f, fun S ↦ ?_⟩
  let T := AddSubmonoid.closure (S : Set M)
  let labels := S.biUnion fun x => (f x).toFinset
  have mem_labels (x : M) (hx : x ∈ T) : ∀ a ∈ f x, a ∈ labels := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨x, hx, Multiset.mem_toFinset.mpr ha⟩
    | zero => simp
    | add x y _ _ hx hy =>
      intro a ha
      rw [map_add, Multiset.mem_add] at ha
      exact ha.elim (hx a) (hy a)
  let number : labels → ℕ := fun a => (Fintype.equivFin labels a).val
  have hnumber : Function.Injective number :=
    Fin.val_injective.comp (Fintype.equivFin labels).injective
  let encode (a : A) : ℕ := if ha : a ∈ labels then number ⟨a, ha⟩ else 0
  let g := (mapLabels encode).comp (f.comp T.subtype)
  refine ⟨g, ?_, fun x => Multiset.card_map _ _⟩
  intro x y he
  apply Subtype.ext
  apply hf
  change (f (x : M)).map encode = (f (y : M)).map encode at he
  rw [← Multiset.rel_eq, Multiset.rel_map] at he
  apply Multiset.rel_eq.mp
  apply he.mono
  intro a ha b hb hab
  have ha' := mem_labels _ x.property a ha
  have hb' := mem_labels _ y.property b hb
  simp only [encode, dif_pos ha', dif_pos hb'] at hab
  exact congrArg Subtype.val (hnumber hab)

private theorem finiteTests_of_submonoidTests {d : M →+ ℕ} (h : SubmonoidTests M d) :
    FiniteTests M d := by
  classical
  intro S
  let T := AddSubmonoid.closure (S : Set M)
  obtain ⟨f, hf, hd⟩ := h S
  let value (x : M) := if hx : x ∈ T then f ⟨x, hx⟩ else Multiset.replicate (d x) 0
  have on_submonoid {x : M} (hx : x ∈ T) : value x = f ⟨x, hx⟩ := dif_pos hx
  have mem_T {x : M} (hx : x ∈ S) : x ∈ T := AddSubmonoid.subset_closure hx
  refine ⟨value, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ T
    · rw [on_submonoid hx, hd]
    · simp [value, hx]
  · intro x hx y hy hxy
    rw [on_submonoid (mem_T hx), on_submonoid (mem_T hy), on_submonoid (mem_T hxy)]
    exact f.map_add ⟨x, mem_T hx⟩ ⟨y, mem_T hy⟩
  · intro x hx y hy he
    rw [on_submonoid (mem_T hx), on_submonoid (mem_T hy)] at he
    exact congrArg Subtype.val (hf he)

-- Equality of two finite multisets of germs is detected on an ultrafilter-large set.
private theorem map_germ_eq_iff {I A B : Type*} (U : Ultrafilter I) (label : A → I → B)
    (s t : Multiset A) :
    s.map (fun a => (label a : Germ (U : Filter I) B)) =
      t.map (fun a => (label a : Germ (U : Filter I) B)) ↔
      ∀ᶠ i in (U : Filter I), s.map (fun a => label a i) = t.map (fun a => label a i) := by
  classical
  let g (a : A) : Germ (U : Filter I) B := label a
  have eventual_agree (a b : A) : ∀ᶠ i in (U : Filter I), (g a = g b ↔ label a i = label b i) := by
    by_cases h : g a = g b
    · filter_upwards [Germ.coe_eq.mp h] with i hi
      exact iff_of_true h hi
    · filter_upwards [U.eventually_not.mpr (mt Germ.coe_eq.mpr h)] with i hi
      exact iff_of_false h hi
  have agree : ∀ᶠ i in (U : Filter I), ∀ a ∈ s, ∀ b ∈ t,
      (g a = g b ↔ label a i = label b i) := by
    simp only [← Multiset.mem_toFinset]
    exact (s.toFinset.eventually_all).2 fun a _ =>
      (t.toFinset.eventually_all).2 fun b _ => eventual_agree a b
  have hcompare (i : I) (hi : ∀ a ∈ s, ∀ b ∈ t, (g a = g b ↔ label a i = label b i)) :
      s.map g = t.map g ↔ s.map (fun a => label a i) = t.map (fun a => label a i) := by
    simp only [← Multiset.rel_eq, Multiset.rel_map]
    exact ⟨fun h => h.mono fun a ha b hb => (hi a ha b hb).mp,
      fun h => h.mono fun a ha b hb => (hi a ha b hb).mpr⟩
  constructor
  · intro h
    exact agree.mono fun i hi => (hcompare i hi).mp h
  · intro h
    obtain ⟨i, hi, he⟩ := (agree.and h).exists
    exact (hcompare i hi).mpr he

private theorem ofFn_get_cast {l : List ℕ} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun j : Fin n => l.get (Fin.cast h.symm j)) = l := by
  subst n
  exact List.ofFn_get l

private theorem embedding_of_finiteTests {d : M →+ ℕ} (h : FiniteTests M d) :
    EmbedsInFree M := by
  classical
  choose v hd hadd hinj using h
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (atTop : Filter (Finset M))
  let Token := Σ x : M, Fin (d x)
  let row (x : M) : Multiset Token :=
    List.ofFn fun j : Fin (d x) => (⟨x, j⟩ : Token)
  let label (a : Token) (S : Finset M) : ℕ :=
    (v S a.1).toList.get (Fin.cast (((v S a.1).length_toList.trans (hd S a.1)).symm) a.2)
  have hlabel (x : M) (S : Finset M) : (row x).map (fun a => label a S) = v S x := by
    simp only [row, Multiset.map_coe, List.map_ofFn, Function.comp_def, label]
    rw [ofFn_get_cast ((v S x).length_toList.trans (hd S x)), Multiset.coe_toList]
  let g (a : Token) : Germ (U : Filter (Finset M)) ℕ := label a
  let f : M →+ Multiset (Germ (U : Filter (Finset M)) ℕ) :=
    { toFun := fun x => (row x).map g
      map_zero' := by simp [row, List.ofFn_zero]
      map_add' := fun x y => by
        change (row (x + y)).map g = (row x).map g + (row y).map g
        rw [← Multiset.map_add]
        apply (map_germ_eq_iff U label _ _).mpr
        have hx := hU (eventually_finset_mem_atTop x)
        have hy := hU (eventually_finset_mem_atTop y)
        have hxy := hU (eventually_finset_mem_atTop (x + y))
        filter_upwards [hx, hy, hxy] with S hx hy hxy
        rw [Multiset.map_add, hlabel, hlabel, hlabel]
        exact hadd S x hx y hy hxy }
  refine ⟨_, f, ?_⟩
  intro x y he
  have same := (map_germ_eq_iff U label (row x) (row y)).mp he
  have hx : ∀ᶠ S in (U : Filter (Finset M)), x ∈ S := hU (eventually_finset_mem_atTop x)
  have hy : ∀ᶠ S in (U : Filter (Finset M)), y ∈ S := hU (eventually_finset_mem_atTop y)
  obtain ⟨S, hS, hxS, hyS⟩ := (same.and (hx.and hy)).exists
  rw [hlabel, hlabel] at hS
  exact hinj S x hxS y hyS hS

end OMA.P438314

theorem OMA.solution : type_of% @OMA.S_mo_438314.main := by
  intro M _
  constructor
  · exact ⟨fun h => (OMA.P438314.submonoidTests_of_embedding h).imp
      fun _ h' => OMA.P438314.finiteTests_of_submonoidTests h',
    fun ⟨_, h⟩ => OMA.P438314.embedding_of_finiteTests h⟩
  · exact ⟨OMA.P438314.submonoidTests_of_embedding,
    fun ⟨_, h⟩ => OMA.P438314.embedding_of_finiteTests
      (OMA.P438314.finiteTests_of_submonoidTests h)⟩
