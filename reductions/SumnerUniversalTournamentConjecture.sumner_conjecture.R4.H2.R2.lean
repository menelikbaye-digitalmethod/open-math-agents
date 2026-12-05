import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

-- Credit: @AlfredMelson
-- The forest-embedding theorem comes from @Stefano299's merged R4.
-- The earlier pendant-reservoir direction was recorded by @kaijin7 in the Sumner team notes.

/-!
# Pendant-subtree reserves for the Sumner inductive core

A single-gate pendant component can be removed before applying smaller-order
induction if a reserve of twice its order supports every attachment image.
The file constructs such reserves for directed pendant paths, including the
logarithmic bound, and for pendant stars and forests of directed paths using
private witnesses. The two remaining orders retain the R4.H2 exclusions and
exclude this common certificate.
-/


/-
A single-gate embedding lemma using the merged R4 forest embedding
theorem by @Stefano299.
-/

namespace SumnerPendantWork
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

lemma embeds_of_pendant_reservoir {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (P : Finset W) (hP : 0 < P.card) (hPn : P.card + 2 ≤ n)
    (p r : W) (hp : p ∉ P) (hr : r ∈ P)
    (hgate : ∀ x ∉ P, ∀ y ∈ P,
      (D.Adj x y → x = p ∧ y = r) ∧ (D.Adj y x → x = p ∧ y = r))
    (Z : Finset V) (hZ : Z.card = 2 * P.card)
    (hres : ∀ x ∉ Z, ∃ g : P → Z, Function.Injective g ∧
      (∀ a b : P, D.Adj a.1 b.1 → G.Adj (g a).1 (g b).1) ∧
      (D.Adj p r → G.Adj x (g ⟨r, hr⟩).1) ∧
      (D.Adj r p → G.Adj (g ⟨r, hr⟩).1 x)) : Embeds D G := by
  classical
  let A : Finset W := Pᶜ
  let U : Finset V := Zᶜ
  have hAcard : A.card = n - P.card := by simp only [A, card_compl, hW]
  have hUcard : U.card = 2 * n - 2 - 2 * P.card := by simp only [U, card_compl, hV, hZ]
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih hD (A := A) (by omega) (by omega) hG
    (U := U) (by omega) (by omega)
  let xp : V := (f ⟨p, mem_compl.mpr hp⟩).1
  have hxp : xp ∉ Z := mem_compl.mp (f ⟨p, mem_compl.mpr hp⟩).2
  obtain ⟨g, hg, hgAdj, hpg, hgp⟩ := hres xp hxp
  let φ : W → V := fun w => if hw : w ∈ P then (g ⟨w, hw⟩).1 else (f ⟨w, mem_compl.mpr hw⟩).1
  have hφP : ∀ w (hw : w ∈ P), φ w = (g ⟨w, hw⟩).1 := by
    intro w hw; simp only [φ, dif_pos hw]
  have hφA : ∀ w (hw : w ∉ P), φ w = (f ⟨w, mem_compl.mpr hw⟩).1 := by
    intro w hw; simp only [φ, dif_neg hw]
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · rw [hφP x hx, hφP y hy]
      exact hgAdj ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · obtain ⟨hyEq, hxEq⟩ := (hgate y hy x hx).2 hxy
      subst y; subst x
      rw [hφP r hr, hφA p hp]
      exact hgp hxy
    · obtain ⟨hxEq, hyEq⟩ := (hgate x hx y hy).1 hxy
      subst x; subst y
      rw [hφA p hp, hφP r hr]
      exact hpg hxy
    · rw [hφA x hx, hφA y hy]
      exact f.map_adj' (u := ⟨x, mem_compl.mpr hx⟩) (v := ⟨y, mem_compl.mpr hy⟩) hxy
  · intro x y heq
    change φ x = φ y at heq
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · rw [hφP x hx, hφP y hy] at heq
      exact congrArg (fun q : P => q.val) (hg (Subtype.ext heq))
    · rw [hφP x hx, hφA y hy] at heq
      exact absurd (heq ▸ (g ⟨x, hx⟩).2) (mem_compl.mp (f ⟨y, mem_compl.mpr hy⟩).2)
    · rw [hφA x hx, hφP y hy] at heq
      exact absurd (heq.symm ▸ (g ⟨y, hy⟩).2) (mem_compl.mp (f ⟨x, mem_compl.mpr hx⟩).2)
    · rw [hφA x hx, hφA y hy] at heq
      exact congrArg (fun q : A => q.val) (hf (Subtype.ext heq))


end SumnerPendantWork

/-
A small prescribed set in a strong tournament fits in a set of size (2r)
where every prescribed vertex reaches at least (r) vertices internally.
-/

namespace SumnerPendant

open Finset Relation

variable {V : Type*}

private theorem widen_reachable (R : V → V → Prop) {U T : Finset V}
    (hUT : U ⊆ T) {a b : V}
    (path : ReflTransGen (fun u v => u ∈ U ∧ v ∈ U ∧ R u v) a b) :
    ReflTransGen (fun u v => u ∈ T ∧ v ∈ T ∧ R u v) a b :=
  ReflTransGen.mono (r := fun u v => u ∈ U ∧ v ∈ U ∧ R u v)
    (p := fun u v => u ∈ T ∧ v ∈ T ∧ R u v)
    (fun _ _ h => ⟨hUT h.1, hUT h.2.1, h.2.2⟩) a b path

private theorem common_reachable [DecidableEq V] (R : V → V → Prop)
    (tourn : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (U : Finset V) (hU : U.Nonempty) :
    ∃ s ∈ U, ∀ x ∈ U,
      ReflTransGen (fun u v => u ∈ U ∧ v ∈ U ∧ R u v) x s := by
  classical
  let C (v : V) := U.filter fun w => ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ R x y) v w
  obtain ⟨s, hs, hmin⟩ := exists_min_image U (fun v => (C v).card) hU
  refine ⟨s, hs, ?_⟩
  intro x hx
  by_cases heq : x = s
  · subst x
    exact ReflTransGen.refl
  by_cases hxs : R x s
  · exact ReflTransGen.single ⟨hx, hs, hxs⟩
  have hsx : ReflTransGen (fun u v => u ∈ U ∧ v ∈ U ∧ R u v) s x :=
    ReflTransGen.single ⟨hs, hx, (tourn s x (Ne.symm heq)).mpr hxs⟩
  have hsub : C x ⊆ C s := by
    intro w hw
    obtain ⟨hwU, hxw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwU, hsx.trans hxw⟩
  have he : C x = C s := eq_of_subset_of_card_le hsub (hmin x hx)
  have hmem : s ∈ C x := by
    rw [he]
    exact mem_filter.mpr ⟨hs, ReflTransGen.refl⟩
  exact (mem_filter.mp hmem).2

variable [Fintype V] [DecidableEq V]

private theorem exists_reachable_insert (R : V → V → Prop)
    (tourn : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (strong : ∀ x y, ReflTransGen R x y)
    (U : Finset V) (hU : U.Nonempty) (hproper : U.card < Fintype.card V) :
    ∃ z ∉ U, ∀ a ∈ U,
      ReflTransGen (fun u v => u ∈ insert z U ∧ v ∈ insert z U ∧ R u v) a z := by
  classical
  obtain ⟨s, hs, hsAll⟩ := common_reachable R tourn U hU
  let C := U.filter fun w => ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ R x y) s w
  have hsC : s ∈ C := mem_filter.mpr ⟨hs, ReflTransGen.refl⟩
  have hExit : ∃ y ∈ C, ∃ z ∉ U, R y z := by
    by_contra hNoExit
    have hclosed {x y : V} (hx : x ∈ C) (hxy : R x y) : y ∈ C := by
      obtain ⟨hxU, hsx⟩ := mem_filter.mp hx
      have hyU : y ∈ U := by
        by_contra h
        exact hNoExit ⟨x, hx, y, h, hxy⟩
      exact mem_filter.mpr ⟨hyU, hsx.tail ⟨hxU, hyU, hxy⟩⟩
    have hstay {x y : V} (p : ReflTransGen R x y) (hx : x ∈ C) : y ∈ C := by
      induction p with
      | refl => exact hx
      | tail _ hr ih => exact hclosed ih hr
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
      (show U.card < (univ : Finset V).card by simpa using hproper)
    exact hv (mem_filter.mp (hstay (strong s v) hsC)).1
  obtain ⟨y, hy, z, hz, hyz⟩ := hExit
  refine ⟨z, hz, fun a ha => ?_⟩
  obtain ⟨hyU, hsy⟩ := mem_filter.mp hy
  have hpath := (hsAll a ha).trans hsy
  have hwiden : ReflTransGen (fun u v => u ∈ insert z U ∧ v ∈ insert z U ∧ R u v) a y :=
    widen_reachable R (subset_insert z U) hpath
  exact hwiden.tail ⟨mem_insert_of_mem hyU, mem_insert_self z U, hyz⟩

/-- The full tournament is strongly connected under the incoming-cut
condition in the Sumner R4 core, specialized to the empty deletion set. -/
theorem strong_of_entering_cut (R : V → V → Prop)
    (entering : ∀ X : Finset V, X.Nonempty → X ≠ univ →
      ∃ x ∈ X, ∃ y ∉ X, R y x) :
    ∀ a b, ReflTransGen R a b := by
  classical
  intro a b
  by_contra hNoPath
  let C := univ.filter fun w => ReflTransGen R a w
  let X := Cᶜ
  have hb : b ∈ X := mem_compl.mpr (fun h => hNoPath (mem_filter.mp h).2)
  have ha : a ∉ X := fun h => mem_compl.mp h (mem_filter.mpr ⟨mem_univ a, ReflTransGen.refl⟩)
  have hX : X ≠ univ := fun h => ha (h.symm ▸ mem_univ a)
  obtain ⟨x, hx, y, hy, hyx⟩ := entering X ⟨b, hb⟩ hX
  have hcy : y ∈ C := not_not.mp (fun h => hy (mem_compl.mpr h))
  exact mem_compl.mp hx (mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hcy).2.tail hyx⟩)

/-- Every small nonempty prescribed set lies in a (2r)-vertex reservoir
in which each prescribed vertex reaches at least (r) vertices. -/
theorem reachable_reservoir (R : V → V → Prop)
    (tourn : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (strong : ∀ x y, ReflTransGen R x y)
    (A : Finset V) (hA : A.Nonempty) (r : ℕ) (hr : 0 < r)
    (hsize : A.card ≤ r + 1) (hhost : 2 * r ≤ Fintype.card V) :
    ∃ Z : Finset V, A ⊆ Z ∧ Z.card = 2 * r ∧ ∀ a ∈ A,
      ∃ S ⊆ Z, r ≤ S.card ∧ ∀ x ∈ S,
        ReflTransGen (fun u v => u ∈ Z ∧ v ∈ Z ∧ R u v) a x := by
  classical
  have grow (k : ℕ) (hk : A.card + k ≤ Fintype.card V) :
      ∃ U : Finset V, A ⊆ U ∧ U.card = A.card + k ∧ ∀ a ∈ A,
        ∃ S ⊆ U, k + 1 ≤ S.card ∧ ∀ x ∈ S,
          ReflTransGen (fun u v => u ∈ U ∧ v ∈ U ∧ R u v) a x := by
    induction k with
    | zero =>
      refine ⟨A, Subset.rfl, by simp, fun a ha => ⟨{a}, ?_, by simp, ?_⟩⟩
      · exact singleton_subset_iff.mpr ha
      · intro x hx
        obtain rfl := mem_singleton.mp hx
        exact ReflTransGen.refl
    | succ k ih =>
      obtain ⟨U, hAU, hUc, hUreach⟩ := ih (by omega)
      obtain ⟨z, hz, hzReach⟩ := exists_reachable_insert R tourn strong U (hA.mono hAU) (by omega)
      refine ⟨insert z U, hAU.trans (subset_insert z U), by rw [card_insert_of_notMem hz, hUc]; omega,
        fun a ha => ?_⟩
      obtain ⟨S, hSU, hSc, hSreach⟩ := hUreach a ha
      have hzS : z ∉ S := fun h => hz (hSU h)
      refine ⟨insert z S, insert_subset_insert _ hSU, by rw [card_insert_of_notMem hzS]; omega, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hxS
      · exact hzReach a (hAU ha)
      · exact widen_reachable R (subset_insert z U) (hSreach x hxS)
  obtain ⟨U, hAU, hUc, hUreach⟩ := grow (r - 1) (by omega)
  have hremaining : 2 * r - U.card ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ]
    omega
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq hremaining
  have hdis : Disjoint U E := by
    rw [Finset.disjoint_left]
    exact fun _ hx he => (mem_sdiff.mp (hE he)).2 hx
  refine ⟨U ∪ E, hAU.trans subset_union_left, ?_, fun a ha => ?_⟩
  · rw [card_union_of_disjoint hdis, hEc]
    omega
  · obtain ⟨S, hSU, hSc, hpath⟩ := hUreach a ha
    exact ⟨S, hSU.trans subset_union_left, by omega, fun x hx =>
      widen_reachable R subset_union_left (hpath x hx)⟩


end SumnerPendant

/- A longest directed path starting at a prescribed vertex in a tournament
contains every vertex reachable from its start. -/

namespace SumnerPendantPath

variable {V : Type*} {R : V → V → Prop}

/-- Insert a new vertex after the last vertex of the path with an edge to it.
The recursion leaves the existing first vertex in place. -/
private theorem insert_after_edge
    (tour : ∀ x y, x ≠ y → R x y ∨ R y x)
    {a z : V} {l : List V} (hc : (a :: l).IsChain R)
    (hn : (a :: l).Nodup) (hz : z ∉ a :: l)
    (he : ∃ v ∈ a :: l, R v z) :
    ∃ l', (a :: l').IsChain R ∧ (a :: l').Nodup ∧
      l'.length = l.length + 1 ∧ ∀ v, v ∈ l' ↔ v = z ∨ v ∈ l := by
  classical
  induction l generalizing a with
  | nil =>
    obtain ⟨v, hv, hvz⟩ := he
    have hva := List.mem_singleton.mp hv
    subst v
    refine ⟨[z], .cons_cons hvz (.singleton _), ?_, rfl, ?_⟩
    · have haz : a ≠ z := fun h => hz (by simp [h])
      simp [haz]
    · intro v
      simp
  | cons b l ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨ha, hntail⟩ := List.nodup_cons.mp hn
    have haz : a ≠ z := fun h => hz (by simp [h])
    have hzrest : z ∉ b :: l := fun h => hz (List.mem_cons_of_mem _ h)
    by_cases he' : ∃ v ∈ b :: l, R v z
    · obtain ⟨l', hc', hn', hl', hm'⟩ := ih htail hntail hzrest he'
      refine ⟨b :: l', .cons_cons hab hc', List.nodup_cons.mpr ⟨?_, hn'⟩, ?_, ?_⟩
      · simpa [List.mem_cons, hm', haz] using ha
      · simp [hl']
      · intro v
        simp only [List.mem_cons, hm']
        tauto
    · have haz' : R a z := by
        obtain ⟨v, hv, hvz⟩ := he
        rcases List.mem_cons.mp hv with rfl | ht
        · exact hvz
        · exact (he' ⟨v, ht, hvz⟩).elim
      have hzb : R z b := by
        have hne : z ≠ b := fun h => hzrest (by simp [h])
        rcases tour z b hne with hr | hr
        · exact hr
        · exact (he' ⟨b, by simp, hr⟩).elim
      refine ⟨z :: b :: l, .cons_cons haz' (.cons_cons hzb htail), ?_, by simp, ?_⟩
      · exact List.nodup_cons.mpr ⟨by simpa [List.mem_cons, haz] using ha,
          List.nodup_cons.mpr ⟨hzrest, hntail⟩⟩
      · intro v
        simp

theorem longest_rooted_path [Fintype V]
    (R : V → V → Prop) (tour : ∀ x y, x ≠ y → R x y ∨ R y x) (a : V) :
    ∃ l : List V, (a :: l).IsChain R ∧ (a :: l).Nodup ∧
      ∀ v, Relation.ReflTransGen R a v → v ∈ a :: l := by
  classical
  let P := fun k : ℕ => ∃ l : List V,
    l.length = k ∧ (a :: l).IsChain R ∧ (a :: l).Nodup
  let m := Nat.findGreatest P (Fintype.card V)
  have hzero : P 0 := ⟨[], rfl, .singleton _, by simp⟩
  obtain ⟨l, hl, hc, hn⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) hzero
  have hlm : l.length = m := hl
  have hclosed : ∀ {x y}, x ∈ a :: l → R x y → y ∈ a :: l := by
    intro x y hx hxy
    by_contra hy
    obtain ⟨l', hc', hn', hl', _⟩ := insert_after_edge tour hc hn hy ⟨x, hx, hxy⟩
    have hlen : l'.length ≤ Fintype.card V :=
      (Nat.le_succ _).trans hn'.length_le_card
    have hle : l'.length ≤ m := Nat.le_findGreatest hlen ⟨l', rfl, hc', hn'⟩
    omega
  refine ⟨l, hc, hn, fun v hv => ?_⟩
  induction hv with
  | refl => simp
  | tail _ he ih => exact hclosed ih he

private theorem chain_adjacent {l : List V} (hc : l.IsChain R) (i : ℕ)
    (hi : i + 1 < l.length) : R l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases l with
    | nil => simp at hi
    | cons b l =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hc
      cases i with
      | zero => exact hab
      | succ i =>
        have hi' : i + 1 < (b :: l).length := by
          simp only [List.length_cons] at hi ⊢
          omega
        exact ih htail i hi'

theorem rooted_path_of_reachable_set [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (tour : ∀ x y, x ≠ y → R x y ∨ R y x) (a : V)
    {S : Finset V} (hreach : ∀ v ∈ S, Relation.ReflTransGen R a v)
    {r : ℕ} (hr : r ≤ S.card) :
    ∃ f : Fin r ↪ V, (∀ i, i.val = 0 → f i = a) ∧
      ∀ (i j : Fin r), i.val + 1 = j.val → R (f i) (f j) := by
  obtain ⟨l, hc, hn, hcover⟩ := longest_rooted_path R tour a
  have hsubset : S ⊆ (a :: l).toFinset :=
    fun v hv => List.mem_toFinset.mpr (hcover v (hreach v hv))
  have hlen : r ≤ (a :: l).length := by
    simpa only [List.toFinset_card_of_nodup hn] using hr.trans (Finset.card_le_card hsubset)
  let f : Fin r ↪ V := ⟨fun i => (a :: l).get ⟨i.val, i.isLt.trans_le hlen⟩,
    fun _ _ h => Fin.ext (congrArg (fun j : Fin (a :: l).length => j.val)
      (hn.injective_get h))⟩
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    change (a :: l)[i.val]'(i.isLt.trans_le hlen) = a
    simp [hi]
  · intro i j hij
    have hj : i.val + 1 < (a :: l).length := hij ▸ j.isLt.trans_le hlen
    simpa only [f, Function.Embedding.coeFn_mk, List.get_eq_getElem, hij] using
      chain_adjacent hc i.val hj

theorem rooted_path_of_reach_card [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (tour : ∀ x y, x ≠ y → R x y ∨ R y x) (a : V)
    [DecidablePred (Relation.ReflTransGen R a)] {r : ℕ}
    (hr : r ≤ (Finset.univ.filter (Relation.ReflTransGen R a)).card) :
    ∃ f : Fin r ↪ V, (∀ i, i.val = 0 → f i = a) ∧
      ∀ (i j : Fin r), i.val + 1 = j.val → R (f i) (f j) :=
  rooted_path_of_reachable_set R tour a (fun _ h => (Finset.mem_filter.mp h).2) hr

theorem hamilton_path_list [DecidableEq V] (R : V → V → Prop)
    (tour : ∀ x y, x ≠ y → R x y ∨ R y x) (S : Finset V) :
    ∃ l : List V, l.IsChain R ∧ l.Nodup ∧ l.toFinset = S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], .nil, by simp, by simp⟩
  | @insert z S hz ih =>
    obtain ⟨l, hc, hn, hset⟩ := ih
    have hz' : z ∉ l := fun h => hz (hset ▸ List.mem_toFinset.mpr h)
    cases l with
    | nil =>
      have hS : S = ∅ := hset.symm.trans List.toFinset_nil
      subst S
      exact ⟨[z], .singleton _, by simp, by simp⟩
    | cons a l =>
      by_cases h : ∃ v ∈ a :: l, R v z
      · obtain ⟨l', hc', hn', _, hm⟩ := insert_after_edge tour hc hn hz' h
        refine ⟨a :: l', hc', hn', ?_⟩
        ext x
        simp only [List.mem_toFinset, List.mem_cons, hm, Finset.mem_insert]
        have hx : x ∈ S ↔ x ∈ a :: l := hset ▸ List.mem_toFinset
        simp only [hx, List.mem_cons]
        tauto
      · have hza : R z a := by
          have hne : z ≠ a := fun e => hz' (by simp [e])
          rcases tour z a hne with hr | hr
          · exact hr
          · exact (h ⟨a, by simp, hr⟩).elim
        exact ⟨z :: a :: l, .cons_cons hza hc, List.nodup_cons.mpr ⟨hz', hn⟩,
          by simpa only [List.toFinset_cons] using congrArg (insert z) hset⟩

theorem hamilton_path [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (tour : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∃ f : Fin (Fintype.card V) ↪ V,
      ∀ (i j : Fin (Fintype.card V)), i.val + 1 = j.val → R (f i) (f j) := by
  obtain ⟨l, hc, hn, hall⟩ := hamilton_path_list R tour Finset.univ
  have hlen : Fintype.card V ≤ l.length := by
    rw [← Finset.card_univ, ← hall, List.toFinset_card_of_nodup hn]
  let f : Fin (Fintype.card V) ↪ V := ⟨fun i => l.get ⟨i.val, i.isLt.trans_le hlen⟩,
    fun _ _ h => Fin.ext (congrArg (fun j : Fin l.length => j.val) (hn.injective_get h))⟩
  refine ⟨f, fun i j hij => ?_⟩
  have hj : i.val + 1 < l.length := hij ▸ j.isLt.trans_le hlen
  simpa only [f, Function.Embedding.coeFn_mk, List.get_eq_getElem, hij] using
    chain_adjacent hc i.val hj

end SumnerPendantPath

/- # Greedy logarithmic absorbing sets in tournaments -/

namespace SumnerPendant

open Finset

variable {V : Type*} [DecidableEq V]

private theorem twice_sum_indegrees (R : V → V → Prop) [DecidableRel R]
    (loopless : ∀ x, ¬ R x x) (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (S : Finset V) :
    2 * (∑ x ∈ S, (S.filter fun y => R y x).card) = S.card * (S.card - 1) := by
  let E := (S ×ˢ S).filter (fun p : V × V => R p.1 p.2)
  let F := (S ×ˢ S).filter (fun p : V × V => R p.2 p.1)
  have hpartition : E ∪ F = S.offDiag := by
    ext ⟨x, y⟩
    simp only [E, F, mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, h⟩)
      · exact ⟨hx, hy, fun e => loopless x (e ▸ h)⟩
      · exact ⟨hx, hy, fun e => loopless x (e ▸ h)⟩
    · rintro ⟨hx, hy, hne⟩
      by_cases ht : R y x
      · exact Or.inr ⟨⟨hx, hy⟩, ht⟩
      · exact Or.inl ⟨⟨hx, hy⟩, (tournament x y hne).2 ht⟩
  have hd : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro p he hf
    have ht : R p.1 p.2 := (mem_filter.mp he).2
    have hrt : R p.2 p.1 := (mem_filter.mp hf).2
    have hn : p.1 ≠ p.2 := fun e => loopless p.1 (e ▸ ht)
    exact (tournament _ _ hn).1 ht hrt
  have hE : E.card = ∑ x ∈ S, (S.filter fun y => R y x).card := by
    simp only [E, card_eq_sum_ones, sum_filter, sum_product]
    rw [sum_comm]
  have hF : F.card = ∑ x ∈ S, (S.filter fun y => R y x).card := by
    simp only [F, card_eq_sum_ones, sum_filter, sum_product]
  have h := congrArg Finset.card hpartition
  rw [card_union_of_disjoint hd, hE, hF, offDiag_card] at h
  simp only [Nat.mul_sub_one] at h ⊢
  omega

private theorem exists_large_indegree (R : V → V → Prop) [DecidableRel R]
    (loopless : ∀ x, ¬ R x x) (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, S.card - 1 ≤ 2 * (S.filter fun y => R y v).card := by
  obtain ⟨v, hv, hm⟩ :=
    exists_max_image S (fun x => (S.filter fun y => R y x).card) hS
  refine ⟨v, hv, ?_⟩
  have hsum := twice_sum_indegrees R loopless tournament S
  have hmax : (∑ x ∈ S, (S.filter fun y => R y x).card) ≤
      S.card * (S.filter fun y => R y v).card := by
    simpa only [sum_const, Nat.nsmul_eq_mul] using
      (sum_le_sum hm : (∑ x ∈ S, (S.filter fun y => R y x).card) ≤
        ∑ _x ∈ S, (S.filter fun y => R y v).card)
  apply Nat.le_of_mul_le_mul_left _ hS.card_pos
  rw [← hsum, Nat.mul_left_comm S.card]
  omega

/-- Each selection leaves fewer than half as many uncovered vertices plus one. -/
theorem absorbing_subset_of_pow (R : V → V → Prop) [DecidableRel R]
    (loopless : ∀ x, ¬ R x x) (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (k : ℕ) (S : Finset V) (h : S.card + 1 < 2 ^ (k + 1)) :
    ∃ A ⊆ S, A.card ≤ k ∧ ∀ x ∈ S, x ∉ A → ∃ a ∈ A, R x a := by
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    simp
  | succ k ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hd⟩ := exists_large_indegree R loopless tournament hS
      let B := insert v (S.filter fun x => R x v)
      have hB : B ⊆ S := insert_subset hv (filter_subset _ _)
      have cardB : B.card = (S.filter fun x => R x v).card + 1 :=
        card_insert_of_notMem (fun h => loopless v (mem_filter.mp h).2)
      have hrest : (S \ B).card + 1 < 2 ^ (k + 1) := by
        rw [card_sdiff_of_subset hB, cardB]
        rw [show (k + 1 + 1) = (k + 1) + 1 from rfl, pow_succ] at h
        have := card_le_card hB
        omega
      obtain ⟨A, hA, hc, habe⟩ := ih _ hrest
      refine ⟨insert v A, insert_subset hv (hA.trans sdiff_subset),
        (card_insert_le v A).trans (by omega), fun x hx hxa => ?_⟩
      have hxv : x ≠ v := fun e => hxa (e ▸ mem_insert_self _ _)
      by_cases hxb : x ∈ B
      · exact ⟨v, mem_insert_self _ _, (mem_filter.mp ((mem_insert.mp hxb).resolve_left hxv)).2⟩
      · obtain ⟨a, ha, hxa'⟩ := habe x (mem_sdiff.mpr ⟨hx, hxb⟩)
          (fun ha => hxa (mem_insert_of_mem ha))
        exact ⟨a, mem_insert_of_mem ha, hxa'⟩
    · rw [not_nonempty_iff_eq_empty.mp hS]
      exact ⟨∅, empty_subset _, by simp, by simp⟩

theorem logarithmic_absorber [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (loopless : ∀ x, ¬ R x x) (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x)) :
    ∃ A : Finset V, A.card ≤ (Fintype.card V + 1).log2 ∧
      ∀ x ∉ A, ∃ a ∈ A, R x a := by
  let k := (Fintype.card V + 1).log2
  have hk : Fintype.card V + 1 < 2 ^ (k + 1) :=
    (Nat.log2_lt (Nat.succ_ne_zero _)).mp (Nat.lt_succ_self _)
  obtain ⟨A, _, hc, ha⟩ := absorbing_subset_of_pow R loopless tournament k univ (by simpa using hk)
  exact ⟨A, hc, fun x => ha x (mem_univ _)⟩


end SumnerPendant

/- # Turning internal reachability into paths at either endpoint -/

namespace SumnerPendant

open Finset Relation

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem lift_internal_reach (R : V → V → Prop) (Z : Finset V)
    {x y : V} (hx : x ∈ Z) (hy : y ∈ Z)
    (h : ReflTransGen (fun u v => u ∈ Z ∧ v ∈ Z ∧ R u v) x y) :
    ReflTransGen (fun u v : Z => R u.val v.val) ⟨x, hx⟩ ⟨y, hy⟩ := by
  revert hy
  induction h with
  | refl => intro _; exact .refl
  | tail h step ih =>
    intro _
    exact (ih step.1).tail step.2.2

private theorem reservoir_starting_paths (R : V → V → Prop)
    (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (strong : ∀ x y, ReflTransGen R x y)
    (A : Finset V) (hA : A.Nonempty) (r : ℕ) (hr : 0 < r)
    (hsize : A.card ≤ r + 1) (hhost : 2 * r ≤ Fintype.card V) :
    ∃ Z : Finset V, A ⊆ Z ∧ Z.card = 2 * r ∧ ∀ a ∈ A,
      ∃ path : Fin r ↪ Z, (∀ i, i.val = 0 → (path i).1 = a) ∧
      ∀ (i j : Fin r), i.val + 1 = j.val → R (path i).1 (path j).1 := by
  obtain ⟨Z, hAZ, hZ, hReach⟩ := reachable_reservoir R tournament strong A hA r hr hsize hhost
  refine ⟨Z, hAZ, hZ, fun a ha => ?_⟩
  obtain ⟨S, hSZ, hc, ht⟩ := hReach a ha
  let lift : S ↪ Z := ⟨fun s => ⟨s.val, hSZ s.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun v : Z => v.val) he)⟩
  let RZ (x y : Z) := R x.val y.val
  have tourZ (x y : Z) (hne : x ≠ y) : RZ x y ∨ RZ y x := by
    by_cases h : RZ y x
    · exact Or.inr h
    · exact Or.inl ((tournament _ _ (fun he => hne (Subtype.ext he))).2 h)
  let aZ : Z := ⟨a, hAZ ha⟩
  have c : r ≤ (univ.map lift).card := by simpa only [card_map, card_univ, Fintype.card_coe] using hc
  have hs (b : Z) (hb : b ∈ univ.map lift) : ReflTransGen RZ aZ b := by
    obtain ⟨s, _, rfl⟩ := mem_map.mp hb
    exact lift_internal_reach R Z (hAZ ha) (hSZ s.2) (ht s.val s.property)
  obtain ⟨f, hf, ha'⟩ := SumnerPendantPath.rooted_path_of_reachable_set RZ tourZ aZ hs c
  exact ⟨f, fun i hi => congrArg (fun z : Z => z.val) (hf i hi), ha'⟩

/-- Any endpoint of the required directed path can be prescribed. Reversing
    the path-construction tournament leaves the set of anchors unchanged. -/
theorem reservoir_paths_at_endpoint (R : V → V → Prop)
    (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (strong : ∀ x y, ReflTransGen R x y)
    (A : Finset V) (hA : A.Nonempty) {r : ℕ} (i : Fin r)
    (endpoint : i.val = 0 ∨ i.val + 1 = r)
    (hsize : A.card ≤ r + 1) (hhost : 2 * r ≤ Fintype.card V) :
    ∃ Z : Finset V, A ⊆ Z ∧ Z.card = 2 * r ∧ ∀ a ∈ A,
      ∃ path : Fin r ↪ Z, (path i).1 = a ∧
      ∀ (j k : Fin r), j.val + 1 = k.val → R (path j).1 (path k).1 := by
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  rcases endpoint with hfirst | hlast
  · obtain ⟨Z, hAZ, hZ, hs⟩ := reservoir_starting_paths R tournament strong A hA r hr hsize hhost
    refine ⟨Z, hAZ, hZ, fun a ha => ?_⟩
    obtain ⟨f, hf, hlink⟩ := hs a ha
    exact ⟨f, hf i hfirst, hlink⟩
  · let reverse (a b : V) := R b a
    have hR (a b : V) (h : a ≠ b) : reverse a b ↔ ¬ reverse b a := tournament b a h.symm
    have hStrong (a b : V) : ReflTransGen reverse a b :=
      ReflTransGen.swap a b (strong b a)
    obtain ⟨Z, hAZ, hZ, hs⟩ := reservoir_starting_paths reverse hR hStrong A hA r hr hsize hhost
    refine ⟨Z, hAZ, hZ, fun a ha => ?_⟩
    obtain ⟨f, hf, hlink⟩ := hs a ha
    let g : Fin r ↪ Z := ⟨fun j => f j.rev, f.injective.comp Fin.rev_involutive.injective⟩
    refine ⟨g, hf i.rev (by rw [Fin.val_rev]; omega), ?_⟩
    intro j k hjk
    exact hlink k.rev j.rev (by simp only [Fin.val_rev]; omega)


end SumnerPendant

/- # Directed pendant paths with a small attachment set -/

namespace SumnerPendant

open Finset Relation Digraph SumnerUniversalTournamentConjecture

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The gate direction selects the absorption condition. The attachment
    index independently selects the starting or ending path reservoir. -/
theorem small_absorber_path_reservoir
    (D : Digraph W) (G : Digraph V) (hG : G.IsTournament)
    (strong : ∀ x y, ReflTransGen G.Adj x y)
    (P : Finset W) (e : Fin P.card ≃ P) (p : W) (i : Fin P.card)
    (hi : i.val = 0 ∨ i.val + 1 = P.card)
    (internal : ∀ j k, D.Adj (e j).1 (e k).1 → j.val + 1 = k.val)
    (A : Finset V) (hA : A.Nonempty) (hAc : A.card ≤ P.card + 1)
    (hHost : 2 * P.card ≤ Fintype.card V)
    (absorb : ∀ x ∉ A, ∃ a ∈ A,
      (D.Adj p (e i).1 → G.Adj x a) ∧ (D.Adj (e i).1 p → G.Adj a x)) :
    ∃ Z : Finset V, Z.card = 2 * P.card ∧ ∀ x ∉ Z, ∃ f : P ↪ Z,
      (∀ u v, D.Adj u.val v.val → G.Adj (f u).val (f v).val) ∧
      (D.Adj p (e i).1 → G.Adj x (f (e i)).val) ∧
      (D.Adj (e i).1 p → G.Adj (f (e i)).val x) := by
  obtain ⟨Z, hAZ, hZ, hzPath⟩ :=
    reservoir_paths_at_endpoint G.Adj hG.2 strong A hA i hi hAc hHost
  refine ⟨Z, hZ, fun x hx => ?_⟩
  obtain ⟨a, ha, hfwd, hback⟩ := absorb x (fun h => hx (hAZ h))
  obtain ⟨path, heq, hlink⟩ := hzPath a ha
  let f : P ↪ Z := ⟨path ∘ e.symm, path.injective.comp e.symm.injective⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u v huv
    apply hlink
    exact internal _ _ (by simpa only [Equiv.apply_symm_apply] using huv)
  · simpa only [f, Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply, heq]
      using hfwd
  · simpa only [f, Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply, heq]
      using hback

theorem embeds_of_small_path_absorber {n : ℕ} (ih : (∀ m, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G))
    (D : Digraph W) [DecidableRel D.Adj] (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (G : Digraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (strong : ∀ x y, ReflTransGen G.Adj x y)
    (P : Finset W) (e : Fin P.card ≃ P) (p : W) (i : Fin P.card)
    (hP : P.card + 2 ≤ n) (hp : p ∉ P) (hi : i.val = 0 ∨ i.val + 1 = P.card)
    (internal : ∀ j k, D.Adj (e j).1 (e k).1 → j.val + 1 = k.val)
    (gate : ∀ x ∉ P, ∀ y ∈ P, D.Adj x y ∨ D.Adj y x → x = p ∧ y = (e i).1)
    (A : Finset V) (hA : A.Nonempty) (hAc : A.card ≤ P.card + 1)
    (absorb : ∀ x ∉ A, ∃ a ∈ A,
      (D.Adj p (e i).1 → G.Adj x a) ∧ (D.Adj (e i).1 p → G.Adj a x)) : Embeds D G := by
  obtain ⟨Z, hZ, hmap⟩ := small_absorber_path_reservoir D G hG strong P e p i hi
    internal A hA hAc (by omega) absorb
  refine SumnerPendantWork.embeds_of_pendant_reservoir ih D hW hD G hV hG
    P (Nat.zero_lt_of_lt i.isLt) hP p (e i).1 hp (e i).2
    (fun x hx y hy => ⟨fun h => gate x hx y hy (Or.inl h), fun h => gate x hx y hy (Or.inr h)⟩)
    Z hZ ?_
  intro x hx
  obtain ⟨f, hf, hforward, hback⟩ := hmap x hx
  exact ⟨f, f.injective, hf, hforward, hback⟩

private theorem nonempty_of_absorbs {R : V → V → Prop} {A : Finset V}
    (hV : 0 < Fintype.card V) (hA : ∀ x ∉ A, ∃ a ∈ A, R x a) : A.Nonempty := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hV
  by_cases hx : x ∈ A
  · exact ⟨x, hx⟩
  · obtain ⟨a, ha, _⟩ := hA x hx
    exact ⟨a, ha⟩

/-- The logarithmic sufficient length written as an exact power-of-two
    bound. The host supplies an absorber in the direction of the gate. -/
theorem embeds_of_logarithmic_pendant {n : ℕ} (ih : (∀ m, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G))
    (D : Digraph W) [DecidableRel D.Adj] (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (G : Digraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (strong : ∀ x y, ReflTransGen G.Adj x y)
    (P : Finset W) (e : Fin P.card ≃ P) (p : W) (i : Fin P.card)
    (hP : P.card + 2 ≤ n) (hp : p ∉ P) (hi : i.val = 0 ∨ i.val + 1 = P.card)
    (internal : ∀ j k, D.Adj (e j).1 (e k).1 → j.val + 1 = k.val)
    (gate : ∀ x ∉ P, ∀ y ∈ P, D.Adj x y ∨ D.Adj y x → x = p ∧ y = (e i).1)
    (hPow : 2 * n - 1 < 2 ^ (P.card + 2)) : Embeds D G := by
  classical
  have hVc : 0 < Fintype.card V := by omega
  have hlog : (Fintype.card V + 1).log2 ≤ P.card + 1 := by
    have hb : Fintype.card V + 1 < 2 ^ (P.card + 2) := by omega
    exact Nat.le_of_lt_succ ((Nat.log2_lt (Nat.succ_ne_zero _)).mpr hb)
  have htr : ∀ {u v}, D.Adj u v → ¬ D.Adj v u := by
    obtain ⟨T, _, ho⟩ := hD
    exact fun h => (ho.2 _ _ (ho.1 _ _ h)).mp h
  by_cases forwards : D.Adj p (e i).1
  · obtain ⟨A, hAc, hA⟩ := logarithmic_absorber G.Adj hG.1 hG.2
    exact embeds_of_small_path_absorber ih D hW hD G hV hG strong P e p i hP hp hi internal gate
      A (nonempty_of_absorbs hVc hA) (hAc.trans hlog) (fun x hx => by
        obtain ⟨a, ha, h⟩ := hA x hx
        exact ⟨a, ha, fun _ => h, fun h' => (htr forwards h').elim⟩)
  · let rev (x y : V) := G.Adj y x
    let : DecidableRel rev := fun x y => inferInstanceAs (Decidable (G.Adj y x))
    obtain ⟨A, hAc, hA⟩ := logarithmic_absorber rev hG.1 (fun x y h => hG.2 y x h.symm)
    exact embeds_of_small_path_absorber ih D hW hD G hV hG strong P e p i hP hp hi internal gate
      A (nonempty_of_absorbs hVc hA) (hAc.trans hlog) (fun x hx => by
        obtain ⟨a, ha, h⟩ := hA x hx
        exact ⟨a, ha, fun h' => (forwards h').elim, fun _ => h⟩)

theorem log2_length_iff_pow {n r : ℕ} (hn : 2 ≤ n) :
    (2 * n - 1).log2 - 1 ≤ r ↔ 2 * n - 1 < 2 ^ (r + 2) := by
  rw [← Nat.log2_lt (show 2 * n - 1 ≠ 0 by omega)]
  omega


end SumnerPendant

/- # Reservoirs built from private witnesses of a minimal absorbing set -/

namespace SumnerPendantWitness

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (R : V → V → Prop) [DecidableRel R]

omit [Fintype V] [DecidableRel R] in
/-- If an absorber is minimal under deletion and a selected vertex has an
out-neighbor inside it, removing that vertex exposes its private witness. -/
theorem exists_private_witness
    (tour : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (loopless : ∀ x, ¬ R x x)
    {A : Finset V} (absorbs : ∀ x ∉ A, ∃ a ∈ A, R x a)
    (minimal : ∀ a ∈ A, ¬ (∀ x ∉ A.erase a, ∃ b ∈ A.erase a, R x b))
    {a : V} (ha : a ∈ A) (hns : ∃ b ∈ A, R a b) :
    ∃ x ∉ A, R x a ∧ ∀ b ∈ A, b ≠ a → R b x := by
  classical
  have hnot := minimal a ha
  push Not at hnot
  obtain ⟨x, hx, hno⟩ := hnot
  have hxa : x ≠ a := by
    rintro rfl
    obtain ⟨b, hb, hab⟩ := hns
    have hbne : b ≠ x := fun e => loopless x (e ▸ hab)
    exact hno b (mem_erase.mpr ⟨hbne, hb⟩) hab
  have hxA : x ∉ A := fun hxA => hx (mem_erase.mpr ⟨hxa, hxA⟩)
  obtain ⟨b, hb, hxb⟩ := absorbs x hxA
  have hba : b = a := by
    by_contra h
    exact hno b (mem_erase.mpr ⟨h, hb⟩) hxb
  refine ⟨x, hxA, hba ▸ hxb, fun b hb hba => ?_⟩
  have hbx : b ≠ x := fun e => hxA (e ▸ hb)
  exact (tour b x hbx).mpr (hno b (mem_erase.mpr ⟨hba, hb⟩))

/-- A minimal absorber of order (d ≥ 3) fits in a reservoir of order (2(d-1)).
Each absorber vertex has at least (d-2) available successors and a predecessor.
Distinct private witnesses provide the capacity without an extra host-size
assumption. -/
theorem private_witness_reservoir
    (tour : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (loopless : ∀ x, ¬ R x x)
    {A : Finset V} (hA : 3 ≤ A.card)
    (absorbs : ∀ x ∉ A, ∃ a ∈ A, R x a)
    (minimal : ∀ a ∈ A, ¬ (∀ x ∉ A.erase a, ∃ b ∈ A.erase a, R x b)) :
    ∃ Z : Finset V, A ⊆ Z ∧ Z.card = 2 * (A.card - 1) ∧
      ∀ a ∈ A, A.card - 2 ≤ (Z.filter (R a)).card ∧
        (Z.filter fun x => R x a).Nonempty := by
  classical
  let N := A.filter fun a => ∃ b ∈ A, R a b
  let T := A.filter fun a => ∀ b ∈ A, ¬ R b a
  have hNA : N ⊆ A := filter_subset ..
  have hTA : T ⊆ A := filter_subset ..
  have hTN : T ⊆ N := by
    intro a hat
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < A.card) a
    exact mem_filter.mpr ⟨hTA hat, b, hb,
      (tour a b hba.symm).mpr ((mem_filter.mp hat).2 b hb)⟩
  have hTc : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hne
    have hab := (tour a b hne).mpr ((mem_filter.mp ha).2 b (hTA hb))
    exact (mem_filter.mp hb).2 a (hTA ha) hab
  have hSc : (A \ N).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have ha' := mem_sdiff.mp ha
    have hb' := mem_sdiff.mp hb
    by_contra hne
    have hab : ¬ R a b := fun h => ha'.2 (mem_filter.mpr ⟨ha'.1, b, hb'.1, h⟩)
    have hba : ¬ R b a := fun h => hb'.2 (mem_filter.mpr ⟨hb'.1, a, ha'.1, h⟩)
    exact hab ((tour a b hne).mpr hba)
  rw [card_sdiff_of_subset hNA] at hSc
  have hNc : A.card - 2 ≤ N.card := by omega
  obtain ⟨B, hTB, hBN, hBc⟩ := exists_subsuperset_card_eq hTN (by omega) hNc
  have hBA : B ⊆ A := hBN.trans hNA
  have hprivate (b : B) : ∃ x ∉ A, R x b ∧ ∀ a ∈ A, a ≠ b → R a x :=
    exists_private_witness R tour loopless absorbs minimal (hBA b.property)
      (mem_filter.mp (hBN b.property)).2
  let w (b : B) : V := Classical.choose (hprivate b)
  have hw (b : B) : w b ∉ A ∧ R (w b) b ∧ ∀ a ∈ A, a ≠ b → R a (w b) :=
    Classical.choose_spec (hprivate b)
  have hwinj : Function.Injective w := by
    intro b c hbc
    apply Subtype.ext
    by_contra hne
    have hwt : R b (w c) := (hw c).2.2 b (hBA b.property) hne
    have hnot : ¬ R b (w b) := (tour (w b) b
      (fun e => (hw b).1 (e.symm ▸ hBA b.property))).mp (hw b).2.1
    exact hnot (hbc.symm ▸ hwt)
  let C := univ.image w
  have hC (b : B) : w b ∈ C := mem_image_of_mem w (mem_univ b)
  have hCd : Disjoint A C := by
    apply disjoint_left.mpr
    intro a ha hc
    obtain ⟨b, _, rfl⟩ := mem_image.mp hc
    exact (hw b).1 ha
  let Z := A ∪ C
  have hZc : Z.card = 2 * (A.card - 1) := by
    have hcc : C.card = B.card := by
      rw [card_image_of_injective _ hwinj, card_univ, Fintype.card_coe]
    rw [card_union_of_disjoint hCd, hcc, hBc]
    omega
  refine ⟨Z, subset_union_left, hZc, fun a ha => ⟨?_, ?_⟩⟩
  · let F := (B.erase a).attach.image fun b => w ⟨b.1, mem_of_mem_erase b.2⟩
    have hFc : F.card = (B.erase a).card := by
      have hinj : Function.Injective
          (fun b : ↥(B.erase a) => w ⟨b.1, mem_of_mem_erase b.2⟩) :=
        fun b c he => Subtype.ext (congrArg (fun x : B => x.val) (hwinj he))
      rw [card_image_of_injective _ hinj, card_attach]
    have hsub : F ⊆ Z.filter (R a) := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := mem_image.mp hx
      let bb : B := ⟨b.1, mem_of_mem_erase b.2⟩
      exact mem_filter.mpr ⟨mem_union_right _ (hC bb),
        (hw bb).2.2 a ha (ne_of_mem_erase b.2).symm⟩
    by_cases hn : a ∈ N
    · obtain ⟨u, hu, hau⟩ := (mem_filter.mp hn).2
      have huf : u ∉ F := by
        intro h
        obtain ⟨b, _, rfl⟩ := mem_image.mp h
        exact (hw ⟨b.1, mem_of_mem_erase b.2⟩).1 hu
      have hplus : (insert u F).card ≤ (Z.filter (R a)).card :=
        card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hu, hau⟩, hsub⟩)
      rw [card_insert_of_notMem huf, hFc, card_erase_eq_ite, hBc] at hplus
      split at hplus <;> omega
    · have hc : F.card ≤ (Z.filter (R a)).card := card_le_card hsub
      rw [hFc, erase_eq_of_notMem (fun h => hn (hBN h)), hBc] at hc
      exact hc
  · by_cases hta : a ∈ T
    · let aa : B := ⟨a, hTB hta⟩
      exact ⟨w aa, mem_filter.mpr ⟨mem_union_right _ (hC aa), (hw aa).2.1⟩⟩
    · have hnot : ¬ (∀ b ∈ A, ¬ R b a) := fun h => hta (mem_filter.mpr ⟨ha, h⟩)
      push Not at hnot
      obtain ⟨b, hb, hba⟩ := hnot
      exact ⟨b, mem_filter.mpr ⟨mem_union_left _ hb, hba⟩⟩

end SumnerPendantWitness

/- # Embedding a rooted piece from its outgoing and inward child sets -/

namespace SumnerPendantWitness

open Finset

variable {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]

/-- Join an embedding of the outward part to the root and the optional
single incoming vertex. The incoming vertex can only point to the root. -/
theorem assemble_rooted_piece
    (D : W → W → Prop) [DecidableRel D] (root : W)
    (hnIn : ∀ u v, D u root → D v root → u = v)
    (hfromIn : ∀ u v, D u root → D u v → v = root)
    (htoIn : ∀ u v, D u v → ¬ D v root)
    (R : V → V → Prop) [DecidableRel R]
    (anti : ∀ u v, R u v → ¬ R v u)
    {Z : Finset V} (a : Z)
    (incoming : (Z.filter fun x => R x a).Nonempty)
    (fOut : ↥((univ : Finset W).filter fun u => u ≠ root ∧ ¬ D u root) ↪
      ↥(Z.filter (R a)))
    (mapOut : ∀ u v, D u.1 v.1 → R (fOut u).1 (fOut v).1) :
    ∃ f : W ↪ Z, f root = a ∧ ∀ u v, D u v → R (f u).1 (f v).1 := by
  classical
  obtain ⟨b, hb⟩ := incoming
  let inwardImage : Z := ⟨b, (mem_filter.mp hb).1⟩
  have hba : R inwardImage.1 a := (mem_filter.mp hb).2
  have outMem (u : W) (hu : u ≠ root) (hi : ¬ D u root) :
      u ∈ (univ : Finset W).filter fun u => u ≠ root ∧ ¬ D u root :=
    mem_filter.mpr ⟨mem_univ _, hu, hi⟩
  let outImage (u : W) (hu : u ≠ root) (hi : ¬ D u root) : Z :=
    let e := fOut ⟨u, outMem u hu hi⟩
    ⟨e.1, (mem_filter.mp e.2).1⟩
  let f (u : W) : Z :=
    if hu : u = root then a
    else if hi : D u root then inwardImage
    else outImage u hu hi
  have hfRoot (u : W) (hu : u = root) : f u = a := by simp [f, hu]
  have hfIn (u : W) (hu : u ≠ root) (hi : D u root) : f u = inwardImage := by
    simp [f, hu, hi]
  have hfOut (u : W) (hu : u ≠ root) (hi : ¬ D u root) : f u = outImage u hu hi := by
    simp [f, hu, hi]
  have hrIn (u : W) (hu : u ≠ root) (hi : D u root) : R (f u).1 a := by
    rw [hfIn u hu hi]
    exact hba
  have hrOut (u : W) (hu : u ≠ root) (hi : ¬ D u root) : R a (f u).1 := by
    rw [hfOut u hu hi]
    exact (mem_filter.mp (fOut ⟨u, outMem u hu hi⟩).2).2
  have hloop (h : R a a) : False := anti _ _ h h
  have hneq (u : W) (hu : u ≠ root) : f u ≠ a := by
    intro h
    by_cases hi : D u root
    · exact hloop (h ▸ hrIn u hu hi)
    · exact hloop (h ▸ hrOut u hu hi)
  refine ⟨⟨f, ?_⟩, hfRoot root rfl, ?_⟩
  · intro u v huv
    change f u = f v at huv
    by_cases hu : u = root
    · rw [hfRoot u hu] at huv
      by_cases hv : v = root
      · exact hu.trans hv.symm
      · exact (hneq v hv huv.symm).elim
    · by_cases hv : v = root
      · exact (hneq u hu (huv.trans (hfRoot v hv))).elim
      · by_cases hi : D u root <;> by_cases hj : D v root
        · exact hnIn u v hi hj
        · have ha := hrIn u hu hi
          rw [huv] at ha
          exact (anti _ _ ha (hrOut v hv hj)).elim
        · have ha := hrOut u hu hi
          rw [huv] at ha
          exact (anti _ _ ha (hrIn v hv hj)).elim
        · rw [hfOut u hu hi, hfOut v hv hj] at huv
          have he : fOut ⟨u, outMem u hu hi⟩ = fOut ⟨v, outMem v hv hj⟩ :=
            Subtype.ext (congrArg (fun x : Z => x.val) huv)
          exact congrArg Subtype.val (fOut.injective he)
  · intro u v huv
    change R (f u).1 (f v).1
    by_cases hu : u = root
    · rw [hfRoot u hu]
      have hi := htoIn u v huv
      have hv : v ≠ root := by
        intro e
        subst u
        subst v
        exact hi huv
      exact hrOut v hv hi
    · by_cases hv : v = root
      · rw [hfRoot v hv]
        exact hrIn u hu (hv ▸ huv)
      · have hi : ¬ D u root := fun h => hv (hfromIn u v h huv)
        have hj := htoIn u v huv
        rw [hfOut u hu hi, hfOut v hv hj]
        exact mapOut ⟨u, outMem u hu hi⟩ ⟨v, outMem v hv hj⟩ huv

/-- An oriented star with at most one inward edge embeds at any chosen
reservoir vertex with enough successors and one predecessor. -/
theorem rooted_star_embedding
    (D : W → W → Prop) [DecidableRel D] (root : W)
    (dAnti : ∀ u v, D u v → ¬ D v u)
    (star : ∀ u v, D u v → u = root ∨ v = root)
    (hnIn : ∀ u v, D u root → D v root → u = v)
    (R : V → V → Prop) [DecidableRel R]
    (anti : ∀ u v, R u v → ¬ R v u)
    {Z : Finset V} (a : Z)
    (outgoing : Fintype.card W - 1 ≤ (Z.filter (R a)).card)
    (incoming : (Z.filter fun x => R x a).Nonempty) :
    ∃ f : W ↪ Z, f root = a ∧ ∀ u v, D u v → R (f u).1 (f v).1 := by
  classical
  let S := (univ : Finset W).filter fun u => u ≠ root ∧ ¬ D u root
  have hsub : S ⊆ (univ : Finset W).erase root := by
    intro u hu
    exact mem_erase.mpr ⟨(mem_filter.mp hu).2.1, mem_univ _⟩
  have hcard : Fintype.card ↥S ≤ Fintype.card ↥(Z.filter (R a)) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    apply le_trans (card_le_card hsub)
    simpa [card_erase_of_mem (mem_univ root)] using outgoing
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine assemble_rooted_piece D root hnIn ?_ ?_ R anti a incoming g ?_
  · intro u v hu huv
    rcases star u v huv with he | he
    · subst u
      exact (dAnti _ _ hu hu).elim
    · exact he
  · intro u v huv hv
    rcases star u v huv with he | he
    · subst u
      exact dAnti _ _ huv hv
    · subst v
      exact dAnti _ _ hv hv
  · intro u v huv
    rcases star _ _ huv with he | he
    · exact ((mem_filter.mp u.2).2.1 he).elim
    · exact ((mem_filter.mp v.2).2.1 he).elim

end SumnerPendantWitness

/- # Packing the directed paths of a rooted pendant subtree -/

namespace SumnerPendantWitness

open Finset BigOperators

/-- Index a family of finite paths by placing each path into a consecutive block. -/
theorem path_slots {k : ℕ} (length : Fin k → ℕ) :
    ∃ f : (Σ i, Fin (length i)) ↪ Fin (∑ i, length i),
      ∀ i (u v : Fin (length i)), u.val + 1 = v.val →
        (f ⟨i, u⟩).val + 1 = (f ⟨i, v⟩).val := by
  let before (i : Fin k) := (univ : Finset (Fin k)).filter (· < i)
  let start (i : Fin k) := ∑ j ∈ before i, length j
  have hstart (i : Fin k) :
      ∑ j ∈ insert i (before i), length j = start i + length i := by
    rw [sum_insert (by simp [before])]
    exact Nat.add_comm _ _
  have hbound (i : Fin k) : start i + length i ≤ ∑ j, length j := by
    rw [← hstart]
    exact sum_le_sum_of_subset (subset_univ _)
  have hstep (i j : Fin k) (hij : i < j) : start i + length i ≤ start j := by
    rw [← hstart]
    apply sum_le_sum_of_subset
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_filter.mpr ⟨mem_univ _, hij⟩
    · exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hu).2).trans hij⟩
  let f (x : Σ i, Fin (length i)) : Fin (∑ i, length i) :=
    ⟨start x.1 + x.2.val, (Nat.add_lt_add_left x.2.isLt _).trans_le (hbound x.1)⟩
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ he
    have h := congrArg Fin.val he
    change start i + u.val = start j + v.val at h
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have := hstep i j hlt
        have := u.isLt
        omega
      · exact heq
      · have := hstep j i hgt
        have := v.isLt
        omega
    subst j
    have huv : u = v := Fin.ext (Nat.add_left_cancel h)
    rw [huv]
  · intro i u v huv
    change start i + u.val + 1 = start i + v.val
    omega

/-- Embed directed paths in disjoint consecutive blocks of a Hamilton path.
The sizes can be zero and the host may have extra vertices. -/
theorem pack_directed_paths {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (tour : ∀ u v, u ≠ v → R u v ∨ R v u)
    {k : ℕ} (length : Fin k → ℕ) (capacity : (∑ i, length i) ≤ Fintype.card V) :
    ∃ f : (Σ i, Fin (length i)) ↪ V,
      ∀ i (u v : Fin (length i)), u.val + 1 = v.val → R (f ⟨i, u⟩) (f ⟨i, v⟩) := by
  obtain ⟨g, hg⟩ := path_slots length
  obtain ⟨f, hf⟩ := SumnerPendantPath.hamilton_path R tour
  refine ⟨g.trans ((Fin.castLEEmb capacity).trans f), ?_⟩
  intro i u v h
  exact hf _ _ (hg i u v h)

/-- An ordered decomposition of the outward part into directed paths and
an optional inward singleton suffices for rooted embedding in a reservoir. -/
theorem rooted_path_forest_embedding {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (D : W → W → Prop) [DecidableRel D] (root : W)
    (hnIn : ∀ u v, D u root → D v root → u = v)
    (hfromIn : ∀ u v, D u root → D u v → v = root)
    (htoIn : ∀ u v, D u v → ¬ D v root)
    {k : ℕ} (length : Fin k → ℕ)
    (order : ↥((univ : Finset W).filter fun u => u ≠ root ∧ ¬ D u root) ≃
      Σ i, Fin (length i))
    (arcs : ∀ u v, D u.1 v.1 → ∃ (i : Fin k) (j l : Fin (length i)),
      order u = ⟨i, j⟩ ∧ order v = ⟨i, l⟩ ∧ j.val + 1 = l.val)
    (R : V → V → Prop) [DecidableRel R]
    (tour : ∀ u v, u ≠ v → R u v ∨ R v u)
    (anti : ∀ u v, R u v → ¬ R v u)
    {Z : Finset V} (a : Z)
    (outgoing : Fintype.card W - 1 ≤ (Z.filter (R a)).card)
    (incoming : (Z.filter fun x => R x a).Nonempty) :
    ∃ f : W ↪ Z, f root = a ∧ ∀ u v, D u v → R (f u).1 (f v).1 := by
  let S := (univ : Finset W).filter fun u => u ≠ root ∧ ¬ D u root
  let T := Z.filter (R a)
  have hsub : S ⊆ (univ : Finset W).erase root := by
    intro u hu
    exact mem_erase.mpr ⟨(mem_filter.mp hu).2.1, mem_univ _⟩
  have hcard : (∑ i, length i) ≤ Fintype.card ↥T := by
    have hC := Fintype.card_congr order
    change Fintype.card ↥S = Fintype.card (Σ i, Fin (length i)) at hC
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] at hC
    rw [Fintype.card_coe, ← hC]
    apply le_trans (card_le_card hsub)
    simpa [T, card_erase_of_mem (mem_univ root)] using outgoing
  obtain ⟨g, hg⟩ := pack_directed_paths (V := ↥T) (fun u v => R u.1 v.1)
    (fun u v h => tour u.1 v.1 (fun he => h (Subtype.ext he))) length hcard
  refine assemble_rooted_piece D root hnIn hfromIn htoIn R anti a incoming
    (order.toEmbedding.trans g) ?_
  intro u v huv
  obtain ⟨i, j, l, hu, hv, h⟩ := arcs u v huv
  change R (g (order u)).1 (g (order v)).1
  rw [hu, hv]
  exact hg i j l h

end SumnerPendantWitness

/- # Absorbing a pendant star or a forest of paths through private witnesses -/

namespace SumnerPendantWitness

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open SumnerPendantWork (embeds_of_pendant_reservoir)

variable {n : ℕ}
variable (ih : ∀ m, 2 ≤ m → m < n →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
    Fintype.card W = m → IsOrientedTree D →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (D : Digraph W) [DecidableRel D.Adj] (hW : Fintype.card W = n)
  (hD : IsOrientedTree D)
variable (G : Digraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 2 * n - 2)
  (hG : G.IsTournament)
variable (P : Finset W) (hP : 2 ≤ P.card) (hPn : P.card + 2 ≤ n)
variable (p r : W) (hp : p ∉ P) (hr : r ∈ P)
variable (hgate : ∀ x ∉ P, ∀ y ∈ P,
  (D.Adj x y → x = p ∧ y = r) ∧ (D.Adj y x → x = p ∧ y = r))
variable (hpr : D.Adj p r)
variable (A : Finset V) (hA : A.card = P.card + 1)
variable (absorbs : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a)
variable (minimal : ∀ a ∈ A, ¬ (∀ x ∉ A.erase a, ∃ b ∈ A.erase a, G.Adj x b))

omit [Fintype V] in
private theorem tournament_no_reverse {G : Digraph V} (hG : G.IsTournament)
    (u v : V) (huv : G.Adj u v) : ¬ G.Adj v u := by
  by_cases he : u = v
  · subst v
    exact (hG.1 _ huv).elim
  · exact (hG.2 u v he).mp huv

omit [Fintype V] [DecidableEq V] in
private theorem tournament_edge_choice {G : Digraph V} (hG : G.IsTournament)
    (u v : V) (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  classical
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))


section Reservoir

include hD hG hP hpr hA absorbs minimal

/-- Private witnesses provide a reservoir for every rooted piece that fits
the available out-neighbors and one in-neighbor. -/
theorem exists_private_reservoir
    (embed : ∀ (Z : Finset V) (a : Z),
      P.card - 1 ≤ (Z.filter (G.Adj a)).card →
      (Z.filter fun x => G.Adj x a).Nonempty →
      ∃ f : P ↪ Z, f ⟨r, hr⟩ = a ∧
        ∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) :
    ∃ Z : Finset V, Z.card = 2 * P.card ∧
      ∀ x ∉ Z, ∃ f : P ↪ Z,
        (∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) ∧
        (D.Adj p r → G.Adj x (f ⟨r, hr⟩).1) ∧
        (D.Adj r p → G.Adj (f ⟨r, hr⟩).1 x) := by
  have hA₃ : 3 ≤ A.card := by omega
  obtain ⟨Z, hAZ, hZ, hdegree⟩ := private_witness_reservoir G.Adj hG.2 hG.1 hA₃
    absorbs minimal
  refine ⟨Z, by omega, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := absorbs x (fun ha => hx (hAZ ha))
  obtain ⟨hout, hin⟩ := hdegree a ha
  have hbound : P.card - 1 ≤ (Z.filter (G.Adj a)).card := by omega
  obtain ⟨f, hf, hmap⟩ := embed Z ⟨a, hAZ ha⟩ hbound hin
  refine ⟨f, hmap, ?_, ?_⟩
  · intro _
    rw [hf]
    exact hxa
  · intro hrp
    obtain ⟨T, _, hOrient⟩ := hD
    exact ((hOrient.2 p r (hOrient.1 p r hpr)).mp hpr hrp).elim

/-- A pendant star with at most one inward edge admits an anchored
reservoir built from its matching minimal absorber. -/
theorem exists_private_star_reservoir
    (star : ∀ u v : P, D.Adj u v → u = ⟨r, hr⟩ ∨ v = ⟨r, hr⟩)
    (oneIn : ∀ u v : P, D.Adj u r → D.Adj v r → u = v) :
    ∃ Z : Finset V, Z.card = 2 * P.card ∧
      ∀ x ∉ Z, ∃ f : P ↪ Z,
        (∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) ∧
        (D.Adj p r → G.Adj x (f ⟨r, hr⟩).1) ∧
        (D.Adj r p → G.Adj (f ⟨r, hr⟩).1 x) := by
  apply exists_private_reservoir D hD G hG P hP p r hr hpr A hA absorbs minimal
  intro Z a hout hin
  have hAnti (u v : P) (h : D.Adj u v) : ¬ D.Adj v u := by
    obtain ⟨T, _, hOrient⟩ := hD
    exact (hOrient.2 u v (hOrient.1 u v h)).mp h
  apply rooted_star_embedding (fun (u v : P) => D.Adj u v) ⟨r, hr⟩ hAnti
    star oneIn G.Adj (tournament_no_reverse hG) a
  · simpa only [Fintype.card_coe] using hout
  · exact hin

/-- An outward family of directed paths and an optional incoming singleton
admit an anchored reservoir from the same construction. -/
theorem exists_private_path_forest_reservoir
    (oneIn : ∀ u v : P, D.Adj u r → D.Adj v r → u = v)
    (hfromIn : ∀ u v : P, D.Adj u r → D.Adj u v → v = ⟨r, hr⟩)
    (htoIn : ∀ u v : P, D.Adj u v → ¬ D.Adj v r)
    {k : ℕ} (length : Fin k → ℕ)
    (order : ↥((univ : Finset ↥P).filter fun (u : P) => u ≠ (⟨r, hr⟩ : P) ∧ ¬ D.Adj u.val r) ≃
      Σ i, Fin (length i))
    (arcs : ∀ u v, D.Adj u.1.val v.1.val → ∃ (i : Fin k) (j l : Fin (length i)),
      order u = ⟨i, j⟩ ∧ order v = ⟨i, l⟩ ∧ j.val + 1 = l.val) :
    ∃ Z : Finset V, Z.card = 2 * P.card ∧
      ∀ x ∉ Z, ∃ f : P ↪ Z,
        (∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) ∧
        (D.Adj p r → G.Adj x (f ⟨r, hr⟩).1) ∧
        (D.Adj r p → G.Adj (f ⟨r, hr⟩).1 x) := by
  apply exists_private_reservoir D hD G hG P hP p r hr hpr A hA absorbs minimal
  intro Z a hout hin
  apply rooted_path_forest_embedding (fun (u v : P) => D.Adj u v) ⟨r, hr⟩
    oneIn hfromIn htoIn length order arcs G.Adj (tournament_edge_choice hG)
    (tournament_no_reverse hG) a
  · simpa only [Fintype.card_coe] using hout
  · exact hin

omit hpr absorbs minimal in
/-- Reverse all arcs to obtain an anchored reservoir at an inward gate
using a minimal dominating set. -/
theorem exists_private_reservoir_dual
    (hrp : D.Adj r p)
    (dominates : ∀ x ∉ A, ∃ a ∈ A, G.Adj a x)
    (domMinimal : ∀ a ∈ A, ¬ (∀ x ∉ A.erase a, ∃ b ∈ A.erase a, G.Adj b x))
    (embed : ∀ (Z : Finset V) (a : Z),
      P.card - 1 ≤ (Z.filter fun x => G.Adj x a).card →
      (Z.filter (G.Adj a)).Nonempty →
      ∃ f : P ↪ Z, f ⟨r, hr⟩ = a ∧
        ∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) :
    ∃ Z : Finset V, Z.card = 2 * P.card ∧
      ∀ x ∉ Z, ∃ f : P ↪ Z,
        (∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) ∧
        (D.Adj p r → G.Adj x (f ⟨r, hr⟩).1) ∧
        (D.Adj r p → G.Adj (f ⟨r, hr⟩).1 x) := by
  let Dr : Digraph W := ⟨fun u v => D.Adj v u⟩
  let Gr : Digraph V := ⟨fun u v => G.Adj v u⟩
  let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have hDr : IsOrientedTree Dr := by
    obtain ⟨T, ht, ho⟩ := hD
    exact ⟨T, ht, ⟨fun u v e => (ho.1 v u e).symm, fun u v h => ho.2 v u h.symm⟩⟩
  have hGr : Gr.IsTournament := ⟨hG.1, fun u v h => hG.2 v u h.symm⟩
  obtain ⟨Z, hZ, hMap⟩ := exists_private_reservoir Dr hDr Gr hGr P hP p r hr hrp
    A hA dominates domMinimal (fun Z a hOut hIn => by
      obtain ⟨f, hf, hpres⟩ := embed Z a hOut hIn
      exact ⟨f, hf, fun u v e => hpres v u e⟩)
  refine ⟨Z, hZ, ?_⟩
  intro x hx
  obtain ⟨g, hg, hg1, hg2⟩ := hMap x hx
  exact ⟨g, fun u v huv => hg v u huv, hg2, hg1⟩

end Reservoir

section Glue

include ih hW hD hV hG hP hPn hp hgate

private theorem embed_certificate
    (certificate : ∃ Z : Finset V, Z.card = 2 * P.card ∧
      ∀ x ∉ Z, ∃ f : P ↪ Z,
        (∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) ∧
        (D.Adj p r → G.Adj x (f ⟨r, hr⟩).1) ∧
        (D.Adj r p → G.Adj (f ⟨r, hr⟩).1 x)) :
    Embeds D G := by
  obtain ⟨Z, hZ, hMap⟩ := certificate
  apply embeds_of_pendant_reservoir ih D hW hD G hV hG P (by omega) hPn p r hp hr hgate Z hZ
  intro x hx
  obtain ⟨g, hArcs, hOut, hIn⟩ := hMap x hx
  exact ⟨g, g.injective, hArcs, hOut, hIn⟩

include hpr hA absorbs minimal

theorem embeds_of_private_reservoir
    (embed : ∀ (Z : Finset V) (a : Z),
      P.card - 1 ≤ (Z.filter (G.Adj a)).card →
      (Z.filter fun x => G.Adj x a).Nonempty →
      ∃ f : P ↪ Z, f ⟨r, hr⟩ = a ∧
        ∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) : Embeds D G :=
  embed_certificate ih D hW hD G hV hG P hP hPn p r hp hr hgate
    (exists_private_reservoir D hD G hG P hP p r hr hpr A hA absorbs minimal embed)

theorem embeds_of_private_star
    (star : ∀ u v : P, D.Adj u v → u = ⟨r, hr⟩ ∨ v = ⟨r, hr⟩)
    (oneIn : ∀ u v : P, D.Adj u r → D.Adj v r → u = v) : Embeds D G :=
  embed_certificate ih D hW hD G hV hG P hP hPn p r hp hr hgate
    (exists_private_star_reservoir D hD G hG P hP p r hr hpr A hA absorbs minimal star oneIn)

theorem embeds_of_private_path_forest
    (oneIn : ∀ u v : P, D.Adj u r → D.Adj v r → u = v)
    (hfromIn : ∀ u v : P, D.Adj u r → D.Adj u v → v = ⟨r, hr⟩)
    (htoIn : ∀ u v : P, D.Adj u v → ¬ D.Adj v r)
    {k : ℕ} (length : Fin k → ℕ)
    (order : ↥((univ : Finset ↥P).filter fun (u : P) => u ≠ (⟨r, hr⟩ : P) ∧ ¬ D.Adj u.val r) ≃
      Σ i, Fin (length i))
    (arcs : ∀ u v, D.Adj u.1.val v.1.val → ∃ (i : Fin k) (j l : Fin (length i)),
      order u = ⟨i, j⟩ ∧ order v = ⟨i, l⟩ ∧ j.val + 1 = l.val) : Embeds D G :=
  embed_certificate ih D hW hD G hV hG P hP hPn p r hp hr hgate
    (exists_private_path_forest_reservoir D hD G hG P hP p r hr hpr A hA absorbs minimal oneIn hfromIn htoIn length order arcs)

omit hpr absorbs minimal in
theorem embeds_of_private_reservoir_dual
    (hrp : D.Adj r p)
    (dominates : ∀ x ∉ A, ∃ a ∈ A, G.Adj a x)
    (domMinimal : ∀ a ∈ A, ¬ (∀ x ∉ A.erase a, ∃ b ∈ A.erase a, G.Adj b x))
    (embed : ∀ (Z : Finset V) (a : Z),
      P.card - 1 ≤ (Z.filter fun x => G.Adj x a).card →
      (Z.filter (G.Adj a)).Nonempty →
      ∃ f : P ↪ Z, f ⟨r, hr⟩ = a ∧
        ∀ u v : P, D.Adj u v → G.Adj (f u).1 (f v).1) : Embeds D G :=
  embed_certificate ih D hW hD G hV hG P hP hPn p r hp hr hgate
    (exists_private_reservoir_dual D hD G hG P hP p r hr A hA hrp dominates domMinimal embed)

end Glue

end SumnerPendantWitness

/- # Remaining branches after absorbing single-gate pendant components -/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R2

open Finset Digraph SumnerUniversalTournamentConjecture

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 14 →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
    let d := D.Adj
    let k := #{w | #{z | d w z ∨ d z w} = 1}
    Fintype.card W = n → IsOrientedTree D →
    (¬ ∃ u : Fin 4 ↪ W,
      (∀ i, i.val ≠ 0 → ∃ j < i, d (u j) (u i) ∨ d (u i) (u j)) ∧
      ∃ A : Finset W, (∀ i, u i ∉ A) ∧ (∀ x ∈ A, #{z | d z x} = 1) ∧
      (∀ y, (∀ i, y ≠ u i) → y ∉ A → #{z | d y z} = 1) ∧
      (∀ x ∈ A, ∀ y, (∀ i, y ≠ u i) → y ∉ A → ¬ d x y ∧ ¬ d y x)) →
    4 < k → n + 4 ≤ 3 * k → 5 ≤ n - k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    let g := G.Adj
    let d' := fun (b : Bool) x y => if b then d x y else d y x
    let g' := fun (b : Bool) x y => if b then g x y else g y x
    Fintype.card V = 2 * n - 2 → G.IsTournament →
    (∀ S : Finset V, #S ≤ 1 → ∀ X, Disjoint S X → X.Nonempty →
      S ∪ X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ S ∧ y ∉ X ∧ g y x) →
    (∃ v, #{u | g v u} ≠ n - 1 ∧ #{u | g v u} ≠ n - 2) →
    (∀ b, ¬ ∃ (j : ℕ) (Z : Finset V), 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
      j ≤ #{w | #{z | d' b z w} = 1 ∧ ∀ z, ¬ d' b w z} ∧
      ∀ w ∉ Z, j ≤ #{z ∈ Z | g' b w z}) →
    (¬ ∃ (P : Finset W) (p a : W) (ha : a ∈ P) (Z : Finset V),
      0 < #P ∧ #P + 2 ≤ n ∧ p ∉ P ∧ #Z = 2 * #P ∧
      (∀ x ∉ P, ∀ y ∈ P, d x y ∨ d y x → x = p ∧ y = a) ∧
      ∀ x ∉ Z, ∃ f : P ↪ Z,
        (∀ u v, d u.val v.val → g (f u).val (f v).val) ∧
        (d p a → g x (f ⟨a, ha⟩).val) ∧ (d a p → g (f ⟨a, ha⟩).val x)) →
    Embeds D G

def H2 : Prop :=
  ∀ n : ℕ, 15 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
    let d := D.Adj
    let k := #{w | #{z | d w z ∨ d z w} = 1}
    Fintype.card W = n → IsOrientedTree D →
    (¬ ∃ u : Fin 4 ↪ W,
      (∀ i, i.val ≠ 0 → ∃ j < i, d (u j) (u i) ∨ d (u i) (u j)) ∧
      ∃ A : Finset W, (∀ i, u i ∉ A) ∧ (∀ x ∈ A, #{z | d z x} = 1) ∧
      (∀ y, (∀ i, y ≠ u i) → y ∉ A → #{z | d y z} = 1) ∧
      (∀ x ∈ A, ∀ y, (∀ i, y ≠ u i) → y ∉ A → ¬ d x y ∧ ¬ d y x)) →
    4 < k → n + 4 ≤ 3 * k → 5 ≤ n - k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    let g := G.Adj
    let d' := fun (b : Bool) x y => if b then d x y else d y x
    let g' := fun (b : Bool) x y => if b then g x y else g y x
    Fintype.card V = 2 * n - 2 → G.IsTournament →
    (∀ S : Finset V, #S ≤ 1 → ∀ X, Disjoint S X → X.Nonempty →
      S ∪ X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ S ∧ y ∉ X ∧ g y x) →
    (∃ v, #{u | g v u} ≠ n - 1 ∧ #{u | g v u} ≠ n - 2) →
    (∀ b, ¬ ∃ (j : ℕ) (Z : Finset V), 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
      j ≤ #{w | #{z | d' b z w} = 1 ∧ ∀ z, ¬ d' b w z} ∧
      ∀ w ∉ Z, j ≤ #{z ∈ Z | g' b w z}) →
    (¬ ∃ (P : Finset W) (p a : W) (ha : a ∈ P) (Z : Finset V),
      0 < #P ∧ #P + 2 ≤ n ∧ p ∉ P ∧ #Z = 2 * #P ∧
      (∀ x ∉ P, ∀ y ∈ P, d x y ∨ d y x → x = p ∧ y = a) ∧
      ∀ x ∉ Z, ∃ f : P ↪ Z,
        (∀ u v, d u.val v.val → g (f u).val (f v).val) ∧
        (d p a → g x (f ⟨a, ha⟩).val) ∧ (d a p → g (f ⟨a, ha⟩).val x)) →
    Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H2 := by
  intro hsmall hlarge n hn ih W _ _ D _ hW hD heart leaves lower core
    V _ _ G _ hV hG twoStrong nonregular oldAbs oldDom
  classical
  by_contra noEmbedding
  have noHeart :
      ¬ ∃ u : Fin 4 ↪ W,
          (∀ i, i.val ≠ 0 → ∃ j < i, D.Adj (u j) (u i) ∨ D.Adj (u i) (u j)) ∧
          ∃ A : Finset W, (∀ i, u i ∉ A) ∧ (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y, (∀ i, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y, (∀ i, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x) := by
    rintro ⟨u, hu, hA⟩
    exact heart ⟨u, u.injective, fun i hi => hu i hi, hA⟩
  let d' (b : Bool) x y := if b then D.Adj x y else D.Adj y x
  let g' (b : Bool) x y := if b then G.Adj x y else G.Adj y x
  have old (b : Bool) :
      ¬ ∃ (j : ℕ) (Z : Finset V), 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
        j ≤ #{w | #{z | d' b z w} = 1 ∧ ∀ z, ¬ d' b w z} ∧
        ∀ w ∉ Z, j ≤ #{z ∈ Z | g' b w z} := by
    cases b
    · simpa [d', g'] using oldDom
    · simpa [d', g'] using oldAbs
  have noReservoir :
      ¬ ∃ (P : Finset W) (p a : W) (ha : a ∈ P) (Z : Finset V),
        0 < #P ∧ #P + 2 ≤ n ∧ p ∉ P ∧ #Z = 2 * #P ∧
        (∀ x ∉ P, ∀ y ∈ P, D.Adj x y ∨ D.Adj y x → x = p ∧ y = a) ∧
        ∀ x ∉ Z, ∃ f : P ↪ Z,
          (∀ u v, D.Adj u.val v.val → G.Adj (f u).val (f v).val) ∧
          (D.Adj p a → G.Adj x (f ⟨a, ha⟩).val) ∧ (D.Adj a p → G.Adj (f ⟨a, ha⟩).val x) := by
    rintro ⟨P, p, a, ha, Z, hp₀, hp₁, hp, hZ, gate, hmaps⟩
    apply noEmbedding
    refine SumnerPendantWork.embeds_of_pendant_reservoir ih D hW hD G hV hG P
      hp₀ hp₁ p a hp ha
      (fun x hx y hy => ⟨fun h => gate x hx y hy (Or.inl h), fun h => gate x hx y hy (Or.inr h)⟩)
      Z hZ ?_
    intro x hx
    obtain ⟨f, hf, hforward, hback⟩ := hmaps x hx
    exact ⟨f, f.injective, hf, hforward, hback⟩
  by_cases h : n ≤ 14
  · exact noEmbedding (hsmall n hn h ih D hW hD noHeart leaves lower core
      G hV hG twoStrong nonregular old noReservoir)
  · exact noEmbedding (hlarge n (by omega) ih D hW hD noHeart leaves lower core
      G hV hG twoStrong nonregular old noReservoir)

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R2
