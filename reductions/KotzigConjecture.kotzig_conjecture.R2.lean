import FormalConjectures.Paper.KotzigConjecture
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

-- Reduction KotzigConjecture.kotzig_conjecture.R2
-- Credit: @perturbedmuffin

/-!
# Cyclic differences and graceful cores

A cover of all nonzero differences is bijective on oriented edges by the
dart cardinality. Translations then partition the host edges. A graceful
core can be enlarged by labeling outside leaves in nondecreasing order of
their parent labels, which fills the remaining positive lengths.

The leaf-extension construction is due to Barrientos and Minion,
`New Advances in Kotzig's Conjecture` (2019).
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R2

open SimpleGraph


/-- A tree whose edges form a consecutive incidence order has a graceful labeling. -/
def H1 : Prop :=
  ∀ {U : Type} [Finite U] (C : SimpleGraph U), C.IsTree →
    ∀ k : ℕ, C.edgeSet.ncard = k →
      (∃ edge : Fin k ≃ C.edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
        ∃ u : U, u ∈ (edge i).val ∧ u ∈ (edge j).val) →
      ∃ g : U ↪ Fin (k + 1), ∀ r : ℕ, 0 < r → r ≤ k →
        ∃ u v, C.Adj u v ∧ (g u).val + r = (g v).val

/-- Trees with no such core and attached leaves need a cyclic difference cover. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
        (T.induce W).edgeSet.ncard = k ∧
        (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
          ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
        Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
        (∀ v ∉ W, ∃ u : W, T.Adj u.val v)) →
      ∃ g : V ↪ Fin (2 * n + 1),
        ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d

theorem decomposition_of_differences {V : Type} [Finite V] (T : SimpleGraph V)
    (n : ℕ) (hn : T.edgeSet.ncard = n) (g : V ↪ Fin (2 * n + 1))
    (hg : ∀ d : Fin (2 * n + 1), d ≠ 0 →
      ∃ u v, T.Adj u v ∧ g v - g u = d) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let δ : T.Dart → {d : Fin (2 * n + 1) // d ≠ 0} :=
    fun a => ⟨g a.snd - g a.fst, sub_ne_zero.mpr (fun h => a.snd_ne_fst (g.injective h))⟩
  have hsurj : Function.Surjective δ := by
    intro d
    obtain ⟨u, v, huv, hd⟩ := hg d.val d.property
    exact ⟨⟨(u, v), huv⟩, Subtype.ext hd⟩
  have hcard₁ : Fintype.card T.Dart = 2 * n := by
    rw [T.dart_card_eq_twice_card_edges, ← hn, Set.ncard_eq_toFinset_card']
    rfl
  have hcard₂ : Fintype.card {d : Fin (2 * n + 1) // d ≠ 0} = 2 * n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  have hinj := ((Fintype.bijective_iff_surjective_and_card δ).mpr
    ⟨hsurj, hcard₁.trans hcard₂.symm⟩).injective
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    ⟨fun v => g v + i, fun _ _ h => g.injective (add_right_cancel h)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i v
    change g v + i = g v + 0 + i
    simp
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, map_adj] at he₁ he₂
      obtain ⟨u, v, huv, rfl, rfl⟩ := he₁
      obtain ⟨u', v', huv', hu, hv⟩ := he₂
      change g u' + j = g u + i at hu
      change g v' + j = g v + i at hv
      have hd : δ ⟨(u, v), huv⟩ = δ ⟨(u', v'), huv'⟩ := by
        apply Subtype.ext
        change g v - g u = g v' - g u'
        calc
          g v - g u = (g v + i) - (g u + i) := by abel
          _ = (g v' + j) - (g u' + j) := by rw [hu, hv]
          _ = g v' - g u' := by abel
      have he := congrArg (fun d : T.Dart => d.fst) (hinj hd)
      change u = u' at he
      rw [← he] at hu
      exact hij (add_left_cancel hu).symm
  · ext a b
    simp only [iSup_adj, top_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (T.map (f i)).ne_of_adj hi
    · intro hab
      obtain ⟨u, v, huv, hd⟩ := hg (b - a) (sub_ne_zero.mpr hab.symm)
      refine ⟨a - g u, ?_⟩
      rw [map_adj]
      refine ⟨u, v, huv, ?_, ?_⟩
      · change g u + (a - g u) = a
        abel
      · change g v + (a - g u) = b
        calc
          g v + (a - g u) = (g v - g u) + a := by abel
          _ = b := by rw [hd]; abel

theorem cyclic_cover_of_positive {V : Type} (T : SimpleGraph V) (n : ℕ)
    (g : V ↪ Fin (2 * n + 1))
    (hpos : ∀ r : ℕ, 0 < r → r ≤ n →
      ∃ u v, T.Adj u v ∧ (g u).val + r = (g v).val) :
    ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d := by
  intro d hd
  have hd0 : d.val ≠ 0 := Fin.val_ne_zero_iff.mpr hd
  by_cases hdn : d.val ≤ n
  · obtain ⟨u, v, huv, hv⟩ := hpos d.val (by omega) hdn
    refine ⟨u, v, huv, Fin.ext ?_⟩
    rw [Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (by omega))]
    omega
  · let r := 2 * n + 1 - d.val
    have hdb := d.isLt
    obtain ⟨u, v, huv, hv⟩ := hpos r (by dsimp [r]; omega) (by dsimp [r]; omega)
    refine ⟨v, u, huv.symm, Fin.ext ?_⟩
    have huv' : g u < g v := by
      apply Fin.lt_def.mpr
      dsimp [r] at hv
      omega
    rw [Fin.coe_sub_iff_lt.mpr huv']
    dsimp [r] at hv
    omega

theorem cover_with_leaves {V : Type} (T : SimpleGraph V) (n k : ℕ) (hk : k ≤ n)
    (W : Set V) (g : W ↪ Fin (k + 1))
    (hcore : ∀ r : ℕ, 0 < r → r ≤ k →
      ∃ u v : W, (T.induce W).Adj u v ∧ (g u).val + r = (g v).val)
    (e : Fin (n - k) ≃ {v // v ∉ W}) (p : Fin (n - k) → W)
    (hparent : ∀ i, T.Adj (p i).val (e i).val) :
    ∃ f : V ↪ Fin (2 * n + 1),
      ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ f v - f u = d := by
  classical
  let π := Tuple.sort (fun i => (g (p i)).val)
  let leaves := π.trans e
  let parent := p ∘ π
  have hmono : Monotone (fun i => (g (parent i)).val) :=
    Tuple.monotone_sort (fun i => (g (p i)).val)
  let vertices : W ⊕ Fin (n - k) ≃ V :=
    (Equiv.sumCongr (Equiv.refl W) leaves).trans (Equiv.sumCompl (fun v => v ∈ W))
  let leafLabel (i : Fin (n - k)) := (g (parent i)).val + k + (i.val + 1)
  have hleafLo (i : Fin (n - k)) : k < leafLabel i := by dsimp [leafLabel]; omega
  have hleafHi (i : Fin (n - k)) : leafLabel i < 2 * n + 1 := by
    have hg := (g (parent i)).isLt
    have hi := i.isLt
    dsimp [leafLabel]
    omega
  have hstrict : StrictMono leafLabel := by
    intro i j hij
    have h₁ : (g (parent i)).val ≤ (g (parent j)).val := hmono (le_of_lt hij)
    have h₂ : i.val < j.val := hij
    dsimp [leafLabel]
    omega
  let label : W ⊕ Fin (n - k) → Fin (2 * n + 1)
    | .inl u => ⟨(g u).val, by have := (g u).isLt; omega⟩
    | .inr i => ⟨leafLabel i, hleafHi i⟩
  have hlabel : Function.Injective label := by
    intro x y hxy
    have h := congrArg Fin.val hxy
    rcases x with u | i <;> rcases y with v | j
    · exact congrArg Sum.inl (g.injective (Fin.ext h))
    · change (g u).val = leafLabel j at h
      have := (g u).isLt
      have := hleafLo j
      omega
    · change leafLabel i = (g v).val at h
      have := (g v).isLt
      have := hleafLo i
      omega
    · exact congrArg Sum.inr (hstrict.injective h)
  let f := vertices.symm.toEmbedding.trans (⟨label, hlabel⟩ : _ ↪ _)
  have hvalue (u : W ⊕ Fin (n - k)) : f (vertices u) = label u := by
    change label (vertices.symm (vertices u)) = label u
    rw [vertices.symm_apply_apply]
  have hW (u : W) : vertices (.inl u) = u.val := rfl
  have hL (i : Fin (n - k)) : vertices (.inr i) = (leaves i).val := rfl
  refine ⟨f, cyclic_cover_of_positive T n f ?_⟩
  intro r hr hrn
  by_cases hrk : r ≤ k
  · obtain ⟨u, v, huv, huvlabel⟩ := hcore r hr hrk
    refine ⟨vertices (.inl u), vertices (.inl v), ?_, ?_⟩
    · rw [hW, hW]
      exact huv
    · rw [hvalue, hvalue]
      exact huvlabel
  · let i : Fin (n - k) := ⟨r - k - 1, by omega⟩
    refine ⟨vertices (.inl (parent i)), vertices (.inr i), ?_, ?_⟩
    · rw [hW, hL]
      exact hparent (π i)
    · rw [hvalue, hvalue]
      change (g (parent i)).val + r = leafLabel i
      dsimp [leafLabel, i]
      omega


theorem main : H1 → H2 → type_of% @KotzigConjecture.kotzig_conjecture := by
  intro h1 h2 V _ T hT n hn
  classical
  by_cases h : ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
      (T.induce W).edgeSet.ncard = k ∧
      (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
        ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
      Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
      (∀ v ∉ W, ∃ u : W, T.Adj u.val v)
  · obtain ⟨W, k, hkn, hTree, hEdges, hOrder, ⟨e⟩, hAttach⟩ := h
    obtain ⟨g, hg⟩ := h1 (T.induce W) hTree k hEdges hOrder
    have hNeighbors (i : Fin (n - k)) : ∃ u : W, T.Adj u.val (e i).val :=
      hAttach (e i).val (e i).property
    choose p hp using hNeighbors
    obtain ⟨f, hf⟩ := cover_with_leaves T n k hkn W g hg e p hp
    exact decomposition_of_differences T n hn f hf
  · obtain ⟨g, hg⟩ := h2 T hT n hn h
    exact decomposition_of_differences T n hn g hg

end OMA.R_KotzigConjecture_kotzig_conjecture_R2
