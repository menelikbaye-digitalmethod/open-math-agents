import FormalConjectures.Wikipedia.PetersenColoringConjecture

/-!
Jaeger's equivalence: Petersen colourings and normal 5-edge-colourings of a cubic graph.

`L` labels the Petersen edge `xy` by the unique element of `Fin 5` outside `x ∪ y`; as the elements
of `Fin 5` sum to `0`, it is minus the sum of `x ∪ y`. One finite check `a` drives the proof: every
Petersen vertex has three edges, and some edge at both `x` and `y` is labelled `i` exactly when `i`
is in `xᶜ ∩ yᶜ` and `xᶜ ∪ yᶜ` has 3 or 5 elements (`x = y` gives the labels at a vertex).
Forward: compose with `L`; a three-element image makes the colouring injective at each vertex.
Backward: `w v` is the complement of the colours at `v`, and `a` supplies, for each edge, a Petersen
edge at both of its end vertices' images carrying its colour; injectivity and counting do the rest.

Reused from the incumbent proof: the missing-element edge label and composing it with the Petersen
colouring; the Petersen vertex whose complement is the set of colours at `v`; the 3-or-5 criterion
on `xᶜ ∪ yᶜ` in both directions checked by `decide +kernel`; the labels at a vertex `x` being `xᶜ`
(there a separate lemma); the membership form of incidence sets (`I`); the edge neighbourhood as
the union of two incidence sets (`J`); injectivity of the colouring at a vertex and the count of
its three colours. New here: the sum formula for `L`, the single lemma `a` replacing six, no
explicit inverse map `E`, choosing the Petersen edge from `a`, and the counting arguments.
-/
open SimpleGraph Finset PetersenColoringConjecture

def L (e : Sym2 PetersenVertex) : Fin 5 := -∑ x ∈ e.toFinset, x.1.sum id

abbrev P (x) := petersenGraph.incidenceFinset x

lemma a : ∀ x y, #(P x) = 3 ∧ ∀ i, (∃ f ∈ P x, f ∈ P y ∧ L f = i) ↔
    i ∈ x.1ᶜ ∧ i ∈ y.1ᶜ ∧ (#(x.1ᶜ ∪ y.1ᶜ) = 3 ∨ #(x.1ᶜ ∪ y.1ᶜ) = 5) := by
  decide +kernel

theorem OMA.solution :
    type_of% @PetersenColoringConjecture.petersen_coloring_conjecture.variants.normal_five_edge_coloring := by
  intro V _ _ G _ U
  let N u := G.incidenceFinset u
  have I u e : e ∈ N u ↔ e ∈ G.edgeFinset ∧ u ∈ e := by simp [N, incidenceSet]
  have D u : #(N u) = 3 := by simp [N, U]
  have J (c : Sym2 V → Fin 5) u v : {f ∈ G.edgeFinset | ∃ w, w ∈ s(u, v) ∧ w ∈ f}.image c =
      (N u).image c ∪ (N v).image c := by grind
  constructor
  · rintro ⟨φ, T⟩
    choose w W _ using T
    have K v : (N v).image (L ∘ φ) = (w v).1ᶜ := by
      rw [← image_image, W]; ext; simpa [card_compl, (w v).2] using (a (w v) (w v)).2 _
    have B v : Set.InjOn (L ∘ φ) (N v) := card_image_iff.1 (by simp [K, card_compl, D, (w v).2])
    refine ⟨L ∘ φ, by grind [Set.InjOn], Sym2.ind fun u v h => ?_⟩
    rw [J, K, K]
    exact (((a (w u) (w v)).2 _).1 ⟨φ s(u, v), by grind, by grind, rfl⟩).2.2
  · rintro ⟨c, S, R⟩
    have B v : Set.InjOn c (N v) := by grind [Set.InjOn]
    choose w W using fun v => show ∃ x : PetersenVertex, x.1ᶜ = (N v).image c from
      ⟨⟨_, by simp [card_compl, card_image_of_injOn (B v), D]⟩, compl_compl _⟩
    have T : ∀ e, ∃ f, ∀ v, e ∈ N v → f ∈ P (w v) ∧ L f = c e := by
      refine Sym2.ind fun u v => ?_
      by_cases h : s(u, v) ∈ G.edgeFinset
      · have := R _ h
        rw [J] at this
        obtain ⟨f, _⟩ := ((a (w u) (w v)).2 (c s(u, v))).2 (by grind)
        exact ⟨f, by grind⟩
      · exact ⟨s(w u, w v), by grind⟩
    choose φ F using T
    have E v : Set.InjOn φ (N v) := by grind [Set.InjOn]
    exact ⟨φ, fun v => ⟨w v, eq_of_subset_of_card_le (by grind)
      (by rw [card_image_of_injOn (E v), D, (a (w v) (w v)).1]), E v⟩⟩
