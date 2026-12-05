import OMAStatements.S_oeis_a136564

namespace DigraphStability

open OMA.S_oeis_a136564

private def singleArc : RawComponent where
  v := 2
  m := 1
  arc := fun _ => (0, 1)
  positive := by decide
  connected := by
    constructor
    intro u v
    by_cases h : u = v
    · subst v
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      refine ⟨h, 0, ?_⟩
      fin_cases u <;> fin_cases v <;> simp_all

private def edge : Component := Quotient.mk _ singleArc

private lemma raw_bound (A : RawComponent) : A.v ≤ A.m + 1 := by
  classical
  let endpoints (i : Fin A.m) : Sym2 (Fin A.v) := s((A.arc i).1, (A.arc i).2)
  have cover : ∀ e ∈ (skeleton A.arc).edgeSet, ∃ i, endpoints i = e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rintro ⟨_, i, h | h⟩
      · exact ⟨i, by simp [endpoints, h]⟩
      · exact ⟨i, by simp [endpoints, h]⟩
  let index (e : (skeleton A.arc).edgeSet) := (cover e e.property).choose
  have hinj : Function.Injective index := by
    intro e f h
    apply Subtype.ext
    exact ((cover e e.property).choose_spec).symm.trans
      ((congrArg endpoints h).trans (cover f f.property).choose_spec)
  have hc := Nat.card_le_card_of_injective index hinj
  have hv := A.connected.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_fin] at hc hv
  omega

private lemma single_arc_class (A : RawComponent) (hm : A.m = 1) (hv : A.v = 2) :
    Quotient.mk componentSetoid A = edge := by
  rcases A with ⟨v, m, a, conn, pos⟩
  change m = 1 at hm
  change v = 2 at hv
  subst m
  subst v
  obtain ⟨u, hne, i, hor⟩ := conn.preconnected.exists_adj_of_nontrivial 0
  have hu : u = 1 := by fin_cases u <;> simp_all
  have hi : i = 0 := Subsingleton.elim _ _
  subst u
  subst i
  apply Quotient.sound
  rcases hor with h | h
  · refine ⟨Equiv.refl _, Equiv.refl _, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change Prod.map (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (a 0) = ((0, 1) : Fin 2 × Fin 2)
    rw [h]
    rfl
  · refine ⟨Equiv.swap (0 : Fin 2) 1, Equiv.refl _, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change Prod.map (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) (a 0) =
      ((0, 1) : Fin 2 × Fin 2)
    rw [h]
    decide

private lemma component_bound (c : Component) (hn : c ≠ edge) :
    2 * numVertices c ≤ 3 * numArcs c := by
  induction c using Quotient.inductionOn with
  | _ A =>
    change 2 * A.v ≤ 3 * A.m
    have := raw_bound A
    have := A.positive
    by_contra! bad
    exact hn (single_arc_class A (by omega) (by omega))

private lemma arcs_pos (c : Component) : 0 < numArcs c := by
  induction c using Quotient.inductionOn with
  | _ A => exact A.positive

private lemma bound_without_edge (g : Digraph) (h : edge ∉ g) :
    2 * vertices g ≤ 3 * arcs g := by
  induction g using Multiset.induction_on with
  | empty => simp [arcs, vertices]
  | cons c g ih =>
    simp only [Multiset.mem_cons, not_or] at h
    have hc := component_bound c (Ne.symm h.1)
    have hg := ih h.2
    simp only [vertices, arcs, Multiset.map_cons, Multiset.sum_cons] at hg ⊢
    omega

private abbrev Graphs (n v : ℕ) := {g : Digraph // arcs g = n ∧ vertices g = v}

private lemma arcs_cons (c : Component) (g : Digraph) :
    arcs (c ::ₘ g) = numArcs c + arcs g := by simp [arcs]

private lemma vertices_cons (c : Component) (g : Digraph) :
    vertices (c ::ₘ g) = numVertices c + vertices g := by simp [vertices]

private lemma stabilize (n k : ℕ) (hn : 2*k ≤ n) :
    graphCount n (2*n-k) = graphCount (n+1) (2*(n+1)-k) := by
  have ea : numArcs edge = 1 := rfl
  have ev : numVertices edge = 2 := rfl
  let addEdge (g : Graphs n (2*n-k)) : Graphs (n+1) (2*(n+1)-k) :=
    ⟨edge ::ₘ g.val, by
      obtain ⟨ha, hv⟩ := g.property
      rw [arcs_cons, vertices_cons]
      omega⟩
  apply Nat.card_eq_of_bijective addEdge
  constructor
  · intro a b hab
    apply Subtype.ext
    exact (Multiset.cons_inj_right edge).mp (congrArg Subtype.val hab)
  · rintro ⟨g, ha, hv⟩
    have hm : edge ∈ g := by
      by_contra h
      have := bound_without_edge g h
      omega
    obtain ⟨g', rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [arcs_cons] at ha
    rw [vertices_cons] at hv
    exact ⟨⟨g', by constructor <;> omega⟩, rfl⟩

private lemma zero_count : graphCount 0 0 = 1 := by
  have empty {g : Digraph} (ha : arcs g = 0) : g = 0 := by
    induction g using Multiset.induction_on with
    | empty => rfl
    | cons c g ih =>
      rw [arcs_cons] at ha
      have := arcs_pos c
      omega
  let : Subsingleton (Graphs 0 0) := ⟨fun x y => Subtype.ext <|
    (empty x.property.1).trans (empty y.property.1).symm⟩
  exact Nat.card_of_subsingleton (⟨0, rfl, rfl⟩ : Graphs 0 0)

theorem result (n k : ℕ) (hn : 2*k ≤ n) :
    graphCount n (2*n-k) = a144047 k := by
  induction n, hn using Nat.le_induction with
  | base =>
    by_cases hk : k = 0
    · subst k
      simpa [a144047] using zero_count
    · simp only [a144047, if_neg hk]
      congr 1
      omega
  | succ n hn ih => exact (stabilize n k hn).symm.trans ih

end DigraphStability

theorem OMA.solution : type_of% @OMA.S_oeis_a136564.main := by
  intro n k _ hn
  exact DigraphStability.result n k hn
