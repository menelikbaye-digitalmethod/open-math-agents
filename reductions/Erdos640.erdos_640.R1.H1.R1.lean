import OMAReductions.R_Erdos640_erdos_640_R1

-- Reduction Erdos640.erdos_640.R1.H1.R1 of step Erdos640.erdos_640.R1.H1
-- Credit: @benskamps
--
-- The path form of Erdős Problem 640 (Steiner's equivalent version, erdosproblems.com forum,
-- 10 August 2025) is split into a known theorem and the open core, and one genuine step of
-- the argument is proved here.
--
-- Proved here (main, by induction on k from k = 2): if some vertex v has a neighbourhood of
-- chromatic number at least the threshold for k, a path in that neighbourhood spanning
-- chromatic number k, preceded by v (adjacent to all of it), spans chromatic number k + 1.
-- So only graphs whose neighbourhoods all have bounded chromatic number remain, the analogue
-- of the bounded clique number case in Gyárfás path arguments.
--
--   H1: a known theorem: large chromatic number forces an induced c-connected subgraph that
--       still has large chromatic number (Alon, Kleitman, Thomassen, Saks and Seymour,
--       J. Graph Theory 11 (1987) 367-371; better bounds: Penev, Thomassé and Trotignon,
--       Isolating highly connected induced subgraphs, arXiv:1406.1671). Connectivity is the
--       standard one: more than c vertices, and deleting fewer than c vertices leaves the
--       rest connected (for c = 0 this only asks for a nonempty U).
--   H2: the open core: a c-connected induced subgraph G[U] of large chromatic number in
--       which every neighbourhood (inside U) has chromatic number at most a yields a path
--       of G whose vertices span a subgraph of chromatic number at least k.
-- H2 is implied by the target (take any c and M the target threshold, apply the target to
-- G[U] and map the path into G). Given H1 and main, H2 and the target are equivalent: the
-- reduction restricts which graphs must be handled directly, it does not weaken the problem.

open SimpleGraph

namespace OMA.R_Erdos640_erdos_640_R1_H1_R1

/-- Large chromatic number forces a c-connected induced subgraph of chromatic number at least
M (Alon, Kleitman, Thomassen, Saks, Seymour 1987; Penev, Thomassé, Trotignon). -/
def H1 : Prop :=
  ∀ c M : ℕ, ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ U : Set V, (c < U.ncard ∧ ∀ X : Set V, X.ncard < c → (G.induce (U \ X)).Connected) ∧
      (M : ℕ∞) ≤ (G.induce U).chromaticNumber

/-- The open core: highly connected, chromatically rich, with every neighbourhood of
bounded chromatic number. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ a : ℕ, ∃ c M : ℕ,
    ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (U : Set V),
    (c < U.ncard ∧ ∀ X : Set V, X.ncard < c → (G.induce (U \ X)).Connected) →
    (M : ℕ∞) ≤ (G.induce U).chromaticNumber →
    (∀ v ∈ U, (G.induce (U ∩ G.neighborSet v)).chromaticNumber ≤ a) →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

theorem card_ne {m : ℕ} (c0 : Fin m) : Fintype.card {c : Fin m // c ≠ c0} = m - 1 := by
  simp [Fintype.card_subtype_compl]

/-- Adding a vertex adjacent to every vertex of `T` raises the chromatic number by one. -/
theorem le_chromaticNumber_insert {V : Type} (G : SimpleGraph V) (T : Set V) (v : V)
    (hadj : ∀ t ∈ T, G.Adj v t) (k : ℕ)
    (hk : (k : ℕ∞) ≤ (G.induce T).chromaticNumber) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (G.induce (insert v T)).chromaticNumber := by
  rw [le_chromaticNumber_iff_colorable] at hk ⊢
  intro m hm
  obtain ⟨C⟩ := hm
  let v' : ↥(insert v T) := ⟨v, Set.mem_insert v T⟩
  let c0 := C v'
  let D : (G.induce T).Coloring {c : Fin m // c ≠ c0} :=
    Coloring.mk (fun t => ⟨C ⟨t.1, Set.mem_insert_of_mem v t.2⟩, by
        intro h
        have hvt : (G.induce (insert v T)).Adj v' ⟨t.1, Set.mem_insert_of_mem v t.2⟩ := by
          simpa [v'] using hadj t.1 t.2
        exact C.valid hvt (by simpa [c0] using h.symm)⟩)
      (by
        intro a b hab heq
        have hab' : (G.induce (insert v T)).Adj ⟨a.1, Set.mem_insert_of_mem v a.2⟩
            ⟨b.1, Set.mem_insert_of_mem v b.2⟩ := by simpa using hab
        exact C.valid hab' (congrArg Subtype.val heq))
  have h1 := hk _ D.colorable
  rw [card_ne] at h1
  have hm0 : 0 < m := Fin.pos (C v')
  omega

/-- The span of a path inside an induced subgraph is no richer than the span of its image. -/
theorem span_le_map {V : Type} (G : SimpleGraph V) (S : Set V) {a b : ↥S}
    (q : (G.induce S).Walk a b) :
    ((G.induce S).induce {x | x ∈ q.support}).chromaticNumber ≤
      (G.induce {x | x ∈ (q.map (Embedding.induce (G := G) S).toHom).support}).chromaticNumber := by
  refine chromaticNumber_mono_of_hom
    { toFun := fun x => ⟨x.1.1, by
        simp only [Set.mem_ofPred_eq, Walk.support_map, List.mem_map]
        exact ⟨x.1, x.2, rfl⟩⟩
      map_rel' := fun h => h }

/-- The path statement for k = 2: any edge. -/
theorem two_rich_path : ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      ((2 : ℕ) : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber := by
  refine ⟨2, fun V _ G hG => ?_⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, G.Adj u v := by
    by_contra h
    push Not at h
    have : G = ⊥ := by ext u v; simp [h u v]
    exact (two_le_chromaticNumber_iff_ne_bot.mp hG) this
  refine ⟨u, v, huv.toWalk, Walk.IsPath.of_adj huv, ?_⟩
  exact two_le_chromaticNumber_of_adj (u := ⟨u, by simp⟩) (v := ⟨v, by simp⟩) (by simpa using huv)

/-- Neighbourhood step: a chromatically rich neighbourhood gives a path one colour richer. -/
theorem step_nbhd {V : Type} [Finite V] (G : SimpleGraph V) (k N' : ℕ)
    (hP : ∀ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      (N' : ℕ∞) ≤ H.chromaticNumber →
      ∃ u v, ∃ p : H.Walk u v, p.IsPath ∧
        (k : ℕ∞) ≤ (H.induce {x | x ∈ p.support}).chromaticNumber)
    (v : V) (hv : (N' : ℕ∞) ≤ (G.induce (G.neighborSet v)).chromaticNumber) :
    ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber := by
  obtain ⟨a, b, q, hq, hqk⟩ := hP _ inferInstance _ hv
  let f := (Embedding.induce (G := G) (G.neighborSet v)).toHom
  have hinj : Function.Injective f := (Embedding.induce (G := G) (G.neighborSet v)).injective
  let q' := q.map f
  have hq' : q'.IsPath := hq.map hinj
  have hmem : ∀ x ∈ q'.support, G.Adj v x := by
    intro x hx
    simp only [q', Walk.support_map, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hva : G.Adj v (f a) := a.2
  have hvq : v ∉ q'.support := fun h => (hmem v h).ne rfl
  refine ⟨v, b.1, Walk.cons hva q', (Walk.cons_isPath_iff _ _).mpr ⟨hq', hvq⟩, ?_⟩
  have h1 : (k : ℕ∞) ≤ (G.induce {x | x ∈ q'.support}).chromaticNumber :=
    hqk.trans (span_le_map G _ q)
  have h2 := le_chromaticNumber_insert G {x | x ∈ q'.support} v hmem k h1
  refine h2.trans (chromaticNumber_mono_of_hom (induceHomOfLE G ?_).toHom)
  intro x hx
  rcases hx with rfl | hx
  · simp
  · exact List.mem_cons_of_mem _ hx

theorem main : H1 → H2 → OMA.R_Erdos640_erdos_640_R1.H1 := by
  intro h1 h2
  have aux : ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
      ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
        (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact two_rich_path
    | succ k hk ih =>
      obtain ⟨N', hN'⟩ := ih
      obtain ⟨c, M, hcM⟩ := h2 (k + 1) (by omega) N'
      obtain ⟨N, hN⟩ := h1 c M
      refine ⟨N, fun V hV G hG => ?_⟩
      by_cases hloc : ∃ v, (N' : ℕ∞) ≤ (G.induce (G.neighborSet v)).chromaticNumber
      · obtain ⟨v, hv⟩ := hloc
        haveI := hV
        exact step_nbhd G k N' hN' v hv
      · push Not at hloc
        obtain ⟨U, hU, hχ⟩ := hN V hV G hG
        refine hcM V hV G U hU hχ ?_
        intro v _
        exact (chromaticNumber_mono_of_hom
          (induceHomOfLE G (Set.inter_subset_right (s := U))).toHom).trans (hloc v).le
  intro k hk
  exact aux k (by omega)

end OMA.R_Erdos640_erdos_640_R1_H1_R1
