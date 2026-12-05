import OMAStatements.S_mo_233187

namespace BigraphAux

open OMA.S_mo_233187

def arrow : BiGraph where
  V := Bool
  place := {false}
  edge p t := p = false ∧ t = true
  edge_parts := by
    rintro p t ⟨rfl, rfl⟩
    simp

def point : BiGraph where
  V := Unit
  place := Set.univ
  edge _ _ := False
  edge_parts := False.elim

lemma const_map (G H : BiGraph) (v : H.V) : IsMap G H (fun _ => v) := by
  intro U hU p t ht e
  exact ht

lemma id_map (G : BiGraph) : IsMap G G id := fun _ h => h

lemma map_edge {G H : BiGraph} {f : G.V → H.V} (hf : IsMap G H f)
    {p t : G.V} (e : G.edge p t) : f p = f t ∨ H.edge (f p) (f t) := by
  let U : Set H.V := {x | x = f t ∨ H.edge x (f t)}
  have hu : IsOpen H U := by
    intro a b hb hab
    rcases hb with heq | hbt
    · exact Or.inr (heq ▸ hab)
    · exact ((H.edge_parts hab).2 (H.edge_parts hbt).1).elim
  exact hf U hu (Or.inl rfl) e

lemma no_arrow_product : ¬ HasProduct arrow arrow := by
  rintro ⟨P, p, q, hp, hq, universal⟩
  obtain ⟨f, ⟨hf, hf_eq⟩, _⟩ :=
    universal arrow id (fun _ => false) (id_map _) (const_map arrow arrow false)
  obtain ⟨g, ⟨hg, hg_eq⟩, _⟩ :=
    universal arrow (fun _ => true) id (const_map arrow arrow true) (id_map _)
  have fedge : P.edge (f false) (f true) := by
    apply (map_edge hf (show arrow.edge false true from ⟨rfl, rfl⟩)).resolve_left
    intro h
    have := (hf_eq false).1.symm.trans ((congrArg p h).trans (hf_eq true).1)
    exact Bool.noConfusion this
  have gedge : P.edge (g false) (g true) := by
    apply (map_edge hg (show arrow.edge false true from ⟨rfl, rfl⟩)).resolve_left
    intro h
    have := (hg_eq false).2.symm.trans ((congrArg q h).trans (hg_eq true).2)
    exact Bool.noConfusion this
  obtain ⟨k, hk, unique⟩ :=
    universal point (fun _ => true) (fun _ => false) (const_map point arrow true) (const_map point arrow false)
  have hfk : (fun _ : point.V => f true) = k :=
    unique _ ⟨const_map point P (f true), fun _ => hf_eq true⟩
  have hgk : (fun _ : point.V => g false) = k :=
    unique _ ⟨const_map point P (g false), fun _ => hg_eq false⟩
  have hfg : f true = g false := congrFun (hfk.trans hgk.symm) ()
  exact (P.edge_parts fedge).2 (hfg.symm ▸ (P.edge_parts gedge).1)

def disjointUnion (G H : BiGraph) : BiGraph where
  V := G.V ⊕ H.V
  place := {v | Sum.elim (· ∈ G.place) (· ∈ H.place) v}
  edge p t := match p, t with
    | .inl x, .inl y => G.edge x y
    | .inr x, .inr y => H.edge x y
    | _, _ => False
  edge_parts := by
    intro p t e
    cases p <;> cases t
    · exact G.edge_parts e
    · exact e.elim
    · exact e.elim
    · exact H.edge_parts e

end BigraphAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233187.main) := by
  intro h
  exact BigraphAux.no_arrow_product (h.1 _ _)
