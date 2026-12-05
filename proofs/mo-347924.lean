import OMAStatements.S_mo_347924

namespace OMA.S_mo_347924

universe u

/-- The constant homomorphism at `a` from the edgeless graph on `ULift Bool` to `G`; every map
out of an edgeless graph is a homomorphism. -/
def constHom {V : Type u} (G : SimpleGraph V) (a : V) :
    (⊥ : SimpleGraph (ULift.{u} Bool)) →g G where
  toFun _ := a
  map_rel' h := h.elim

/-- Two constant homomorphisms are adjacent in `homGraph` exactly when their values are adjacent
in `G`: evaluate at one vertex for one direction; adjacent values are different, so the maps are
different, for the other. -/
theorem constHom_adj {V : Type u} (G : SimpleGraph V) (a b : V) :
    (homGraph (⊥ : SimpleGraph (ULift.{u} Bool)) G).Adj (constHom G a) (constHom G b) ↔
      G.Adj a b :=
  ⟨fun h => h.2 (ULift.up true),
    fun h => ⟨fun e => h.ne (congrArg (fun f => f (ULift.up true)) e), fun _ => h⟩⟩

end OMA.S_mo_347924

/-- Take `H` the edgeless graph on two vertices and `K = G`; `a ↦ constHom G a` is an embedding
of `G` into `homGraph H K`. -/
theorem OMA.solution : type_of% @OMA.S_mo_347924.main := fun V G =>
  ⟨ULift Bool, V, ⊥, G, inferInstance,
    ⟨{ toFun := OMA.S_mo_347924.constHom G
       inj' := fun _ _ h => congrArg (fun f => f (ULift.up true)) h
       map_rel_iff' := OMA.S_mo_347924.constHom_adj G _ _ }⟩⟩
