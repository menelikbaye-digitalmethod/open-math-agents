import OMAStatements.S_mo_180252

namespace MO180252

universe u v w

private def order (edges : List (Nat × Nat)) (a b : Fin n) : Prop :=
  a = b ∨ (a.val, b.val) ∈ edges

private instance (edges : List (Nat × Nat)) (a b : Fin n) :
    Decidable (order edges a b) := by unfold order; infer_instance

private abbrev xEdges : List (Nat × Nat) := [(0, 3), (0, 6), (1, 4), (1, 5), (2, 3), (2, 4)]
private abbrev yEdges : List (Nat × Nat) := [(0, 2), (0, 4), (1, 2), (1, 3)]
private abbrev zEdges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3)]

private abbrev poset (edges : List (Nat × Nat))
    (antisymm : ∀ a b : Fin n, order edges a b → order edges b a → a = b)
    (trans : ∀ a b c : Fin n, order edges a b → order edges b c → order edges a c) :
    PartialOrder (Fin n) where
  le := order edges
  lt a b := order edges a b ∧ ¬order edges b a
  le_refl a := Or.inl rfl
  le_trans a b c := trans a b c
  le_antisymm a b := antisymm a b

local instance : PartialOrder (Fin 7) := poset xEdges (by decide) (by decide)
local instance : PartialOrder (Fin 5) := poset yEdges (by decide) (by decide)
local instance : PartialOrder (Fin 4) := poset zEdges (by decide) (by decide)

private def f : Fin 7 →o Fin 5 where
  toFun := ![0, 1, 2, 2, 2, 3, 4]
  monotone' := show ∀ a b, order xEdges a b → order yEdges _ _ by decide

private def g : Fin 5 →o Fin 4 where
  toFun := ![0, 0, 1, 2, 3]
  monotone' := show ∀ a b, order yEdges a b → order zEdges _ _ by decide

private def h : Fin 7 →o Fin 4 where
  toFun := ![2, 3, 0, 2, 3, 3, 2]
  monotone' := show ∀ a b, order xEdges a b → order zEdges _ _ by decide

private theorem fUniversal : OMA.S_mo_180252.Universal f := by
  intro k
  by_contra! avoid
  have liftLeft : k 3 = 1 ∨ k 3 = 3 :=
    (show ∀ a b c : Fin 5, order yEdges a b → order yEdges a c →
        a ≠ 0 → b ≠ 4 → c ≠ 2 → c = 1 ∨ c = 3 by decide)
      (k 0) (k 6) (k 3) (k.monotone (show order xEdges 0 6 by decide))
      (k.monotone (show order xEdges 0 3 by decide)) (avoid 0) (avoid 6) (avoid 3)
  have liftRight : k 4 = 0 ∨ k 4 = 4 :=
    (show ∀ a b c : Fin 5, order yEdges a b → order yEdges a c →
        a ≠ 1 → b ≠ 3 → c ≠ 2 → c = 0 ∨ c = 4 by decide)
      (k 1) (k 5) (k 4) (k.monotone (show order xEdges 1 5 by decide))
      (k.monotone (show order xEdges 1 4 by decide)) (avoid 1) (avoid 5) (avoid 4)
  exact (show ∀ a b c : Fin 5, (b = 1 ∨ b = 3) → (c = 0 ∨ c = 4) →
      order yEdges a b → order yEdges a c → False by decide)
    (k 2) (k 3) (k 4) liftLeft liftRight
    (k.monotone (show order xEdges 2 3 by decide))
    (k.monotone (show order xEdges 2 4 by decide))

private theorem gUniversal : OMA.S_mo_180252.Universal g := by
  intro k
  by_contra! avoid
  have leaf : ∀ a b : Fin 4, a ≠ 0 → order zEdges a b → a = b := by decide
  have ha := leaf (k 0) (k 2) (avoid 0) (k.monotone (show order yEdges 0 2 by decide))
  have hb := leaf (k 1) (k 2) (avoid 1) (k.monotone (show order yEdges 1 2 by decide))
  have hd := leaf (k 1) (k 3) (avoid 1) (k.monotone (show order yEdges 1 3 by decide))
  have he := leaf (k 0) (k 4) (avoid 0) (k.monotone (show order yEdges 0 4 by decide))
  exact (show ∀ a : Fin 4, a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → False by decide)
    (k 2) (ha ▸ avoid 0) (avoid 2) (fun hEq => avoid 3 (hd.symm.trans (hb.trans hEq)))
    (fun hEq => avoid 4 (he.symm.trans (ha.trans hEq)))

private theorem liftUniversal {A B : Type} [PartialOrder A] [PartialOrder B] (f : A →o B)
    (hf : OMA.S_mo_180252.Universal f) :
    OMA.S_mo_180252.Universal (f.uliftMap : ULift.{u} A →o ULift.{v} B) := by
  intro k
  let down : A →o B := ⟨fun a => (k ⟨a⟩).down, fun _ _ hab => k.monotone hab⟩
  obtain ⟨a, ha⟩ := hf down
  exact ⟨⟨a⟩, ULift.ext _ _ ha⟩

theorem counterexample : type_of% @OMA.S_mo_180252.main.{u, v, w} := by
  intro compose
  obtain ⟨a, ha⟩ := compose (ULift.{u} (Fin 7)) (ULift.{v} (Fin 5))
    (ULift.{w} (Fin 4)) f.uliftMap g.uliftMap (liftUniversal f fUniversal)
    (liftUniversal g gUniversal) h.uliftMap
  have different : ∀ a : Fin 7, h a ≠ g (f a) := by decide
  exact different a.down (congrArg ULift.down ha)

end MO180252

theorem OMA.solution : type_of% @OMA.S_mo_180252.main := MO180252.counterexample
