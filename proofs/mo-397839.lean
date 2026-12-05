import OMAStatements.S_mo_397839

/-!
The axioms only constrain the colour `f (op x y)`, not `op x y` itself. On `X = Fin 3 × Bool` with
`f = Prod.fst` and `op x y = (-(x.1 + y.1), x.2)` (in `ℤ/3`, `-(a + b)` is the third colour when
`a ≠ b` and is `a` when `a = b`) the axioms hold, but `op (0, true) (0, false) = (0, true)` and
`op (0, false) (0, true) = (0, false)`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397839.main) := by
  intro h
  have hbox : OMA.S_mo_397839.IsBox (X := Fin 3 × Bool) Prod.fst
      (fun x y => (-(x.1 + y.1), x.2)) := by
    refine ⟨fun a => ⟨(a, true), rfl⟩, ?_, ?_⟩
    · intro x y hne
      obtain ⟨a, s⟩ := x
      obtain ⟨b, t⟩ := y
      have key : ∀ a b : Fin 3, a ≠ b → a ≠ -(a + b) ∧ -(a + b) ≠ b := by decide
      exact key a b hne
    · intro x y he
      obtain ⟨a, s⟩ := x
      obtain ⟨b, t⟩ := y
      have key : ∀ a b : Fin 3, a = b → -(a + b) = a := by decide
      exact key a b he
  have h1 := h _ _ _ hbox ((0 : Fin 3), true) ((0 : Fin 3), false)
  have h2 := congrArg Prod.snd h1
  exact absurd h2 (by decide)
