import OMAStatements.S_mo_405424

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405424.main) := by
  intro h
  have h2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> decide
  let f₁ : AddAut (ℤ × ZMod 2) := AddEquiv.refl (ℤ × ZMod 2)
  let f₂ : AddAut (ℤ × ZMod 2) :=
    { toFun := fun p => (-p.1, p.2), invFun := fun p => (-p.1, p.2),
      left_inv := fun ⟨x, _⟩ => Prod.ext (neg_neg x) rfl,
      right_inv := fun ⟨x, _⟩ => Prod.ext (neg_neg x) rfl,
      map_add' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ => Prod.ext (neg_add x₁ x₂) rfl }
  let f₃ : AddAut (ℤ × ZMod 2) :=
    { toFun := fun p => (p.1, p.2 + (p.1 : ZMod 2)),
      invFun := fun p => (p.1, p.2 + (p.1 : ZMod 2)),
      left_inv := fun p => Prod.ext rfl (by simp [add_assoc, h2]),
      right_inv := fun p => Prod.ext rfl (by simp [add_assoc, h2]),
      map_add' := fun p q => Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring) }
  let g : Fin 3 → AddAut (ℤ × ZMod 2) := fun i => match i with | 0 => f₁ | 1 => f₂ | 2 => f₃
  have hg : Function.Injective g := fun i j hij => by
    have heval : g i (1, 0) = g j (1, 0) := congrArg (fun e => e (1, 0)) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [g, f₁, f₂, f₃] at heval
  have : Finite (AddAut (ℤ × ZMod 2)) := Nat.finite_of_card_ne_zero (by omega)
  have hle : 3 ≤ Nat.card (AddAut (ℤ × ZMod 2)) := by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective g hg
  omega
