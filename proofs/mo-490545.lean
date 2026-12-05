import OMAStatements.S_mo_490545

open OMA.S_mo_490545
theorem OMA.solution : type_of% @OMA.S_mo_490545.main := by
  intro n k hk1 hkn F hF
  have : NeZero n := ⟨by omega⟩
  let toEmb : F × ZMod n → (Fin k ↪ ZMod n) := fun ⟨⟨σ, _⟩, i⟩ =>
    ⟨window k σ i, fun j₁ j₂ hj => Fin.ext (by
      have := congrArg ZMod.val (add_left_cancel (σ.injective hj))
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (j₁.2.trans_le hkn),
        Nat.mod_eq_of_lt (j₂.2.trans_le hkn)] at this)⟩
  have hinj : Function.Injective toEmb := by
    rintro ⟨⟨σ, hσ⟩, i⟩ ⟨⟨τ, hτ⟩, j⟩ h
    have hw : window k σ i = window k τ j := congrArg DFunLike.coe h
    obtain rfl : σ = τ := of_not_not fun hne => hF σ hσ τ hτ hne i j hw
    obtain rfl : i = j := σ.injective (by simpa [window] using congrFun hw ⟨0, hk1⟩)
    rfl
  have := Fintype.card_le_of_injective toEmb hinj
  rwa [Fintype.card_prod, Fintype.card_coe, ZMod.card n, Fintype.card_embedding_eq,
    ZMod.card n, Fintype.card_fin, mul_comm] at this
