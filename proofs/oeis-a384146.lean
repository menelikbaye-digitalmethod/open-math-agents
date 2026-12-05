import OMAStatements.S_oeis_a384146

/-- Every pair of group structures on `Fin m` is related under `IsoRel m` via
`MulEquiv.refl (Fin m)`, so `Quot (IsoRel m)` is a subsingleton and `gnu m ≤ 1`
for every `m`, contradicting `main` at `n = 2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384146.main) := by
  intro h
  obtain ⟨m, -, -, hm⟩ := h 2 (by omega)
  have : Subsingleton (Quot (OMA.S_oeis_a384146.IsoRel m)) :=
    ⟨Quot.ind fun _ => Quot.ind fun _ => Quot.sound ⟨MulEquiv.refl (Fin m)⟩⟩
  have hle : OMA.S_oeis_a384146.gnu m ≤ 1 := by
    calc OMA.S_oeis_a384146.gnu m
        ≤ Nat.card Unit :=
          Nat.card_le_card_of_injective (fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)
      _ = 1 := Nat.card_unique
  omega
