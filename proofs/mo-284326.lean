import OMAStatements.S_mo_284326

namespace OMA.P_mo_284326

/-- A string fixed by both generators is fixed by every element of the generated subgroup. -/
theorem invariant {N m : ℕ} {π : Equiv.Perm (Fin m)} {s : Fin m → Fin N}
    (hr : ∀ j, s (Fin.rev j) = s j) (hp : ∀ j, s (π j) = s j) {g : Equiv.Perm (Fin m)}
    (hg : g ∈ Subgroup.closure ({π, Fin.revPerm} : Set (Equiv.Perm (Fin m)))) :
    ∀ j, s (g j) = s j := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  | one => intro j; rfl
  | mul x y _ _ ihx ihy => intro j; rw [Equiv.Perm.mul_apply, ihx, ihy]
  | inv x _ ih => intro j; simpa using (ih (x⁻¹ j)).symm

end OMA.P_mo_284326

open OMA.P_mo_284326 in
theorem OMA.solution : type_of% @OMA.S_mo_284326.main := by
  intro N n π
  set G := Subgroup.closure ({π, Fin.revPerm} : Set (Equiv.Perm (Fin (2 * n))))
  have hπ : π ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)
  have hr : Fin.revPerm ∈ G :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let e : {s : Fin (2 * n) → Fin N //
      (∀ j, s (Fin.rev j) = s j) ∧ ∀ j, s (π j) = s j} ≃
      (MulAction.orbitRel.Quotient G (Fin (2 * n)) → Fin N) :=
    { toFun := fun s => Quotient.lift s.1 (by
        rintro a b h
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        exact invariant s.2.1 s.2.2 g.2 b)
      invFun := fun f => ⟨fun j => f (Quotient.mk _ j), by
        refine ⟨fun j => ?_, fun j => ?_⟩
        · exact congrArg f (Quotient.sound
            (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨_, hr⟩, rfl⟩)))
        · exact congrArg f (Quotient.sound
            (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨_, hπ⟩, rfl⟩)))⟩
      left_inv := fun s => rfl
      right_inv := fun f => funext (Quotient.ind fun j => rfl) }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_fin]
