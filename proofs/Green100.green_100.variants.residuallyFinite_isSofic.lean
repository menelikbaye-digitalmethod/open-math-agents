import FormalConjectures.GreensOpenProblems.«100»

/-! Residually finite groups are sofic: act on a finite quotient that separates the pairs of `F`.
Original proof: @niclorusso (#692); this shortens the regular-action version
(git author rodolfoquint), following the approach of @LordMike's pending proof (#499). -/

open Green100 in
theorem OMA.solution : type_of% @Green100.green_100.variants.residuallyFinite_isSofic := by
  intro G _ _ F ε hε
  classical
  choose K hK using fun p : F.offDiag =>
    Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ (Finset.mem_offDiag.1 p.2).2.2
  let Q := ∀ p : F.offDiag, G ⧸ (K p).toSubgroup
  let φ : G →* Q := MonoidHom.pi fun p => QuotientGroup.mk' (K p).toSubgroup
  have : Finite Q := inferInstance
  let e := Finite.equivFin Q
  let θ : G →* Equiv.Perm (Fin (Nat.card Q)) :=
    e.permCongrHom.toMonoidHom.comp ((MulAction.toPermHom Q Q).comp φ)
  refine ⟨_, θ, fun _ _ _ _ _ => by simp [hammingDistNorm, hε], fun _ => by
    simp [hammingDistNorm, hε], fun x hx y hy hxy => ?_⟩
  have h (i) : θ x i ≠ θ y i := fun hi => hK ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩⟩
    (congrFun (by simpa [θ, Equiv.permCongr_apply] using e.injective hi) _)
  simp [hammingDistNorm, hammingDist, h, Nat.card_pos.ne']
  norm_num
