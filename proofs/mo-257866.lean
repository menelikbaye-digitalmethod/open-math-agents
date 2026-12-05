import OMAStatements.S_mo_257866

open OMA.S_mo_257866

private theorem fromOffsets {G : Type} [CommRing G] {k : ℕ} (e : G ≃ Fin k)
    (d : Fin 6 → Fin 6 → G)
    (distinct : ∀ r s : Fin 6, r ≠ s → ∀ a b : Fin 6,
      d r a - d s a = d r b - d s b → a = b) : Perfect k := by
  let seat (r : Fin 6) : Equiv.Perm (Players k) :=
    { toFun := fun p => (p.1, e (e.symm p.2 + d r p.1))
      invFun := fun p => (p.1, e (e.symm p.2 - d r p.1))
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  refine ⟨seat, ?_⟩
  rintro r s ⟨a,x⟩ ⟨b,y⟩ hrs hr hs
  have hr' : e.symm x + d r a = e.symm y + d r b := e.injective hr
  have hs' : e.symm x + d s a = e.symm y + d s b := e.injective hs
  have hab : a = b := distinct r s hrs a b (by
    linear_combination hr' - hs')
  subst b
  exact Prod.ext rfl (e.symm.injective (add_right_cancel hr'))

/-- Six distinct field labels give six rounds with no repeated pair at a table. -/
private theorem fromField {K : Type} [Field K] {k : ℕ} (e : K ≃ Fin k)
    (hk : 6 ≤ k) : Perfect k := by
  let u : Fin 6 ↪ K := (Fin.castLEEmb hk).trans e.symm.toEmbedding
  apply fromOffsets e (fun r a => u r * u a)
  intro r s hrs a b h
  apply u.injective
  apply mul_left_cancel₀ (sub_ne_zero.mpr (u.injective.ne hrs))
  simpa only [sub_mul] using h

private theorem primePower (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0)
    (hk : 6 ≤ p ^ m) : Perfect (p ^ m) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p m) := Fintype.ofFinite _
  exact fromField (Fintype.equivFinOfCardEq (α := GaloisField p m) (by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm])) hk

-- The additive translation setup and exceptional order-ten offsets are from max-otc's original construction:
-- https://github.com/lefttosolve2/open-math-agents/commit/bafc363db054f588cdb242ddc9b28bbcbd11fcb2
private def offset10 : Fin 6 → Fin 6 → ZMod 10 :=
  ![![0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5],
    ![0, 2, 1, 5, 7, 3],
    ![0, 3, 8, 1, 5, 2],
    ![0, 8, 5, 2, 9, 1],
    ![0, 4, 7, 9, 2, 6]]

theorem OMA.solution : type_of% @OMA.S_mo_257866.main := by
  intro k hlo hhi
  interval_cases k
  · simpa using primePower 7 1 (by decide) (by decide) (by decide)
  · exact primePower 2 3 (by decide) (by decide) (by decide)
  · exact primePower 3 2 (by decide) (by decide) (by decide)
  · exact fromOffsets (ZMod.finEquiv 10).symm offset10 (by decide)
  · simpa using primePower 11 1 (by decide) (by decide) (by decide)
