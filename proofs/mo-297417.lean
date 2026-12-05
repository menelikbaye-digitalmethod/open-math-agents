import OMAStatements.S_mo_297417

open OMA.S_mo_297417

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

theorem mapTriple {X Y : Type*} (k : X → Y) (a b c : X) :
    k ∘ ![a, b, c] = ![k a, k b, k c] := by
  funext i
  fin_cases i <;> rfl

theorem directSumTriple (f : Form R V) (g : Form R W) (x y z : V × W) :
    directSumForm f g ![x, y, z] = f ![x.1, y.1, z.1] + g ![x.2, y.2, z.2] := by
  change f (Prod.fst ∘ ![x, y, z]) + g (Prod.snd ∘ ![x, y, z]) = _
  rw [mapTriple, mapTriple]

theorem memRadicalSum (f : Form R V) (g : Form R W) (x : V × W) :
    x ∈ radical (directSumForm f g) ↔ x.1 ∈ radical f ∧ x.2 ∈ radical g := by
  constructor
  · intro h
    constructor
    · intro y z
      have he := h (y, 0) (z, 0)
      have hzero : g ![x.2, 0, 0] = 0 := g.map_coord_zero 1 rfl
      rwa [directSumTriple, hzero, add_zero] at he
    · intro y z
      have he := h (0, y) (0, z)
      have hzero : f ![x.1, 0, 0] = 0 := f.map_coord_zero 1 rfl
      rwa [directSumTriple, hzero, zero_add] at he
  · rintro ⟨hf, hg⟩ y z
    rw [directSumTriple, hf y.1 z.1, hg y.2 z.2, zero_add]

theorem radicalCardProd (f : Form R V) (g : Form R W) :
    Nat.card (radical (directSumForm f g)) =
      Nat.card (radical f) * Nat.card (radical g) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun := fun x => ⟨⟨x.1.1, ((memRadicalSum f g x.1).mp x.2).1⟩,
      ⟨x.1.2, ((memRadicalSum f g x.1).mp x.2).2⟩⟩
    invFun := fun x => ⟨(x.1.1, x.2.1), (memRadicalSum f g (x.1.1, x.2.1)).mpr ⟨x.1.2, x.2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem radicalCardEquiv {X : Type*} [AddCommGroup X] [Module R X]
    (f g : Form R X) (e : X ≃ₗ[R] X)
    (he : ∀ u : Fin 3 → X, f u = g (e ∘ u)) :
    Nat.card (radical f) = Nat.card (radical g) := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  constructor
  · intro hx y z
    have h := he ![x, e.symm y, e.symm z]
    rw [mapTriple, e.apply_symm_apply, e.apply_symm_apply, hx _ _] at h
    exact h.symm
  · intro hx y z
    rw [he, mapTriple]
    exact hx _ _

theorem OMA.solution : type_of% @OMA.S_mo_297417.main := by
  intro R V W _ _ _ _ _ _ _ f g
  refine ⟨radicalCardProd f g, ?_⟩
  intro e he
  have h := radicalCardEquiv (directSumForm f g) (directSumForm 0 g) e he
  rw [radicalCardProd, radicalCardProd] at h
  letI : Nonempty (radical g) := ⟨⟨0, fun _ _ => g.map_coord_zero 0 rfl⟩⟩
  have hcards := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := radical g)) h
  have hzero : radical (0 : Form R V) = Set.univ := by ext; simp [radical]
  rw [hzero, Nat.card_congr (Equiv.Set.univ V)] at hcards
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (radical f) := Fintype.ofFinite (radical f)
  ext u
  change f u = 0
  by_contra hu
  have htuple : ![u 0, u 1, u 2] = u := by
    funext i
    fin_cases i <;> rfl
  have hx : u 0 ∉ radical f := fun hn => hu (htuple ▸ hn (u 1) (u 2))
  have hlt := Fintype.card_subtype_lt hx
  simp only [Nat.card_eq_fintype_card] at hcards
  exact (ne_of_lt hlt) hcards
