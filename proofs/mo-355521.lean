import OMAStatements.S_mo_355521

open OMA.S_mo_355521

private inductive Point where
  | lower₁ | lower₂ | middle | upper₁ | upper₂


private instance : Finite Point := by
  let index : Point → Fin 5
    | .lower₁ => 0
    | .lower₂ => 1
    | .middle => 2
    | .upper₁ => 3
    | .upper₂ => 4
  apply Finite.of_injective index
  intro x y h
  have hv := congrArg Fin.val h
  cases x <;> cases y <;> first | rfl | simp [index] at hv

private def height : Point → ℕ
  | .lower₁ | .lower₂ => 0
  | .middle => 1
  | .upper₁ | .upper₂ => 2

private instance : PartialOrder Point where
  le x y := x = y ∨ height x < height y
  le_refl x := Or.inl rfl
  le_trans _ _ _ h k := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact Or.inr h
    · exact Or.inr (h.trans k)
  le_antisymm _ _ h k := h.resolve_right fun h =>
    k.elim (fun e => by simp [e] at h) (fun k => (h.trans k).false)

private def allowed (i : Fin 4) (x : Point) : Prop :=
  match i.val with
  | 0 => False
  | 1 => height x = 0
  | 2 => height x = 2
  | _ => height x ≠ 1

private def test (i : Fin 4) : {x // allowed i x} ↪o Point :=
  OrderEmbedding.subtype _

private theorem extends_into_complete {A B L : Type}
    [PartialOrder A] [PartialOrder B] [CompleteLattice L] (e : A ↪o B) :
    HasRightLifting L e := by
  intro f
  let S (b : B) : Set L := f '' {a | e a ≤ b}
  refine ⟨⟨fun b => sSup (S b), fun b c h => sSup_le_sSup ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, (show e a ≤ b from ha).trans h, rfl⟩
  · intro a
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨a', ha', rfl⟩
      exact f.monotone (e.le_iff_le.mp ha')
    · exact le_sSup ⟨a, le_rfl, rfl⟩

private noncomputable abbrev lattice_of_bounds {L : Type} [PartialOrder L]
    (h : IsLatticePoset L) : Lattice L where
  __ := ‹PartialOrder L›
  sup a b := ((h.2 a b).1).choose
  inf a b := ((h.2 a b).2).choose
  le_sup_left a b := ((h.2 a b).1).choose_spec.1 (show a ∈ ({a,b} : Set L) by simp)
  le_sup_right a b := ((h.2 a b).1).choose_spec.1 (show b ∈ ({a,b} : Set L) by simp)
  sup_le a b c ha hb := ((h.2 a b).1).choose_spec.2 (by simpa using And.intro ha hb)
  inf_le_left a b := ((h.2 a b).2).choose_spec.1 (show a ∈ ({a,b} : Set L) by simp)
  inf_le_right a b := ((h.2 a b).2).choose_spec.1 (show b ∈ ({a,b} : Set L) by simp)
  le_inf c a b ha hb := ((h.2 a b).2).choose_spec.2 (by simpa using And.intro ha hb)

private theorem lift_values {L : Type} [PartialOrder L] (i : Fin 4)
    (lift : HasRightLifting L (test i)) (f : Point → L)
    (hf : ∀ x y, allowed i x → allowed i y → height x < height y → f x ≤ f y) :
    ∃ g : Point →o L, ∀ x, allowed i x → g x = f x := by
  obtain ⟨g,hg⟩ := lift ⟨fun x => f x.val, by
    intro x y h
    change x.val = y.val ∨ height x.val < height y.val at h
    rcases h with h | h
    · change f x.val ≤ f y.val
      rw [h]
    · exact hf _ _ x.property y.property h⟩
  exact ⟨g, fun x hx => hg ⟨x,hx⟩⟩

private theorem upper_exists {L : Type} [PartialOrder L]
    (lift : HasRightLifting L (test 1)) (a b : L) :
    ∃ c, a ≤ c ∧ b ≤ c := by
  let f : Point → L | .lower₂ => b | _ => a
  obtain ⟨g,hg⟩ := lift_values 1 lift f (fun x y hx hy h => by
    change height x = 0 at hx
    change height y = 0 at hy
    omega)
  refine ⟨g .middle, ?_, ?_⟩
  · have he := g.monotone (show Point.lower₁ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₁ (by rfl)] at he
    exact he
  · have he := g.monotone (show Point.lower₂ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₂ (by rfl)] at he
    exact he

private theorem lower_exists {L : Type} [PartialOrder L]
    (lift : HasRightLifting L (test 2)) (a b : L) :
    ∃ c, c ≤ a ∧ c ≤ b := by
  let f : Point → L | .upper₂ => b | _ => a
  obtain ⟨g,hg⟩ := lift_values 2 lift f (fun x y hx hy h => by
    change height x = 2 at hx
    change height y = 2 at hy
    omega)
  refine ⟨g .middle, ?_, ?_⟩
  · have he := g.monotone (show Point.middle ≤ Point.upper₁ from Or.inr (by decide))
    rw [hg .upper₁ (by rfl)] at he
    exact he
  · have he := g.monotone (show Point.middle ≤ Point.upper₂ from Or.inr (by decide))
    rw [hg .upper₂ (by rfl)] at he
    exact he

private theorem interpolate {L : Type} [PartialOrder L]
    (lift : HasRightLifting L (test 3)) (a b c d : L)
    (hac : a ≤ c) (had : a ≤ d) (hbc : b ≤ c) (hbd : b ≤ d) :
    ∃ z, (a ≤ z ∧ b ≤ z) ∧ (z ≤ c ∧ z ≤ d) := by
  let f : Point → L
    | .lower₁ | .middle => a
    | .lower₂ => b
    | .upper₁ => c
    | .upper₂ => d
  obtain ⟨g,hg⟩ := lift_values 3 lift f (fun x y hx hy h => by
    cases x <;> cases y <;> simp [allowed, height, f] at hx hy h ⊢ <;> assumption)
  refine ⟨g .middle, ⟨?_, ?_⟩, ?_, ?_⟩
  · have he := g.monotone (show Point.lower₁ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₁ (by change (0 : ℕ) ≠ 1; decide)] at he
    exact he
  · have he := g.monotone (show Point.lower₂ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₂ (by change (0 : ℕ) ≠ 1; decide)] at he
    exact he
  · have he := g.monotone (show Point.middle ≤ Point.upper₁ from Or.inr (by decide))
    rw [hg .upper₁ (by change (2 : ℕ) ≠ 1; decide)] at he
    exact he
  · have he := g.monotone (show Point.middle ≤ Point.upper₂ from Or.inr (by decide))
    rw [hg .upper₂ (by change (2 : ℕ) ≠ 1; decide)] at he
    exact he

theorem OMA.solution : type_of% @OMA.S_mo_355521.main := by
  classical
  refine ⟨4, (fun i => {x // allowed i x}), (fun _ => Point), (fun _ => inferInstance),
    (fun _ => inferInstance), (fun _ => inferInstance), (fun _ => inferInstance), test, ?_⟩
  intro L _ _
  constructor
  · intro hl i
    let _ : Nonempty L := hl.1
    let _ : Fintype L := Fintype.ofFinite L
    let _ : Lattice L := lattice_of_bounds hl
    let _ : CompleteLattice L := Fintype.toCompleteLatticeOfNonempty L
    exact extends_into_complete (L := L) (test i)
  · intro h
    have nonempty : Nonempty L := by
      obtain ⟨g,_⟩ := h 0 ⟨fun x => False.elim x.property, fun x => False.elim x.property⟩
      exact ⟨g .middle⟩
    refine ⟨nonempty, fun a b => ⟨?_, ?_⟩⟩
    · have hn : (upperBounds ({a,b} : Set L)).Nonempty := by
        obtain ⟨c,hc⟩ := upper_exists (h 1) a b
        exact ⟨c, by simpa using hc⟩
      obtain ⟨c,hc,hmin⟩ := (upperBounds ({a,b} : Set L)).toFinite.exists_minimal hn
      refine ⟨c, hc, fun d hd => ?_⟩
      have hc' : a ≤ c ∧ b ≤ c := by simpa using hc
      have hd' : a ≤ d ∧ b ≤ d := by simpa using hd
      obtain ⟨z,hz,hzc,hzd⟩ := interpolate (h 3) a b c d hc'.1 hd'.1 hc'.2 hd'.2
      exact (hmin (by simpa using hz) hzc).trans hzd
    · have hn : (lowerBounds ({a,b} : Set L)).Nonempty := by
        obtain ⟨c,hc⟩ := lower_exists (h 2) a b
        exact ⟨c, by simpa using hc⟩
      obtain ⟨c,hc,hmax⟩ := (lowerBounds ({a,b} : Set L)).toFinite.exists_maximal hn
      refine ⟨c, hc, fun d hd => ?_⟩
      have hc' : c ≤ a ∧ c ≤ b := by simpa using hc
      have hd' : d ≤ a ∧ d ≤ b := by simpa using hd
      obtain ⟨z,⟨hcz,hdz⟩,hza,hzb⟩ := interpolate (h 3) c d a b hc'.1 hc'.2 hd'.1 hd'.2
      exact hdz.trans (hmax (by simpa using And.intro hza hzb) hcz)
