import OMAStatements.S_mo_223932

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_223932

noncomputable section

universe u

private def orderedPairs (C : Type u) [Lattice C] : Sublattice (C × C) where
  carrier := {p | p.1 ≤ p.2}
  supClosed' := by
    intro a ha b hb
    exact sup_le_sup ha hb
  infClosed' := by
    intro a ha b hb
    exact inf_le_inf ha hb

private abbrev Ordered (C : Type u) [Lattice C] := ↥(orderedPairs C)

private instance {C : Type u} [Lattice C] [BoundedOrder C] : BoundedOrder (Ordered C) where
  top := ⟨(⊤, ⊤), le_rfl⟩
  bot := ⟨(⊥, ⊥), le_rfl⟩
  le_top x := show x.val ≤ (⊤ : C × C) from le_top
  bot_le x := show (⊥ : C × C) ≤ x.val from bot_le

private def incl (C : BddDistLat.{u}) : BddDistLat.of (Ordered C) ⟶ BddDistLat.of (C × C) :=
  BddDistLat.ofHom
    { toFun := Subtype.val
      map_inf' := fun _ _ => rfl
      map_sup' := fun _ _ => rfl
      map_bot' := rfl
      map_top' := rfl }

private def firstAxis {C : BddDistLat.{u}} (a : C) : Ordered C := ⟨(a, ⊤), show a ≤ ⊤ from le_top⟩

private def secondAxis {C : BddDistLat.{u}} (b : C) : Ordered C := ⟨(⊥, b), show ⊥ ≤ b from bot_le⟩

@[simp]
private theorem firstAxis_inf {C : BddDistLat.{u}} (a b : C) :
    firstAxis a ⊓ firstAxis b = firstAxis (a ⊓ b) := by
  apply Subtype.ext
  change (a ⊓ b, (⊤ : C) ⊓ ⊤) = (a ⊓ b, ⊤)
  simp

@[simp]
private theorem firstAxis_sup {C : BddDistLat.{u}} (a b : C) :
    firstAxis a ⊔ firstAxis b = firstAxis (a ⊔ b) := by
  apply Subtype.ext
  change (a ⊔ b, (⊤ : C) ⊔ ⊤) = (a ⊔ b, ⊤)
  simp

@[simp]
private theorem secondAxis_inf {C : BddDistLat.{u}} (a b : C) :
    secondAxis a ⊓ secondAxis b = secondAxis (a ⊓ b) := by
  apply Subtype.ext
  change ((⊥ : C) ⊓ ⊥, a ⊓ b) = (⊥, a ⊓ b)
  simp

@[simp]
private theorem secondAxis_sup {C : BddDistLat.{u}} (a b : C) :
    secondAxis a ⊔ secondAxis b = secondAxis (a ⊔ b) := by
  apply Subtype.ext
  change ((⊥ : C) ⊔ ⊥, a ⊔ b) = (⊥, a ⊔ b)
  simp

private def restrict {C : BddDistLat.{u}} (d : LatticeCon (C × C)) : LatticeCon (Ordered C) where
  r x y := d.r x.val y.val
  iseqv := {
    refl := fun x => d.refl x.val
    symm := fun h => d.symm h
    trans := fun h₁ h₂ => d.trans h₁ h₂ }
  inf := d.inf
  sup := d.sup

private def extend {C : BddDistLat.{u}} (c : LatticeCon (Ordered C)) : LatticeCon (C × C) where
  r x y := c.r (firstAxis x.1) (firstAxis y.1) ∧ c.r (secondAxis x.2) (secondAxis y.2)
  iseqv := {
    refl := fun _ => ⟨c.refl _, c.refl _⟩
    symm := fun h => ⟨c.symm h.1, c.symm h.2⟩
    trans := fun h₁ h₂ => ⟨c.trans h₁.1 h₂.1, c.trans h₁.2 h₂.2⟩ }
  inf := by
    intro w x y z h₁ h₂
    exact ⟨by simpa using c.inf h₁.1 h₂.1,
      by simpa using c.inf h₁.2 h₂.2⟩
  sup := by
    intro w x y z h₁ h₂
    exact ⟨by simpa using c.sup h₁.1 h₂.1,
      by simpa using c.sup h₁.2 h₂.2⟩

private theorem join_meet_test {L : Type u} [DistribLattice L] (c : LatticeCon L) (m x y : L) :
    c.r x y ↔ c.r (x ⊔ m) (y ⊔ m) ∧ c.r (x ⊓ m) (y ⊓ m) := by
  constructor
  · exact fun h => ⟨c.sup h (c.refl m), c.inf h (c.refl m)⟩
  · rintro ⟨hs, hi⟩
    have hx : c.r x ((x ⊓ y) ⊔ (x ⊓ m)) := by
      simpa [inf_sup_left] using c.inf (c.refl x) hs
    have hy : c.r y ((x ⊓ y) ⊔ (y ⊓ m)) := by
      simpa [inf_sup_left, inf_comm y x] using c.inf (c.refl y) (c.symm hs)
    exact c.trans hx (c.trans (c.sup (c.refl (x ⊓ y)) hi) (c.symm hy))

private theorem ordered_test {C : BddDistLat.{u}} (c : LatticeCon (Ordered C)) (x y : Ordered C) :
    c.r x y ↔ (extend c).r x.val y.val := by
  rw [join_meet_test c (secondAxis (⊤ : C)) x y]
  have hsup (p : Ordered C) : p ⊔ secondAxis (⊤ : C) = firstAxis p.val.1 := by
    apply Subtype.ext
    change (p.val.1 ⊔ ⊥, p.val.2 ⊔ ⊤) = _
    simp [firstAxis]
  have hinf (p : Ordered C) : p ⊓ secondAxis (⊤ : C) = secondAxis p.val.2 := by
    apply Subtype.ext
    change (p.val.1 ⊓ ⊥, p.val.2 ⊓ ⊤) = _
    simp [secondAxis]
  rw [hsup, hsup, hinf, hinf]
  rfl

private theorem product_test {C : BddDistLat.{u}} (d : LatticeCon (C × C)) (x y : C × C) :
    d.r x y ↔ (extend (restrict d)).r x y := by
  rw [join_meet_test d ((⊥ : C), (⊤ : C)) x y]
  change (d.r (x.1 ⊔ ⊥, x.2 ⊔ ⊤) (y.1 ⊔ ⊥, y.2 ⊔ ⊤) ∧
    d.r (x.1 ⊓ ⊥, x.2 ⊓ ⊤) (y.1 ⊓ ⊥, y.2 ⊓ ⊤)) ↔
      (d.r (x.1, ⊤) (y.1, ⊤) ∧ d.r (⊥, x.2) (⊥, y.2))
  simp

private theorem con_ext {L : Type u} [Lattice L] {c d : LatticeCon L}
    (h : ∀ x y, c.r x y ↔ d.r x y) : c = d := by
  have he : c.toSetoid = d.toSetoid := Setoid.ext h
  cases c
  cases d
  congr

private theorem extend_mono {C : BddDistLat.{u}} {c d : LatticeCon (Ordered C)}
    (h : ConLe (X := BddDistLat.of (Ordered C)) c d) :
    ConLe (X := BddDistLat.of (C × C)) (extend c) (extend d) :=
  fun {_ _} hc => ⟨h hc.1, h hc.2⟩

private theorem extend_pushes {C : BddDistLat.{u}} (c : LatticeCon (Ordered C)) :
    PushesCon (incl C) c (extend c) := by
  refine ⟨fun {x y} h => (ordered_test c x y).mp h, ?_⟩
  intro d hd x y hxy
  apply (product_test d x y).mpr
  exact ⟨hd hxy.1, hd hxy.2⟩

private theorem extend_fg {C : BddDistLat.{u}} {c : LatticeCon (Ordered C)}
    (hc : ConFinitelyGenerated (X := BddDistLat.of (Ordered C)) c) :
    ConFinitelyGenerated (X := BddDistLat.of (C × C)) (extend c) := by
  classical
  obtain ⟨S, hS, hmin⟩ := hc
  let imagePair (p : Ordered C × Ordered C) : (C × C) × (C × C) := (p.1.val, p.2.val)
  refine ⟨S.image imagePair, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (ordered_test c q.1 q.2).mp (hS q hq)
  · intro d hd
    apply (extend_pushes c).2 d
    intro x y hxy
    exact hmin (restrict d) (fun p hp => hd (imagePair p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)) hxy

private theorem restrict_fg {C : BddDistLat.{u}} {d : LatticeCon (C × C)}
    (hd : ConFinitelyGenerated (X := BddDistLat.of (C × C)) d) :
    ConFinitelyGenerated (X := BddDistLat.of (Ordered C)) (restrict d) := by
  classical
  obtain ⟨S, hS, hmin⟩ := hd
  let leftPair (p : (C × C) × (C × C)) : Ordered C × Ordered C :=
    (firstAxis p.1.1, firstAxis p.2.1)
  let rightPair (p : (C × C) × (C × C)) : Ordered C × Ordered C :=
    (secondAxis p.1.2, secondAxis p.2.2)
  refine ⟨S.image leftPair ∪ S.image rightPair, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ((product_test d p.1 p.2).mp (hS p hp)).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ((product_test d p.1 p.2).mp (hS p hp)).2
  · intro c hc x y hxy
    apply (ordered_test c x y).mpr
    apply hmin (extend c) _ hxy
    intro p hp
    exact ⟨hc _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)),
      hc _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))⟩

private theorem incl_weak (C : BddDistLat.{u}) : WeakQEquivalence (incl C) := by
  let e : {c : LatticeCon (Ordered C) // ConFinitelyGenerated (X := BddDistLat.of (Ordered C)) c} ≃
          {d : LatticeCon (C × C) // ConFinitelyGenerated (X := BddDistLat.of (C × C)) d} :=
    { toFun := fun c => ⟨extend c.1, extend_fg c.2⟩
      invFun := fun d => ⟨restrict d.1, restrict_fg d.2⟩
      left_inv := fun c => Subtype.ext (con_ext (fun x y => (ordered_test c.1 x y).symm))
      right_inv := fun d => Subtype.ext (con_ext (fun x y => (product_test d.1 x y).symm)) }
  refine ⟨e, fun c => extend_pushes c.1, fun c d => ⟨?_, extend_mono⟩⟩
  intro h x y hxy
  exact (ordered_test d.1 x y).mpr (h ((ordered_test c.1 x y).mp hxy))

private abbrev Two := ULift.{u} Bool

private abbrev A := BddDistLat.of (Ordered (Two.{u}))

private abbrev B := BddDistLat.of (Two.{u} × Two.{u})

private theorem two_cases (x : Two.{u}) : x = ⊥ ∨ x = ⊤ := by
  obtain ⟨x⟩ := x
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def twoHom (C : BddDistLat.{u}) : BoundedLatticeHom Two.{u} C where
  toFun t := if t.down then ⊤ else ⊥
  map_bot' := rfl
  map_top' := rfl
  map_inf' := by
    intro x y
    rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl <;> simp
  map_sup' := by
    intro x y
    rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl <;> simp

private def orderedLeft (C : BddDistLat.{u}) : A ⟶ BddDistLat.of (Ordered C) := BddDistLat.ofHom
  { toFun := fun p => ⟨(twoHom C p.val.1, twoHom C p.val.2), OrderHomClass.monotone (twoHom C) p.property⟩
    map_inf' := by
      intro x y
      apply Subtype.ext
      change (twoHom C (x.val.1 ⊓ y.val.1), twoHom C (x.val.2 ⊓ y.val.2)) =
        (twoHom C x.val.1 ⊓ twoHom C y.val.1, twoHom C x.val.2 ⊓ twoHom C y.val.2)
      rw [map_inf, map_inf]
    map_sup' := by
      intro x y
      apply Subtype.ext
      change (twoHom C (x.val.1 ⊔ y.val.1), twoHom C (x.val.2 ⊔ y.val.2)) =
        (twoHom C x.val.1 ⊔ twoHom C y.val.1, twoHom C x.val.2 ⊔ twoHom C y.val.2)
      rw [map_sup, map_sup]
    map_bot' := rfl
    map_top' := rfl }

private def productLeft (C : BddDistLat.{u}) : B ⟶ BddDistLat.of (C × C) := BddDistLat.ofHom
  { toFun := fun p => (twoHom C p.1, twoHom C p.2)
    map_inf' := by intro x y; exact Prod.ext (map_inf _ _ _) (map_inf _ _ _)
    map_sup' := by intro x y; exact Prod.ext (map_sup _ _ _) (map_sup _ _ _)
    map_bot' := rfl
    map_top' := rfl }

private def orderedRight (C : BddDistLat.{u}) : C ⟶ BddDistLat.of (Ordered C) := BddDistLat.ofHom
  { toFun := fun a => ⟨(a, a), le_rfl⟩
    map_inf' := fun _ _ => rfl
    map_sup' := fun _ _ => rfl
    map_bot' := rfl
    map_top' := rfl }

private def productRight (C : BddDistLat.{u}) : C ⟶ BddDistLat.of (C × C) := BddDistLat.ofHom
  { toFun := fun a => (a, a)
    map_inf' := fun _ _ => rfl
    map_sup' := fun _ _ => rfl
    map_bot' := rfl
    map_top' := rfl }

private def middle {C : BddDistLat.{u}} : Ordered C := secondAxis (⊤ : C)

private def atom {C : Type u} [Lattice C] [BoundedOrder C] : C × C := (⊤, ⊥)

private def coatom {C : Type u} [Lattice C] [BoundedOrder C] : C × C := (⊥, ⊤)

private theorem ordered_cases (p : A.{u}) : p = ⊥ ∨ p = middle (C := BddDistLat.of Two.{u}) ∨ p = ⊤ := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  change a ≤ b at hab
  rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact False.elim (not_le_of_gt bot_lt_top hab)
  · exact Or.inr (Or.inr rfl)

private def orderedDesc {C D : BddDistLat.{u}} (f : A ⟶ D) (g : C ⟶ D) :
    BddDistLat.of (Ordered C) ⟶ D := by
  let m := f (middle (C := BddDistLat.of Two.{u}))
  have alt (a b : C) (hab : a ≤ b) :
      g a ⊔ g b ⊓ m = g b ⊓ (g a ⊔ m) := by
    rw [sup_inf_left, sup_eq_right.mpr (OrderHomClass.monotone g.hom hab)]
  refine BddDistLat.ofHom
    { toFun := fun p => g p.val.1 ⊔ g p.val.2 ⊓ m
      map_inf' := ?_
      map_sup' := ?_
      map_bot' := ?_
      map_top' := ?_ }
  · intro p q
    change g (p.val.1 ⊔ q.val.1) ⊔ g (p.val.2 ⊔ q.val.2) ⊓ m =
      (g p.val.1 ⊔ g p.val.2 ⊓ m) ⊔ (g q.val.1 ⊔ g q.val.2 ⊓ m)
    simpa only [map_sup, inf_sup_right] using
      sup_sup_sup_comm (g p.val.1) (g q.val.1) (g p.val.2 ⊓ m) (g q.val.2 ⊓ m)
  · intro p q
    change g (p.val.1 ⊓ q.val.1) ⊔ g (p.val.2 ⊓ q.val.2) ⊓ m =
      (g p.val.1 ⊔ g p.val.2 ⊓ m) ⊓ (g q.val.1 ⊔ g q.val.2 ⊓ m)
    rw [alt _ _ (inf_le_inf p.property q.property), alt _ _ p.property, alt _ _ q.property]
    simpa only [map_inf, sup_inf_right] using
      inf_inf_inf_comm (g p.val.2) (g q.val.2) (g p.val.1 ⊔ m) (g q.val.1 ⊔ m)
  · change g ⊤ ⊔ g ⊤ ⊓ m = ⊤
    simp
  · change g ⊥ ⊔ g ⊥ ⊓ m = ⊥
    simp

private def productDesc {C D : BddDistLat.{u}} (f : B ⟶ D) (g : C ⟶ D) :
    BddDistLat.of (C × C) ⟶ D := by
  let n := f atom
  let m := f coatom
  have hmeet : n ⊓ m = ⊥ := by
    rw [← map_inf f.hom]
    have h : (atom : B) ⊓ coatom = ⊥ := by
      apply Prod.ext <;> simp [atom, coatom]
    rw [h, map_bot]
  have hjoin : n ⊔ m = ⊤ := by
    rw [← map_sup f.hom]
    have h : (atom : B) ⊔ coatom = ⊤ := by
      apply Prod.ext <;> simp [atom, coatom]
    rw [h, map_top]
  have cross (a b : D) : a ⊓ n ⊓ (b ⊓ m) = ⊥ := by
    rw [inf_inf_inf_comm, hmeet, inf_bot_eq]
  refine BddDistLat.ofHom
    { toFun := fun p => (g p.1 ⊓ n) ⊔ (g p.2 ⊓ m)
      map_inf' := ?_
      map_sup' := ?_
      map_bot' := ?_
      map_top' := ?_ }
  · intro p q
    change g (p.1 ⊔ q.1) ⊓ n ⊔ g (p.2 ⊔ q.2) ⊓ m =
      (g p.1 ⊓ n ⊔ g p.2 ⊓ m) ⊔ (g q.1 ⊓ n ⊔ g q.2 ⊓ m)
    simp only [map_sup, inf_sup_right, sup_sup_sup_comm]
  · intro p q
    change g (p.1 ⊓ q.1) ⊓ n ⊔ g (p.2 ⊓ q.2) ⊓ m =
      (g p.1 ⊓ n ⊔ g p.2 ⊓ m) ⊓ (g q.1 ⊓ n ⊔ g q.2 ⊓ m)
    have h₁ := cross (g p.1) (g q.2)
    have h₂ : g p.2 ⊓ m ⊓ (g q.1 ⊓ n) = ⊥ := by
      rw [inf_comm]
      exact cross _ _
    simp only [map_inf, inf_sup_right, inf_sup_left, h₁, h₂, sup_bot_eq, bot_sup_eq]
    rw [inf_inf_inf_comm, inf_idem, inf_inf_inf_comm, inf_idem]
  · change (g ⊤ ⊓ n) ⊔ (g ⊤ ⊓ m) = ⊤
    simpa using hjoin
  · change (g ⊥ ⊓ n) ⊔ (g ⊥ ⊓ m) = ⊥
    simp

private theorem ordered_decompose (C : BddDistLat.{u}) (p : Ordered C) :
    orderedRight C p.val.1 ⊔ (orderedRight C p.val.2 ⊓
      orderedLeft C (middle (C := BddDistLat.of Two.{u}))) = p := by
  apply Subtype.ext
  change (p.val.1 ⊔ (p.val.2 ⊓ ⊥), p.val.1 ⊔ (p.val.2 ⊓ ⊤)) = p.val
  exact Prod.ext (by simp) (by simpa using sup_eq_right.mpr (show p.val.1 ≤ p.val.2 from p.property))

private theorem product_decompose (C : BddDistLat.{u}) (p : C × C) :
    (productRight C p.1 ⊓ productLeft C (atom : B)) ⊔
      (productRight C p.2 ⊓ productLeft C (coatom : B)) = p := by
  change (p.1 ⊓ ⊤ ⊔ p.2 ⊓ ⊥, p.1 ⊓ ⊥ ⊔ p.2 ⊓ ⊤) = p
  exact Prod.ext (by simp) (by simp)

private theorem ordered_colimit (C : BddDistLat.{u}) :
    Nonempty (IsColimit (BinaryCofan.mk (orderedLeft C) (orderedRight C))) := by
  refine ⟨BinaryCofan.isColimitMk (fun s => orderedDesc s.inl s.inr) ?_ ?_ ?_⟩
  · intro s
    apply BddDistLat.ext
    let f : A ⟶ s.pt := s.inl
    let g : C ⟶ s.pt := s.inr
    intro x
    rcases ordered_cases x with rfl | rfl | rfl
    · change g.hom ⊥ ⊔ g.hom ⊥ ⊓ f.hom (middle (C := BddDistLat.of Two.{u})) = f.hom ⊥
      simp
    · change g.hom ⊥ ⊔ g.hom ⊤ ⊓ f.hom (middle (C := BddDistLat.of Two.{u})) =
        f.hom (middle (C := BddDistLat.of Two.{u}))
      simp
    · change g.hom ⊤ ⊔ g.hom ⊤ ⊓ f.hom (middle (C := BddDistLat.of Two.{u})) = f.hom ⊤
      simp
  · intro s
    apply BddDistLat.ext
    intro x
    change s.inr x ⊔ s.inr x ⊓ s.inl (middle (C := BddDistLat.of Two.{u})) = s.inr x
    exact sup_inf_self
  · intro s m hl hr
    apply BddDistLat.ext
    intro p
    have hl' (x : A) : m (orderedLeft C x) = s.inl x :=
      DFunLike.congr_fun (f := (orderedLeft C ≫ m).hom) (g := s.inl.hom) (congrArg (fun f => f.hom) hl) x
    have hr' (x : C) : m (orderedRight C x) = s.inr x :=
      DFunLike.congr_fun (f := (orderedRight C ≫ m).hom) (g := s.inr.hom) (congrArg (fun f => f.hom) hr) x
    change m p = s.inr p.val.1 ⊔ s.inr p.val.2 ⊓ s.inl (middle (C := BddDistLat.of Two.{u}))
    conv_lhs => rw [← ordered_decompose C p]
    rw [map_sup m.hom, map_inf m.hom, hl', hr', hr']

private theorem product_colimit (C : BddDistLat.{u}) :
    Nonempty (IsColimit (BinaryCofan.mk (productLeft C) (productRight C))) := by
  refine ⟨BinaryCofan.isColimitMk (fun s => productDesc s.inl s.inr) ?_ ?_ ?_⟩
  · intro s
    apply BddDistLat.ext
    let f : B ⟶ s.pt := s.inl
    let g : C ⟶ s.pt := s.inr
    rintro ⟨a, b⟩
    rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl
    · change g.hom ⊥ ⊓ f.hom atom ⊔ g.hom ⊥ ⊓ f.hom coatom = f.hom ⊥
      simp
    · change g.hom ⊥ ⊓ f.hom atom ⊔ g.hom ⊤ ⊓ f.hom coatom = f.hom coatom
      simp
    · change g.hom ⊤ ⊓ f.hom atom ⊔ g.hom ⊥ ⊓ f.hom coatom = f.hom atom
      simp
    · change g.hom ⊤ ⊓ f.hom atom ⊔ g.hom ⊤ ⊓ f.hom coatom = f.hom ⊤
      rw [map_top g.hom, top_inf_eq, top_inf_eq, ← map_sup f.hom]
      congr 1
  · intro s
    apply BddDistLat.ext
    let f : B ⟶ s.pt := s.inl
    let g : C ⟶ s.pt := s.inr
    intro x
    change g.hom x ⊓ f.hom atom ⊔ g.hom x ⊓ f.hom coatom = g.hom x
    rw [← inf_sup_left, ← map_sup f.hom]
    have h : (atom : B) ⊔ coatom = ⊤ := by
      apply Prod.ext <;> simp [atom, coatom]
    rw [h, map_top, inf_top_eq]
  · intro s m hl hr
    apply BddDistLat.ext
    intro p
    have hl' (x : B) : m (productLeft C x) = s.inl x :=
      DFunLike.congr_fun (f := (productLeft C ≫ m).hom) (g := s.inl.hom) (congrArg (fun f => f.hom) hl) x
    have hr' (x : C) : m (productRight C x) = s.inr x :=
      DFunLike.congr_fun (f := (productRight C ≫ m).hom) (g := s.inr.hom) (congrArg (fun f => f.hom) hr) x
    change m p = s.inr p.1 ⊓ s.inl atom ⊔ s.inr p.2 ⊓ s.inl coatom
    conv_lhs => rw [← product_decompose C p]
    rw [map_sup m.hom, map_inf m.hom, map_inf m.hom, hl', hl', hr', hr']

end

end OMA.S_mo_223932

open OMA.S_mo_223932 in
theorem OMA.solution : type_of% @OMA.S_mo_223932.main := by
  refine ⟨A, B, incl (BddDistLat.of Two), Finite.of_injective Subtype.val Subtype.val_injective,
    inferInstance, ?_, ?_⟩
  · intro h
    obtain ⟨p, hp⟩ := h atom
    change p.val = atom at hp
    have he : p.val.1 ≤ p.val.2 := p.property
    rw [hp] at he
    exact (not_le_of_gt bot_lt_top) he
  · intro C
    refine ⟨BinaryCofan.mk (orderedLeft C) (orderedRight C),
      BinaryCofan.mk (productLeft C) (productRight C), incl C,
      ordered_colimit C, product_colimit C, ?_, ?_, incl_weak C⟩
    · rfl
    · rfl
