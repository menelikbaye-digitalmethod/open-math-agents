-- Credit: @zhibuzhibu
import OMAStatements.S_mo_290187

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj Opposite

namespace OMA.Work

abbrev C := SingleObj (Multiplicative (ZMod 2))
abbrev pt : Cᵒᵖ := op (SingleObj.star _)
abbrev Sh := Sheaf (⊥ : GrothendieckTopology C) (Type 0)
abbrev H := ZMod 3

lemma sh_ext {X Y : Sh} {f g : X ⟶ Y}
    (h : ∀ x a, f.hom.app x a = g.hom.app x a) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext x
  exact ConcreteCategory.hom_ext _ _ (h x)

@[simp] lemma eval_comp {X Y Z : Sh} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Cᵒᵖ)
    (a : X.obj.obj x) : (f ≫ g).hom.app x a = g.hom.app x (f.hom.app x a) := rfl

@[simp] lemma eval_fst (X Y : Sh) (x : Cᵒᵖ) (a : X.obj.obj x × Y.obj.obj x) :
    (fst X Y).hom.app x a = a.1 := rfl

@[simp] lemma eval_snd (X Y : Sh) (x : Cᵒᵖ) (a : X.obj.obj x × Y.obj.obj x) :
    (snd X Y).hom.app x a = a.2 := rfl

@[simp] lemma eval_lift {X Y Z : Sh} (f : X ⟶ Y) (g : X ⟶ Z) (x : Cᵒᵖ)
    (a : X.obj.obj x) : (lift f g).hom.app x a = (f.hom.app x a, g.hom.app x a) := by
  apply Prod.ext
  · exact congrArg (fun k : X ⟶ Y => k.hom.app x a) (lift_fst f g)
  · exact congrArg (fun k : X ⟶ Z => k.hom.app x a) (lift_snd f g)

@[simp] lemma eval_wleft (X : Sh) {Y Z : Sh} (f : Y ⟶ Z) (x : Cᵒᵖ)
    (a : X.obj.obj x × Y.obj.obj x) :
    (X ◁ f).hom.app x a = (a.1, f.hom.app x a.2) := rfl

@[simp] lemma eval_wright {X Y : Sh} (f : X ⟶ Y) (Z : Sh) (x : Cᵒᵖ)
    (a : X.obj.obj x × Z.obj.obj x) :
    (f ▷ Z).hom.app x a = (f.hom.app x a.1, a.2) := rfl

@[simp] lemma eval_assoc (X Y Z : Sh) (x : Cᵒᵖ)
    (a : (X.obj.obj x × Y.obj.obj x) × Z.obj.obj x) :
    (α_ X Y Z).hom.hom.app x a = (a.1.1, (a.1.2, a.2)) := rfl

def turn {A : Type} (s : A → A) (b : ZMod 2) (a : A) : A :=
  if b = 0 then a else s a

lemma turn_add {A : Type} (s : A → A) (hs : Function.Involutive s)
    (b d : ZMod 2) (a : A) :
    turn s (b + d) a = turn s d (turn s b a) := by
  fin_cases b <;> fin_cases d
  · rfl
  · rfl
  · rfl
  · exact (hs a).symm

abbrev involutionFunctor (A : Type) (s : A → A) (hs : Function.Involutive s) :
    Cᵒᵖ ⥤ Type 0 where
  obj _ := A
  map f := ↾(turn s (Multiplicative.toAdd f.unop))
  map_id _ := by ext a; rfl
  map_comp f g := by
    ext a
    exact turn_add s hs (Multiplicative.toAdd f.unop) (Multiplicative.toAdd g.unop) a

abbrev involutionSheaf (A : Type) (s : A → A) (hs : Function.Involutive s) : Sh :=
  ⟨involutionFunctor A s hs, Presheaf.isSheaf_bot _⟩

def flipH (t : Bool) (a : H) : H := if t then -a else a

lemma flipH_involutive (t : Bool) : Function.Involutive (flipH t) := by
  intro a
  cases t <;> simp [flipH]

lemma flipH_add (t : Bool) (a b : H) : flipH t (a + b) = flipH t a + flipH t b := by
  cases t <;> simp [flipH, add_comm]

lemma turn_H_add (t : Bool) (e : ZMod 2) (a b : H) :
    turn (flipH t) e (a + b) = turn (flipH t) e a + turn (flipH t) e b := by
  by_cases he : e = 0 <;> simp [turn, he, flipH_add]

lemma turn_H_zero (t : Bool) (e : ZMod 2) : turn (flipH t) e 0 = 0 := by
  cases t <;> simp [turn, flipH]

lemma turn_H_neg (t : Bool) (e : ZMod 2) (a : H) :
    turn (flipH t) e (-a) = -turn (flipH t) e a := by
  cases t <;> by_cases he : e = 0 <;> simp [turn, he, flipH]

abbrev hSheaf (t : Bool) : Sh := involutionSheaf H (flipH t) (flipH_involutive t)

def hOne (t : Bool) : 𝟙_ Sh ⟶ hSheaf t :=
  ⟨{ app := fun _ => ↾fun _ => 0
     naturality := by
       intro x y f
       ext a
       exact (turn_H_zero t (Multiplicative.toAdd f.unop)).symm }⟩

def hMul (t : Bool) : hSheaf t ⊗ hSheaf t ⟶ hSheaf t :=
  ⟨{ app := fun _ => ↾fun a => a.1 + a.2
     naturality := by
       intro x y f
       ext a
       exact (turn_H_add t (Multiplicative.toAdd f.unop) a.1 a.2).symm }⟩

def hInv (t : Bool) : hSheaf t ⟶ hSheaf t :=
  ⟨{ app := fun _ => ↾fun a => -a
     naturality := by
       intro x y f
       ext a
       exact (turn_H_neg t (Multiplicative.toAdd f.unop) a).symm }⟩

abbrev group (t : Bool) : Grp Sh where
  X := hSheaf t
  grp :=
    { one := hOne t
      mul := hMul t
      one_mul := by apply sh_ext; intro x ⟨u, a⟩; exact zero_add a
      mul_one := by apply sh_ext; intro x ⟨a, u⟩; exact add_zero a
      mul_assoc := by apply sh_ext; intro x ⟨⟨a, b⟩, c⟩; exact add_assoc a b c
      inv := hInv t
      left_inv := by
        apply sh_ext
        intro x a
        exact neg_add_cancel a
      right_inv := by
        apply sh_ext
        intro x a
        exact add_neg_cancel a }

lemma obstruction (P : Type) (L : H → P → P) (R : P → H → P) (s : P → P) (p : P)
    (trans : ∀ q, ∃ g, L g p = q)
    (assoc : ∀ g k q, L g (L k q) = L (g + k) q)
    (comm : ∀ g q h, L g (R q h) = R (L g q) h)
    (natL : ∀ g q, s (L g q) = L g (s q))
    (natR : ∀ q h, s (R q h) = R (s q) (-h))
    (inj : ∀ q, Function.Injective (R q)) : False := by
  obtain ⟨g, hg⟩ := trans (s p)
  obtain ⟨k, hk⟩ := trans (R p 1)
  have he : R (s p) (-1) = R (s p) 1 := calc
    R (s p) (-1) = s (R p 1) := (natR p 1).symm
    _ = s (L k p) := congrArg s hk.symm
    _ = L k (s p) := natL k p
    _ = L k (L g p) := congrArg (L k) hg.symm
    _ = L (k + g) p := assoc k g p
    _ = L (g + k) p := by rw [add_comm k g]
    _ = L g (L k p) := (assoc g k p).symm
    _ = L g (R p 1) := congrArg (L g) hk
    _ = R (L g p) 1 := comm g p 1
    _ = R (s p) 1 := congrArg (fun q => R q 1) hg
  have hn : (-1 : H) ≠ 1 := by decide
  exact hn (inj (s p) he)

abbrev base : Sh := involutionSheaf Bool Bool.not (by intro b; cases b <;> rfl)

lemma base_support : OMA.S_mo_290187.HasGlobalSupport base := by
  constructor
  intro Z f g h
  ext x u
  have hx := congrArg (fun k : base ⟶ Z => k.hom.app x false) h
  cases u
  exact hx

def localMap : base ⊗ (group false).X ⟶ base ⊗ (group true).X :=
  ⟨{ app := fun _ => ↾fun a => (a.1, flipH a.1 a.2)
     naturality := by
       intro x y f
       apply ConcreteCategory.hom_ext
       intro ⟨b, a⟩
       change (turn Bool.not (Multiplicative.toAdd f.unop) b,
           flipH (turn Bool.not (Multiplicative.toAdd f.unop) b)
             (turn (flipH false) (Multiplicative.toAdd f.unop) a)) =
         (turn Bool.not (Multiplicative.toAdd f.unop) b,
           turn (flipH true) (Multiplicative.toAdd f.unop) (flipH b a))
       by_cases he : Multiplicative.toAdd f.unop = 0 <;>
         cases b <;> simp [turn, he, flipH] }⟩

def localInv : base ⊗ (group true).X ⟶ base ⊗ (group false).X :=
  ⟨{ app := fun _ => ↾fun a => (a.1, flipH a.1 a.2)
     naturality := by
       intro x y f
       apply ConcreteCategory.hom_ext
       intro ⟨b, a⟩
       change (turn Bool.not (Multiplicative.toAdd f.unop) b,
           flipH (turn Bool.not (Multiplicative.toAdd f.unop) b)
             (turn (flipH true) (Multiplicative.toAdd f.unop) a)) =
         (turn Bool.not (Multiplicative.toAdd f.unop) b,
           turn (flipH false) (Multiplicative.toAdd f.unop) (flipH b a))
       by_cases he : Multiplicative.toAdd f.unop = 0 <;>
         cases b <;> simp [turn, he, flipH] }⟩

def localIso : base ⊗ (group false).X ≅ base ⊗ (group true).X where
  hom := localMap
  inv := localInv
  hom_inv_id := by apply sh_ext; intro x ⟨b, a⟩; exact Prod.ext rfl (flipH_involutive b a)
  inv_hom_id := by apply sh_ext; intro x ⟨b, a⟩; exact Prod.ext rfl (flipH_involutive b a)

lemma locally_iso : OMA.S_mo_290187.LocallyIsoGroups (group false) (group true) := by
  refine ⟨base, base_support, localIso, ?_, ?_, ?_⟩
  · apply sh_ext
    intro x a
    rfl
  · apply sh_ext
    intro x b
    change (b, flipH b 0) = (b, (0 : H))
    cases b <;> simp [flipH]
  · apply sh_ext
    intro x ⟨⟨b, a⟩, d⟩
    change (b, flipH b (a + d)) = (b, flipH b a + flipH b d)
    rw [flipH_add]

lemma point_nonempty (P : Sh) (h : OMA.S_mo_290187.HasGlobalSupport P) :
    Nonempty (P.obj.obj pt) := by
  let _ : Epi (toUnit P) := h
  let F := (sheafBotEquivalence (C := C) (Type 0)).functor
  have : Epi (F.map (toUnit P)) := inferInstance
  have : Epi ((F.map (toUnit P)).app pt) := inferInstance
  obtain ⟨p, _⟩ := surjective_of_epi ((F.map (toUnit P)).app pt) PUnit.unit
  exact ⟨p⟩

lemma app_bijective {X Y : Sh} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (f.hom.app pt) := by
  have : IsIso ((sheafToPresheaf _ _).map f) := inferInstance
  exact (isIso_iff_bijective (f.hom.app pt)).mp inferInstance

def tau : pt ⟶ pt := (SingleObj.toEnd _ (Multiplicative.ofAdd (1 : ZMod 2))).op

lemma no_bitorsor : ¬ OMA.S_mo_290187.ExistsBitorsor (group false) (group true) := by
  rintro ⟨P, aL, aR, hL, hR, hc⟩
  obtain ⟨p⟩ := point_nonempty P hL.1
  let L : H → P.obj.obj pt → P.obj.obj pt := fun g q => aL.hom.app pt (g, q)
  let R : P.obj.obj pt → H → P.obj.obj pt := fun q h => aR.hom.app pt (q, h)
  let s : P.obj.obj pt → P.obj.obj pt := fun q => P.obj.map tau q
  have : IsIso (lift aL (snd (group false).X P)) := hL.2.2
  have : IsIso (lift (fst P (group true).X) aR) := hR.2.2
  have lb := app_bijective (lift aL (snd (group false).X P))
  have rb := app_bijective (lift (fst P (group true).X) aR)
  apply obstruction (P.obj.obj pt) L R s p
  · intro q
    obtain ⟨⟨g, r⟩, hr⟩ := lb.2 (q, p)
    change (L g r, r) = (q, p) at hr
    have hp : r = p := congrArg Prod.snd hr
    refine ⟨g, ?_⟩
    simpa only [hp] using congrArg Prod.fst hr
  · intro g k q
    have ht := congrArg (fun f : ((group false).X ⊗ (group false).X) ⊗ P ⟶ P =>
      f.hom.app pt ((g, k), q)) hL.2.1.2
    change L g (L k q) = L (g + k) q at ht
    exact ht
  · intro g q h
    exact congrArg (fun f : ((group false).X ⊗ P) ⊗ (group true).X ⟶ P =>
      f.hom.app pt ((g, q), h)) hc
  · intro g q
    have ht := ConcreteCategory.congr_hom (CC := fun X : Type => X)
      (aL.hom.naturality tau) (g, q)
    change L (turn (flipH false) 1 g) (s q) = s (L g q) at ht
    simpa [turn, flipH] using ht.symm
  · intro q h
    have ht := ConcreteCategory.congr_hom (CC := fun X : Type => X)
      (aR.hom.naturality tau) (q, h)
    change R (s q) (turn (flipH true) 1 h) = s (R q h) at ht
    simpa [turn, flipH] using ht.symm
  · intro q h k he
    have hh := rb.1 (a₁ := (q, h)) (a₂ := (q, k)) (by
      change (q, R q h) = (q, R q k)
      exact Prod.ext rfl he)
    exact congrArg Prod.snd hh

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290187.main) := by
  intro claim
  exact OMA.Work.no_bitorsor
    (claim OMA.Work.C ⊥ (OMA.Work.group false) (OMA.Work.group true) OMA.Work.locally_iso)
