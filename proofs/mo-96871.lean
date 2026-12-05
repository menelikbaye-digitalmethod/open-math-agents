import OMAStatements.S_mo_96871

open CategoryTheory Opposite OMA.S_mo_96871

noncomputable section

namespace CokernelExample

inductive Extension (G A : Type)
  | groupElt (g : G)
  | atom (a : A)
  | zero

namespace Extension

variable {G A B N : Type} [Monoid G] [MulAction G A]

def multiply (x y : Extension G A) : Extension G A :=
  match x, y with
  | .groupElt g, .groupElt h => .groupElt (g * h)
  | .groupElt g, .atom a => .atom (g • a)
  | .atom a, .groupElt _ => .atom a
  | _, _ => .zero

instance : Monoid (Extension G A) where
  mul := multiply
  one := groupElt 1
  one_mul x := by
    change multiply (groupElt 1) x = x
    cases x <;> simp [multiply]
  mul_one x := by
    change multiply x (groupElt 1) = x
    cases x <;> simp [multiply]
  mul_assoc x y z := by
    change multiply (multiply x y) z = multiply x (multiply y z)
    cases x <;> cases y <;> cases z <;> simp [multiply, mul_assoc, mul_smul]

lemma unit_mul_atom (g : G) (a : A) : (groupElt g * atom a : Extension G A) = atom (g • a) := rfl

def mapAtomsFun (f : A → B) (x : Extension G A) : Extension G B :=
  match x with
  | .groupElt g => .groupElt g
  | .atom a => .atom (f a)
  | .zero => .zero

def mapAtoms [MulAction G B] (f : A → B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    Extension G A →* Extension G B where
  toFun := mapAtomsFun f
  map_one' := rfl
  map_mul' x y := by
    change mapAtomsFun f (multiply x y) = multiply (mapAtomsFun f x) (mapAtomsFun f y)
    cases x <;> cases y <;> simp [mapAtomsFun, multiply, hf]

local instance trivialAction (X : Type) : MulAction PUnit X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def quotientFun (f : A → B) (x : Extension G A) : Extension PUnit B :=
  match x with
  | .groupElt _ => .groupElt PUnit.unit
  | .atom a => .atom (f a)
  | .zero => .zero

def quotientMap (f : A → B) (hf : ∀ (g : G) (a : A), f (g • a) = f a) :
    Extension G A →* Extension PUnit B where
  toFun := quotientFun f
  map_one' := rfl
  map_mul' x y := by
    change quotientFun f (multiply x y) = multiply (quotientFun f x) (quotientFun f y)
    cases x <;> cases y <;> first | rfl | simp [quotientFun, multiply, hf]

lemma quotientMap_surjective (f : A → B) (hf : ∀ (g : G) (a : A), f (g • a) = f a)
    (hs : Function.Surjective f) : Function.Surjective (quotientMap f hf) := by
  intro b
  cases b with
  | groupElt u => cases u; exact ⟨groupElt 1, rfl⟩
  | atom b =>
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨atom a, rfl⟩
  | zero => exact ⟨zero, rfl⟩

lemma respects_quotient [Monoid N] (f : A → B) (hf : ∀ (g : G) (a : A), f (g • a) = f a)
    (orbit : ∀ a b, f a = f b → ∃ g : G, g • a = b)
    (F : Extension G A →* N) (hF : ∀ g, F (groupElt g) = 1)
    {x y : Extension G A} (h : quotientMap f hf x = quotientMap f hf y) :
    F x = F y := by
  change quotientFun f x = quotientFun f y at h
  cases x <;> cases y <;> simp [quotientFun, hF] at h ⊢
  case atom.atom a b =>
    obtain ⟨g, hg⟩ := orbit a b h
    rw [← hg, ← unit_mul_atom g a, map_mul, hF, one_mul]

lemma lift_surjection [Monoid N] {M Q : Type} [Monoid M] [Monoid Q]
    (q : M →* Q) (hq : Function.Surjective q) (f : M →* N)
    (hf : ∀ {a b}, q a = q b → f a = f b) :
    ∃! k : Q →* N, k.comp q = f := by
  let s := Function.surjInv hq
  have hs : ∀ x, q (s x) = x := Function.rightInverse_surjInv hq
  let k : Q →* N :=
    { toFun := fun x => f (s x)
      map_one' := by
        rw [← f.map_one]
        exact hf ((hs 1).trans q.map_one.symm)
      map_mul' := by
        intro x y
        rw [← f.map_mul]
        apply hf
        rw [hs, q.map_mul, hs, hs] }
  have hk : k.comp q = f := by
    ext x
    exact hf (hs (q x))
  refine ⟨k, hk, ?_⟩
  intro g hg
  ext x
  obtain ⟨a, rfl⟩ := hq x
  exact (DFunLike.congr_fun hg a).trans (DFunLike.congr_fun hk a).symm

lemma quotientMap_cokernel [Monoid N] (f : A → B) (hf : ∀ (g : G) (a : A), f (g • a) = f a)
    (hs : Function.Surjective f) (orbit : ∀ a b, f a = f b → ∃ g : G, g • a = b)
    (F : Extension G A →* N) (hF : ∀ g, F (groupElt g) = 1) :
    ∃! k : Extension PUnit B →* N, k.comp (quotientMap f hf) = F :=
  lift_surjection (quotientMap f hf) (quotientMap_surjective f hf hs) F
    (fun h => respects_quotient f hf orbit F hF h)

end Extension

open Simplicial

structure ActionDiagram (G : Type) [Monoid G] where
  atoms : SSet.{0}
  actions (n : SimplexCategoryᵒᵖ) : MulAction G (atoms.obj n)
  commute {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n) (g : G) (a : atoms.obj m) :
    atoms.map α (@SMul.smul _ _ (actions m).toSMul g a) =
      @SMul.smul _ _ (actions n).toSMul g (atoms.map α a)

namespace ActionDiagram

variable {G : Type} [Monoid G]

def monoid (D : ActionDiagram G) : SimplicialMonoid where
  obj n := by
    letI := D.actions n
    exact MonCat.of (Extension G (D.atoms.obj n))
  map {m n} α := by
    letI := D.actions m
    letI := D.actions n
    exact MonCat.ofHom (Extension.mapAtoms (D.atoms.map α) (D.commute α))
  map_id n := by
    letI := D.actions n
    apply MonCat.Hom.ext
    apply MonoidHom.ext
    intro x
    cases x <;> try rfl
    case atom a =>
      change Extension.atom (D.atoms.map (𝟙 n) a) = Extension.atom a
      rw [D.atoms.map_id]
      rfl
  map_comp {m n p} f g := by
    letI := D.actions m
    letI := D.actions n
    letI := D.actions p
    apply MonCat.Hom.ext
    apply MonoidHom.ext
    intro x
    cases x <;> try rfl
    case atom a =>
      change Extension.atom (D.atoms.map (f ≫ g) a) =
        Extension.atom (D.atoms.map g (D.atoms.map f a))
      rw [D.atoms.map_comp]
      rfl

def invariant (D : ActionDiagram G) (n : SimplexCategoryᵒᵖ) (g : G) (a : D.atoms.obj n) :
    D.atoms.obj n := @SMul.smul _ _ (D.actions n).toSMul g a

def trivial (G : Type) [Monoid G] (X : SSet.{0}) : ActionDiagram G where
  atoms := X
  actions _ := { smul := fun _ a => a, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  commute _ _ _ := rfl

def hom {D E : ActionDiagram G} (f : D.atoms ⟶ E.atoms)
    (hf : ∀ n g a, f.app n (D.invariant n g a) = E.invariant n g (f.app n a)) :
    D.monoid ⟶ E.monoid where
  app n := by
    letI := D.actions n
    letI := E.actions n
    exact MonCat.ofHom (Extension.mapAtoms (f.app n) (hf n))
  naturality {m n} α := by
    ext x
    cases x <;> try rfl
    case atom a =>
      change Extension.atom (f.app n (D.atoms.map α a)) =
        Extension.atom (E.atoms.map α (f.app m a))
      exact congrArg Extension.atom (ConcreteCategory.congr_hom (f.naturality α) a)

def groupInclusion (D : ActionDiagram G) :
    (Functor.const (SimplexCategoryᵒᵖ)).obj (MonCat.of G) ⟶ D.monoid where
  app n := by
    letI := D.actions n
    exact MonCat.ofHom
      { toFun := Extension.groupElt, map_one' := rfl, map_mul' := fun _ _ => rfl }
  naturality {m n} α := by ext g; rfl

def quotient {D : ActionDiagram G} {X : SSet.{0}} (f : D.atoms ⟶ X)
    (hf : ∀ n g a, f.app n (D.invariant n g a) = f.app n a) :
    D.monoid ⟶ (trivial PUnit X).monoid where
  app n := by
    letI := D.actions n
    exact MonCat.ofHom (Extension.quotientMap (f.app n) (hf n))
  naturality {m n} α := by
    ext x
    cases x <;> try rfl
    case atom a =>
      change Extension.atom (f.app n (D.atoms.map α a)) =
        Extension.atom (X.map α (f.app m a))
      exact congrArg Extension.atom (ConcreteCategory.congr_hom (f.naturality α) a)

end ActionDiagram

lemma action_quotient_cokernel {G : Type} [Monoid G] {D : ActionDiagram G} {X : SSet.{0}}
    (f : D.atoms ⟶ X) (hf : ∀ n g a, f.app n (D.invariant n g a) = f.app n a)
    (hs : ∀ n, Function.Surjective (f.app n))
    (orbit : ∀ n a b, f.app n a = f.app n b → ∃ g, D.invariant n g a = b) :
    isCokernel D.groupInclusion (D.quotient f hf) := by
  let q := D.quotient f hf
  have hq (n : SimplexCategoryᵒᵖ) : Function.Surjective (q.app n) := by
    letI := D.actions n
    exact Extension.quotientMap_surjective (f.app n) (hf n) (hs n)
  refine ⟨fun _ _ => rfl, ?_⟩
  intro T H hH
  have ex (n : SimplexCategoryᵒᵖ) :
      ∃ k : (ActionDiagram.trivial PUnit X).monoid.obj n ⟶ T.obj n, q.app n ≫ k = H.app n := by
    letI := D.actions n
    obtain ⟨k, hk, -⟩ := Extension.quotientMap_cokernel (f.app n) (hf n) (hs n) (orbit n)
      (H.app n).hom (hH n)
    exact ⟨MonCat.ofHom k, by ext a; exact DFunLike.congr_fun hk a⟩
  choose k hk using ex
  have key (n : SimplexCategoryᵒᵖ) (a : D.monoid.obj n) :
      k n (q.app n a) = H.app n a := ConcreteCategory.congr_hom (hk n) a
  let v : (ActionDiagram.trivial PUnit X).monoid ⟶ T :=
    { app := k
      naturality := by
        intro m n α
        ext b
        obtain ⟨a, rfl⟩ := hq m b
        change k n ((ActionDiagram.trivial PUnit X).monoid.map α (q.app m a)) =
          T.map α (k m (q.app m a))
        have hh := ConcreteCategory.congr_hom (q.naturality α) a
        change q.app n (D.monoid.map α a) =
          (ActionDiagram.trivial PUnit X).monoid.map α (q.app m a) at hh
        rw [← hh, key n, key m]
        exact ConcreteCategory.congr_hom (H.naturality α) a }
  have hv : q ≫ v = H := by ext n a; exact key n a
  refine ⟨v, hv, ?_⟩
  intro w hw
  ext n b
  obtain ⟨a, rfl⟩ := hq n b
  exact (ConcreteCategory.congr_hom (congrArg (fun z => z.app n) hw) a).trans (key n a).symm

def configurations (G : Type) : SSet.{0} where
  obj n := (Fin (n.unop.len + 1) → G)
  map α := ↾fun a i => a (α.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

def configurationAction (G : Type) [Group G] : ActionDiagram G where
  atoms := configurations G
  actions _ := {
    smul := fun g a i => g * a i
    one_smul := fun a => funext (fun i => one_mul (a i))
    mul_smul := fun g h a => funext (fun i => mul_assoc g h (a i)) }
  commute _ _ _ := rfl

def trivialAtoms : SSet.{0} :=
  (Functor.const (SimplexCategoryᵒᵖ)).obj PUnit

def collapseAtoms (G : Type) : configurations G ⟶ trivialAtoms where
  app _ := ↾fun _ => PUnit.unit
  naturality {m n} α := rfl

def configurationSection (G : Type) [Group G] : trivialAtoms ⟶ configurations G where
  app _ := ↾fun _ _ => 1
  naturality {m n} α := rfl

def orbitChain {G : Type} [Group G] {n : ℕ} (a : Fin (n + 1) → G) :
    ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := (a j)⁻¹ * a i
  map_id i := inv_mul_cancel _
  map_comp {i j k} f g := by
    change (a k)⁻¹ * a i = ((a k)⁻¹ * a j) * ((a j)⁻¹ * a i)
    group

def orbitAtoms (G : Type) [Group G] : configurations G ⟶ nerve (SingleObj G) where
  app _ := ↾fun a => orbitChain a
  naturality {m n} α := by
    ext a
    rfl

lemma orbit_atoms_invariant {G : Type} [Group G] (n : SimplexCategoryᵒᵖ)
    (g : G) (a : (configurations G).obj n) :
    (orbitAtoms G).app n ((configurationAction G).invariant n g a) = (orbitAtoms G).app n a := by
  change orbitChain (fun i => g * a i) = orbitChain a
  refine CategoryTheory.Functor.ext (F := orbitChain (fun i => g * a i))
    (G := orbitChain a) (fun _ => rfl) ?_
  intro i j f
  change (g * a j)⁻¹ * (g * a i) = 1 * ((a j)⁻¹ * a i) * 1
  group

lemma singleObj_eqToHom {G : Type} [Group G] {x y : SingleObj G} (h : x = y) :
    (eqToHom h : G) = 1 := by cases h; rfl

lemma orbit_atoms_surjective {G : Type} [Group G] (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((orbitAtoms G).app n) := by
  intro F
  change ComposableArrows (SingleObj G) n.unop.len at F
  let a : Fin (n.unop.len + 1) → G := fun i =>
    (F.map (homOfLE (show (0 : Fin (n.unop.len + 1)) ≤ i from Fin.zero_le i)) : G)⁻¹
  refine ⟨a, ?_⟩
  change orbitChain a = F
  refine CategoryTheory.Functor.ext (F := orbitChain a) (G := F)
    (fun _ => Subsingleton.elim _ _) ?_
  intro i j f
  simp only [SingleObj.comp_as_mul, singleObj_eqToHom, one_mul, mul_one]
  have hc := F.map_comp (homOfLE (show (0 : Fin (n.unop.len + 1)) ≤ i from Fin.zero_le i)) f
  have he : (homOfLE (show (0 : Fin (n.unop.len + 1)) ≤ i from Fin.zero_le i)) ≫ f =
      homOfLE (show (0 : Fin (n.unop.len + 1)) ≤ j from Fin.zero_le j) :=
    Subsingleton.elim _ _
  rw [he] at hc
  change (a j)⁻¹ * a i = _
  have hx : (F.map (homOfLE (Fin.zero_le j)) : G) =
      (F.map f : G) * (F.map (homOfLE (Fin.zero_le i)) : G) := hc
  simp only [a, inv_inv, hx, mul_inv_cancel_right]

lemma orbit_atoms_fiber {G : Type} [Group G] (n : SimplexCategoryᵒᵖ)
    (a b : (configurations G).obj n)
    (h : (orbitAtoms G).app n a = (orbitAtoms G).app n b) :
    ∃ g, (configurationAction G).invariant n g a = b := by
  refine ⟨b 0 * (a 0)⁻¹, ?_⟩
  funext i
  have he : (a i)⁻¹ * a 0 = (b i)⁻¹ * b 0 := by
    exact congrArg (fun F : ComposableArrows (SingleObj G) n.unop.len =>
      (F.map (homOfLE (Fin.zero_le i)) : G)) h
  change (b 0 * (a 0)⁻¹) * a i = b i
  calc
    (b 0 * (a 0)⁻¹) * a i = b 0 * ((a i)⁻¹ * a 0)⁻¹ := by group
    _ = b 0 * ((b i)⁻¹ * b 0)⁻¹ := by rw [he]
    _ = b i := by group

def terminalMap (X : SSet.{0}) : X ⟶ trivialAtoms where
  app _ := ↾fun _ => PUnit.unit
  naturality {m n} α := rfl

def orbitPoint (G : Type) [Group G] : trivialAtoms ⟶ nerve (SingleObj G) :=
  configurationSection G ≫ orbitAtoms G

def includeAtoms {G : Type} [Monoid G] (D : ActionDiagram G) : D.atoms ⟶ underlying D.monoid where
  app _ := ↾Extension.atom
  naturality {m n} α := rfl

def projectAtoms {G : Type} [Monoid G] (D : ActionDiagram G) (p : trivialAtoms ⟶ D.atoms) :
    underlying D.monoid ⟶ D.atoms where
  app n := ↾fun x => match x with
    | .groupElt _ => p.app n PUnit.unit
    | .atom a => a
    | .zero => p.app n PUnit.unit
  naturality {m n} α := by
    ext x
    cases x <;> try rfl
    all_goals exact ConcreteCategory.congr_hom (p.naturality α) PUnit.unit

lemma atom_retract {G : Type} [Monoid G] (D : ActionDiagram G) (p : trivialAtoms ⟶ D.atoms) :
    includeAtoms D ≫ projectAtoms D p = 𝟙 D.atoms := by
  ext n a
  rfl

lemma SimplicialHomotopic.refl {X Y : SSet.{0}} (f : X ⟶ Y) : SimplicialHomotopic f f :=
  ⟨fun n x _ => f.app n x,
    fun m n α x _ => (ConcreteCategory.congr_hom (f.naturality α) x).symm,
    fun _ _ => rfl, fun _ _ => rfl⟩

def M : ActionDiagram C₂ := configurationAction C₂
def K : ActionDiagram C₂ := ActionDiagram.trivial C₂ trivialAtoms
def Q : ActionDiagram PUnit := ActionDiagram.trivial PUnit (nerve (SingleObj C₂))
def R : ActionDiagram PUnit := ActionDiagram.trivial PUnit trivialAtoms

def collapse : M.monoid ⟶ K.monoid :=
  ActionDiagram.hom (collapseAtoms C₂) (fun _ _ _ => rfl)

def quotientM : M.monoid ⟶ Q.monoid :=
  ActionDiagram.quotient (orbitAtoms C₂) orbit_atoms_invariant

def quotientK : K.monoid ⟶ R.monoid :=
  ActionDiagram.quotient (𝟙 trivialAtoms) (fun _ _ _ => rfl)

def quotientCollapse : Q.monoid ⟶ R.monoid :=
  ActionDiagram.hom (terminalMap (nerve (SingleObj C₂))) (fun _ _ _ => rfl)

lemma quotientM_isCokernel : isCokernel M.groupInclusion quotientM :=
  action_quotient_cokernel (D := M) (X := nerve (SingleObj C₂))
    (orbitAtoms C₂) orbit_atoms_invariant orbit_atoms_surjective orbit_atoms_fiber

lemma quotientK_isCokernel : isCokernel K.groupInclusion quotientK :=
  action_quotient_cokernel (𝟙 trivialAtoms) (fun _ _ _ => rfl)
    (fun _ b => ⟨b, rfl⟩) (fun _ a b h => ⟨1, h⟩)

lemma collapse_restricts : M.groupInclusion ≫ collapse = K.groupInclusion := by
  ext n g
  rfl

lemma groupInclusion_injective {G : Type} [Monoid G] (D : ActionDiagram G)
    (n : SimplexCategoryᵒᵖ) : Function.Injective (D.groupInclusion.app n) := by
  intro a b h
  exact Extension.groupElt.inj h

lemma cokernel_square : quotientM ≫ quotientCollapse = collapse ≫ quotientK := by
  ext n x
  cases x <;> rfl

def collapseSection : underlying K.monoid ⟶ underlying M.monoid where
  app n := ↾Extension.mapAtomsFun ((configurationSection C₂).app n)
  naturality {m n} α := by
    ext x
    cases x <;> rfl

lemma section_right : collapseSection ≫ underlyingMap collapse = 𝟙 (underlying K.monoid) := by
  ext n x
  cases x with
  | groupElt g => rfl
  | atom a => cases a; rfl
  | zero => rfl

def contract (n : SimplexCategoryᵒᵖ) (x : (underlying M.monoid).obj n)
    (s : Fin (n.unop.len + 1) →o Fin 2) : (underlying M.monoid).obj n :=
  match x with
  | .groupElt g => .groupElt g
  | .atom a => .atom fun i => if s i = 0 then 1 else a i
  | .zero => .zero

lemma collapse_homotopy_equiv : SimplicialHomotopyEquiv (underlyingMap collapse) := by
  refine ⟨collapseSection, ⟨contract, ?_, ?_, ?_⟩, ?_⟩
  · intro m n α x s
    cases x <;> rfl
  · intro n x
    cases x with
    | groupElt g => rfl
    | zero => rfl
    | atom a =>
      change Extension.atom (fun i => if (0 : Fin 2) = 0 then 1 else a i) =
        (Extension.atom (fun _ => 1) : Extension C₂ (Fin (n.unop.len + 1) → C₂))
      simp
  · intro n x
    cases x with
    | groupElt g => rfl
    | zero => rfl
    | atom a =>
      change Extension.atom (fun i => if (1 : Fin 2) = 0 then 1 else a i) =
        (Extension.atom a : Extension C₂ (Fin (n.unop.len + 1) → C₂))
      simp
  · rw [section_right]
    exact SimplicialHomotopic.refl _

lemma groupReflection_not_surjective : ¬ Function.Surjective groupReflection := by
  let d : FreeGroup PUnit →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hn (l : FreeMonoid PUnit) : 0 ≤ Multiplicative.toAdd (d (groupReflection l)) := by
    unfold groupReflection
    rw [FreeMonoid.hom_map_lift, FreeMonoid.lift_apply]
    induction (FreeMonoid.toList l) with
    | nil => exact le_rfl
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons]
      change 0 ≤ Multiplicative.toAdd (d (FreeGroup.of a)) +
        Multiplicative.toAdd ((List.map (d ∘ FreeGroup.of) t).prod)
      have hd : d (FreeGroup.of a) = Multiplicative.ofAdd 1 := by simp [d]
      rw [hd]
      exact add_nonneg (by decide) ih
  intro hs
  obtain ⟨l, hl⟩ := hs (FreeGroup.of PUnit.unit)⁻¹
  have hh := hn l
  rw [hl, map_inv] at hh
  have hd : d (FreeGroup.of PUnit.unit) = Multiplicative.ofAdd 1 := by simp [d]
  rw [hd] at hh
  norm_num at hh

def quotientAtomsToPointNerve : Q.atoms ⟶ nerve (SingleObj PUnit) :=
  terminalMap Q.atoms ≫ orbitPoint PUnit

def pointNerveToCollapsedQuotient : nerve (SingleObj PUnit) ⟶ underlying R.monoid :=
  terminalMap _ ≫ includeAtoms R

lemma quotientCollapse_on_atoms :
    includeAtoms Q ≫ underlyingMap quotientCollapse =
      quotientAtomsToPointNerve ≫ pointNerveToCollapsedQuotient := by
  ext n x
  rfl

lemma quotientCollapse_losesLoop : losesLoop (underlyingMap quotientCollapse) := by
  let X : SSet.{0} := nerve (SingleObj C₂)
  let Y : SSet.{0} := nerve (SingleObj PUnit)
  let i : X ⟶ underlying Q.monoid := includeAtoms Q
  let p : underlying Q.monoid ⟶ X := projectAtoms Q (orbitPoint C₂)
  let q : underlying Q.monoid ⟶ underlying R.monoid := underlyingMap quotientCollapse
  let j : X ⟶ Y := quotientAtomsToPointNerve
  let k : Y ⟶ underlying R.monoid := pointNerveToCollapsedQuotient
  let H := SSet.hoFunctor.{0}
  let I : H.obj X ≅ Cat.of (SingleObj C₂) :=
    (CategoryTheory.nerveFunctorCompHoFunctorIso).app (Cat.of (SingleObj C₂))
  let I' : H.obj Y ≅ Cat.of (SingleObj PUnit) :=
    (CategoryTheory.nerveFunctorCompHoFunctorIso).app (Cat.of (SingleObj PUnit))
  let F : Cat.of (SingleObj C₂) ⟶ H.obj (underlying Q.monoid) := I.inv ≫ H.map i
  let U : H.obj (underlying Q.monoid) ⟶ Cat.of (SingleObj C₂) := H.map p ≫ I.hom
  have hip : i ≫ p = 𝟙 X := atom_retract Q (orbitPoint C₂)
  have hr : H.map i ≫ H.map p = 𝟙 (H.obj X) :=
    (H.map_comp i p).symm.trans ((congrArg H.map hip).trans (H.map_id X))
  have hretract : F ≫ U = 𝟙 _ := by
    calc
      F ≫ U = I.inv ≫ ((H.map i ≫ H.map p) ≫ I.hom) := by simp only [F, U, Category.assoc]
      _ = I.inv ≫ (𝟙 (H.obj X) ≫ I.hom) :=
        congrArg (fun t : H.obj X ⟶ H.obj X => I.inv ≫ (t ≫ I.hom)) hr
      _ = 𝟙 _ := by rw [Category.id_comp, Iso.inv_hom_id]
  have he : F.toFunctor ⋙ U.toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor hretract
  have hfaith : F.toFunctor.Faithful := CategoryTheory.Functor.Faithful.of_comp_eq he
  let A : Cat.of (SingleObj C₂) ⟶ Cat.of (SingleObj PUnit) :=
    I.inv ≫ H.map j ≫ I'.hom
  let B : Cat.of (SingleObj PUnit) ⟶ H.obj (underlying R.monoid) :=
    I'.inv ≫ H.map k
  have hiq : i ≫ q = j ≫ k := quotientCollapse_on_atoms
  have ha : H.map i ≫ H.map q = H.map j ≫ H.map k :=
    (H.map_comp i q).symm.trans ((congrArg H.map hiq).trans (H.map_comp j k))
  have hfactor : F ≫ H.map q = A ≫ B := by
    calc
      F ≫ H.map q = I.inv ≫ (H.map i ≫ H.map q) := Category.assoc _ _ _
      _ = I.inv ≫ (H.map j ≫ H.map k) :=
        congrArg (fun t : H.obj X ⟶ H.obj (underlying R.monoid) => I.inv ≫ t) ha
      _ = A ≫ B := by simp only [A, B, Category.assoc, Iso.hom_inv_id_assoc]
  let o := SingleObj.star C₂
  let generator : o ⟶ o := Multiplicative.ofAdd (1 : ZMod 2)
  let a := asIso generator
  let b := Iso.refl o
  have hab : generator ≠ 𝟙 o := by
    change Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2)
    decide
  refine ⟨F.toFunctor.obj o, F.toFunctor.mapIso a, F.toFunctor.mapIso b, ?_, ?_⟩
  · intro h
    apply hab
    exact F.toFunctor.map_injective (congrArg Iso.hom h)
  · change (F ≫ SSet.hoFunctor.map (underlyingMap quotientCollapse)).toFunctor.mapIso a =
      (F ≫ SSet.hoFunctor.map (underlyingMap quotientCollapse)).toFunctor.mapIso b
    change (F ≫ H.map q).toFunctor.mapIso a = (F ≫ H.map q).toFunctor.mapIso b
    rw [hfactor]
    have h : A.toFunctor.mapIso a = A.toFunctor.mapIso b := by
      apply Iso.ext
      exact @Subsingleton.elim PUnit _ _ _
    exact congrArg B.toFunctor.mapIso h

end CokernelExample

open CokernelExample

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_96871.main := by
  exact ⟨⟨M.monoid, K.monoid, Q.monoid, R.monoid, M.groupInclusion, K.groupInclusion,
    collapse, quotientM, quotientK, quotientCollapse,
    groupInclusion_injective M, groupInclusion_injective K, collapse_restricts,
    collapse_homotopy_equiv, quotientM_isCokernel, quotientK_isCokernel, cokernel_square,
    quotientCollapse_losesLoop⟩, groupReflection_not_surjective⟩
