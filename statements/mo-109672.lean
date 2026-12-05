import Mathlib

/-!
# Question on bigraded modules

Source: https://mathoverflow.net/questions/109672

Formalization of both claims from Knot's MathOverflow question 109672.
We index graded `R`-modules over `ℤ` and bigraded `S`-modules over `ℤ × ℤ`
(with `R` and `S` supported in `ℕ` and `ℕ × ℕ` respectively) so that
arbitrary grading shifts `(-a, -b)`, `(-a)` and slices `M^(n - b)` are
uniformly defined without natural-number subtraction truncation.
-/

open CategoryTheory
open scoped DirectSum

namespace OMA.S_mo_109672

noncomputable section

open Classical

abbrev PolyR (k : Type) [Field k] (r : ℕ) := MvPolynomial (Fin r) k

abbrev PolyS (k : Type) [Field k] (r s : ℕ) := MvPolynomial (Fin r ⊕ Fin s) k

def weightR (r : ℕ) : Fin r → ℤ := fun _ => 1

def gradeRG (k : Type) [Field k] (r : ℕ) : ℤ → Submodule k (PolyR k r) :=
  MvPolynomial.weightedHomogeneousSubmodule k (weightR r)

def weightS {s : ℕ} (r : ℕ) (p : Fin s → ℕ) : Fin r ⊕ Fin s → ℤ × ℤ
  | Sum.inl _ => (1, 0)
  | Sum.inr j => ((p j : ℤ), 1)

def gradeSG (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ) :
    ℤ × ℤ → Submodule k (PolyS k r s) :=
  MvPolynomial.weightedHomogeneousSubmodule k (weightS r p)

instance instGradedRingR (k : Type) [Field k] (r : ℕ) : GradedRing (gradeRG k r) :=
  MvPolynomial.weightedGradedAlgebra k (weightR r)

instance instGradedRingS (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ) :
    GradedRing (gradeSG k r p) :=
  MvPolynomial.weightedGradedAlgebra k (weightS r p)

def embedRS (k : Type) [Field k] (r s : ℕ) : PolyR k r →+* PolyS k r s :=
  (MvPolynomial.rename Sum.inl).toRingHom



structure GradedMod {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) where
  Carrier : Type
  [addCommGroup : AddCommGroup Carrier]
  [module : Module A Carrier]
  grade : ι → AddSubgroup Carrier
  [decomp : DirectSum.Decomposition grade]
  smul_mem : ∀ (d i : ι) (a : A) (m : Carrier),
    a ∈ G d → m ∈ grade i → a • m ∈ grade (d + i)

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) (M : GradedMod G) :
    AddCommGroup M.Carrier := M.addCommGroup

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) (M : GradedMod G) :
    Module A M.Carrier := M.module

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) (M : GradedMod G) :
    DirectSum.Decomposition M.grade := M.decomp

structure GradedHom {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) where
  toLinearMap : M.Carrier →ₗ[A] N.Carrier
  map_grade : ∀ (i : ι) (m : M.Carrier), m ∈ M.grade i → toLinearMap m ∈ N.grade i

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    FunLike (GradedHom M N) M.Carrier N.Carrier where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr 1
    exact LinearMap.coe_injective h



instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    Add (GradedHom M N) where
  add f g := ⟨f.toLinearMap + g.toLinearMap, fun i m hm =>
    (N.grade i).add_mem (f.map_grade i m hm) (g.map_grade i m hm)⟩

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    Zero (GradedHom M N) where
  zero := ⟨0, fun i _ _ => (N.grade i).zero_mem⟩

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    Neg (GradedHom M N) where
  neg f := ⟨-f.toLinearMap, fun i m hm => (N.grade i).neg_mem (f.map_grade i m hm)⟩

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    Sub (GradedHom M N) where
  sub f g := ⟨f.toLinearMap - g.toLinearMap, fun i m hm =>
    (N.grade i).sub_mem (f.map_grade i m hm) (g.map_grade i m hm)⟩

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    SMul ℕ (GradedHom M N) where
  smul n f := ⟨n • f.toLinearMap, fun i m hm => (N.grade i).nsmul_mem (f.map_grade i m hm) n⟩

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    SMul ℤ (GradedHom M N) where
  smul z f := ⟨z • f.toLinearMap, fun i m hm => (N.grade i).zsmul_mem (f.map_grade i m hm) z⟩

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M N : GradedMod G) :
    AddCommGroup (GradedHom M N) :=
  Function.Injective.addCommGroup
    GradedHom.toLinearMap
    (fun f g h => by cases f; cases g; cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) : Category (GradedMod G) where
  Hom M N := GradedHom M N
  id _ := ⟨LinearMap.id, fun _ _ hx => hx⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap, fun i m hm => g.map_grade i _ (f.map_grade i m hm)⟩
  id_comp _ := DFunLike.ext _ _ fun _ => rfl
  comp_id _ := DFunLike.ext _ _ fun _ => rfl
  assoc _ _ _ := DFunLike.ext _ _ fun _ => rfl

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) :
    ConcreteCategory (GradedMod G) GradedHom where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

instance {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) : Preadditive (GradedMod G) where
  homGroup M N := (inferInstance : AddCommGroup (GradedHom M N))
  add_comp P Q R f f' g := by
    have extH : ∀ {a b : GradedHom P R}, a.toLinearMap = b.toLinearMap → a = b := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
    exact extH (LinearMap.ext fun x => map_add g.toLinearMap (f.toLinearMap x) (f'.toLinearMap x))
  comp_add P Q R f g g' := by
    have extH : ∀ {a b : GradedHom P R}, a.toLinearMap = b.toLinearMap → a = b := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
    exact extH (LinearMap.ext fun _ => rfl)

def selfGrade {ι A σ : Type} [AddCommMonoid ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) (d : ι) : AddSubgroup A where
  carrier := G d
  zero_mem' := zero_mem _
  add_mem' := add_mem
  neg_mem' := neg_mem

def GradedMod.self {ι A σ : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) [GradedRing G] : GradedMod G where
  Carrier := A
  grade := selfGrade G
  decomp := {
    decompose' := fun a =>
      DirectSum.toAddMonoid (fun i =>
        (DirectSum.of (fun j => ↥(selfGrade G j)) i).comp
          { toFun := fun c => ⟨c.1, c.2⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl })
        (DirectSum.decompose G a)
    left_inv := fun a => by
      dsimp
      have h1 : ∀ y : ⨁ i, ↥(G i),
          DirectSum.coeAddMonoidHom (selfGrade G)
            (DirectSum.toAddMonoid (fun i =>
              (DirectSum.of (fun j => ↥(selfGrade G j)) i).comp
                { toFun := fun c => ⟨c.1, c.2⟩
                  map_zero' := rfl
                  map_add' := fun _ _ => rfl }) y) = DirectSum.coeAddMonoidHom G y := by
        intro y
        induction y using DirectSum.induction_on with
        | zero => simp
        | of i c => simp
        | add x y hx hy => simp [hx, hy]
      rw [h1]
      exact DirectSum.Decomposition.left_inv a
    right_inv := fun y => by
      dsimp
      induction y using DirectSum.induction_on with
      | zero => simp
      | of i c =>
        have hc : (c : A) ∈ G i := c.2
        have hdec : DirectSum.decompose G (c : A) =
            DirectSum.of (fun j => ↥(G j)) i ⟨c.1, hc⟩ :=
          DirectSum.decompose_coe G ⟨c.1, hc⟩
        simp [hdec]
      | add x y hx hy => simp [hx, hy]
  }
  smul_mem _ _ a m ha hm := by
    change a * m ∈ G _
    exact SetLike.mul_mem_graded ha hm

def GradedMod.twist {ι A σ : Type} [AddCommGroup ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (M : GradedMod G) (d : ι) :
    GradedMod G where
  Carrier := M.Carrier
  grade x := M.grade (x + d)
  decomp := {
    decompose' := fun m =>
      DirectSum.toAddMonoid (fun i =>
        (DirectSum.of (fun x => ↥(M.grade (x + d))) (i - d)).comp
          { toFun := fun c => ⟨c.1, by simp [c.2]⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl })
        (DirectSum.decompose M.grade m)
    left_inv := fun m => by
      dsimp
      have h1 : ∀ y : ⨁ i, ↥(M.grade i),
          DirectSum.coeAddMonoidHom (fun x => M.grade (x + d))
            (DirectSum.toAddMonoid (fun i =>
              (DirectSum.of (fun x => ↥(M.grade (x + d))) (i - d)).comp
                { toFun := fun c => ⟨c.1, by simp [c.2]⟩
                  map_zero' := rfl
                  map_add' := fun _ _ => rfl }) y) =
            DirectSum.coeAddMonoidHom M.grade y := by
        intro y
        induction y using DirectSum.induction_on with
        | zero => simp
        | of i c => simp
        | add x y hx hy => simp [hx, hy]
      rw [h1]
      exact DirectSum.Decomposition.left_inv m
    right_inv := fun y => by
      dsimp
      induction y using DirectSum.induction_on with
      | zero => simp
      | of i c =>
        rw [DirectSum.coeAddMonoidHom_of]
        have hc : (c : M.Carrier) ∈ M.grade (i + d) := c.2
        have hdec : DirectSum.decompose M.grade (c : M.Carrier) =
            DirectSum.of (fun j => ↥(M.grade j)) (i + d) ⟨c.1, hc⟩ :=
          DirectSum.decompose_coe M.grade ⟨c.1, hc⟩
        rw [hdec, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply]
        have hcongr : ∀ (a b : ι) (hab : a = b)
            (x : ↥(M.grade (a + d))) (y : ↥(M.grade (b + d))),
            (x : M.Carrier) = y →
            DirectSum.of (fun z => ↥(M.grade (z + d))) a x =
              DirectSum.of (fun z => ↥(M.grade (z + d))) b y := by
          rintro a b rfl x y h
          congr 1
          exact Subtype.ext h
        exact hcongr (i + d - d) i (add_sub_cancel_right i d) _ c rfl
      | add x y hx hy => simp [hx, hy]
  }
  smul_mem a i r m hr hm := by
    simpa [add_assoc] using M.smul_mem a (i + d) r m hr hm

def dsGrade {ι A σ α : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} (F : α → GradedMod G) (d : ι) :
    AddSubgroup (⨁ i : α, (F i).Carrier) where
  carrier := { x | ∀ i, x i ∈ (F i).grade d }
  zero_mem' i := by simp [(F i).grade d |>.zero_mem]
  add_mem' hx hy i := (F i).grade d |>.add_mem (hx i) (hy i)
  neg_mem' hx i := (F i).grade d |>.neg_mem (hx i)

def dsOfPiece {ι A σ α : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} [DecidableEq α]
    (F : α → GradedMod G) (i : α) (d : ι) :
    ↥((F i).grade d) →+ ↥(dsGrade F d) where
  toFun c := ⟨DirectSum.of (fun j => (F j).Carrier) i c.1, fun j => by
    by_cases hj : j = i
    · subst hj; simp [c.2]
    · rw [DirectSum.of_eq_of_ne _ _ _ hj]; exact ((F j).grade d).zero_mem⟩
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [map_add]

def GradedMod.directSum {ι A σ α : Type} [AddCommMonoid ι] [DecidableEq ι] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ι → σ} [DecidableEq α]
    (F : α → GradedMod G) : GradedMod G where
  Carrier := ⨁ i : α, (F i).Carrier
  grade := dsGrade F
  decomp := {
    decompose' :=
      DirectSum.toAddMonoid fun i =>
        (DirectSum.toAddMonoid fun d =>
          (DirectSum.of (fun d => ↥(dsGrade F d)) d).comp (dsOfPiece F i d)).comp
          { toFun := DirectSum.decompose (F i).grade
            map_zero' := DirectSum.decompose_zero _
            map_add' := DirectSum.decompose_add _ }
    left_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i m =>
        have h1 : ∀ y : ⨁ d, ↥((F i).grade d),
            DirectSum.coeAddMonoidHom (dsGrade F) (DirectSum.toAddMonoid (fun d =>
              (DirectSum.of (fun d => ↥(dsGrade F d)) d).comp (dsOfPiece F i d)) y) =
              DirectSum.of (fun j => (F j).Carrier) i (DirectSum.coeAddMonoidHom (F i).grade y) := by
          intro y
          induction y using DirectSum.induction_on with
          | zero => simp
          | of d c => simp [dsOfPiece]
          | add a b ha hb => simp [ha, hb, map_add]
        simp only [DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply]
        rw [h1]
        congr 1
        exact DirectSum.Decomposition.left_inv m
      | add x y hx hy => simp [map_add, hx, hy]
    right_inv := fun y => by
      induction y using DirectSum.induction_on with
      | zero => simp
      | of d x =>
        rw [DirectSum.coeAddMonoidHom_of]
        have hx : (x : ⨁ i, (F i).Carrier) =
            ∑ i ∈ (x : ⨁ i, (F i).Carrier).support,
              DirectSum.of (fun j => (F j).Carrier) i ((x : ⨁ i, (F i).Carrier) i) :=
          (DirectSum.sum_support_of x.1).symm
        conv_lhs => rw [hx]
        simp only [map_sum, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hterm : ∀ i,
            DirectSum.toAddMonoid (fun d' =>
              (DirectSum.of (fun d => ↥(dsGrade F d)) d').comp (dsOfPiece F i d'))
              (DirectSum.decompose (F i).grade ((x : ⨁ j, (F j).Carrier) i)) =
              DirectSum.of (fun d => ↥(dsGrade F d)) d
                (dsOfPiece F i d ⟨(x : ⨁ j, (F j).Carrier) i, x.2 i⟩) := by
          intro i
          rw [DirectSum.decompose_coe (F i).grade ⟨(x : ⨁ j, (F j).Carrier) i, x.2 i⟩,
            DirectSum.toAddMonoid_of]
          rfl
        simp_rw [hterm]
        rw [← map_sum]
        congr 1
        apply Subtype.ext
        exact (map_sum (AddSubgroup.subtype (dsGrade F d)) _ _).trans hx.symm
      | add a b ha hb => simp [map_add, ha, hb]
  }
  smul_mem a d r x hr hx i := (F i).smul_mem a d r (x i) hr (hx i)

def sliceAddSubgroup {k : Type} [Field k] {r s : ℕ} {p : Fin s → ℕ}
    (M : GradedMod (gradeSG k r p)) (n : ℤ) : AddSubgroup M.Carrier where
  carrier := { m | ∀ u v, v ≠ n → DirectSum.decompose M.grade m (u, v) = 0 }
  zero_mem' u v _ := by simp [DirectSum.decompose_zero]
  add_mem' hx hy u v h := by simp [DirectSum.decompose_add, hx u v h, hy u v h]
  neg_mem' hx u v h := by
    rw [DirectSum.decompose_neg, DFinsupp.coe_neg, Pi.neg_apply, hx u v h, neg_zero]

def SliceCarrier (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (M : GradedMod (gradeSG k r p)) (n : ℤ) : Type :=
  ↥(sliceAddSubgroup M n)

instance {k : Type} [Field k] {r s : ℕ} {p : Fin s → ℕ}
    (M : GradedMod (gradeSG k r p)) (n : ℤ) : AddCommGroup (SliceCarrier k r p M n) :=
  inferInstanceAs (AddCommGroup ↥(sliceAddSubgroup M n))



instance {k : Type} [Field k] {r s : ℕ} {p : Fin s → ℕ}
    (M : GradedMod (gradeSG k r p)) (n : ℤ) : Module (PolyR k r) (SliceCarrier k r p M n) where
  smul a x := ⟨embedRS k r s a • x.1, by
    have hembed : ∀ {d : ℤ} {a : PolyR k r}, a ∈ gradeRG k r d →
          embedRS k r s a ∈ gradeSG k r p (d, 0) := by
        intro d a ha
        unfold gradeSG
        rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
        unfold gradeRG at ha
        rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at ha
        intro m hm
        change MvPolynomial.coeff m (MvPolynomial.rename Sum.inl a) ≠ 0 at hm
        rw [← MvPolynomial.mem_support_iff,
          MvPolynomial.support_rename_of_injective Sum.inl_injective] at hm
        rcases Finset.mem_image.mp hm with ⟨e, he, rfl⟩
        have hwe : Finsupp.weight (weightR r) e = d := ha (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
          (fun _ a b => by simp [add_smul])]
        rw [Finsupp.weight_apply] at hwe
        simp only [weightS, weightR] at hwe ⊢
        ext
        · simpa [Finsupp.sum, Prod.fst_sum] using hwe
        · simp [Finsupp.sum, Prod.snd_sum]
    intro u' v' hv'
    have ha : a = ∑ d ∈ (DirectSum.decompose (gradeRG k r) a).support,
        ((DirectSum.decompose (gradeRG k r) a d : PolyR k r)) :=
      (DirectSum.sum_support_decompose (gradeRG k r) a).symm
    have hm' : x.1 = ∑ uv ∈ (DirectSum.decompose M.grade x.1).support,
        ((DirectSum.decompose M.grade x.1 uv : M.Carrier)) :=
      (DirectSum.sum_support_decompose M.grade x.1).symm
    let eval : (⨁ uv : ℤ × ℤ, ↥(M.grade uv)) →+ ↥(M.grade (u', v')) :=
      { toFun := fun z => z (u', v')
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change eval (DirectSum.decompose M.grade (embedRS k r s a • x.1)) = 0
    conv_lhs => rw [ha, hm']
    simp only [map_sum, Finset.sum_smul, Finset.smul_sum, DirectSum.decompose_sum]
    apply Finset.sum_eq_zero
    intro uv _
    apply Finset.sum_eq_zero
    intro d _
    by_cases hvn : uv.2 = n
    · have hmul : embedRS k r s ↑(DirectSum.decompose (gradeRG k r) a d) •
          (DirectSum.decompose M.grade x.1 uv : M.Carrier) ∈ M.grade (d + uv.1, uv.2) := by
        have h1 := hembed (DirectSum.decompose (gradeRG k r) a d).2
        have h2 := (DirectSum.decompose M.grade x.1 uv).2
        have heq : (d, 0) + uv = (d + uv.1, uv.2) := Prod.ext rfl (zero_add uv.2)
        exact heq ▸ M.smul_mem (d, 0) uv _ _ h1 h2
      rw [DirectSum.decompose_coe M.grade ⟨_, hmul⟩]
      have hne : (u', v') ≠ (d + uv.1, uv.2) := fun heq => hv' ((congrArg Prod.snd heq).trans hvn)
      exact DirectSum.of_eq_of_ne _ _ _ hne
    · have hzero : (DirectSum.decompose M.grade x.1 uv : M.Carrier) = 0 := by
        rw [x.2 uv.1 uv.2 hvn]; rfl
      simp [hzero]⟩
  one_smul x := Subtype.ext (by change embedRS k r s 1 • x.1 = x.1; simp)
  mul_smul a b x := Subtype.ext (by
    change embedRS k r s (a * b) • x.1 = embedRS k r s a • (embedRS k r s b • x.1)
    simp [map_mul, mul_smul])
  smul_zero a := Subtype.ext (by change embedRS k r s a • (0 : M.Carrier) = 0; simp)
  smul_add a x y := Subtype.ext (by
    change embedRS k r s a • (x.1 + y.1) = embedRS k r s a • x.1 + embedRS k r s a • y.1
    simp [smul_add])
  add_smul a b x := Subtype.ext (by
    change embedRS k r s (a + b) • x.1 = embedRS k r s a • x.1 + embedRS k r s b • x.1
    simp [map_add, add_smul])
  zero_smul x := Subtype.ext (by change embedRS k r s 0 • x.1 = 0; simp)

def sliceGrade (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (M : GradedMod (gradeSG k r p)) (n : ℤ) (u : ℤ) : AddSubgroup (SliceCarrier k r p M n) where
  carrier := { x | x.1 ∈ M.grade (u, n) }
  zero_mem' := (M.grade (u, n)).zero_mem
  add_mem' hx hy := (M.grade (u, n)).add_mem hx hy
  neg_mem' hx := (M.grade (u, n)).neg_mem hx

def sliceDecompPiece {k : Type} [Field k] {r s : ℕ} {p : Fin s → ℕ}
    (M : GradedMod (gradeSG k r p)) (n : ℤ) (uv : ℤ × ℤ) :
    ↥(M.grade uv) →+ ⨁ u : ℤ, ↥(sliceGrade k r p M n u) :=
  if h : uv.2 = n then
    (DirectSum.of (fun u => ↥(sliceGrade k r p M n u)) uv.1).comp
      { toFun := fun c => ⟨⟨c.1, fun u v hv => by
          rw [DirectSum.decompose_coe]
          have hne : (u, v) ≠ uv := fun heq => hv ((congrArg Prod.snd heq).trans h)
          simp [DirectSum.of_eq_of_ne _ _ _ hne]⟩,
          by show c.1 ∈ M.grade (uv.1, n); exact h ▸ c.2⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  else 0

def sliceObj (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ)
    (M : GradedMod (gradeSG k r p)) (n : ℤ) : GradedMod (gradeRG k r) where
  Carrier := SliceCarrier k r p M n
  grade := sliceGrade k r p M n
  decomp := {
    decompose' := fun x =>
      DirectSum.toAddMonoid (sliceDecompPiece M n) (DirectSum.decompose M.grade x.1)
    left_inv := fun x => by
      dsimp
      apply Subtype.ext
      let f : SliceCarrier k r p M n →+ M.Carrier :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
      let g : (⨁ uv : ℤ × ℤ, ↥(M.grade uv)) →+ M.Carrier :=
        (f.comp (DirectSum.coeAddMonoidHom (sliceGrade k r p M n))).comp
          (DirectSum.toAddMonoid (sliceDecompPiece M n))
      change g (DirectSum.decompose M.grade x.1) = x.1
      let y := DirectSum.decompose M.grade x.1
      have hy : y = ∑ uv ∈ y.support, DirectSum.of (fun uv => ↥(M.grade uv)) uv (y uv) :=
        (DirectSum.sum_support_of y).symm
      calc g y = ∑ uv ∈ y.support, g (DirectSum.of _ uv (y uv)) := by
            conv_lhs => rw [hy]
            exact map_sum g _ _
        _ = ∑ uv ∈ y.support, (y uv : M.Carrier) := by
            apply Finset.sum_congr rfl
            intro uv huv
            have hvn : uv.2 = n := by
              by_contra hne
              exact (DFinsupp.mem_support_iff.mp huv) (x.2 uv.1 uv.2 hne)
            simp [g, f, sliceDecompPiece, hvn]; rfl
        _ = DirectSum.coeAddMonoidHom M.grade y := by
            conv_rhs => rw [hy]
            simp [map_sum]
        _ = x.1 := DirectSum.Decomposition.left_inv x.1
    right_inv := fun y => by
      dsimp
      induction y using DirectSum.induction_on with
      | zero =>
        change DirectSum.toAddMonoid (sliceDecompPiece M n)
          (DirectSum.decompose M.grade (0 : M.Carrier)) = 0
        simp [DirectSum.decompose_zero]
      | of u c =>
        rw [DirectSum.coeAddMonoidHom_of]
        have hc : (c : SliceCarrier k r p M n).1 ∈ M.grade (u, n) := c.2
        have hdec : DirectSum.decompose M.grade (c : SliceCarrier k r p M n).1 =
            DirectSum.of (fun uv => ↥(M.grade uv)) (u, n) ⟨_, hc⟩ :=
          DirectSum.decompose_coe M.grade ⟨_, hc⟩
        change DirectSum.toAddMonoid (sliceDecompPiece M n)
          (DirectSum.decompose M.grade (c : SliceCarrier k r p M n).1) = _
        rw [hdec, DirectSum.toAddMonoid_of, sliceDecompPiece, dif_pos rfl]
        rfl
      | add x y hx hy =>
        rw [map_add]
        have hsum : ((DirectSum.coeAddMonoidHom (sliceGrade k r p M n) x : SliceCarrier k r p M n) +
            (DirectSum.coeAddMonoidHom (sliceGrade k r p M n) y : SliceCarrier k r p M n)).1 =
            (DirectSum.coeAddMonoidHom (sliceGrade k r p M n) x).1 +
            (DirectSum.coeAddMonoidHom (sliceGrade k r p M n) y).1 := rfl
        change DirectSum.toAddMonoid (sliceDecompPiece M n)
          (DirectSum.decompose M.grade
            (((DirectSum.coeAddMonoidHom (sliceGrade k r p M n) x : SliceCarrier k r p M n) +
              (DirectSum.coeAddMonoidHom (sliceGrade k r p M n) y : SliceCarrier k r p M n)).1)) =
          x + y
        rw [hsum, DirectSum.decompose_add, map_add, hx, hy]
  }
  smul_mem d u a x ha hx := by
    have hembed : ∀ {d : ℤ} {a : PolyR k r}, a ∈ gradeRG k r d →
        embedRS k r s a ∈ gradeSG k r p (d, 0) := by
      intro d a ha
      unfold gradeSG
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      unfold gradeRG at ha
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at ha
      intro m hm
      change MvPolynomial.coeff m (MvPolynomial.rename Sum.inl a) ≠ 0 at hm
      rw [← MvPolynomial.mem_support_iff,
        MvPolynomial.support_rename_of_injective Sum.inl_injective] at hm
      rcases Finset.mem_image.mp hm with ⟨e, he, rfl⟩
      have hwe : Finsupp.weight (weightR r) e = d := ha (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
        (fun _ a b => by simp [add_smul])]
      rw [Finsupp.weight_apply] at hwe
      simp only [weightS, weightR] at hwe ⊢
      ext
      · simpa [Finsupp.sum, Prod.fst_sum] using hwe
      · simp [Finsupp.sum, Prod.snd_sum]
    have ha' := hembed ha
    change embedRS k r s a • x.1 ∈ M.grade (d + u, n)
    have heq : (d, 0) + (u, n) = (d + u, n) := Prod.ext rfl (zero_add n)
    exact heq ▸ M.smul_mem (d, 0) (u, n) _ _ ha' hx

def sliceMap (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ) (n : ℤ)
    {M N : GradedMod (gradeSG k r p)} (φ : M ⟶ N) :
    sliceObj k r p M n ⟶ sliceObj k r p N n :=
  { toLinearMap :=
      { toFun := fun x => ⟨φ.toLinearMap x.1, fun u v hv => by
          have hx : x.1 = ∑ uv ∈ (DirectSum.decompose M.grade x.1).support,
              ((DirectSum.decompose M.grade x.1 uv : M.Carrier)) :=
            (DirectSum.sum_support_decompose M.grade x.1).symm
          let eval : (⨁ uv : ℤ × ℤ, ↥(N.grade uv)) →+ ↥(N.grade (u, v)) :=
            { toFun := fun z => z (u, v)
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          change eval (DirectSum.decompose N.grade (φ.toLinearMap x.1)) = 0
          conv_lhs => rw [hx, map_sum, DirectSum.decompose_sum, map_sum]
          apply Finset.sum_eq_zero
          intro uv huv
          have huvn : uv.2 = n := by
            by_contra hne
            exact (DFinsupp.mem_support_iff.mp huv) (x.2 uv.1 uv.2 hne)
          have hmem : φ.toLinearMap ↑(DirectSum.decompose M.grade x.1 uv) ∈ N.grade uv :=
            φ.map_grade uv _ (DirectSum.decompose M.grade x.1 uv).2
          rw [DirectSum.decompose_coe N.grade ⟨_, hmem⟩]
          have hne : (u, v) ≠ uv := fun heq => hv ((congrArg Prod.snd heq).trans huvn)
          exact DirectSum.of_eq_of_ne _ _ _ hne⟩
        map_add' := fun x y => Subtype.ext (map_add φ.toLinearMap x.1 y.1)
        map_smul' := fun a x => Subtype.ext (by
          change φ.toLinearMap (embedRS k r s a • x.1) =
            embedRS k r s a • φ.toLinearMap x.1
          exact map_smul φ.toLinearMap _ _) }
    map_grade := fun u x hx => φ.map_grade (u, n) x.1 hx }

def sliceFunctor (k : Type) [Field k] (r : ℕ) {s : ℕ} (p : Fin s → ℕ) (n : ℤ) :
    GradedMod (gradeSG k r p) ⥤ GradedMod (gradeRG k r) where
  obj M := sliceObj k r p M n
  map φ := sliceMap k r p n φ
  map_id M := by
    have extH : ∀ {a b : GradedHom (sliceObj k r p M n) (sliceObj k r p M n)},
        a.toLinearMap = b.toLinearMap → a = b := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
    exact extH (LinearMap.ext fun _ => rfl)
  map_comp {M N P} f g := by
    have extH : ∀ {a b : GradedHom (sliceObj k r p M n) (sliceObj k r p P n)},
        a.toLinearMap = b.toLinearMap → a = b := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
    exact extH (LinearMap.ext fun _ => rfl)

/-- Claim 1 and Claim 2 from MathOverflow 109672. -/
theorem main :
    ∀ (k : Type) [Field k] (r s : ℕ) (f : Fin s → PolyR k r),
      (∀ j, f j ≠ 0) →
      let p : Fin s → ℕ := fun j => (f j).totalDegree
      (∀ n : ℤ,
        (sliceFunctor k r p n).Additive ∧
        (∀ {M₁ M₂ M₃ : GradedMod (gradeSG k r p)} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃),
          Function.Exact φ ψ →
            Function.Exact ((sliceFunctor k r p n).map φ) ((sliceFunctor k r p n).map ψ)) ∧
        (∀ {M₁ M₂ : GradedMod (gradeSG k r p)} (φ : M₁ ⟶ M₂),
          (Function.Injective φ → Function.Injective ((sliceFunctor k r p n).map φ)) ∧
          (Function.Surjective φ → Function.Surjective ((sliceFunctor k r p n).map φ)))) ∧
      (∀ a b n : ℤ,
        let SMod : GradedMod (gradeSG k r p) := GradedMod.self (gradeSG k r p)
        let RMod : GradedMod (gradeRG k r) := GradedMod.self (gradeRG k r)
        Nonempty
          ((sliceFunctor k r p n).obj (GradedMod.twist SMod (-a, -b)) ≅
            GradedMod.twist ((sliceFunctor k r p (n - b)).obj SMod) (-a)) ∧
        Nonempty
          (GradedMod.twist ((sliceFunctor k r p (n - b)).obj SMod) (-a) ≅
            GradedMod.directSum (fun c : {c : Fin s → ℕ // ∑ j, (c j : ℤ) = n - b} =>
              GradedMod.twist RMod (- ∑ j, (c.1 j : ℤ) * (p j : ℤ) - a)))) := by
  sorry

end

end OMA.S_mo_109672
