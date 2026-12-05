import OMAStatements.S_mo_315267
open OMA.S_mo_315267 CategoryTheory CategoryTheory.Abelian
open scoped DirectSum

namespace Tri315267

abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 2)

def lower : Subring Mat where
  carrier := {a | a 0 1 = 0}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' := by intro a b ha hb; change a 0 1 + b 0 1 = 0; aesop
  neg_mem' := by intro a ha; change -(a 0 1) = 0; aesop
  mul_mem' := by
    intro a b ha hb
    change a 0 1 = 0 at ha
    change b 0 1 = 0 at hb
    change (a * b) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

abbrev R := lower

def e : R := ⟨!![1,0;0,0], rfl⟩
def f : R := ⟨!![0,0;0,1], rfl⟩
def t : R := ⟨!![0,0;1,0], rfl⟩

lemma ee : e * e = e := by decide
lemma ff : f * f = f := by decide
lemma ef : e * f = 0 := by decide
lemma te : t * e = t := by decide
lemma fn : f ≠ 0 := by decide

lemma fa (r : R) : r * f = f * (r * f) := by
  have hr : r.val 0 1 = 0 := r.property
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change (r.val * f.val) i j = (f.val * (r.val * f.val)) i j
  fin_cases i <;> fin_cases j <;> simp [f, Matrix.mul_apply, Fin.sum_univ_two, hr]

def killed (a : R) (X : ModuleCat R) := ∀ x : X, a • x = 0

lemma localKilled (a : R) (ha : a * a = a) : localizingSerre (killed a) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y b h y
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [← b.map_smul, h, map_zero]
  · intro X Y b hb h x
    apply hb
    rw [b.map_smul, h, map_zero]
  · intro X Y b hb h y
    obtain ⟨x, rfl⟩ := hb y
    rw [← b.map_smul, h, map_zero]
  · intro X Y Z i p _ _ h hi hp y
    have hk : a • y ∈ LinearMap.ker p := by
      change p (a • y) = 0
      rw [p.map_smul, hp]
    rw [← h] at hk
    obtain ⟨x, hx⟩ := hk
    calc
      a • y = (a*a) • y := by rw [ha]
      _ = a • (i x) := by rw [mul_smul, hx]
      _ = 0 := by rw [← i.map_smul, hi, map_zero]
  · intro ι M h x
    change a • (x : ⨁ j, M j) = 0
    apply DirectSum.ext_component (R := R)
    intro j
    rw [map_smul, h j, map_zero]

/-- The principal left ideal Ra when a is idempotent. -/
def ideal (a : R) : Submodule R R where
  carrier := {r | r*a = r}
  zero_mem' := zero_mul _
  add_mem' := by intro x y hx hy; change x*a = x at hx; change y*a = y at hy; exact (add_mul x y a).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by intro c x hx; change x*a = x at hx; change (c*x)*a=c*x; rw [mul_assoc,hx]

def project (a : R) (h : a*a=a) : R →ₗ[R] ideal a :=
  (LinearMap.mulRight R a).codRestrict _ (fun r => by change (r*a)*a=r*a; rw [mul_assoc,h])

lemma orth (a : R) (h : a*a=a) (Y : ModuleCat R) (hy : killed a Y) (n : ℕ) :
    Subsingleton (Ext.{0} (ModuleCat.of R (ideal a)) Y n) := by
  let _ : Module.Projective R (ideal a) := Module.Projective.of_split (ideal a).subtype (project a h)
    (by apply LinearMap.ext; intro x; exact Subtype.ext x.property)
  cases n with
  | succ n =>
    have :=  (IsProjective.iff_projective (R := R) (ideal a)).mp (inferInstance : Module.Projective R (ideal a))
    exact Ext.subsingleton_of_projective _ _ n
  | zero =>
    apply Ext.homEquiv₀.subsingleton_congr.mpr
    apply subsingleton_of_forall_eq (0 : ModuleCat.of R (ideal a) ⟶ Y)
    intro g
    let z : ideal a := ⟨a,h⟩
    have hz : a • z = z := Subtype.ext h
    have hg : g.hom z = 0 := by rw [← hz, g.hom.map_smul, hy]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x.val • z = x := Subtype.ext x.property
    change g.hom x = 0
    rw [← hx, g.hom.map_smul, hg, smul_zero]

def fixed (Y : ModuleCat R) : Submodule R Y where
  carrier := {y | f • y = y}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change f • x = x at hx
    change f • y = y at hy
    exact (smul_add f x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    change f • x = x at hx
    change f • (r • x) = r • x
    calc
      f • (r • x) = f • (r • (f • x)) := by rw [hx]
      _ = (f*(r*f)) • x := by simp only [mul_smul]
      _ = r • x := by rw [← fa, mul_smul, hx]

/-- A left-orthogonal object has zero quotient by the image of f. -/
lemma ekilled (Y : ModuleCat R) (hy : leftOrth (killed f) Y) : killed e Y := by
  let T := fixed Y
  let Z := ModuleCat.of R (Y ⧸ T)
  have hz : killed f Z := by
    intro z
    obtain ⟨x, rfl⟩ := T.mkQ_surjective z
    rw [← T.mkQ.map_smul]
    apply (Submodule.Quotient.mk_eq_zero T).mpr
    change f • (f • x) = f • x
    rw [← mul_smul, ff]
  have : Subsingleton (Ext.{0} Y Z 0) := hy Z hz 0
  have : Subsingleton (Y ⟶ Z) := Ext.homEquiv₀.symm.injective.subsingleton
  have hm : (ModuleCat.ofHom T.mkQ : Y ⟶ Z) = 0 := Subsingleton.elim _ _
  intro y
  have hq : T.mkQ y = 0 := congrArg (fun g : Y ⟶ Z => g.hom y) hm
  have hfy : f • y = y := (Submodule.Quotient.mk_eq_zero T).mp hq
  calc
    e • y = e • (f • y) := by rw [hfy]
    _ = 0 := by rw [← mul_smul, ef, zero_smul]

def embedding : ideal f →ₗ[R] ideal e :=
  ((LinearMap.mulRight R t).comp (ideal f).subtype).codRestrict _
    (fun x => by change (x.val*t)*e=x.val*t; rw [mul_assoc,te])

lemma embed_inj : Function.Injective embedding := by
  intro x y h
  let s : Mat := !![0,1;0,0]
  have ts : t.val * s = f.val := by decide
  have ht : x.val.val * t.val = y.val.val * t.val :=
    congrArg (fun z : ideal e => z.val.val) h
  have hh := congrArg (fun z : Mat => z * s) ht
  change (x.val.val*t.val)*s = (y.val.val*t.val)*s at hh
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ts] at hh
  have hxy : x.val*f = y.val*f := Subtype.ext hh
  apply Subtype.ext
  exact x.property.symm.trans (hxy.trans y.property)

end Tri315267

open Tri315267

theorem OMA.solution : type_of% @OMA.S_mo_315267.main := by
  intro H
  let Q := ModuleCat.of R (ideal f)
  let P := ModuleCat.of R (ideal e)
  have hQ : leftOrth (killed f) Q := fun Y hy n => orth f ff Y hy n
  have hP : leftOrth (leftOrth (killed f)) P := fun Y hy n => orth e ee Y (ekilled Y hy) n
  have hsub := (H R (killed f) (localKilled f ff)).1.2.1
  have hh := hsub Q P embedding embed_inj hP
  have : Subsingleton (Ext.{0} Q Q 0) := hh Q hQ 0
  have : Subsingleton (Q ⟶ Q) := Ext.homEquiv₀.symm.injective.subsingleton
  let z : Q := (⟨f,ff⟩ : ideal f)
  have hz : z = 0 := congrArg (fun g : Q ⟶ Q => g.hom z) (Subsingleton.elim (𝟙 Q) 0)
  exact fn (congrArg (fun x : ideal f => x.val) hz)
