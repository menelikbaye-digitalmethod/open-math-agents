import OMAStatements.S_oeis_a385355
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Module
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Stable kernel and invertible image of a binary matrix -/
namespace Conjectures.BinaryNullity
open Module LinearMap
noncomputable section

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
abbrev End (n : ℕ) := Module.End F (V n)
abbrev Auto (n : ℕ) := V n ≃ₗ[F] V n
abbrev Nil (n : ℕ) := {a : End n // IsNilpotent a}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F

def stableKer {n : ℕ} (f : End n) := LinearMap.ker (f^n)
def stableIm {n : ℕ} (f : End n) := LinearMap.range (f^n)

theorem dim_space (n : ℕ) : finrank F (V n)=n := by simp [Module.finrank_fintype_fun_eq_card]

theorem ker_bound {n : ℕ} (f : End n) (m : ℕ) : ker (f^m) ≤ stableKer f := by
  simpa only [stableKer,dim_space] using Module.End.ker_pow_le_ker_pow_finrank f m

theorem stable_dimensions {n : ℕ} (f : End n) :
    finrank F (stableIm f)+finrank F (stableKer f)=n := by
  exact ((f^n).finrank_range_add_finrank_ker).trans (dim_space n)

theorem stable_compl {n : ℕ} (f : End n) : IsCompl (stableKer f) (stableIm f) := by
  apply (Submodule.isCompl_iff_disjoint _ _ (by rw [dim_space,add_comm,stable_dimensions])).mpr
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y,rfl⟩
  change (f^n) ((f^n) y)=0 at hx
  have hy : y∈ker (f^(n+n)) := by rw [mem_ker,pow_add,Module.End.mul_apply];exact hx
  exact ker_bound f _ hy

theorem ker_maps {n : ℕ} (f : End n) : ∀ x∈stableKer f, f x∈stableKer f := by
  intro x hx
  change (f^n) x=0 at hx
  change (f^n) (f x)=0
  rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hx,map_zero]

theorem image_maps {n : ℕ} (f : End n) : ∀ x∈stableIm f, f x∈stableIm f := by
  rintro _ ⟨y,rfl⟩
  refine ⟨f y,?_⟩
  rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply]

def onKer {n : ℕ} (f : End n) : Module.End F (stableKer f) := f.restrict (ker_maps f)

def onIm {n : ℕ} (f : End n) : Module.End F (stableIm f) := f.restrict (image_maps f)

theorem onKer_pow {n : ℕ} (f : End n) (m : ℕ) (x : stableKer f) :
    (((onKer f)^m) x : V n)=(f^m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ' f,Module.End.mul_apply,Module.End.mul_apply]
    exact congrArg f ih

theorem onKer_nil {n : ℕ} (f : End n) : IsNilpotent (onKer f) := by
  refine ⟨n,LinearMap.ext fun x => Subtype.ext ?_⟩
  exact (onKer_pow f n x).trans x.property

theorem onIm_bijective {n : ℕ} (f : End n) : Function.Bijective (onIm f) := by
  have inj : Function.Injective (onIm f) := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hfx : f (x:V n)=0 := congrArg Subtype.val (show onIm f x=0 from hx)
    have hk := ker_bound f 1 (x:=(x:V n)) (by simpa only [pow_one,mem_ker] using hfx)
    exact Subtype.ext ((Submodule.disjoint_def.mp (stable_compl f).disjoint) _ hk x.property)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩

def imAuto {n : ℕ} (f : End n) : stableIm f ≃ₗ[F] stableIm f :=
  LinearEquiv.ofBijective (onIm f) (onIm_bijective f)

theorem nil_at_dimension {k : ℕ} (a : Nil k) {n : ℕ} (hk : k≤n) : a.val^n=0 := by
  obtain ⟨m,hm⟩ := a.property
  apply LinearMap.ext
  intro x
  have h : x∈ker (a.val^m) := by rw [hm];simp
  have h0 : (a.val^k) x=0 := ker_bound a.val m h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm,pow_add,Module.End.mul_apply,h0,map_zero,LinearMap.zero_apply]

end
end Conjectures.BinaryNullity

/-! # Choosing bases in the two stable subspaces -/
namespace Conjectures.BinaryNullity
open Module LinearMap
noncomputable section

abbrev Chart (k l : ℕ) := (V k × V l) ≃ₗ[F] V (k+l)
abbrev Bases (k l : ℕ) (f : End (k+l)) :=
  (V k ≃ₗ[F] stableKer f) × (V l ≃ₗ[F] stableIm f)

def chart {k l : ℕ} {f : End (k+l)} (b : Bases k l f) : Chart k l :=
  (b.1.prodCongr b.2).trans ((stableKer f).prodEquivOfIsCompl _ (stable_compl f))

theorem chart_apply {k l : ℕ} {f : End (k+l)} (b : Bases k l f) (x : V k) (y : V l) :
    chart b (x,y)=(b.1 x:V (k+l))+(b.2 y:V (k+l)) := rfl

def nilCoordinates {k l : ℕ} {f : End (k+l)} (b : Bases k l f) : Nil k :=
  ⟨b.1.symm.conjAlgEquiv F (onKer f), by
    obtain ⟨m,hm⟩ := onKer_nil f
    exact ⟨m,by rw [← map_pow,hm,map_zero]⟩⟩

def unitCoordinates {k l : ℕ} {f : End (k+l)} (b : Bases k l f) : Auto l :=
  (b.2.trans (imAuto f)).trans b.2.symm

theorem chart_action {k l : ℕ} {f : End (k+l)} (b : Bases k l f) (x : V k) (y : V l) :
    f (chart b (x,y))=chart b ((nilCoordinates b).val x,unitCoordinates b y) := by
  rw [chart_apply,map_add,chart_apply]
  congr 1
  · change f (b.1 x)=(b.1 (b.1.symm ((onKer f) (b.1 x))) : V (k+l))
    rw [b.1.apply_symm_apply]
    rfl
  · change f (b.2 y)=(b.2 (b.2.symm (imAuto f (b.2 y))) : V (k+l))
    rw [b.2.apply_symm_apply]
    rfl

def realize {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) : End (k+l) :=
  e.conj ((a.val).prodMap b.toLinearMap)

theorem realize_apply {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    realize e a b (e (x,y))=e (a.val x,b y) := by
  simp [realize,LinearEquiv.conj_apply_apply]

theorem realize_pow {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (m : ℕ) (x : V k) (y : V l) :
    (realize e a b ^ m) (e (x,y))=e ((a.val^m) x,(b^m) y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih,realize_apply,pow_succ',pow_succ']
    rfl

theorem reconstruct {k l : ℕ} {f : End (k+l)} (b : Bases k l f) :
    realize (chart b) (nilCoordinates b) (unitCoordinates b)=f := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (chart b).surjective z
  exact (realize_apply _ _ _ x y).trans (chart_action b x y).symm

private theorem stable_power {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    (realize e a b^(k+l)) (e (x,y))=e (0,(b^(k+l)) y) := by
  rw [realize_pow,nil_at_dimension a (Nat.le_add_right k l),LinearMap.zero_apply]

theorem kernel_coordinates {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    e (x,y) ∈ stableKer (realize e a b) ↔ y=0 := by
  change (realize e a b^(k+l)) (e (x,y))=0 ↔ _
  rw [stable_power]
  simp

theorem image_coordinates {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    e (x,y) ∈ stableIm (realize e a b) ↔ x=0 := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective z
    rw [stable_power] at h
    exact (congrArg Prod.fst (e.injective h)).symm
  · rintro rfl
    exact ⟨e (0,(b^(k+l)).symm y),by rw [stable_power,LinearEquiv.apply_symm_apply]⟩

end
end Conjectures.BinaryNullity

/-! # A bijection for counting endomorphisms with a fixed stable nullity -/
namespace Conjectures.BinaryNullity
open Module LinearMap
noncomputable section

def kernelBasis {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) :
    V k ≃ₗ[F] stableKer (realize e a b) :=
  let g := (e.toLinearMap.comp (LinearMap.inl F (V k) (V l))).codRestrict
    (stableKer (realize e a b)) (fun x => (kernel_coordinates _ _ _ x 0).mpr rfl)
  LinearEquiv.ofBijective g ⟨by
    intro x y h
    exact congrArg Prod.fst (e.injective (congrArg Subtype.val h)),by
    rintro ⟨z,hz⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    obtain rfl := (kernel_coordinates _ _ _ _ _).mp hz
    exact ⟨x,Subtype.ext rfl⟩⟩

def imageBasis {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) :
    V l ≃ₗ[F] stableIm (realize e a b) :=
  let g := (e.toLinearMap.comp (LinearMap.inr F (V k) (V l))).codRestrict
    (stableIm (realize e a b)) (fun y => (image_coordinates _ _ _ 0 y).mpr rfl)
  LinearEquiv.ofBijective g ⟨by
    intro x y h
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val h)),by
    rintro ⟨z,hz⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    obtain rfl := (image_coordinates _ _ _ _ _).mp hz
    exact ⟨y,Subtype.ext rfl⟩⟩

def recover {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) : Bases k l (realize e a b) :=
  (kernelBasis e a b,imageBasis e a b)

theorem chart_recover {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) :
    chart (recover e a b)=e := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨x,y⟩ := z
  change e (x,0)+e (0,y)=e (x,y)
  rw [← map_add]
  simp

theorem chart_injective {k l : ℕ} (f : End (k+l)) : Function.Injective (chart (f:=f) (k:=k) (l:=l)) := by
  intro c d h
  apply Prod.ext
  · apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    have e := congrArg (fun e : Chart k l => e (x,0)) h
    simpa [chart_apply] using e
  · apply LinearEquiv.ext
    intro y
    apply Subtype.ext
    have e := congrArg (fun e : Chart k l => e (0,y)) h
    simpa [chart_apply] using e

theorem realize_unique {k l : ℕ} (e : Chart k l) {a a' : Nil k} {b b' : Auto l}
    (h : realize e a b=realize e a' b') : a=a' ∧ b=b' := by
  have eq (x : V k) (y : V l) : (a.val x,b y)=(a'.val x,b' y) := by
    apply e.injective
    rw [← realize_apply,← realize_apply,h]
  constructor
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact congrArg Prod.fst (eq x 0)
  · apply LinearEquiv.ext
    intro y
    exact congrArg Prod.snd (eq 0 y)

def frameEquiv (k l : ℕ) : (Σ f : End (k+l), Bases k l f) ≃ Chart k l × Nil k × Auto l :=
  Equiv.ofBijective (fun z => (chart z.2,nilCoordinates z.2,unitCoordinates z.2)) ⟨by
    rintro ⟨f,c⟩ ⟨g,d⟩ h
    obtain ⟨ec,ea,eb⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have fg : f=g := by
      rw [← reconstruct c,← reconstruct d,ec,ea,eb]
    subst g
    have baseEq : c=d := chart_injective f ec
    subst d
    rfl,by
    rintro ⟨e,a,b⟩
    let c := recover e a b
    have ec : chart c=e := chart_recover _ _ _
    have hw := reconstruct c
    rw [ec] at hw
    have h := realize_unique e hw
    exact ⟨⟨_,c⟩,Prod.ext ec (Prod.ext h.1 h.2)⟩⟩

end
end Conjectures.BinaryNullity

/-! # Counting adapted frames gives all stable-nullity counts at once -/
namespace Conjectures.BinaryNullity
open Finset Module LinearMap
noncomputable section

local instance finiteMap {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Finite X] [Finite Y] : Finite (X →ₗ[F] Y) :=
  Finite.of_injective (fun f : X →ₗ[F] Y => (f : X → Y)) DFunLike.coe_injective

local instance finiteEquiv {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Finite X] [Finite Y] : Finite (X ≃ₗ[F] Y) :=
  Finite.of_injective (fun e : X ≃ₗ[F] Y => (e : X → Y)) DFunLike.coe_injective

def gl (n : ℕ) := Nat.card (Auto n)
def nilCount (n : ℕ) := Nat.card (Nil n)
def count (n k : ℕ) := Nat.card {f : End n // finrank F (stableKer f)=k}

theorem gl_pos (n : ℕ) : 0<gl n := Nat.card_pos

def domainSwitch {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] (e : X ≃ₗ[F] Y) : (X ≃ₗ[F] Z) ≃ (Y ≃ₗ[F] Z) where
  toFun a := e.symm.trans a
  invFun b := e.trans b
  left_inv a := LinearEquiv.ext fun _ => by simp
  right_inv b := LinearEquiv.ext fun _ => by simp

def codomainSwitch {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] (e : Y ≃ₗ[F] Z) : (X ≃ₗ[F] Y) ≃ (X ≃ₗ[F] Z) where
  toFun a := a.trans e
  invFun b := b.trans e.symm
  left_inv a := LinearEquiv.ext fun _ => by simp
  right_inv b := LinearEquiv.ext fun _ => by simp

theorem bases_count (k l : ℕ) (f : End (k+l)) : Nat.card (Bases k l f) =
    if finrank F (stableKer f)=k then gl k*gl l else 0 := by
  classical
  by_cases e : finrank F (stableKer f)=k
  · rw [if_pos e,Nat.card_prod]
    have ed := stable_dimensions f
    have ku : finrank F (V k)=finrank F (stableKer f) := (dim_space k).trans e.symm
    have iv : finrank F (V l)=finrank F (stableIm f) := by rw [dim_space];omega
    rw [Nat.card_congr (codomainSwitch (X:=V k) (LinearEquiv.ofFinrankEq _ _ ku).symm),
      Nat.card_congr (codomainSwitch (X:=V l) (LinearEquiv.ofFinrankEq _ _ iv).symm)]
    rfl
  · rw [if_neg e]
    letI : IsEmpty (Bases k l f) := ⟨fun b => e ((b.1.finrank_eq.symm).trans (dim_space k))⟩
    exact Nat.card_of_isEmpty

theorem chart_count (k l : ℕ) : Nat.card (Chart k l)=gl (k+l) := by
  have e : finrank F (V k × V l)=finrank F (V (k+l)) := by rw [Module.finrank_prod];simp only [dim_space]
  exact Nat.card_congr (domainSwitch (Z:=V (k+l)) (LinearEquiv.ofFinrankEq _ _ e))

theorem count_sum (n k : ℕ) [Fintype (End n)] :
    count n k = ∑ f : End n, if finrank F (stableKer f)=k then 1 else 0 := by
  classical
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem exact_count (k l : ℕ) : count (k+l) k*gl k=gl (k+l)*nilCount k := by
  classical
  letI := Fintype.ofFinite (End (k+l))
  have h := Nat.card_congr (frameEquiv k l)
  rw [Nat.card_sigma,Nat.card_prod,Nat.card_prod,chart_count] at h
  simp_rw [bases_count] at h
  change (∑ f : End (k+l), if finrank F (stableKer f)=k then gl k*gl l else 0)=
    gl (k+l)*(nilCount k*gl l) at h
  apply Nat.eq_of_mul_eq_mul_right (gl_pos l)
  rw [Nat.mul_assoc,Nat.mul_assoc,count_sum,Finset.sum_mul]
  simpa only [ite_mul,one_mul,zero_mul] using h

theorem matrix_count (n : ℕ) : Nat.card (End n)=2^(n*n) := by
  have e : Mat n ≃ End n := Matrix.toLinAlgEquiv'.toEquiv
  rw [← Nat.card_congr e]
  simp [Mat,Matrix,Nat.card_fun,ZMod.card,pow_mul]

theorem sum_counts (n : ℕ) : ∑ k∈range (n+1),count n k=2^(n*n) := by
  classical
  letI := Fintype.ofFinite (End n)
  simp_rw [count_sum]
  rw [sum_comm]
  have each (f : End n) : (∑ k∈range (n+1), if finrank F (stableKer f)=k then 1 else 0)=1 := by
    have le := (Submodule.finrank_le (stableKer f)).trans_eq (dim_space n)
    simp [mem_range.mpr (Nat.lt_succ_of_le le)]
  simp_rw [each]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id,Nat.card_eq_fintype_card] using matrix_count n

end
end Conjectures.BinaryNullity

/-! # The exact invertible proportion over the field with two elements -/
namespace Conjectures.BinaryNullity
open Finset Matrix
noncomputable section

def mass (n : ℕ) : ℝ := gl n/(2:ℝ)^(n*n)

def factor (j : ℕ) : ℝ := 1-1/(2:ℝ)^(j+1)

theorem mass_pos (n : ℕ) : 0<mass n := div_pos (by exact_mod_cast gl_pos n) (by positivity)

theorem gl_formula (n : ℕ) : gl n = ∏ i : Fin n, ((2:ℕ)^n-2^i.val) := by
  have e : Matrix.GeneralLinearGroup (Fin n) F ≃ Auto n :=
    Matrix.GeneralLinearGroup.toLin.toEquiv.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F (V n)).toEquiv
  rw [gl,← Nat.card_congr e,Matrix.card_GL_field,ZMod.card]

private theorem term_eq (n : ℕ) (i : Fin n) :
    (((2:ℕ)^n-2^i.val : ℕ):ℝ)/2^n = factor i.rev.val := by
  have h : (2:ℕ)^i.val ≤ 2^n := Nat.pow_le_pow_right (by decide) i.isLt.le
  rw [Nat.cast_sub h]
  push_cast
  have ei : i.val+(i.rev.val+1)=n := by simp [Fin.rev];omega
  have ep : (2:ℝ)^i.val * 2^(i.rev.val+1)=2^n := by rw [← pow_add,ei]
  unfold factor
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*2^(i.rev.val+1)) ep]

theorem mass_product (n : ℕ) : mass n=∏ j∈range n,factor j := by
  have den : (∏ _ : Fin n,(2:ℝ)^n)=2^(n*n) := by simp [pow_mul]
  rw [mass,gl_formula,Nat.cast_prod,← den,← prod_div_distrib]
  simp_rw [term_eq]
  calc
    _ = ∏ i : Fin n,factor i.val := Equiv.prod_comp Fin.revPerm (fun i : Fin n => factor i.val)
    _ = _ := Fin.prod_univ_eq_prod_range _ _

theorem mass_zero : mass 0=1 := by simp [mass_product]

theorem mass_next (n : ℕ) : mass (n+1)=mass n*(1-1/(2:ℝ)^(n+1)) := by
  simp only [mass_product,prod_range_succ,factor]

export OMA.S_oeis_a385355 (qfactorial ratio)

theorem qfactorial_pos (k : ℕ) : 0<qfactorial k := by
  apply prod_pos
  intro j _
  have hj : 1<(2:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  omega

theorem ratio_balances (k : ℕ) : ratio k * (2:ℝ)^k * mass k=1 := by
  induction k with
  | zero => simp [ratio,qfactorial,mass_zero]
  | succ k ih =>
    have hg : qfactorial (k+1)=qfactorial k*(2^(k+1)-1) := prod_range_succ _ _
    have hchoose : (k+1).choose 2=k.choose 2+k := by rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
    have hpow : 1<(2:ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
    have hQ : (qfactorial k:ℝ)≠0 := by exact_mod_cast (qfactorial_pos k).ne'
    have hc : ((2:ℝ)^(k+1)-1)≠0 := by exact_mod_cast (show (2:ℤ)^(k+1)-1≠0 by exact sub_ne_zero.mpr (by exact_mod_cast hpow.ne'))
    rw [ratio,hg,hchoose,pow_add,mass_next]
    push_cast [Nat.cast_sub hpow.le]
    unfold ratio at ih
    field_simp at ih ⊢
    exact ih

end
end Conjectures.BinaryNullity

/-! # Finite law of the stable nullity -/
namespace Conjectures.BinaryNullity
open Finset Module
noncomputable section

def coefficient (k : ℕ) : ℝ := nilCount k/(gl k:ℝ)

theorem scaled_count (n k : ℕ) (hk : k≤n) : (count n k:ℝ)=(gl n:ℝ)*coefficient k := by
  unfold coefficient
  have hg : (gl k:ℝ)≠0 := by exact_mod_cast (gl_pos k).ne'
  have h := exact_count k (n-k)
  rw [Nat.add_sub_of_le hk] at h
  field_simp
  exact_mod_cast h

theorem sum_coefficients (n : ℕ) : (∑ k∈range (n+1),coefficient k)=(mass n)⁻¹ := by
  have h : (∑ k∈range (n+1),(count n k:ℝ))=(2:ℝ)^(n*n) := by exact_mod_cast sum_counts n
  rw [sum_congr rfl (fun k hk => scaled_count n k (by have := mem_range.mp hk;omega)),
    ← mul_sum] at h
  have hg : (gl n:ℝ)≠0 := by exact_mod_cast (gl_pos n).ne'
  rw [mass,inv_div]
  apply (eq_div_iff hg).mpr
  rwa [mul_comm]

theorem coefficient_balances (k : ℕ) : coefficient k*(2:ℝ)^k*mass k=1 := by
  cases k with
  | zero => simpa [mass_zero] using sum_coefficients 0
  | succ k =>
    have h := sum_coefficients (k+1)
    rw [sum_range_succ,sum_coefficients] at h
    have hm := (mass_pos k).ne'
    have hs := (mass_pos (k+1)).ne'
    have e : coefficient (k+1)=(mass (k+1))⁻¹-(mass k)⁻¹ := by linarith
    rw [e,sub_mul,sub_mul]
    have f : (mass (k+1))⁻¹*2^(k+1)*mass (k+1)=(2:ℝ)^(k+1) := by field_simp
    rw [f,mass_next]
    field_simp <;> ring

theorem coefficient_eq (k : ℕ) : coefficient k=ratio k := by
  have h := (coefficient_balances k).trans (ratio_balances k).symm
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^k≠0)
    (mul_right_cancel₀ (mass_pos k).ne' h)

export OMA.S_oeis_a385355 (probability)

theorem probability_law (n k : ℕ) (hk : k≤n) : probability n k=ratio k*mass n := by
  let e : Mat n ≃ₐ[F] End n := Matrix.toLinAlgEquiv'
  have h (A : Mat n) : Matrix.toLin' (A^n)=(e A)^n := map_pow e A n
  have c := Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (p:=fun A =>
      Module.finrank F (LinearMap.ker (Matrix.toLin' (A^n)))=k)
    (q:=fun f => Module.finrank F (stableKer f)=k) (fun A => by rw [stableKer,h];rfl))
  unfold probability
  change _=ratio k*((gl n:ℝ)/2^(n*n))
  rw [c,← count,scaled_count n k hk,coefficient_eq]
  ring

end
end Conjectures.BinaryNullity

/-! # A385355. Limiting stable nullity of a uniform binary matrix

The finite formula puts the k-dependent coefficient outside the product.
At k=4, the literal product proposed in OEIS exceeds the true limit.
-/
namespace Conjectures.BinaryNullity
open Finset Filter
open scoped Topology
noncomputable section

export OMA.S_oeis_a385355 (productLimit)

theorem product_tendsto (c : ℝ) :
    Tendsto (fun n => ∏ j∈range n,(1-c/(2:ℝ)^(j+1))) atTop (𝓝 (productLimit c)) := by
  have h : Summable (fun j : ℕ => (-c/2)*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have e (j : ℕ) : 1+(-c/2)*(1/2:ℝ)^j=1-c/2^(j+1) := by
    rw [div_pow,pow_succ,one_pow];field_simp;ring
  have prod := Real.multipliable_one_add_of_summable h
  simp_rw [e] at prod
  exact prod.hasProd.tendsto_prod_nat

theorem mass_tendsto : Tendsto mass atTop (𝓝 (productLimit 1)) := by
  simpa only [funext mass_product,factor] using product_tendsto 1

theorem probability_limit (k : ℕ) :
    Tendsto (fun n => probability n k) atTop (𝓝 (ratio k * productLimit 1)) := by
  apply (mass_tendsto.const_mul (ratio k)).congr'
  filter_upwards [eventually_ge_atTop k] with n hn using (probability_law n k hn).symm

theorem mass_le_one (n : ℕ) : mass n ≤ 1 := by
  induction n with
  | zero => rw [mass_zero]
  | succ n ih =>
    rw [mass_next]
    calc
      _ ≤ mass n*1 := mul_le_mul_of_nonneg_left (by linarith [show (0:ℝ)≤1/2^(n+1) by positivity]) (mass_pos n).le
      _ ≤ 1 := by simpa using ih

theorem ratio_four : ratio 4=64/315 := by norm_num [ratio,qfactorial,prod_range_succ,Nat.choose]

private theorem lower_partial {c : ℝ} (hc : 0≤c) (hc' : c≤1) (n : ℕ) :
    1-c+c/(2:ℝ)^n ≤ ∏ j∈range n,(1-c/(2:ℝ)^(j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have x : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have x' : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
    have hpos : 0≤1-c/(2:ℝ)^(n+1) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hc'.trans x'))
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hpos)
    rw [pow_succ]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr x)]

theorem literal_fails : ¬ Tendsto (fun n => probability n 4) atTop (𝓝 (productLimit (ratio 4))) := by
  intro h
  have e := tendsto_nhds_unique (probability_limit 4) h
  have upper := le_of_tendsto' mass_tendsto mass_le_one
  have lower : 1-ratio 4 ≤ productLimit (ratio 4) := by
    apply ge_of_tendsto' (product_tendsto (ratio 4))
    intro n
    have h₁ : 0≤ratio 4 := by rw [ratio_four];norm_num
    have h₂ : ratio 4≤1 := by rw [ratio_four];norm_num
    exact (le_add_of_nonneg_right (div_nonneg h₁ (by positivity))).trans (lower_partial h₁ h₂ n)
  rw [ratio_four] at e lower
  linarith

theorem main :
    (∀ n k : ℕ, k≤n → probability n k=ratio k*(∏ j∈range n,(1-1/(2:ℝ)^(j+1)))) ∧
    (∀ k : ℕ, Tendsto (fun n => probability n k) atTop (𝓝 (ratio k*productLimit 1))) ∧
    ¬ Tendsto (fun n => probability n 4) atTop (𝓝 (productLimit (ratio 4))) :=
  ⟨fun n k hk => (probability_law n k hk).trans (by rw [mass_product];rfl),probability_limit,literal_fails⟩

end
end Conjectures.BinaryNullity

theorem OMA.solution : type_of% @OMA.S_oeis_a385355.main := Conjectures.BinaryNullity.main
