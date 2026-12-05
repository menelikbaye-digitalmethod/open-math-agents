import OMAStatements.S_mo_453342
import Mathlib
noncomputable section
namespace MO453342
open Set MvPolynomial OMA.S_mo_453342
structure A where
  a : ℂˣ
  b : ℂ
lemma A.ext {x y : A} (ha : x.a=y.a) (hb : x.b=y.b) : x=y := by cases x; cases y; congr
instance : Mul A := ⟨fun x y => ⟨x.a*y.a, x.b + x.a*y.b⟩⟩
instance : One A := ⟨⟨1,0⟩⟩
instance : Inv A := ⟨fun x => ⟨x.a⁻¹,-(↑(x.a⁻¹) : ℂ)*x.b⟩⟩
@[simp] lemma ma (x y : A) : (x*y).a = x.a*y.a := rfl
@[simp] lemma mb (x y : A) : (x*y).b = x.b+(x.a:ℂ)*y.b := rfl
@[simp] lemma ia (x : A) : x⁻¹.a = x.a⁻¹ := rfl
@[simp] lemma ib (x : A) : x⁻¹.b = -(↑x.a⁻¹ : ℂ)*x.b := rfl
@[simp] lemma oa : (1:A).a = 1 := rfl
@[simp] lemma ob : (1:A).b = 0 := rfl
instance : Group A where
  mul_assoc x y z := by apply A.ext <;> simp [mul_assoc] <;> ring
  one_mul x := by apply A.ext <;> simp
  mul_one x := by apply A.ext <;> simp
  inv_mul_cancel x := by apply A.ext <;> simp
abbrev G := A × A
def c (x : G) : Fin 6 → ℂ := ![x.1.a, (↑x.1.a⁻¹ : ℂ), x.1.b, x.2.a, (↑x.2.a⁻¹ : ℂ), x.2.b]
def H : Subgroup G where
  carrier := {x | x.1 = x.2}
  one_mem' := rfl
  mul_mem' := fun h j => congrArg₂ (·*·) h j
  inv_mem' := fun h => congrArg Inv.inv h
lemma inj : Function.Injective c := by
  intro x y h
  exact Prod.ext (A.ext (Units.ext (congrFun h 0)) (congrFun h 2)) (A.ext (Units.ext (congrFun h 3)) (congrFun h 5))
lemma inR (v : Fin 6 → ℂ) (p : v 0*v 1=1) (q : v 3*v 4=1) : v ∈ range c := by
  refine ⟨(⟨⟨v 0,v 1,p,by rwa [mul_comm]⟩,v 2⟩,⟨⟨v 3,v 4,q,by rwa [mul_comm]⟩,v 5⟩), ?_⟩
  funext i; fin_cases i <;> rfl
lemma closedR : ZClosed (range c) := by
  intro v hv
  by_cases p : v 0*v 1=1
  · have q : v 3*v 4 ≠ 1 := fun h => hv (inR v p h)
    exact ⟨X 3 * X 4 - 1, by rintro _ ⟨x,rfl⟩; simp [c], by simpa using sub_ne_zero.mpr q⟩
  · exact ⟨X 0 * X 1 - 1, by rintro _ ⟨x,rfl⟩; simp [c], by simpa using sub_ne_zero.mpr p⟩
lemma closedH : ZClosed (c '' (H : Set G)) := by
  intro v hv
  by_cases h : v ∈ range c
  · obtain ⟨⟨x,y⟩,rfl⟩ := h
    have hn : x ≠ y := fun e => hv ⟨(x,y),e,rfl⟩
    by_cases e : x.a = y.a
    · refine ⟨X 2-X 5, ?_, ?_⟩
      · rintro _ ⟨⟨z,w⟩, (rfl : z = w),rfl⟩; simp [c]
      · simpa [c] using sub_ne_zero.mpr (fun f => hn (A.ext e f))
    · refine ⟨X 0-X 3, ?_, ?_⟩
      · rintro _ ⟨⟨z,w⟩, (rfl : z = w),rfl⟩; simp [c]
      · simpa [c] using sub_ne_zero.mpr (fun f => e (Units.ext f))
  · obtain ⟨p,hp,hv'⟩ := closedR v h
    exact ⟨p, by rintro _ ⟨x,_,rfl⟩; exact hp _ ⟨x,rfl⟩,hv'⟩
lemma closedEu {s : Set (Fin 6 → ℂ)} (h : ZClosed s) : IsClosed s := by
  have eq : s = ⋂ p : {p : MvPolynomial (Fin 6) ℂ // ∀ x ∈ s, eval x p = 0}, {v | eval v p.val = 0} := by
    ext v; simp only [mem_iInter,mem_setOf_eq]; constructor
    · exact fun hv p => p.prop _ hv
    · intro hv; by_contra hn; obtain ⟨p,hp,hq⟩ := h v hn; exact hq (hv ⟨p,hp⟩)
  rw [eq]; exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
lemma conn {s : Set (Fin 6 → ℂ)} (h : IsPreconnected s) : ZConn s := by
  intro u v hu hv
  exact isPreconnected_iff_subset_of_disjoint_closed.mp h u v (closedEu hu) (closedEu hv)
abbrev P := ℂˣ × ℂ
def param (x : P) : A := ⟨x.1,x.2⟩
lemma cont : Continuous (fun x : P × P => c (param x.1,param x.2)) := by
  apply continuous_pi; intro i; fin_cases i <;> dsimp [c,param] <;> fun_prop
lemma connR : ZConn (range c) := by
  apply conn
  convert isPreconnected_range cont using 1
  ext v; constructor
  · rintro ⟨⟨x,y⟩,rfl⟩; exact ⟨((x.a,x.b),(y.a,y.b)),rfl⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,rfl⟩
lemma connH : ZConn (c '' (H : Set G)) := by
  apply conn
  have h := isPreconnected_range (cont.comp (continuous_id.prodMk continuous_id : Continuous (fun x : P => (x,x))))
  convert h using 1
  ext v; constructor
  · rintro ⟨⟨x,y⟩,(rfl : x = y),rfl⟩; exact ⟨(x.a,x.b),rfl⟩
  · rintro ⟨x,rfl⟩; exact ⟨(param x,param x),rfl,rfl⟩
def L (i : Fin 6) : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := X (.inl i)
def RR (i : Fin 6) : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := X (.inr i)
lemma mulreg (i : Fin 6) : ∃ p : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ, ∀ x y, eval (Sum.elim (c x) (c y)) p = c (x*y) i := by
  refine ⟨![L 0*RR 0,RR 1*L 1,L 2+L 0*RR 2,L 3*RR 3,RR 4*L 4,L 5+L 3*RR 5] i,?_⟩
  intro x y; fin_cases i <;> simp [L,RR,c,mul_comm]
lemma invreg (i : Fin 6) : ∃ p : MvPolynomial (Fin 6) ℂ, ∀ x, eval (c x) p = c x⁻¹ i := by
  refine ⟨![X 1,X 0,-X 1*X 2,X 4,X 3,-X 4*X 5] i,?_⟩
  intro x; fin_cases i <;> simp [c]
def t : A := ⟨1,1⟩
def d : A := ⟨-1,0⟩
lemma normH : Subgroup.normalizer (H : Set G) = H := by
  apply le_antisymm _ H.le_normalizer
  rintro ⟨x,y⟩ h
  have eq (z : A) : x*z*x⁻¹ = y*z*y⁻¹ := (Subgroup.mem_normalizer_iff.mp h (z,z)).mp rfl
  have com (z : A) : (y⁻¹*x)*z = z*(y⁻¹*x) := by
    calc _ = y⁻¹*(x*z*x⁻¹)*x := by group
         _ = y⁻¹*(y*z*y⁻¹)*x := by rw [eq]
         _ = _ := by group
  let w := y⁻¹*x
  have ht := congrArg A.b (com t)
  change w.b + (w.a : ℂ)*1 = 1 + 1*w.b at ht
  have ha : w.a = 1 := Units.ext (by change (w.a : ℂ) = 1; linear_combination ht)
  have hd := congrArg A.b (com d)
  change w.b + (w.a : ℂ)*0 = 0 + (-1)*w.b at hd
  have hb : w.b = 0 := by linear_combination hd / 2
  have he : y⁻¹*x = 1 := A.ext ha hb
  exact inv_mul_eq_one.mp he |>.symm
lemma tout : (t,(1 : A)) ∉ H := by intro h; have hb := congrArg A.b (show t = 1 from h); norm_num [t] at hb
end MO453342
open MO453342 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453342.main) := by
  intro all
  obtain ⟨⟨x,y⟩,(rfl : x = y),h⟩ := all ℂ G 6 c inj closedR connR mulreg invreg H (fun e => tout (e ▸ Subgroup.mem_top _)) closedH connH normH
  by_cases e : x = 1
  · subst x; apply tout; apply h; simp; exact H.one_mem
  · apply e; apply h (x,1); change x*x*x⁻¹ = 1*x*(1:A)⁻¹; simp
