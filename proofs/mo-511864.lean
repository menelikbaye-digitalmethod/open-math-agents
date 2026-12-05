import OMAStatements.S_mo_511864
import Mathlib

namespace Mo511864Counterexample

inductive S5 : Type
  | o | t | e | s | top
  deriving DecidableEq

namespace S5

def add : S5 → S5 → S5
  | o, x => x
  | x, o => x
  | top, _ => top
  | _, top => top
  | t, t => t
  | t, e => e
  | e, t => e
  | e, e => e
  | s, s => s
  | _, _ => top

def mul : S5 → S5 → S5
  | o, _ => o
  | _, o => o
  | top, _ => top
  | _, top => top
  | e, x => x
  | x, e => x
  | t, t => t
  | t, s => s
  | s, t => s
  | s, s => t

instance : CommSemiring S5 where
  add := add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := o
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := @nsmulRec S5 ⟨o⟩ ⟨add⟩
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := e
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  npow := @npowRec S5 ⟨e⟩ ⟨mul⟩
  mul_comm a b := by cases a <;> cases b <;> rfl

inductive B2 : Type
  | b0 | b1 | bs | btop
  deriving DecidableEq

def badd : B2 → B2 → B2
  | .b0, x => x
  | x, .b0 => x
  | .btop, _ => .btop
  | _, .btop => .btop
  | .b1, .b1 => .b1
  | .bs, .bs => .bs
  | _, _ => .btop

def bmul : B2 → B2 → B2
  | .b0, _ => .b0
  | _, .b0 => .b0
  | .btop, _ => .btop
  | _, .btop => .btop
  | .b1, x => x
  | x, .b1 => x
  | .bs, .bs => .b1

def proj : S5 → B2
  | o => .b0
  | t => .b1
  | e => .b1
  | s => .bs
  | top => .btop

lemma proj_add (x y : S5) : proj (x + y) = badd (proj x) (proj y) := by
  cases x <;> cases y <;> rfl

lemma proj_mul (x y : S5) : proj (x * y) = bmul (proj x) (proj y) := by
  cases x <;> cases y <;> rfl

lemma badd_bs (u v : B2) : bmul (badd u v) .bs = badd (bmul u .bs) (bmul v .bs) := by
  cases u <;> cases v <;> rfl

lemma bmul_assoc_bs (u v : B2) : bmul (bmul u v) .bs = bmul u (bmul v .bs) := by
  cases u <;> cases v <;> rfl

lemma bmul_twist (u v : B2) : bmul (bmul u .bs) (bmul v .bs) = bmul u v := by
  cases u <;> cases v <;> rfl

def RSub : Subsemiring (S5 × S5) where
  carrier := {p | proj p.1 = proj p.2}
  mul_mem' {a b} ha hb := by
    show proj (a.1 * b.1) = proj (a.2 * b.2)
    rw [proj_mul, proj_mul, ha, hb]
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    show proj (a.1 + b.1) = proj (a.2 + b.2)
    rw [proj_add, proj_add, ha, hb]
  zero_mem' := rfl

instance : FaithfulSMul RSub (S5 × S5) where
  eq_of_smul_eq_smul {r₁ r₂} h := Subtype.ext <| by
    have h1 : r₁.1 * 1 = r₂.1 * 1 := h (1 : S5 × S5)
    simpa only [mul_one] using h1

def IMod : Submodule RSub (S5 × S5) where
  carrier := {p | bmul (proj p.1) .bs = proj p.2}
  add_mem' {a b} ha hb := by
    show bmul (proj (a.1 + b.1)) .bs = proj (a.2 + b.2)
    rw [proj_add, proj_add, badd_bs, ha, hb]
  zero_mem' := rfl
  smul_mem' r x hx := by
    show bmul (proj (r.1.1 * x.1)) .bs = proj (r.1.2 * x.2)
    rw [proj_mul, proj_mul, bmul_assoc_bs, hx, r.2]

lemma imod_sq_eq_one : IMod * IMod = 1 := by
  apply le_antisymm
  · refine Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mem_one.mpr ⟨⟨a * b, ?_⟩, rfl⟩
    show proj (a.1 * b.1) = proj (a.2 * b.2)
    rw [proj_mul, proj_mul, ← ha, ← hb, bmul_twist]
  · rw [Submodule.one_le]
    have h1 : ((e, s) : S5 × S5) ∈ IMod := rfl
    have h2 : ((s, e) : S5 × S5) ∈ IMod := rfl
    have heq : (1 : S5 × S5) = (e, s) * (e, s) + (s, e) * (s, e) := rfl
    rw [heq]
    exact add_mem (Submodule.mul_mem_mul h1 h1) (Submodule.mul_mem_mul h2 h2)

def toR : Fin 7 → RSub
  | 0 => ⟨(o, o), rfl⟩
  | 1 => ⟨(t, t), rfl⟩
  | 2 => ⟨(t, e), rfl⟩
  | 3 => ⟨(e, t), rfl⟩
  | 4 => ⟨(e, e), rfl⟩
  | 5 => ⟨(s, s), rfl⟩
  | 6 => ⟨(top, top), rfl⟩

def fromRPair : S5 → S5 → Fin 7
  | o, o => 0
  | t, t => 1
  | t, e => 2
  | e, t => 3
  | e, e => 4
  | s, s => 5
  | top, top => 6
  | _, _ => 0

def equivR : Fin 7 ≃ RSub where
  toFun := toR
  invFun x := fromRPair x.1.1 x.1.2
  left_inv i := by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
    | ⟨n + 7, hn⟩ => omega
  right_inv x := by
    rcases x with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> first | exact Subtype.ext rfl | cases h

def toI : Fin 6 → IMod
  | 0 => ⟨(o, o), rfl⟩
  | 1 => ⟨(t, s), rfl⟩
  | 2 => ⟨(e, s), rfl⟩
  | 3 => ⟨(s, t), rfl⟩
  | 4 => ⟨(s, e), rfl⟩
  | 5 => ⟨(top, top), rfl⟩

def fromIPair : S5 → S5 → Fin 6
  | o, o => 0
  | t, s => 1
  | e, s => 2
  | s, t => 3
  | s, e => 4
  | top, top => 5
  | _, _ => 0

def equivI : Fin 6 ≃ IMod where
  toFun := toI
  invFun x := fromIPair x.1.1 x.1.2
  left_inv i := by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
    | ⟨n + 6, hn⟩ => omega
  right_inv x := by
    rcases x with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> first | exact Subtype.ext rfl | cases h

instance : Finite RSub := Finite.of_equiv (Fin 7) equivR

instance : Finite (Ideal RSub) := Finite.of_injective SetLike.coe SetLike.coe_injective

instance : Finite (MaximalSpectrum RSub) :=
  Finite.of_injective MaximalSpectrum.asIdeal fun _ _ ↦ MaximalSpectrum.ext

noncomputable def iUnit : (Submodule RSub (S5 × S5))ˣ :=
  ⟨IMod, IMod, imod_sq_eq_one, imod_sq_eq_one⟩

instance : Module.Invertible RSub IMod :=
  Module.Invertible.left (Submodule.tensorInvEquiv iUnit)

end S5

end Mo511864Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511864.main) := by
  intro hmain
  let R := Mo511864Counterexample.S5.RSub
  have hsub : Subsingleton (CommRing.Pic R) := hmain R inferInstance
  have hu1 : CommRing.Pic.mk R Mo511864Counterexample.S5.IMod = 1 := hsub.elim _ _
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_one_iff.mp hu1
  have hcard : Fintype.card (Fin 6) = Fintype.card (Fin 7) :=
    Fintype.card_congr
      (Mo511864Counterexample.S5.equivI.trans
        (e.toEquiv.trans Mo511864Counterexample.S5.equivR.symm))
  simp at hcard
