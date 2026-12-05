import OMAStatements.S_mo_482500
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# A cyclic reflexive module with a dual that is not finitely generated

The ring consists of pairs of binary sequences that differ at only finitely
many coordinates. It acts on the module of all binary sequences by the first
projection. A linear functional is determined by its value at the constant
sequence one, whose second projection vanishes. The first projection is
therefore finitely supported. Each coordinate is realized by a functional,
so finitely many such supports cannot generate the dual.

Every functional on the dual is an evaluation: its values on the coordinate
functionals recover the evaluating sequence. Multiplication by the coordinate
idempotents proves equality of both components.
-/

private theorem not_finite_of_finite_coordinates
    {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    (coord : ℕ → V →ₗ[R] W)
    (hfinite : ∀ v, {i | coord i v ≠ 0}.Finite)
    (hrealize : ∀ i, ∃ v, coord i v ≠ 0) :
    ¬ Module.Finite R V := by
  classical
  intro h
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp h.fg_top
  have hbad : (⋃ v ∈ s, {i | coord i v ≠ 0}).Finite :=
    hs.biUnion fun v _ => hfinite v
  obtain ⟨i, hi⟩ := hbad.exists_notMem
  have hle : Submodule.span R s ≤ (coord i).ker := by
    apply Submodule.span_le.mpr
    intro v hv
    change coord i v = 0
    by_contra hne
    exact hi (Set.mem_iUnion₂.mpr ⟨v, hv, hne⟩)
  obtain ⟨v, hv⟩ := hrealize i
  apply hv
  exact hle (show v ∈ Submodule.span R s by rw [hspan]; exact Submodule.mem_top)

namespace OMA.P_mo_482500

private abbrev Seq := ℕ → ZMod 2

private def glued : Subring (Seq × Seq) where
  carrier := {p | {i | p.1 i ≠ p.2 i}.Finite}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    apply (ha.union hb).subset
    intro i hi
    change a.1 i ≠ a.2 i ∨ b.1 i ≠ b.2 i
    by_contra! he
    apply hi
    change a.1 i + b.1 i = a.2 i + b.2 i
    rw [he.1, he.2]
  mul_mem' {a b} ha hb := by
    apply (ha.union hb).subset
    intro i hi
    change a.1 i ≠ a.2 i ∨ b.1 i ≠ b.2 i
    by_contra! he
    apply hi
    change a.1 i * b.1 i = a.2 i * b.2 i
    rw [he.1, he.2]
  neg_mem' {a} ha := by
    apply ha.subset
    intro i hi he
    apply hi
    change -a.1 i = -a.2 i
    exact congrArg Neg.neg he

private abbrev A := ↥glued
private abbrev M := Seq

private def first : A →+* M :=
  (RingHom.fst Seq Seq).comp glued.subtype

private instance : Module A M := Module.compHom M first

private def diagonal (v : M) : A := ⟨(v, v), by simp [glued]⟩

private def pulse (i : ℕ) : Seq := fun j => if j = i then 1 else 0

private lemma support_pulse (i : ℕ) : {j | pulse i j ≠ 0}.Finite :=
  (Set.finite_singleton i).subset (by intro j hj; by_contra hj'; exact hj (if_neg hj'))

private def left (i : ℕ) : A := ⟨(pulse i, 0), support_pulse i⟩

private def right (i : ℕ) : A := ⟨(0, pulse i), by
  change {j | (0 : ZMod 2) ≠ pulse i j}.Finite
  simpa only [ne_comm] using support_pulse i⟩

private lemma coordL (i j : ℕ) : (left i).val.1 j = pulse i j := rfl
private lemma coordR (i j : ℕ) : (right i).val.2 j = pulse i j := rfl

private lemma extA {a b : A} (h₁ : ∀ j, a.val.1 j = b.val.1 j)
    (h₂ : ∀ j, a.val.2 j = b.val.2 j) : a = b :=
  Subtype.ext (Prod.ext (funext h₁) (funext h₂))

private lemma smulM (a : A) (m : M) (i : ℕ) : (a • m) i = a.val.1 i * m i := rfl

private abbrev D := Module.Dual A M

private lemma reconstruct (f : D) (v : M) : f v = diagonal v * f 1 := by
  have hv : diagonal v • (1 : M) = v := by ext i; simp [smulM, diagonal]
  simpa only [hv, smul_eq_mul] using f.map_smul (diagonal v) (1 : M)

private lemma right_smul_zero (i : ℕ) (f : D) : right i • f = 0 := by
  apply LinearMap.ext
  intro v
  change right i * f v = 0
  have hv : right i • v = 0 := by ext j; simp [smulM, right]
  simpa only [hv, map_zero, smul_eq_mul] using (f.map_smul (right i) v).symm

private lemma second_zero (f : D) (v : M) (i : ℕ) : (f v).val.2 i = 0 := by
  have h := congrArg (fun g : D => (g v).val.2 i) (right_smul_zero i f)
  change pulse i i * (f v).val.2 i = 0 at h
  simpa [pulse] using h

private def pointFunctional (i : ℕ) : D where
  toFun v := left i * diagonal v
  map_add' v w := by
    apply extA
    · intro j
      change pulse i j * (v j + w j) = pulse i j * v j + pulse i j * w j
      exact mul_add ..
    · intro j
      change 0 * (v j + w j) = 0 * v j + 0 * w j
      simp
  map_smul' a v := by
    apply extA
    · intro j
      change pulse i j * (a • v) j = a.val.1 j * (pulse i j * v j)
      rw [smulM]
      ring
    · intro j
      change 0 * (a • v) j = a.val.2 j * (0 * v j)
      simp

private lemma pointFunctional_one (i : ℕ) : pointFunctional i 1 = left i := by
  change left i * diagonal 1 = left i
  rw [show diagonal 1 = 1 by rfl, mul_one]

private lemma left_smul_coordinates (f : D) (i : ℕ) :
    left i • f = diagonal (fun _ => (f 1).val.1 i) • pointFunctional i := by
  apply LinearMap.ext
  intro v
  change left i * f v = diagonal (fun _ => (f 1).val.1 i) * pointFunctional i v
  rw [reconstruct f v]
  apply extA
  · intro j
    change pulse i j * (v j * (f 1).val.1 j) =
      (f 1).val.1 i * (pulse i j * v j)
    by_cases h : j = i
    · subst j
      simp only [pulse]
      ring
    · simp [pulse, h]
  · intro j
    change 0 * (v j * (f 1).val.2 j) =
      (f 1).val.1 i * (0 * v j)
    simp

private lemma finiteM : Module.Finite A M := by
  let q : A →ₗ[A] M :=
    { toFun := fun a => a.val.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Module.Finite.of_surjective q (fun v => ⟨diagonal v, rfl⟩)

private lemma reflexive : Function.Bijective (Module.Dual.eval A M) := by
  constructor
  · intro v w h
    ext i
    have hi := congrArg (fun F : Module.Dual A D => (F (pointFunctional i)).val.1 i) h
    change pulse i i * v i = pulse i i * w i at hi
    simpa [pulse] using hi
  · intro F
    let v : M := fun i => (F (pointFunctional i)).val.1 i
    refine ⟨v, ?_⟩
    apply LinearMap.ext
    intro f
    rw [Module.Dual.eval_apply, reconstruct f v]
    apply extA
    · intro i
      have h := congrArg (fun x : A => x.val.1 i) (congrArg F (left_smul_coordinates f i))
      rw [F.map_smul, F.map_smul] at h
      change pulse i i * (F f).val.1 i = (f 1).val.1 i * v i at h
      change v i * (f 1).val.1 i = (F f).val.1 i
      simpa [pulse, mul_comm] using h.symm
    · intro i
      have h := congrArg (fun x : A => x.val.2 i) (F.map_smul (right i) f)
      rw [right_smul_zero, map_zero] at h
      change 0 = pulse i i * (F f).val.2 i at h
      change v i * (f 1).val.2 i = (F f).val.2 i
      rw [second_zero f 1 i, mul_zero]
      simpa [pulse] using h

private def coord (i : ℕ) : D →ₗ[A] A where
  toFun f := left i * f 1
  map_add' f g := mul_add ..
  map_smul' a f := by change left i * (a * f 1) = a * (left i * f 1); ring

private lemma finiteCoordinates (f : D) : {i | coord i f ≠ 0}.Finite := by
  have hs : {i | (f 1).val.1 i ≠ (f 1).val.2 i}.Finite := (f 1).property
  apply hs.subset
  intro i hi
  change (f 1).val.1 i ≠ (f 1).val.2 i
  intro he
  apply hi
  apply extA
  · intro j
    change pulse i j * (f 1).val.1 j = 0
    by_cases h : j = i
    · subst j
      rw [he, second_zero f 1 i, mul_zero]
    · simp [pulse, h]
  · intro j
    change 0 * (f 1).val.2 j = 0
    simp

private lemma nonzeroCoordinate (i : ℕ) : ∃ f : D, coord i f ≠ 0 := by
  refine ⟨pointFunctional i, ?_⟩
  intro h
  have hi := congrArg (fun x : A => x.val.1 i) h
  simp [coord, pointFunctional_one, left, pulse] at hi


private theorem counterexample : ¬ (type_of% @OMA.S_mo_482500.main) := by
  intro claim
  exact not_finite_of_finite_coordinates coord finiteCoordinates nonzeroCoordinate
    (claim A M finiteM reflexive)

end OMA.P_mo_482500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482500.main) :=
  OMA.P_mo_482500.counterexample
