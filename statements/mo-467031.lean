import Mathlib

/-!
# On a lemma of projective dimension

Source: https://mathoverflow.net/questions/467031 (Noto_Ootori, 14 March 2024)
Credit: @sobrien032

Question (MathOverflow 467031). Let $R$ be a finite-dimensional algebra, and
$A=R\oplus A_1\oplus A_2\oplus \dotsb$ be an $\mathbb{N}$-graded algebra which is locally
finite (i.e. all $A_i$'s are of finite dimension). Let $\text{GrMod}A$ denote the category of
graded right $A$-modules, and $\underline{\text{Ext}}$ denote the graded Ext functor.
The authors [1] state the following lemma without a proof:

> Lemma 3.2 Let $0\neq M\in\text{GrMod} A$ such that $\text{pd}_A M<\infty$.
> If, for some $n\in\mathbb{N}$, $\underline{\text{Ext}}^i_A(M, A)=0$ for $i\neq n$,
> then $\text{pd}_A M = n$.

`main` states this implication for all the algebras and modules in the question.

* The base is an arbitrary field, and the underlying types share Lean's ambient universe.
  The Lean algebra `B` is the opposite of the question's
  algebra `A`, so a left `B`-module is a right `A`-module. Opposite preserves the grading
  and the dimensions of the pieces. The finite-dimensional degree-zero algebra in the
  question is the opposite of the degree-zero piece of `B`.
* A graded module has integer degrees and is the direct sum of its homogeneous pieces.
  `Components` gives their additive projections. Orthogonality and the finite-sum law
  express the direct sum, and `compatible` is the graded module law. There is no finite
  generation or lower bound on the module degrees.
* Degree `s` maps take degree `j` to degree `j + s`. Graded projective resolutions
  are exact resolutions by projectives with degree-zero maps. A graded projective is
  projective after forgetting the grading, and conversely a lift from an underlying
  projective can be made graded by taking its homogeneous component of degree zero.
  This follows first for shifted free modules and then for their direct summands.
  Taking syzygies of graded free covers therefore computes the same projective dimension
  as for the underlying module. The finite bound and conclusion use Mathlib's
  `projectiveDimension`.
* Graded Ext vanishes in cohomological degree `i` if every homogeneous map in the
  kernel of the Hom differential is a coboundary, for every integer internal degree.
  In degree zero there are no coboundaries. This is computed on any graded projective
  resolution, by the projective resolution comparison theorem. The regular module has
  its algebra grading, with zero pieces in negative degrees.
* The question's attempted proof and bibliographic discussion add no further assertion.
-/

namespace OMA.S_mo_467031

open CategoryTheory

/-- Homogeneous projections of an integer-graded left module over the opposite algebra. -/
structure Components {k B : Type} [Field k] [Ring B] [Algebra k B]
    (g : ℕ → Submodule k B) (V : ModuleCat.{0} B) where
  proj : ℤ → V →+ V
  orthogonal : ∀ i j v, proj i (proj j v) = if i = j then proj j v else 0
  split : ∀ v, ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ i ∈ t, proj i v = v
  compatible : ∀ (i : ℕ) (a : B), a ∈ g i → ∀ (j : ℤ) (v : V),
    proj ((i : ℤ) + j) (a • v) = a • proj j v

/-- The homogeneous projections of the graded regular module. -/
noncomputable def regular {k B : Type} [Field k] [Ring B] [Algebra k B]
    (g : ℕ → Submodule k B) [GradedRing g] (d : ℤ) : B →+ B :=
  if 0 ≤ d then
    (g d.toNat).subtype.toAddMonoidHom.comp
      (((DirectSum.component k ℕ (fun n => ↥(g n)) d.toNat).toAddMonoidHom).comp (DirectSum.decomposeAddEquiv g).toAddMonoidHom)
  else 0

/-- A map of internal degree `s` between modules with homogeneous projections. -/
def OfDegree {B V W : Type} [Ring B] [AddCommGroup V] [AddCommGroup W]
    [Module B V] [Module B W]
    (p : ℤ → V →+ V) (q : ℤ → W →+ W) (s : ℤ) (f : V →ₗ[B] W) : Prop :=
  ∀ j v, f (p j v) = q (j + s) (f v)

/-- Graded projective resolution including its augmentation in degree zero. -/
structure Resolution {k B : Type} [Field k] [Ring B] [Algebra k B]
    (g : ℕ → Submodule k B) (V : ModuleCat.{0} B) (c : Components g V) where
  P : ℕ → ModuleCat.{0} B
  grading : ∀ i, Components g (P i)
  projective : ∀ i, Projective (P i)
  aug : P 0 →ₗ[B] V
  surj : Function.Surjective aug
  aug_degree : OfDegree (grading 0).proj c.proj 0 aug
  d : ∀ i, P (i + 1) →ₗ[B] P i
  degree : ∀ i, OfDegree (grading (i + 1)).proj (grading i).proj 0 (d i)
  exact_aug : Function.Exact (d 0) aug
  exact_d : ∀ i, Function.Exact (d (i + 1)) (d i)

/-- Vanishing of the degree-`s` part of Ext in cohomological degree `i`. -/
def ExtZero {k B : Type} [Field k] [Ring B] [Algebra k B]
    (g : ℕ → Submodule k B) [GradedRing g] {V : ModuleCat.{0} B} {c : Components g V}
    (C : Resolution g V c) (i : ℕ) (s : ℤ) : Prop :=
  ∀ f : C.P i →ₗ[B] B, OfDegree (C.grading i).proj (regular g) s f →
    f.comp (C.d i) = 0 →
    match i with
    | 0 => f = 0
    | j + 1 => ∃ b : C.P j →ₗ[B] B,
        OfDegree (C.grading j).proj (regular g) s b ∧ b.comp (C.d j) = f

theorem main :
    ∀ (k B : Type) [Field k] [Ring B] [Algebra k B]
      (g : ℕ → Submodule k B) [GradedRing g], (∀ j, FiniteDimensional k (g j)) →
      ∀ (V : ModuleCat.{0} B) (c : Components g V) (n : ℕ), Nontrivial V →
        projectiveDimension V < ⊤ →
        (∃ C : Resolution g V c, ∀ i, i ≠ n → ∀ s : ℤ, ExtZero g C i s) →
        projectiveDimension V = n := by
  sorry

end OMA.S_mo_467031
