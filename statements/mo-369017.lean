import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.LinearMap.End

/-!
# About Homotopy Transfer Lemma

Source: https://mathoverflow.net/questions/369017

The complementary degree-zero projections `e` and `1 - e` on the graded module
represent the summands `A` and `M` of their direct sum. Maps are extended by zero
on the other summand. The grading is an internal direct sum indexed by the integers,
with differentials of degree −1 and homotopies of degree +1.

We ask for the perturbation lemma with two homotopies in place of a strict
retraction. A small perturbation uses the inverse `u` of `1 + t * h`
and the formula `dM + f * (u * t) * i`. The output consists of chain maps
and homotopies for both composites. We also ask whether such transfer exists
for every perturbation satisfying even the two separate equations in the post,
in the case where the original retraction identity genuinely fails.
-/

namespace OMA.S_mo_369017

/-- A map extended by zero, with target projection `l` and source projection `r`. -/
def Corner {E : Type*} [Ring E] (l r x : E) : Prop :=
  l * x = x ∧ x * r = x

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The map shifts the internal grading by `k`. -/
def Homogeneous (G : ℤ → Submodule R V) (k : ℤ) (x : Module.End R V) : Prop :=
  ∀ n v, v ∈ G n → x v ∈ G (n + k)

/-- The graded version of a map supported on two summands. -/
def GradedCorner (G : ℤ → Submodule R V) (l r : Module.End R V)
    (k : ℤ) (x : Module.End R V) : Prop :=
  Corner l r x ∧ Homogeneous G k x

/-- The initial complex structures and the two homotopy-inverse maps, together with
the two annihilation identities from the question. -/
structure Initial (G : ℤ → Submodule R V) (e d b i f h p : Module.End R V) : Prop where
  projection : e * e = e
  projection_degree : Homogeneous G 0 e
  d_grade : GradedCorner G e e (-1) d
  b_grade : GradedCorner G (1 - e) (1 - e) (-1) b
  i_grade : GradedCorner G e (1 - e) 0 i
  f_grade : GradedCorner G (1 - e) e 0 f
  h_grade : GradedCorner G e e 1 h
  p_grade : GradedCorner G (1 - e) (1 - e) 1 p
  d_sq : d * d = 0
  b_sq : b * b = 0
  chain_i : d * i = i * b
  chain_f : b * f = f * d
  hom_A : i * f = e - (d * h + h * d)
  hom_M : f * i = (1 - e) - (b * p + p * b)
  h_i : h * i = 0
  f_h : f * h = 0

/-- The transferred complexes and their homotopy equivalence. -/
structure Transfer (G : ℤ → Submodule R V) (e D B I F H P : Module.End R V) : Prop where
  B_grade : GradedCorner G (1 - e) (1 - e) (-1) B
  I_grade : GradedCorner G e (1 - e) 0 I
  F_grade : GradedCorner G (1 - e) e 0 F
  H_grade : GradedCorner G e e 1 H
  P_grade : GradedCorner G (1 - e) (1 - e) 1 P
  B_sq : B * B = 0
  chain_I : D * I = I * B
  chain_F : B * F = F * D
  hom_A : I * F = e - (D * H + H * D)
  hom_M : F * I = (1 - e) - (B * P + P * B)

/-- The explicitly transferred data. The last field records the annihilation identities
when the original homotopy is square-zero. -/
def Formula (G : ℤ → Submodule R V) (e d b i f h p t u : Module.End R V) : Prop :=
  let a := u * t
  let q := (1 - e) - f * i
  let B := b + f * a * i
  let I := i - h * a * i
  let F := f - f * a * h
  let H := h - h * a * h
  let P := q * p * q + f * a * h ^ 3 * a * i
  Transfer G e (d + t) B I F H P ∧ (h * h = 0 → H * I = 0 ∧ F * H = 0)

universe u v

/-- The weak perturbation lemma with its explicit differential and the obstruction to
an unconditional version. -/
theorem main :
    (∀ {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
      (G : ℤ → Submodule R V), DirectSum.IsInternal G →
      ∀ (e d b i f h p t u : Module.End R V), Initial G e d b i f h p →
        GradedCorner G e e (-1) t → (d + t) * (d + t) = 0 →
        u * (1 + t * h) = 1 → (1 + t * h) * u = 1 →
        Formula G e d b i f h p t u) ∧
    ¬ (∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
      (G : ℤ → Submodule R V), DirectSum.IsInternal G →
      ∀ (e d b i f h p t : Module.End R V), Initial G e d b i f h p →
        f * i ≠ 1 - e → GradedCorner G e e (-1) t → d * t + t * d = 0 → t * t = 0 →
        ∃ B I F H P, Transfer G e (d + t) B I F H P) := by
  sorry

end OMA.S_mo_369017
