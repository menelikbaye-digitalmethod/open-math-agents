import Mathlib

/-!
Source: https://mathoverflow.net/questions/290801

Do the two discrete Lions–Peetre constructions with a bilateral c₀ sum
give the same interpolation space with equivalent norms, a quotient map
by summation and an isomorphic embedding by constant sequences?

We work in the common sum space Z, with continuous injections of the two
Banach spaces. Complex couples can be regarded as real spaces here since
both canonical maps are given by summation and constant sequences. The two
positive weight bases are the exponentials of the parameters. We orient
the integer index so that the first base exceeds one and the second is less
than one. Reversing all indices gives the other orientation. Convergence
along the cofinite filter is the bilateral c₀ condition. A gauge is the
infimum of the positive uniform bounds for the indicated representations.
The two entries of a pair describe the same element for the intersection
and are added for the sum. The last norm uses the individual weighted sum
norms in the target of the constant-sequence embedding.

The question has no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_290801

open Filter Set
open scoped Topology

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]

def boundedWeight (a : ℝ) (f : ℤ → X) (M : ℝ) : Prop :=
  (∀ n, ‖a ^ n • f n‖ ≤ M) ∧ Tendsto (fun n => a ^ n • f n) cofinite (𝓝 0)

def intersectionBound (a b : ℝ) (i : X →L[ℝ] Z) (j : Y →L[ℝ] Z)
    (p : ℤ → X × Y) (M : ℝ) : Prop :=
  (∀ n, i (p n).1 = j (p n).2) ∧ boundedWeight a (fun n => (p n).1) M ∧
    boundedWeight b (fun n => (p n).2) M

def seriesBound (a b : ℝ) (i : X →L[ℝ] Z) (j : Y →L[ℝ] Z) (z : Z) (M : ℝ) : Prop :=
  ∃ p, intersectionBound a b i j p M ∧ HasSum (fun n => i (p n).1) z

def decompositionBound (a b : ℝ) (i : X →L[ℝ] Z) (j : Y →L[ℝ] Z) (z : Z) (M : ℝ) : Prop :=
  ∃ p : ℤ → X × Y, (∀ n, i (p n).1 + j (p n).2 = z) ∧
    boundedWeight a (fun n => (p n).1) M ∧ boundedWeight b (fun n => (p n).2) M

noncomputable def coordinateNorm (a b : ℝ) (i : X →L[ℝ] Z) (j : Y →L[ℝ] Z) (n : ℤ)
    (z : Z) : ℝ :=
  sInf {s | ∃ x y, i x + j y = z ∧ s = ‖a ^ n • x‖ + ‖b ^ n • y‖}

def directSumBound (a b : ℝ) (i : X →L[ℝ] Z) (j : Y →L[ℝ] Z) (v : ℤ → Z) (M : ℝ) : Prop :=
  (∀ n, ∃ x y, i x + j y = v n) ∧
    (∀ n, coordinateNorm a b i j n (v n) ≤ M) ∧
    Tendsto (fun n => coordinateNorm a b i j n (v n)) cofinite (𝓝 0)

def space {T : Type*} (B : T → ℝ → Prop) : Set T := {z | ∃ M > 0, B z M}

noncomputable def gauge {T : Type*} (B : T → ℝ → Prop) (z : T) : ℝ :=
  sInf {M | 0 < M ∧ B z M}

noncomputable def Q (i : X →L[ℝ] Z) (p : ℤ → X × Y) : Z := ∑' n, i (p n).1

def J (z : Z) : ℤ → Z := fun _ => z

theorem main : ∀ [CompleteSpace X] [CompleteSpace Y] (i : X →L[ℝ] Z) (j : Y →L[ℝ] Z),
    Function.Injective i → Function.Injective j → ∀ a b : ℝ, 1 < a → 0 < b → b < 1 →
    let E := intersectionBound a b i j
    let U := seriesBound a b i j
    let V := decompositionBound a b i j
    let F := directSumBound a b i j
    space U = space V ∧
    (∃ C > 0, ∀ z ∈ space U, gauge U z ≤ C * gauge V z ∧ gauge V z ≤ C * gauge U z) ∧
    Q i '' space E = space U ∧
    (∀ p ∈ space E, HasSum (fun n => i (p n).1) (Q i p)) ∧
    (∀ z ∈ space U, gauge U z = sInf {r | ∃ p ∈ space E, Q i p = z ∧ r = gauge E p}) ∧
    (∀ p ∈ space E, ∀ q ∈ space E, ∀ c : ℝ, Q i (c • p + q) = c • Q i p + Q i q) ∧
    MapsTo J (space V) (space F) ∧ Function.Injective (@J Z) ∧
    (∃ C > 0, ∀ z ∈ space V, gauge V z ≤ C * gauge F (J z) ∧
      gauge F (J z) ≤ C * gauge V z) := by
  sorry

end OMA.S_mo_290801

