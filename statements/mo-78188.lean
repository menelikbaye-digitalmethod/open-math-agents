import Mathlib

/-!
# Singularity of non-Hurwitz products of Givens rotations

Source: https://mathoverflow.net/questions/78188
Credit: @jaredwilder

READING CHOICES:
- The source asks universally over other ordered products of Givens
  plane rotations. For n coordinates, the word has precisely n choose 2
  rotations, each using an ordered plane i<j, each plane once.
- An angle tuple is a member of the product real topology ℝ^(n choose 2).
  The product of Givens rotations acts on real coordinate vectors.
- Singularity of a rotation-coordinate parametrization is expressed as
  local failure of injectivity: arbitrarily near a parameter tuple are
  distinct tuples giving exactly the same rotation. For a smooth map
  between equal-dimensional manifolds, this forces singular differential
  by the inverse function theorem.
- The proposed universal restriction is that any such singular point
  must have an angle equal to 0 or π. Its contrapositive is the theorem.
- The question also mentions arbitrary independent distributions, but
  the location of a coordinate singularity depends on the parametrization,
  not on the choice of iid uniform angle density.
- The disproof uses n=3 with the three distinct coordinate planes
  (0,1), (0,2), (1,2), and all three angles π/2. It is not a degenerate
  word with repeated planes.
-/

namespace OMA.S_mo_78188

open Filter

noncomputable section

def givens (n : ℕ) (i j : Fin n) (a : ℝ)
    (x : Fin n → ℝ) : (Fin n → ℝ) :=
  fun k => if k = i then Real.cos a * x i - Real.sin a * x j
    else if k = j then Real.sin a * x i + Real.cos a * x j
    else x k

def rotations (n m : ℕ) (w : Fin m → Fin n × Fin n)
    (ang : Fin m → ℝ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  (List.ofFn (fun t : Fin m => givens n (w t).1 (w t).2 (ang t))).foldr
    Function.comp id

def LocalSingular (n m : ℕ) (w : Fin m → Fin n × Fin n)
  (θ : Fin m → ℝ) : Prop :=
  ∀ U : Set (Fin m → ℝ), U ∈ nhds θ →
    ∃ φ : Fin m → ℝ, φ ∈ U ∧ φ ≠ θ ∧
      rotations n m w φ = rotations n m w θ


theorem main :
    ∀ (n m : ℕ), 2 ≤ n → m = n.choose 2 →
      ∀ (w : Fin m → Fin n × Fin n),
        (∀ t : Fin m, (w t).1 < (w t).2) →
        Function.Injective w →
        ∀ (θ : Fin m → ℝ),
          (∀ t : Fin m, θ t ≠ 0 ∧ θ t ≠ Real.pi) →
          ¬ LocalSingular n m w θ := by
  sorry

end

end OMA.S_mo_78188
