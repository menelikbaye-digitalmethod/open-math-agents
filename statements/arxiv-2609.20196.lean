import Mathlib

/-!
# Tail derivative vanishing for symmetric holomorphic functions

Source: https://arxiv.org/abs/2609.20196
Credit: @harryxo

Feldman and Bannon, Rigidity of Symmetric Holomorphic Functions on Infinite-Dimensional
Sequence Spaces, Proposition 3.4. If a point of the domain is eventually constant with
value (c), the differential vanishes on the coordinate vector at each index where the
point has value (c). The domain and the function are invariant under finite
permutations, and the function is admissibly holomorphic on a locally box-open domain.

`main` states the tail vanishing assertion. A disproof would give a domain and function
satisfying the hypotheses with a nonzero coordinate derivative at such an index.

Formalization notes:
* The directional space `c00` is the submodule of bounded complex sequences with
  finite support, with the inherited supremum norm. `coord i` is the unit sequence at `i`.
* The domain `X` is a set of complex sequences. As the assertions about the function are
  local to `X`, it is represented by a total extension. Box-openness ensures that its
  germ on each line and in the finite-support directions is independent of the extension.
* The two conditions of admissible holomorphy are complex differentiability in a
  neighborhood along each coordinate line and a bounded first-order expansion on
  `c00`. The latter is `HasFDerivAt` with a continuous complex-linear differential.
* Finitely many exceptional coordinates are equivalent to the existence of a cutoff
  `N`. The conclusion covers every coordinate equal to `c`, including any below `N`.
-/

namespace OMA.S_arxiv_2609_20196

/-- The finitely supported sequences with the norm inherited from bounded sequences. -/
def c00 : Submodule ℂ (BoundedContinuousFunction ℕ ℂ) where
  carrier := {h | Function.HasFiniteSupport (h : ℕ → ℂ)}
  zero_mem' := by
    change Function.HasFiniteSupport (0 : ℕ → ℂ)
    simp [Function.HasFiniteSupport]
  add_mem' := by
    intro u v hu hv
    change Function.HasFiniteSupport ((u : ℕ → ℂ) + (v : ℕ → ℂ))
    exact Function.HasFiniteSupport.add hu hv
  smul_mem' := by
    intro a u hu
    change Function.HasFiniteSupport (a • (u : ℕ → ℂ))
    exact Set.Finite.subset hu (Function.support_const_smul_subset a _)

/-- The coordinate vector with value one at `i` and zero elsewhere. -/
noncomputable def coord (i : ℕ) : c00 := by
  let u : ℕ → ℂ := fun j => if j = i then 1 else 0
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨u, continuous_of_discreteTopology⟩ 2 ?_, ?_⟩
  · intro j k
    change dist (u j) (u k) ≤ 2
    calc
      dist (u j) (u k) ≤ ‖u j‖ + ‖u k‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 := by
        have h (m : ℕ) : ‖u m‖ ≤ 1 := by
          by_cases hm : m = i <;> simp [u, hm]
        linarith [h j, h k]
  · change (Function.support u).Finite
    refine (Set.finite_singleton i).subset ?_
    intro j hj
    by_cases h : j = i
    · exact Set.mem_singleton_iff.mpr h
    · exact (hj (by simp [u, h])).elim

/-- Add a finitely supported perturbation to a complex sequence. -/
noncomputable def perturb (x : ℕ → ℂ) (h : c00) : ℕ → ℂ := fun j => x j + h.val j

/-- Every point admits a ball of finitely supported perturbations inside the domain. -/
def LocallyBoxOpen (X : Set (ℕ → ℂ)) : Prop :=
  ∀ x ∈ X, ∃ r : ℝ, 0 < r ∧ ∀ h : c00, ‖h‖ < r → perturb x h ∈ X

/-- Invariance of the domain and function under permutations moving finitely many indices. -/
def PermutationInvariant (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) : Prop :=
  ∀ x ∈ X, ∀ σ : Equiv.Perm ℕ, (Set.Finite {j | σ j ≠ j}) →
    x ∘ σ ∈ X ∧ f (x ∘ σ) = f x

/-- The two holomorphy conditions with the specified differential on finite support. -/
def AdmissiblyHolomorphic (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ)
    (D : (ℕ → ℂ) → c00 →L[ℂ] ℂ) : Prop :=
  ∀ x ∈ X, (∀ i : ℕ, ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ (fun z : ℂ => f (perturb x (z • coord i))) (Metric.ball 0 r)) ∧
    HasFDerivAt (fun h : c00 => f (perturb x h)) (D x) 0

theorem main : ∀ (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ)
    (D : (ℕ → ℂ) → c00 →L[ℂ] ℂ),
    LocallyBoxOpen X → PermutationInvariant X f → AdmissiblyHolomorphic X f D →
    ∀ x ∈ X, ∀ c : ℂ, (∃ N : ℕ, ∀ j ≥ N, x j = c) →
      ∀ i : ℕ, x i = c → D x (coord i) = 0 := by
  sorry

end OMA.S_arxiv_2609_20196
