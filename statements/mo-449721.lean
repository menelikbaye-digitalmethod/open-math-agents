import Mathlib

/-!
# Does this variant coincide with the usual Hölder space?

Source: https://mathoverflow.net/questions/449721
Credit: @xor2k

The question (MathOverflow 449721) reads, in part:
  Let α ∈ (0, 1] and d, j ∈ ℕ*.
  The usual Hölder space C^{j,α} := C^{j,α}(ℝ^d; ℝ) is defined as the space of continuous
  functions f : ℝ^d → ℝ whose mixed partial derivatives exist up to order j and that admit a
  finite norm
    ‖f‖_{j,α} := Σ_{k ∈ ℕ^d, |k|_1 ≤ j} sup_{x ∈ ℝ^d} |D^k f(x)|
               + Σ_{k ∈ ℕ^d, |k|_1 = j} sup_{x, y ∈ ℝ^d, 0 < |x-y|} |D^k f(x) - D^k f(y)| / |x-y|^α,
  [...] Let H^{j+α} := H^{j+α}(ℝ^d; ℝ) be the space of continuous functions f : ℝ^d → ℝ whose
  mixed partial derivatives exist up to order j and that admit a finite norm
    ‖f‖_{j+α} := Σ_{k ∈ ℕ^d, |k|_1 ≤ j} sup_{x ∈ ℝ^d} |D^k f(x)|
               + Σ_{k ∈ ℕ^d, |k|_1 = j} sup_{x, y ∈ ℝ^d, 0 < |x-y| ≤ 1} |D^k f(x) - D^k f(y)| / |x-y|^α.
  [...]
  Is it true that H^{j+α} = C^{j,α} and that ‖·‖_{j+α}, ‖·‖_{j,α} are equivalent norms?

What is stated: the answer YES to this third question. `main` says that there is a finite
constant C such that ‖f‖_{j+α} ≤ ‖f‖_{j,α} ≤ C ‖f‖_{j+α} for every continuous f whose mixed
partial derivatives exist up to order j. Since both spaces are cut out of the same class of
functions by the finiteness of their norm, this gives H^{j+α} = C^{j,α} as sets and the
equivalence of the two norms. The first two questions of the post (reasons for the restriction
|x - y| ≤ 1, textbooks that use it) are not mathematical claims and are not stated.

Conventions and reading choices:
* ℝ^d is `EuclideanSpace ℝ (Fin d)`, so |x - y| is the Euclidean distance `dist x y`.
* `pd i g x` is the partial derivative of g at x along the i-th coordinate vector, taken as the
  derivative of t ↦ g (x + t e_i) at t = 0 (Mathlib's `deriv`, which is 0 where it does not
  exist); `D k f` is ∂_1^{k_1} ⋯ ∂_d^{k_d} f, the partial derivatives in the d-th coordinate
  applied first.
* `Admissible d j f` (the common requirement of both spaces): f is continuous and every
  `D k f` with |k|_1 < j has all first partial derivatives at every point, i.e. the mixed
  partial derivatives D^k f exist for |k|_1 ≤ j.
* Suprema and norms take values in [0, ∞], so that a norm is finite exactly when it is less
  than ⊤.
* The multi-indices k with |k|_1 ≤ j (resp. = j) form the finite sets `idxLe d j`
  (resp. `idxEq d j`).
-/

namespace OMA.S_mo_449721

open scoped ENNReal

/-- The partial derivative of `g` in the direction of the `i`-th coordinate vector, at `x`
(the value `0` is used where it does not exist, as for `deriv`). -/
noncomputable def pd {d : ℕ} (i : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t : ℝ => g (x + t • EuclideanSpace.single i (1 : ℝ))) 0

/-- The mixed partial derivative `D^k f = ∂_1^{k_1} ⋯ ∂_d^{k_d} f` of a multi-index `k`. -/
noncomputable def D {d : ℕ} (k : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (List.finRange d).foldr (fun i g => (pd i)^[k i] g) f

/-- The multi-indices `k ∈ ℕ^d` with `|k|_1 ≤ j`. -/
def idxLe (d j : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (j + 1)).filter fun k => ∑ i, k i ≤ j

/-- The multi-indices `k ∈ ℕ^d` with `|k|_1 = j`. -/
def idxEq (d j : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (j + 1)).filter fun k => ∑ i, k i = j

/-- `sup_x |g x|`, with value in `[0, ∞]`. -/
noncomputable def supNorm {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal |g x|

/-- `sup_{0 < |x - y|} |g x - g y| / |x - y|^α`, with value in `[0, ∞]`. -/
noncomputable def holder {d : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (x) (y) (_ : 0 < dist x y), ENNReal.ofReal (|g x - g y| / dist x y ^ α)

/-- `sup_{0 < |x - y| ≤ 1} |g x - g y| / |x - y|^α`, with value in `[0, ∞]`. -/
noncomputable def holderLoc {d : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (x) (y) (_ : 0 < dist x y) (_ : dist x y ≤ 1),
    ENNReal.ofReal (|g x - g y| / dist x y ^ α)

/-- The norm `‖f‖_{j,α}` of the usual Hölder space `C^{j,α}`. -/
noncomputable def normC (d j : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  (∑ k ∈ idxLe d j, supNorm (D k f)) + ∑ k ∈ idxEq d j, holder α (D k f)

/-- The norm `‖f‖_{j+α}` of the variant `H^{j+α}`. -/
noncomputable def normH (d j : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  (∑ k ∈ idxLe d j, supNorm (D k f)) + ∑ k ∈ idxEq d j, holderLoc α (D k f)

/-- The common requirement of both spaces: `f` is continuous and its mixed partial derivatives
exist up to order `j` (every `D^k f` with `|k|_1 < j` has all first partial derivatives). -/
def Admissible (d j : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous f ∧ ∀ k ∈ idxLe d j, ∑ i, k i < j → ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    DifferentiableAt ℝ (fun t : ℝ => D k f (x + t • EuclideanSpace.single i (1 : ℝ))) 0

/-- `H^{j+α} = C^{j,α}` with equivalent norms: for admissible `f` the two norms bound each
other up to a finite constant factor, so one is finite exactly when the other is. -/
theorem main : ∀ (α : ℝ), 0 < α → α ≤ 1 → ∀ (d j : ℕ), 1 ≤ d → 1 ≤ j →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Admissible d j f →
      normH d j α f ≤ normC d j α f ∧ normC d j α f ≤ C * normH d j α f := by
  sorry

end OMA.S_mo_449721
