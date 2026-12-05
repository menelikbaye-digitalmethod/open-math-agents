import Mathlib

/-!
# Dimension of curvature invariants

Source: https://mathoverflow.net/questions/237687
Credit: Sudharsan Rajendiran

Let V be a Euclidean space of dimension n, K(V) ⊂ Sym²(Λ²V) the space of algebraic curvature
tensors (those satisfying the first Bianchi identity), and D_k(n) the dimension of the space of
O(V)-invariant tensors in Sym^k(K(V)). The asker notes D_k(n+1) ≥ D_k(n) and
D_k(2k) ≥ D_k(2k-1) + 1, and asks: is D_k(n) = D_k(2k-1) + 1 for all n ≥ 2k? The asker thinks
the answer is positive for k = 1, 2; we state the positive answer for all k ≥ 1.

Formalization conventions:
* V = ℝⁿ with the standard inner product; a curvature tensor is R : (Fin n)⁴ → ℝ with
  R i j k l = -R j i k l = -R i j l k = R k l i j and R i j k l + R i k l j + R i l j k = 0.
* Over ℝ, and using the O(V)-invariant inner product to identify K(V) with its dual,
  O(V)-invariants in Sym^k(K(V)) correspond to O(n)-invariant homogeneous polynomial functions of
  degree k on K(V). D_k(n) is the dimension of the space of such functions on K(V) (functions are
  compared only on K(V)); they are restrictions of homogeneous degree-k polynomials in the n⁴
  tensor coordinates, invariant under R ↦ g · R for g in the orthogonal group.
* k ≥ 1 is assumed (for k = 0 both sides are degenerate: D_0 = 1 and 2k - 1 is not defined).
-/

namespace OMA.S_mo_237687

/-- 4-tensors on ℝⁿ. -/
abbrev T (n : ℕ) : Type := Fin n → Fin n → Fin n → Fin n → ℝ

/-- Algebraic curvature tensors: Riemann symmetries plus the first Bianchi identity. -/
def IsCurv {n : ℕ} (R : T n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
    (∀ i j k l, R i j k l = R k l i j) ∧
    (∀ i j k l, R i j k l + R i k l j + R i l j k = 0)

/-- The coordinates of a 4-tensor, indexed by quadruples. -/
def coords {n : ℕ} (R : T n) : Fin n × Fin n × Fin n × Fin n → ℝ :=
  fun q => R q.1 q.2.1 q.2.2.1 q.2.2.2

/-- The natural action of a matrix g on 4-tensors. -/
def act {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) : T n :=
  fun i j k l => ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    g i a * g j b * g k c * g l d * R a b c d

/-- Functions on curvature tensors given by an O(n)-invariant homogeneous polynomial of
degree k in the tensor coordinates. -/
def InvSet (n k : ℕ) : Set ({R : T n // IsCurv R} → ℝ) :=
  {f | ∃ p : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ, p.IsHomogeneous k ∧
    (∀ R : {R : T n // IsCurv R}, f R = MvPolynomial.eval (coords R.1) p) ∧
    ∀ g ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ R : {R : T n // IsCurv R},
      MvPolynomial.eval (coords (act g R.1)) p = MvPolynomial.eval (coords R.1) p}

/-- D_k(n): the dimension of the space of O(n)-invariant degree-k polynomial functions on the
space of curvature tensors of ℝⁿ. -/
noncomputable def D (k n : ℕ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (InvSet n k))

theorem main :
    ∀ k n : ℕ, 1 ≤ k → 2 * k ≤ n → D k n = D k (2 * k - 1) + 1 := by
  sorry

end OMA.S_mo_237687
