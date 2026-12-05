import Mathlib

/-!
# The covariance term A_* vanishes when there are one or two closest points

Source: https://arxiv.org/abs/2503.01537 (Christian Léonard and Roya Mohayaee, Monge-Ampère
gravitating fluids. Least action principles and particle systems, Section 8 (Newton equation for a
k-fluid): part (d) of the lemma on the energy gap c(y), with the definitions of S_*(y), n_*(y) and
A_*(y) given at the start of Section 8)

> S_*(y) := { x_*^1(y), ..., x_*^{n_*(y)}(y) } = argmin_S ‖y − ·‖ ⊂ S
> be the subset of all the n_*(y) closest points to y in S [...]
> A_*(y) := [Cov(x_*^1, ..., x_*^{n_*}) x̄_*](y)
>   = n_*^{−1} ∑_{1 ≤ n ≤ n_*} [x̄_* · (x_*^n − x̄_*) (x_*^n − x̄_*)](y)
> where x̄_*(y) = n_*(y)^{−1} ∑_{1 ≤ n ≤ n_*(y)} x_*^n(y).
>
> Lemma. Let r := ‖x‖, x ∈ S, be the common norm of the elements of S. [...]
> (d) Furthermore, if n_*(y) = 1 or n_*(y) = 2, then A_*(y) = 0.
>     But this generally fails when n_*(y) ≥ 3.

What is stated: part (d) of the lemma, both sentences. First conjunct: for every finite set S of
vectors of a real inner product space whose elements all have the same norm r, and every point y,
if the set S_*(y) of closest points of S to y has one or two elements then A_*(y) = 0. In the paper
S is the finite set {x^σ : σ} ⊂ ℝ^{dk} of permuted configurations; the proof of (d) only uses that
the elements of S have a common norm, and the statement here is for every such finite S in every
real inner product space (so it contains the paper's case). Second conjunct ("this generally fails
when n_*(y) ≥ 3"): there is a finite set S of vectors of common norm in the Euclidean plane and a
point y with n_*(y) = 3 and A_*(y) ≠ 0 (the paper's example uses a = e₁, b = e₂, c = −a).

Conventions: `closest S y` is S_*(y), the elements x of the finset S with ‖y − x‖ ≤ ‖y − x'‖ for
all x' ∈ S; `nstar S y` is its cardinality n_*(y); `bar T` is the barycenter of a finset T;
`Astar S y` is n_*^{−1} ∑_{x ∈ S_*(y)} ⟨x̄_*, x − x̄_*⟩ (x − x̄_*), the inner product being
`inner ℝ`. The Euclidean plane is `EuclideanSpace ℝ (Fin 2)`.
-/

namespace OMA.S_arxiv_2503_01537

open Classical in
/-- `S_*(y)`: the points of `S` closest to `y`. -/
noncomputable def closest {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset E) (y : E) : Finset E :=
  S.filter (fun x => ∀ x' ∈ S, ‖y - x‖ ≤ ‖y - x'‖)

/-- `n_*(y)`: the number of points of `S` closest to `y`. -/
noncomputable def nstar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset E) (y : E) : ℕ :=
  (closest S y).card

/-- The barycenter of a finite set of vectors. -/
noncomputable def bar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Finset E) : E :=
  ((T.card : ℝ)⁻¹) • ∑ x ∈ T, x

/-- `A_*(y) = n_*^{−1} ∑_{x ∈ S_*(y)} ⟨x̄_*, x − x̄_*⟩ (x − x̄_*)`. -/
noncomputable def Astar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset E) (y : E) : E :=
  (((closest S y).card : ℝ)⁻¹) •
    ∑ x ∈ closest S y, (inner ℝ (bar (closest S y)) (x - bar (closest S y))) •
      (x - bar (closest S y))

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Finset E) (r : ℝ) (y : E),
      (∀ x ∈ S, ‖x‖ = r) → (nstar S y = 1 ∨ nstar S y = 2) → Astar S y = 0) ∧
    (∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ S, ‖x‖ = r) ∧ nstar S y = 3 ∧ Astar S y ≠ 0) := by
  sorry

end OMA.S_arxiv_2503_01537
