import Mathlib

/-!
# The 2-action of a symmetric third-order tensor is a symmetric multi-P-operator

Source: https://arxiv.org/abs/2308.00226 (Giulio Zucal, *Action convergence of general hypergraphs and
tensors*, Lemma 9.7 in Section 9.2, Properties of s-actions as P-operators)

> Lemma. For a 3-rd order symmetric tensor T=((T)_{i,j,k})_{i,j,k∈[n]} the multi-P-operator (T)_2 is
> symmetric.

with the definitions used there:

> The tensor T is symmetric if its entries are invariant under any permutation of their indices.

> In particular, for a third-order n-dimensional symmetric tensor T the 2-action of T on the n×n
> symmetric matrices f=(f_{i,j})_{i,j∈[n]} and g=(g_{i,j})_{i,j∈[n]} is the operation
> (T[f,g])_{i,k} = 1/2 (∑_{j=1}^n T_{j,i,k} f_{j,i} g_{j,k} + ∑_{j=1}^n T_{j,k,i} f_{j,k} g_{j,i}).

> [...] the 2-action as T_2 : (L^∞([n]×[n],Sym))^2 → L^1([n]×[n],Sym) where Sym is the symmetric
> σ-algebra on [n]×[n] [with the uniform probability measure on [n]^2].

> Definition 7.1. [...] A is symmetric if E[A[v_1,…,v_{r−1}]v_r] = E[A[v_{π(1)},…,v_{π(r−1)}]v_{π(r)}]
> holds for every v_1,…,v_r ∈ L^∞(Ω) and for every π permutation of [r].

What is stated: the lemma for every n, written concretely on the finite probability space
Ω = [n]×[n] with the symmetric σ-algebra and the uniform probability measure (r = 3): for a real
tensor T invariant under all permutations of its three indices, for all symmetric real n×n matrices
v_1, v_2, v_3 and every permutation π of the three positions,
E[T_2[v_1,v_2] v_3] = E[T_2[v_{π(1)},v_{π(2)}] v_{π(3)}].

Conventions: [n] is `Fin n` and the three positions are `Fin 3` = {0, 1, 2} (so v_1, v_2, v_3 are
`v 0, v 1, v 2`). A function on [n]×[n] measurable for the symmetric σ-algebra is exactly a symmetric
matrix `f i j = f j i`, so L^∞(Ω) = L^1(Ω) is the space of symmetric real matrices (every function on
a finite space is bounded). The expectation for the uniform probability measure is
`expect n X = (1/n^2) ∑_{i,k} X i k`. `act2 T f g` is the paper's 2-action T[f,g] = (T)_2[f,g]
(the formula above, with the factor 1/2). Symmetry of T is stated as invariance under every
`σ : Equiv.Perm (Fin 3)` acting on the index positions.
-/

namespace OMA.S_arxiv_2308_00226

/-- The 2-action `(T[f,g])_{i,k} = 1/2 (∑_j T_{j,i,k} f_{j,i} g_{j,k} + ∑_j T_{j,k,i} f_{j,k} g_{j,i})`. -/
noncomputable def act2 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (f g : Fin n → Fin n → ℝ)
    (i k : Fin n) : ℝ :=
  (1 / 2) * (∑ j, T j i k * f j i * g j k + ∑ j, T j k i * f j k * g j i)

/-- Expectation on `[n]×[n]` with the uniform probability measure. -/
noncomputable def expect (n : ℕ) (X : Fin n → Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ i, ∑ k, X i k

theorem main :
    ∀ (n : ℕ) (T : Fin n → Fin n → Fin n → ℝ),
      (∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin n),
        T (x (σ 0)) (x (σ 1)) (x (σ 2)) = T (x 0) (x 1) (x 2)) →
      ∀ (v : Fin 3 → Fin n → Fin n → ℝ), (∀ m i j, v m i j = v m j i) →
      ∀ (π : Equiv.Perm (Fin 3)),
        expect n (fun i k => act2 T (v 0) (v 1) i k * v 2 i k) =
          expect n (fun i k => act2 T (v (π 0)) (v (π 1)) i k * v (π 2) i k) := by
  sorry

end OMA.S_arxiv_2308_00226
