import OMAStatements.S_aist_rank_4x4_matrix_multiplication_char0

/-!
# Rank 47 for 4×4 matrix multiplication over ℚ: Brent's equations

The question asks for a bilinear algorithm: coefficients `α β γ` such that a polynomial
identity in the 32 entries of `A` and `B` holds for all rational matrices. This reduction
replaces that universally quantified identity by the finite algebraic system that every
search for such algorithms (Brent 1970, AlphaTensor, flip graphs, AlphaEvolve) solves.

* `H1`, the structure tensor of matrix multiplication (provable, classical). In cyclic
  form, `(A * B) i k = ∑ A_(a,b) B_(c,d)` over the index pairs with `b = c`, `d = k` and
  `i = a`; equivalently `⟨n,n,n⟩ = ∑ e_ij ⊗ e_jk ⊗ e_ki`.
* `H2`, Brent's equations for rank 47 (the open core). Rational `u v w` indexed by
  `Fin 47` and a position of a 4×4 matrix with
  `∑_r u_r(a,b) v_r(c,d) w_r(e,f) = [b = c][d = e][f = a]` for all `4^6 = 4096` index
  tuples, i.e. the ⟨4,4,4⟩ tensor is a sum of 47 rational rank-one tensors. This is a
  finite system of 4096 cubic equations in `3 · 47 · 16 = 2256` unknowns, and a candidate
  solution is checked equation by equation.
* `main` turns a decomposition of the tensor into a bilinear algorithm with `α = u`,
  `β = v` and `γ r i k = w r k i`: the output entry `(i, k)` pairs with the third factor
  `e_ki` of the cyclic form, so its index is transposed. The proof expands the product of
  the two linear forms, exchanges the three finite sums, replaces the sum over `r` by the
  Kronecker deltas of `H2` and contracts them with `H1`.

Evaluating a bilinear algorithm at pairs of matrix units gives Brent's equations back, so
`H2` is equivalent to the question: nothing is lost, and what is left is purely the
existence of a rational point on the rank-47 Brent variety. It is known to have points over
`𝔽₂` (AlphaTensor, 2022) and none is known over ℚ, where the record is 48
(Dumas, Pernet and Sedoglavic, arXiv:2506.13242).

Credit: @pix3l-p33p3r
-/

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1

/-- The structure tensor of `n×n` matrix multiplication in cyclic form: `(A * B) i k` is
the sum of `A_(a,b) B_(c,d)` over the index pairs with `b = c`, `d = k` and `i = a`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℚ) (i k : Fin n),
    (A * B) i k = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : ℚ) else 0) * (A p.1 p.2 * B q.1 q.2)

/-- Brent's equations: the 4×4 matrix multiplication tensor `∑ e_ij ⊗ e_jk ⊗ e_ki` is a sum
of 47 rank-one tensors `u_r ⊗ v_r ⊗ w_r` with rational coefficients. -/
def H2 : Prop :=
  ∃ u v w : Fin 47 → Fin 4 → Fin 4 → ℚ,
    ∀ a b c d e f : Fin 4,
      ∑ r : Fin 47, u r a b * v r c d * w r e f =
        (if b = c ∧ d = e ∧ f = a then 1 else 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_aist_rank_4x4_matrix_multiplication_char0.main := by
  intro h1 h2
  obtain ⟨u, v, w, hB⟩ := h2
  refine ⟨u, v, fun r i k => w r k i, fun A B i k => ?_⟩
  show (A * B) i k = ∑ r : Fin 47, w r k i *
      (∑ p : Fin 4 × Fin 4, u r p.1 p.2 * A p.1 p.2) *
      (∑ p : Fin 4 × Fin 4, v r p.1 p.2 * B p.1 p.2)
  calc (A * B) i k
      = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : ℚ) else 0) *
            (A p.1 p.2 * B q.1 q.2) := h1 4 A B i k
    _ = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, ∑ r : Fin 47,
          w r k i * (u r p.1 p.2 * A p.1 p.2) * (v r q.1 q.2 * B q.1 q.2) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← hB p.1 p.2 q.1 q.2 k i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
    _ = ∑ p : Fin 4 × Fin 4, ∑ r : Fin 47, ∑ q : Fin 4 × Fin 4,
          w r k i * (u r p.1 p.2 * A p.1 p.2) * (v r q.1 q.2 * B q.1 q.2) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ r : Fin 47, ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          w r k i * (u r p.1 p.2 * A p.1 p.2) * (v r q.1 q.2 * B q.1 q.2) :=
        Finset.sum_comm
    _ = ∑ r : Fin 47, w r k i *
          (∑ p : Fin 4 × Fin 4, u r p.1 p.2 * A p.1 p.2) *
          (∑ p : Fin 4 × Fin 4, v r p.1 p.2 * B p.1 p.2) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1
