import Mathlib

/-!
# Inequalities involving traces of products of hermitian positive semidefinite matrices

Source: https://mathoverflow.net/questions/418239 (Malkoun, 16 March 2022).

The question: fix an integer n ≥ 2 and let A_1, ..., A_n be hermitian positive semidefinite
m by m matrices. Write σ in the symmetric group S_n as a product of disjoint cycles
σ = c_1 ⋯ c_r. To a cycle c = (i_1, ..., i_κ) associate E(c) = tr(A_{i_1} ⋯ A_{i_κ}), and to
σ associate E(σ) = E(c_1) ⋯ E(c_r). For example, for n = 6 and σ = (12)(456),
E(σ) = tr(A_1 A_2) tr(A_3) tr(A_4 A_5 A_6); so fixed points count as cycles of length one.
The asker states the inequality

  ∑_{σ ∈ S_n ∖ {1}} E(σ) ≥ 0,

says that they have proved it (the proof is not in the post), and asks whether it is new or
interesting. For n = 2 it reads tr(A_1 A_2) ≥ 0, and for n = 3 it reads
tr(A_1 A_2) tr(A_3) + tr(A_2 A_3) tr(A_1) + tr(A_3 A_1) tr(A_2) + tr(A_1 A_2 A_3)
+ tr(A_1 A_3 A_2) ≥ 0.

Statement: the inequality itself, for all n ≥ 2, all m and all such matrices.

How the question is encoded:
- The matrices are `A : Fin n → Matrix (Fin m) (Fin m) ℂ`, each `(A i).PosSemidef`
  (hermitian and positive semidefinite). `ComplexOrder` is opened only because Mathlib states
  `Matrix.PosSemidef` over ℂ with that order (z ≥ 0 means: z is real and ≥ 0).
- `E A σ` is E(σ), with every trace written out in coordinates. For a cycle
  c = (i_1, ..., i_κ),
    tr(A_{i_1} ⋯ A_{i_κ}) = ∑ A_{i_1}[k_1, k_2] · A_{i_2}[k_2, k_3] ⋯ A_{i_κ}[k_κ, k_1],
  the sum being over all k_1, ..., k_κ. Call the summation index k_j attached to the factor
  A_{i_j} by the name K(i_j). Since σ(i_j) = i_{j+1} (and σ(i_κ) = i_1), the factor coming
  from A_i is the entry A_i[K(i), K(σ(i))]. A fixed point i gives ∑ A_i[K(i), K(i)] = tr(A_i).
  Multiplying over the cycles of σ, every i in {1, ..., n} carries one summation index, so
    E(σ) = ∑_K ∏_i A_i[K(i), K(σ(i))],
  the sum being over all functions K from {1, ..., n} to {1, ..., m}. This is the definition
  of `E`. For σ = (1 2 3) it gives tr(A_1 A_2 A_3), and for σ = (1 3 2) it gives
  tr(A_1 A_3 A_2).
- The sum is over `Finset.univ.erase 1`, the permutations other than the identity.
- The sum is a complex number, so the inequality is stated as: its real part is ≥ 0 and its
  imaginary part is 0.

Not stated here: whether the inequality is new or interesting, which is not a mathematical
claim. The copy of the question read for this statement ends shortly after the remark that
the asker's proof is short; nothing after that point is encoded. That copy lists no posted
answer. The asker's proof was not available; the proof submitted with this statement is the
submitter's own. It rests on a known result, Marcus's inequality per(G) ≥ ∏ G_ii for positive
semidefinite G (M. Marcus, The permanent analogue of the Hadamard determinant theorem,
Bull. Amer. Math. Soc. 69, 1963).
-/

namespace OMA.S_mo_418239

open ComplexOrder

/-- `E A σ` is E(σ), the product over the cycles of `σ` of the traces of the products of the
`A i` along the cycle, written in coordinates: `K i` is the summation index attached to the
factor `A i`, and the next factor in the cycle of `i` is `A (σ i)`. -/
def E {n m : ℕ} (A : Fin n → Matrix (Fin m) (Fin m) ℂ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ∑ K : Fin n → Fin m, ∏ i, A i (K i) (K (σ i))

theorem main :
    ∀ (n m : ℕ) (A : Fin n → Matrix (Fin m) (Fin m) ℂ), 2 ≤ n → (∀ i, (A i).PosSemidef) →
      0 ≤ (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), E A σ).re ∧
      (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), E A σ).im = 0 := by
  sorry

end OMA.S_mo_418239
