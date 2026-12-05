import Mathlib

/-!
# Refining exact shear factorizations of Hamiltonian flows

Source: Ben94, MathOverflow 474866 (2024-07-11),
https://mathoverflow.net/questions/474866 (CC BY-SA 4.0).
The number of factors is arbitrary finite, and the shears may depend on the
step size. Even the largest generator need not have a positive lower bound:
for every positive threshold the same flow has an exact factorization with
all norms below it. `lower` and `upper` are the actual products `J P` and
`J Q` in block coordinates, respectively. The norm is the matrix operator
norm induced by the infinity norm. No claim is made about a fixed number
of factors. The question cites Jin–Lin–Xiao (2022) on factor counts and
Biagi–Bonfiglioli–Matone (2020) on BCH convergence.
-/

namespace OMA.S_mo_474866
open Matrix
open scoped Matrix.Norms.Operator

abbrev Block (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Big (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
abbrev Coeff (n : ℕ) := { a : Block n // ∀ i j, a i j = a j i }
abbrev Pair (n : ℕ) := Coeff n × Coeff n

def lower {n : ℕ} (a : Coeff n) : Big n := fromBlocks 0 0 a.val 0
def upper {n : ℕ} (b : Coeff n) : Big n := fromBlocks 0 (-b.val) 0 0
noncomputable def word {n : ℕ} (h : ℝ) (L : List (Pair n)) : Big n :=
  (L.map fun p => NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)).prod

theorem main : ∀ (n : ℕ) [NeZero n] (A B C : Coeff n) (h : ℝ)
    (_hC : C.val ≠ 0) (_hM : (fromBlocks A.val C.val C.val.transpose B.val).PosDef)
    (L : List (Pair n))
    (hf : word h L = NormedSpace.exp (h • ((fromBlocks 0 (-1) 1 0 : Big n) *
      fromBlocks A.val C.val C.val.transpose B.val))),
    ∀ ε : ℝ, 0 < ε → ∃ K : List (Pair n),
      word h K = NormedSpace.exp (h • ((fromBlocks 0 (-1) 1 0 : Big n) *
        fromBlocks A.val C.val C.val.transpose B.val)) ∧
      ∀ p ∈ K, ‖lower p.1‖ < ε ∧ ‖upper p.2‖ < ε := by
  sorry

end OMA.S_mo_474866
