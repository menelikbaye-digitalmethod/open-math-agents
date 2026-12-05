import Mathlib

/-!
# The crossing-point 4-cycle acts by a nilpotent Jordan block on a state module

Source: https://arxiv.org/abs/2110.14740 (Véronique Bazier-Matte and Ralf Schiffler, Knot theory and
cluster algebras, Section 6.1 (The state module M(S)): the identities stated right after the definition
of the matrices J_ℓ, V_ℓ, H_ℓ, and Remark 6.2, right after Definition 6.1)

> We point out that J_ℓ is a Jordan block of size ℓ+1 with eigenvalue 0, and that H_ℓ V_ℓ = J_ℓ and
> V_ℓ H_ℓ = J_{ℓ−1}.
> [...] There are four cases depending on the sequence s(p).
> (i) If s(p) = (abcd)^ℓ then e_a = e_b = e_c = e_d = ℓ and M_δ = J_{ℓ−1}, M_γ = M_β = M_α = I_ℓ.
> (ii) If s(p) = (abcd)^ℓ a then e_a = ℓ+1, e_b = e_c = e_d = ℓ and M_δ = V_ℓ, M_γ = M_β = I_ℓ,
> M_α = H_ℓ.
> (iii) If s(p) = (abcd)^ℓ ab then e_a = e_b = ℓ+1, e_c = e_d = ℓ and M_δ = V_ℓ, M_γ = I_ℓ,
> M_β = H_ℓ, M_α = I_{ℓ+1}.
> (iv) If s(p) = (abcd)^ℓ abc then e_a = e_b = e_c = ℓ+1, e_d = ℓ and M_δ = V_ℓ, M_γ = H_ℓ,
> M_β = M_α = I_{ℓ+1}.
> Remark. In all four cases (i)-(iv) above the composition of the four matrices along the cycle w_p is
> equal to J_{ℓ−1}. Thus the action of w_p on M(S) is given by this matrix.

Here the 4-cycle of the quiver is a → d → c → b → a with arrows δ : a → d, γ : d → c, β : c → b,
α : b → a, and M_x = 𝕜^{e_x}.

What is stated: the two identities H_ℓ V_ℓ = J_ℓ, V_ℓ H_ℓ = J_{ℓ−1}, and, in each of the four cases
(i)-(iv), the composite of the four linear maps around the cycle, starting and ending at each of the four
vertices x ∈ {a, b, c, d}, computed with the matrices of the paper. At every vertex the composite is
the nilpotent Jordan block of size e_x = dim M_x: this is J_{ℓ−1} at the vertices of dimension ℓ (in
particular at d in all four cases, which is the Remark literally), and J_ℓ at the vertices of dimension
ℓ+1. This vertex-by-vertex form is the one the paper uses later (proof that T(i) is indecomposable: the
action of w_p on T(i)_j is J_{d−1} with d = dim T(i)_j). The paper works over an algebraically closed
field 𝕜; the statement is made over an arbitrary field K, which contains that case.

Conventions: matrices act on column vectors, so the composite of the maps of a path x → y → z with
matrices A (for x → y) and B (for y → z) is B * A. Indices of `Fin n` are 0-based. `Jb K n` is the
n × n matrix with ones on the superdiagonal (entry (i, j) is 1 iff j = i + 1), i.e. the Jordan block of
size n with eigenvalue 0; the paper's J_ℓ is `Jb K (ℓ + 1)` and J_{ℓ−1} is `Jb K ℓ`. `V K ℓ` is the
ℓ × (ℓ+1) matrix (0 | I_ℓ) (first column zero, then the identity), `H K ℓ` is the (ℓ+1) × ℓ matrix with
I_ℓ on top of a zero row. I_n is `(1 : Matrix (Fin n) (Fin n) K)`. ℓ ranges over all of ℕ (for ℓ = 0
the vertices of dimension 0 carry 0 × 0 matrices).
-/

namespace OMA.S_arxiv_2110_14740

/-- The `n × n` nilpotent Jordan block: ones on the superdiagonal. The paper's `J_ℓ` is `Jb K (ℓ+1)`. -/
def Jb (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- The paper's `V_ℓ`: the `ℓ × (ℓ+1)` matrix `(0 | I_ℓ)`. -/
def V (K : Type) [Field K] (ℓ : ℕ) : Matrix (Fin ℓ) (Fin (ℓ + 1)) K :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- The paper's `H_ℓ`: the `(ℓ+1) × ℓ` matrix with `I_ℓ` on top of a zero row. -/
def H (K : Type) [Field K] (ℓ : ℕ) : Matrix (Fin (ℓ + 1)) (Fin ℓ) K :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

theorem main : ∀ (K : Type) [Field K] (ℓ : ℕ),
    -- H_ℓ V_ℓ = J_ℓ and V_ℓ H_ℓ = J_{ℓ-1}
    (H K ℓ * V K ℓ = Jb K (ℓ + 1) ∧ V K ℓ * H K ℓ = Jb K ℓ) ∧
    -- case (i): M_δ = J_{ℓ-1}, M_γ = M_β = M_α = I_ℓ; composites at a, b, c, d
    (let Mδ := Jb K ℓ
     let Mγ := (1 : Matrix (Fin ℓ) (Fin ℓ) K)
     let Mβ := (1 : Matrix (Fin ℓ) (Fin ℓ) K)
     let Mα := (1 : Matrix (Fin ℓ) (Fin ℓ) K)
     Mα * Mβ * Mγ * Mδ = Jb K ℓ ∧ Mβ * Mγ * Mδ * Mα = Jb K ℓ ∧
       Mγ * Mδ * Mα * Mβ = Jb K ℓ ∧ Mδ * Mα * Mβ * Mγ = Jb K ℓ) ∧
    -- case (ii): M_δ = V_ℓ, M_γ = M_β = I_ℓ, M_α = H_ℓ; composites at a, b, c, d
    (let Mδ := V K ℓ
     let Mγ := (1 : Matrix (Fin ℓ) (Fin ℓ) K)
     let Mβ := (1 : Matrix (Fin ℓ) (Fin ℓ) K)
     let Mα := H K ℓ
     Mα * Mβ * Mγ * Mδ = Jb K (ℓ + 1) ∧ Mβ * Mγ * Mδ * Mα = Jb K ℓ ∧
       Mγ * Mδ * Mα * Mβ = Jb K ℓ ∧ Mδ * Mα * Mβ * Mγ = Jb K ℓ) ∧
    -- case (iii): M_δ = V_ℓ, M_γ = I_ℓ, M_β = H_ℓ, M_α = I_{ℓ+1}; composites at a, b, c, d
    (let Mδ := V K ℓ
     let Mγ := (1 : Matrix (Fin ℓ) (Fin ℓ) K)
     let Mβ := H K ℓ
     let Mα := (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) K)
     Mα * Mβ * Mγ * Mδ = Jb K (ℓ + 1) ∧ Mβ * Mγ * Mδ * Mα = Jb K (ℓ + 1) ∧
       Mγ * Mδ * Mα * Mβ = Jb K ℓ ∧ Mδ * Mα * Mβ * Mγ = Jb K ℓ) ∧
    -- case (iv): M_δ = V_ℓ, M_γ = H_ℓ, M_β = M_α = I_{ℓ+1}; composites at a, b, c, d
    (let Mδ := V K ℓ
     let Mγ := H K ℓ
     let Mβ := (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) K)
     let Mα := (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) K)
     Mα * Mβ * Mγ * Mδ = Jb K (ℓ + 1) ∧ Mβ * Mγ * Mδ * Mα = Jb K (ℓ + 1) ∧
       Mγ * Mδ * Mα * Mβ = Jb K (ℓ + 1) ∧ Mδ * Mα * Mβ * Mγ = Jb K ℓ) := by
  sorry

end OMA.S_arxiv_2110_14740
