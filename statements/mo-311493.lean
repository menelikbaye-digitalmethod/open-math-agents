import Mathlib

/-!
# semisimplicity of maps in braided vector spaces

Source: https://mathoverflow.net/questions/311493
Credit: @Aryan-Poonacha

Is it true that $Ker(ш_n) = Ker(ш_n^2)$?
We use a basis of V, with tensor words indexing a basis of each tensor power. The later questions about modular fusion categories and finite braid-group quotients are omitted. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_311493

/-- The operator `1 ⊗ ⋯ ⊗ c ⊗ ⋯ ⊗ 1` acting on the factors `i, i+1` (zero-based) of `V^{⊗n}`, as a
matrix in the word basis; the entry `c (k, l) (i, j)` is the coefficient of `e_k ⊗ e_l` in
`c (e_i ⊗ e_j)`. -/
def braidAt {R : Type*} [Zero R] {d n : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) R) (i : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) R :=
  Matrix.of fun u w =>
    if h : i + 1 < n then
      if ∀ j : Fin n, j.val ≠ i → j.val ≠ i + 1 → u j = w j then
        c (u ⟨i, by omega⟩, u ⟨i + 1, h⟩) (w ⟨i, by omega⟩, w ⟨i + 1, h⟩)
      else 0
    else 0

/-- The adjacent transposition `(i, i+1)` of `Fin n` (zero-based). -/
def adjSwap (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : i + 1 < n then Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ else 1

/-- `l = [i₁, …, i_k]` is an expression `τ = s_{i₁} ⋯ s_{i_k}`. -/
def IsWord (n : ℕ) (τ : Equiv.Perm (Fin n)) (l : List ℕ) : Prop :=
  (∀ i ∈ l, i + 1 < n) ∧ (l.map (adjSwap n)).prod = τ

/-- `l` is an expression of `τ` of minimal length. -/
def IsReducedWord (n : ℕ) (τ : Equiv.Perm (Fin n)) (l : List ℕ) : Prop :=
  IsWord n τ l ∧ ∀ l' : List ℕ, IsWord n τ l' → l.length ≤ l'.length

/-- The canonical lift `s_n τ = σ_{i₁} ⋯ σ_{i_k}` acting on `V^{⊗n}`, for a reduced expression. -/
noncomputable def lift {d : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((Classical.epsilon (IsReducedWord n τ)).map (braidAt (n := n) c)).prod

/-- The operator `ш_n = (1/n!) ∑_{τ ∈ S_n} s_n τ` on `V^{⊗n}`. -/
noncomputable def shuffle {d : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((n.factorial : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin n), lift c n τ

theorem main :
    ∀ (d : ℕ) (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ), IsUnit c →
      braidAt (n := 3) c 0 * braidAt (n := 3) c 1 * braidAt (n := 3) c 0 =
        braidAt (n := 3) c 1 * braidAt (n := 3) c 0 * braidAt (n := 3) c 1 →
      ∀ (n : ℕ) (x : (Fin n → Fin d) → ℂ),
        (shuffle c n).mulVec x = 0 ↔ (shuffle c n ^ 2).mulVec x = 0 := by
  sorry

end OMA.S_mo_311493
