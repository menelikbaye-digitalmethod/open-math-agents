import Mathlib

/-!
# Is SL_n/S(GL_k x GL_n-k) symmetric?

Source: https://mathoverflow.net/questions/136055
Credit: @Aryan-Poonacha

The source defines: `G/H` is symmetric when there is an involution `θ` of the semisimple
algebraic group `G` with `G^θ ⊆ H ⊆ N_G(G^θ)`, where `G^θ = {g | θ g = g}` and
`N_G(G^θ) = {h | h G^θ h⁻¹ = G^θ}`. It asks, for `G = SL_n(ℂ)` and
`H = S(GL_k × GL_{n-k})`, whether `G/H` is symmetric (and, if so, which involution works).

Conventions taken here (the standard reading):
* `S(GL_k × GL_{n-k})` is the subgroup of `SL_n(ℂ)` of block-diagonal matrices with an upper-left
  `k × k` block and a lower-right `(n-k) × (n-k)` block: the entry `(i, j)` vanishes whenever
  exactly one of `i, j` is among the first `k` indices. The determinant-one condition
  `det g det g' = 1` is membership in `SL_n(ℂ)`.
* `0 < k < n`, so that both blocks are nonempty (this also gives `n ≥ 2`, so `SL_n(ℂ)` is
  semisimple).
* An involution of the algebraic group `G` is a group automorphism `θ` with `θ ∘ θ = id` that is
  a morphism of varieties: each matrix entry of `θ g` is a fixed complex polynomial in the
  entries of `g` (regular functions on the closed subvariety `SL_n ⊆ 𝔸^{n²}` are restrictions
  of polynomials; `θ` is its own inverse, so it is then an automorphism of varieties).

The second part of the question asks which involution works. The update of the source proposes
conjugation by the diagonal matrix `D` with entries `1` on the first `k` indices and `-1` on the
others (the source notes that `-D` gives the same map), so the statement names that map: `θ` is
the involution `g ↦ D g D⁻¹ = D g D`.
-/

namespace OMA.S_mo_136055

open Matrix

/-- `H = S(GL_k × GL_{n-k})` inside `SL_n(ℂ)`: the entries outside the two diagonal blocks
(indices `< k` and indices `≥ k`) vanish. -/
def blockH (n k : ℕ) : Set (SpecialLinearGroup (Fin n) ℂ) :=
  {g | ∀ i j : Fin n, ¬ ((i : ℕ) < k ↔ (j : ℕ) < k) → (g : Matrix (Fin n) (Fin n) ℂ) i j = 0}

/-- A map `SL_n(ℂ) → SL_n(ℂ)` is a morphism of varieties: every entry of the image is a
polynomial in the entries of the argument. -/
def IsRegularMap {n : ℕ} (φ : SpecialLinearGroup (Fin n) ℂ → SpecialLinearGroup (Fin n) ℂ) :
    Prop :=
  ∃ P : Fin n → Fin n → MvPolynomial (Fin n × Fin n) ℂ, ∀ g i j,
    (φ g : Matrix (Fin n) (Fin n) ℂ) i j =
      MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) (P i j)

/-- The fixed group `G^θ = {g | θ g = g}`. -/
def fixedSubgroup {n : ℕ}
    (θ : SpecialLinearGroup (Fin n) ℂ ≃* SpecialLinearGroup (Fin n) ℂ) :
    Subgroup (SpecialLinearGroup (Fin n) ℂ) where
  carrier := {g | θ g = g}
  mul_mem' := fun {a b} (ha : θ a = a) (hb : θ b = b) => show θ (a * b) = a * b by
    rw [map_mul, ha, hb]
  one_mem' := show θ 1 = 1 from map_one θ
  inv_mem' := fun {a} (ha : θ a = a) => show θ a⁻¹ = a⁻¹ by rw [map_inv, ha]

/-- The diagonal matrix `diag(1, …, 1, -1, …, -1)` with `k` entries `1`. -/
def signMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) < k then 1 else -1

/-- For `G = SL_n(ℂ)` and `H = S(GL_k × GL_{n-k})` with `0 < k < n`, `G/H` is symmetric, with
involution conjugation by `D = diag(1_k, -1_{n-k})`: the map `θ g = D g D` is an algebraic
involution of `G` with `G^θ ⊆ H ⊆ N_G(G^θ)`. -/
theorem main :
    ∀ n k : ℕ, 0 < k → k < n →
      ∃ θ : SpecialLinearGroup (Fin n) ℂ ≃* SpecialLinearGroup (Fin n) ℂ,
        (∀ g, (θ g : Matrix (Fin n) (Fin n) ℂ) =
          signMatrix n k * (g : Matrix (Fin n) (Fin n) ℂ) * signMatrix n k) ∧
        (∀ g, θ (θ g) = g) ∧ IsRegularMap θ ∧
        ((fixedSubgroup θ : Set (SpecialLinearGroup (Fin n) ℂ)) ⊆ blockH n k) ∧
        blockH n k ⊆
          (Subgroup.normalizer (fixedSubgroup θ : Set (SpecialLinearGroup (Fin n) ℂ)) :
            Set (SpecialLinearGroup (Fin n) ℂ)) := by
  sorry

end OMA.S_mo_136055
