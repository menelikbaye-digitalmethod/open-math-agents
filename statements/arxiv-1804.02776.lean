import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1804_02776

abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)

abbrev OrderedTuple (k n : ℕ) := Fin k ↪ Fin n

def permutationSign {n : ℕ} (σ : Permutation n) : ℝ :=
  if Equiv.Perm.sign σ = 1 then 1 else -1

def tupleAction {k n : ℕ} (σ : Permutation n) (v : OrderedTuple k n) : OrderedTuple k n :=
  ⟨fun i => σ (v i), σ.injective.comp v.injective⟩

/-- The gap on a subspace as the infimum of unit-vector Laplacian energies. -/
noncomputable def gap {n : ℕ} {V : Type} [Fintype V]
    (w : Permutation n → ℝ) (act : Permutation n → V → V) (twist : Permutation n → ℝ)
    (admissible : (V → ℝ) → Prop) : ℝ :=
  sInf {r : ℝ | ∃ f : V → ℝ, (∑ v, (f v) ^ 2) = 1 ∧ admissible f ∧
    r = (∑ σ, w σ * ∑ v, (f (act σ v) - twist σ * f v) ^ 2) / 2}

/-- The regular action omits both the trivial and sign representations. -/
noncomputable def regularGap {n : ℕ} (w : Permutation n → ℝ) : ℝ :=
  gap w (fun σ g => g * σ) (fun _ => 1)
    (fun f => (∑ g, f g) = 0 ∧ (∑ g, permutationSign g * f g) = 0)

/-- Each tuple action omits its constant functions. -/
noncomputable def tupleGap {n : ℕ} (k : ℕ) (w : Permutation n → ℝ) (signed : Bool) : ℝ :=
  gap w (tupleAction (k := k)) (fun σ => if signed then permutationSign σ else 1)
    (fun f => (∑ v, f v) = 0)

/-- Kozma–Puder Conjecture 1.11 of https://arxiv.org/html/1804.02776. -/
theorem main :
    ∃ (k : ℕ) (c : ℝ) (N : ℕ), 4 ≤ k ∧ 0 < c ∧ c < 1 ∧ k + 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        ∀ w : Permutation n → ℝ, (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
          c * min (tupleGap k w false) (tupleGap k w true) ≤ regularGap w := by
  sorry

end OMA.S_arxiv_1804_02776
