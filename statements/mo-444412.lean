import Mathlib

/-!
# Is 'weak' Strassen Conjecture true?

Source: https://mathoverflow.net/questions/444412
Credit: @MBMMurad

The question: "Strassen conjectured for two tensors T₁ and T₂, rank(T₁ ⊕ T₂) = rank(T₁) + rank(T₂).
This is not generally true according to Yaroslav Shitov's paper. However since rank(T₁ ⊕ T₂) ≥
max(rank(T₁), rank(T₂)), we have rank(T₁ ⊕ T₂) ≥ (1/2)(rank(T₁) + rank(T₂)). [...] I wonder if
there is a constant ε > 0 such that for any T₁ and T₂, rank(T₁ ⊕ T₂) ≥ (1/2 + ε)(rank(T₁) +
rank(T₂))." No answer has been posted.

Formalization notes:
* Strassen's direct sum conjecture concerns 3-tensors; they are taken over `ℂ` (the setting of
  Shitov's counterexample). A tensor of format `a × b × c` is an array
  `Fin a → Fin b → Fin c → ℂ`, and `rank T` is the least `r` such that `T` is a sum of `r`
  decomposable tensors `u ⊗ v ⊗ w` (the set of such `r` contains `a * b * c`, so it is nonempty).
* `dsum T₁ T₂` is the block-diagonal direct sum, of format `(a₁ + a₂) × (b₁ + b₂) × (c₁ + c₂)`:
  it agrees with `T₁` on the first block, with `T₂` on the second, and is zero elsewhere.
-/

namespace OMA.S_mo_444412

/-- A complex 3-tensor of format `a × b × c`. -/
abbrev Tensor3 (a b c : ℕ) : Type := Fin a → Fin b → Fin c → ℂ

/-- The tensor rank: the least `r` with `T = ∑_{l < r} u_l ⊗ v_l ⊗ w_l`. -/
noncomputable def rank {a b c : ℕ} (T : Tensor3 a b c) : ℕ :=
  sInf {r | ∃ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ),
    ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k}

/-- The direct sum `T₁ ⊕ T₂`, block diagonal in all three modes. -/
def dsum {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (T₁ : Tensor3 a₁ b₁ c₁) (T₂ : Tensor3 a₂ b₂ c₂) :
    Tensor3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := fun i j k =>
  Fin.addCases (motive := fun _ => ℂ)
    (fun i₁ => Fin.addCases (motive := fun _ => ℂ)
      (fun j₁ => Fin.addCases (motive := fun _ => ℂ) (fun k₁ => T₁ i₁ j₁ k₁) (fun _ => 0) k)
      (fun _ => 0) j)
    (fun i₂ => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0)
      (fun j₂ => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (fun k₂ => T₂ i₂ j₂ k₂) k) j) i

/-- Some `ε > 0` has `rank (T₁ ⊕ T₂) ≥ (1/2 + ε) (rank T₁ + rank T₂)` for all complex 3-tensors. -/
theorem main : ∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂) := by
  sorry

end OMA.S_mo_444412
