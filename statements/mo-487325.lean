import Mathlib
/-! # How can I define an invariant inner product on a Schur module?
https://mathoverflow.net/questions/487325

Use the standard Hermitian structure on `ℂⁿ` and the orthonormal tensor-word basis of
its tensor power with factors indexed by the boxes of the diagram. The Schur module
is the image of the unnormalized Young symmetrizer, in the convention of row
symmetrization after column antisymmetrization. No normalization of the tableau
vectors is made. -/
namespace OMA.S_mo_487325
open scoped BigOperators ComplexConjugate
noncomputable section
variable {r n : ℕ}
abbrev Cell (l : Fin r → ℕ) := (i : Fin r) × Fin (l i)
abbrev Word (l : Fin r → ℕ) (n : ℕ) := Cell l → Fin n
abbrev Tensor (l : Fin r → ℕ) (n : ℕ) := EuclideanSpace ℂ (Word l n)
abbrev Rows (l : Fin r → ℕ) := {p : Equiv.Perm (Cell l) // ∀ i, (p i).1 = i.1}
abbrev Cols (l : Fin r → ℕ) := {p : Equiv.Perm (Cell l) // ∀ i, (p i).2.val = i.2.val}
def signC {l : Fin r → ℕ} (p : Cols l) : ℂ := ((Equiv.Perm.sign p.val : ℤˣ) : ℤ)
def young {l : Fin r → ℕ} : Tensor l n →ₗ[ℂ] Tensor l n where
  toFun x := WithLp.toLp 2 fun w => ∑ a : Rows l, ∑ b : Cols l, signC b * x (w ∘ a.val ∘ b.val)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext w
    change (∑ a : Rows l, ∑ b : Cols l, signC b * (x (w ∘ a.val ∘ b.val) + y (w ∘ a.val ∘ b.val))) = _
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    funext w
    change (∑ a : Rows l, ∑ b : Cols l, signC b * (c * x (w ∘ a.val ∘ b.val))) = c * (∑ a : Rows l, ∑ b : Cols l, signC b * x (w ∘ a.val ∘ b.val))
    simp only [Finset.mul_sum, mul_left_comm (signC _) c]
def schur (l : Fin r → ℕ) (n : ℕ) : Submodule ℂ (Tensor l n) := LinearMap.range young
def tableVec {l : Fin r → ℕ} (t : Word l n) : schur l n := ⟨young (WithLp.toLp 2 fun w => if w = t then 1 else 0), LinearMap.mem_range.mpr ⟨_, rfl⟩⟩
def coeff {l : Fin r → ℕ} (t w : Word l n) : ℂ := ∑ a : Rows l, ∑ b : Cols l, if w ∘ a.val ∘ b.val = t then signC b else 0
def SS {l : Fin r → ℕ} (t : Word l n) : Prop := (∀ i j, i.1 = j.1 → i.2.val ≤ j.2.val → t i ≤ t j) ∧ (∀ i j, i.2.val = j.2.val → i.1 < j.1 → t i < t j)
abbrev Tableau (l : Fin r → ℕ) (n : ℕ) := {t : Word l n // SS t}
noncomputable instance (l : Fin r → ℕ) (n : ℕ) : Fintype (Tableau l n) := Fintype.ofFinite _
def gram {l : Fin r → ℕ} (t s : Tableau l n) : ℂ := ∑ w, conj (coeff t.val w) * coeff s.val w
def kernel {l : Fin r → ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (w v : Word l n) := ∏ i, U (w i) (v i)
def act {l : Fin r → ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (x : Tensor l n) : Tensor l n := WithLp.toLp 2 fun w => ∑ v, kernel U w v * x v
/-- The tensor Hermitian product restricts to a unitary-invariant product on the Schur module.
Its Gram matrix in the semistandard tableau vectors is given by signed word counts. -/
theorem main : ∀ {r n : ℕ} (l : Fin r → ℕ), Antitone l → (∀ i, 0 < l i) → 0 < n →
 (∀ (U : Matrix (Fin n) (Fin n) ℂ), (∀ i j, ∑ k, conj (U k i) * U k j = if i = j then 1 else 0) →
 (∀ x : schur l n, act U x.val ∈ schur l n) ∧ (∀ x y : schur l n, inner ℂ (act U x.val) (act U y.val) = inner ℂ x y)) ∧
 (∀ t s : Tableau l n, inner ℂ (tableVec t.val) (tableVec s.val) = gram t s) := by sorry
end
end OMA.S_mo_487325
