import OMAStatements.S_mo_389414
import Mathlib

open OMA.S_mo_389414

theorem OMA.prodzpow {ι : Type*} (s : Finset ι) (x : OMA.S_mo_389414.Coeff) (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

theorem OMA.wsum (n : ℕ) : ∑ i : Fin (n+1), weight n i = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n+1)) (weight n)
  have h2 : ∀ i : Fin (n+1), weight n (Fin.revPerm i) = - weight n i := by
    intro i
    simp only [weight, Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt
    push_cast [show i.val ≤ n by omega, Nat.sub_add_comm]
    omega
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

theorem OMA.triang (n : ℕ) : (rMatrix n).BlockTriangular id := by
  intro out inp hlt
  simp only [id] at hlt
  unfold rMatrix
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k hk
  unfold ladderEntry
  rcases hO : ofLex out with ⟨i', j'⟩
  rcases hI : ofLex inp with ⟨i, j⟩
  have : inp = toLex (i, j) := by rw [← hI]; rfl
  have : out = toLex (i', j') := by rw [← hO]; rfl
  subst inp out
  rw [Prod.Lex.lt_iff] at hlt
  simp only
  rw [if_neg]
  intro ⟨h1, h2⟩
  rcases hlt with h | ⟨h, h'⟩
  · simp only [ofLex_toLex, Fin.lt_def] at h; omega
  · simp only [ofLex_toLex, Fin.lt_def, Fin.ext_iff] at h h'; omega

theorem OMA.diag (n : ℕ) (x : Index n) :
    rMatrix n x x = rootQ ^ (weight n (ofLex x).1 * weight n (ofLex x).2) := by
  unfold rMatrix
  rw [Finset.sum_eq_single 0]
  · simp [ladderEntry, qFactorial]
  · intro k _ hk
    unfold ladderEntry
    simp only
    rw [if_neg]
    omega
  · intro h; simp at h

theorem OMA.solution : type_of% @OMA.S_mo_389414.main := by
  intro n
  rw [Matrix.det_of_isUpperTriangular (triang n)]
  simp only [diag]
  have hx : rootQ ≠ 0 := RatFunc.X_ne_zero
  rw [prodzpow _ _ hx]
  have : ∑ x : Index n, weight n (ofLex x).1 * weight n (ofLex x).2
      = ∑ x : Fin (n+1) × Fin (n+1), weight n x.1 * weight n x.2 := rfl
  rw [this, Fintype.sum_prod_type, ← Finset.sum_mul_sum, wsum]
  simp

