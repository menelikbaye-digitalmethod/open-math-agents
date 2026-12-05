import OMAStatements.S_mo_103986
import Mathlib

open OMA.S_mo_103986 Polynomial

private def conv (l : List ℕ) : List ℕ :=
  (List.range (l.length + 2)).map fun k => ∑ i ∈ Finset.range 3, if i ≤ k then l.getD (k - i) 0 else 0

private def row : ℕ → List ℕ
  | 0 => [1]
  | d + 1 => conv (row d)

theorem OMA.solution : type_of% @OMA.S_mo_103986.main := by
  intro h
  have rc (d : ℕ) : ∀ k, ((∑ i ∈ Finset.range 3, (X : Polynomial ℕ) ^ i) ^ d).coeff k = (row d).getD k 0 := by
    induction d with
    | zero => rintro (_ | k) <;> simp [row, coeff_one]
    | succ d ih =>
      intro k; rw [pow_succ', Finset.sum_mul, finsetSum_coeff, row]
      have cg : (conv (row d)).getD k 0 = ∑ i ∈ Finset.range 3, if i ≤ k then (row d).getD (k - i) 0 else 0 := by
        unfold conv; by_cases hk : k < (row d).length + 2
        · rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp
        · rw [List.getD_eq_default _ _ (by simp; omega)]
          exact (Finset.sum_eq_zero fun i hi => by
            split_ifs <;> [exact List.getD_eq_default _ _ (by simp at hi; omega); rfl]).symm
      rw [cg]; exact Finset.sum_congr rfl fun i _ => by rw [coeff_X_pow_mul', ih]
  have hM : 9513228123 ≤ M 2 23 := by
    rw [show 9513228123 = (row 23).getD 23 0 by decide +kernel, ← rc]
    exact Finset.le_sup (f := fun k => ((∑ i ∈ Finset.range 3, (X : Polynomial ℕ) ^ i) ^ 23).coeff k)
      (Finset.mem_range.2 (by decide))
  have hC : OMA.S_mo_103986.C 2 23 ≤ 3155170590 := by unfold OMA.S_mo_103986.C; decide +kernel
  have h1 := h 2 23
  rw [show Nat.choose (2 + 1) ((2 + 1) / 2) = 3 by decide] at h1
  omega
