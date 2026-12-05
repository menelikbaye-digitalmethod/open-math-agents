import OMAStatements.S_mo_508592
-- Credit: @LordMike. Shortened from the proof by @lucasfreund2-cmd.
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
Disproof of `mo-508592`: A centralizer coset and distinct eigenvalues.

Counterexample for `n = 4`:
- `A = I + N` where `N` is the 4x4 superdiagonal shift (`E_{0,1} + E_{1,2} + E_{2,3}`),
  invertible with inverse `I - N + N^2 - N^3`.
- `B = I + E_{2,1}`, invertible with inverse `I - E_{2,1}`.

1. `A` and `B` are not simultaneously triangularizable: if `P A P⁻¹ = U` and `P B P⁻¹ = V`
   are upper triangular, then `Q = P⁻¹` satisfies `N Q = Q (U - I)` with `(U - I)^4 = 0`,
   forcing `U` to have `1`s on the diagonal and `Q` to be upper triangular. Then the `(2, 1)`
   entry of `B Q = Q V` gives `Q 1 1 = 0`, contradicting invertibility of `Q`.
2. Any matrix `C` commuting with `A` commutes with `N`, so `C` has column `0` equal to
   `(a, 0, 0, 0)^T` and row `3` equal to `(0, 0, 0, a)` for `a = C 0 0`. Hence `M = C * B`
   also has column `0` equal to `a * e_0` and row `3` equal to `a * e_3^T`. If `P M P⁻¹ = diag d`
   with `d` injective, then both `P e_0` and `e_3^T P⁻¹` must be supported on the unique index
   `i_0` with `d i_0 = a`, giving `(P⁻¹ * P) 3 0 = (P⁻¹) 3 i_0 * P i_0 0 ≠ 0`, contradiction.
-/

namespace OMA.P_mo_508592

open OMA.S_mo_508592

private def matA : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 0, 0;
     0, 1, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

private def matAInv : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, -1, 1, -1;
     0, 1, -1, 1;
     0, 0, 1, -1;
     0, 0, 0, 1]

private def matB : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 1, 1, 0;
     0, 0, 0, 1]

private def matBInv : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, -1, 1, 0;
     0, 0, 0, 1]

private lemma matA_mul_inv : matA * matAInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, matAInv, Matrix.mul_apply, Fin.sum_univ_four]

private lemma matAInv_mul : matAInv * matA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, matAInv, Matrix.mul_apply, Fin.sum_univ_four]

private lemma matB_mul_inv : matB * matBInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matB, matBInv, Matrix.mul_apply, Fin.sum_univ_four]

private lemma matBInv_mul : matBInv * matB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matB, matBInv, Matrix.mul_apply, Fin.sum_univ_four]

private def unitA : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨matA, matAInv, matA_mul_inv, matAInv_mul⟩

private def unitB : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨matB, matBInv, matB_mul_inv, matBInv_mul⟩

private lemma matN_pow_four : (matA - 1) ^ 4 = 0 := by
  have h2 : (matA - 1) * (matA - 1) = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA, Matrix.mul_apply, Fin.sum_univ_four]
  have h4 : (matA - 1) ^ 4 = ((matA - 1) * (matA - 1)) * ((matA - 1) * (matA - 1)) := by
    calc (matA - 1) ^ 4 = (matA - 1) ^ (2 + 2) := rfl
      _ = (matA - 1) ^ 2 * (matA - 1) ^ 2 := pow_add (matA - 1) 2 2
      _ = ((matA - 1) * (matA - 1)) * ((matA - 1) * (matA - 1)) := by rw [sq]
  rw [h4, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma upper_diag_mul {X Y : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X.IsUpperTriangular) (hY : Y.IsUpperTriangular) (i : Fin 4) :
    (X * Y) i i = X i i * Y i i := by
  replace hX : ∀ i j : Fin 4, j < i → X i j = 0 := hX
  replace hY : ∀ i j : Fin 4, j < i → Y i j = 0 := hY
  rw [Matrix.mul_apply]
  fin_cases i <;>
    simp [Fin.sum_univ_four,
      hX,
      hY]

private lemma upper_sub_one_diag_zero {U : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : U.IsUpperTriangular) (hpow : (U - 1) ^ 4 = 0) (i : Fin 4) :
    U i i = 1 := by
  have hW : (U - 1).IsUpperTriangular := by
    intro r c hcr
    have hne : r ≠ c := ne_of_gt hcr
    simp only [Matrix.sub_apply, Matrix.one_apply, hU hcr, hne, ite_false, sub_zero]
  have hW2 : ((U - 1) * (U - 1)).IsUpperTriangular := by
    intro r c hcr
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rcases lt_or_ge c k with hck | hkc
    · rw [hW hck, mul_zero]
    · have hkr : k < r := lt_of_le_of_lt hkc hcr
      rw [hW hkr, zero_mul]
  have h4 : (U - 1) ^ 4 = ((U - 1) * (U - 1)) * ((U - 1) * (U - 1)) := by
    calc (U - 1) ^ 4 = (U - 1) ^ (2 + 2) := rfl
      _ = (U - 1) ^ 2 * (U - 1) ^ 2 := pow_add (U - 1) 2 2
      _ = ((U - 1) * (U - 1)) * ((U - 1) * (U - 1)) := by rw [sq]
  have hi : ((U - 1) ^ 4 : Matrix (Fin 4) (Fin 4) ℂ) i i = 0 := by rw [hpow]; rfl
  rw [h4, upper_diag_mul hW2 hW2 i, upper_diag_mul hW hW i] at hi
  have hz : (U - 1) i i = 0 := by
    rcases mul_eq_zero.mp hi with h | h <;> exact (mul_self_eq_zero.mp h)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hz
  exact sub_eq_zero.mp hz

private lemma not_simul_tri : ¬ SimultaneouslyTriangularizable matA matB := by
  rintro ⟨P, hU, hV⟩
  set U := P.val * matA * (P⁻¹).val
  set V := P.val * matB * (P⁻¹).val
  set Q := (P⁻¹).val
  have hPQ : P.val * Q = 1 := P.mul_inv
  have hQP : Q * P.val = 1 := P.inv_mul
  have hWpow : (U - 1) ^ 4 = 0 := by
    have hconj : U - 1 = P.val * (matA - 1) * Q := by
      dsimp only [U]
      calc P.val * matA * Q - 1
          = P.val * matA * Q - P.val * 1 * Q := by rw [mul_one, hPQ]
        _ = P.val * (matA - 1) * Q := by rw [mul_sub, sub_mul]
    have hstep : ∀ k : ℕ, (P.val * (matA - 1) * Q) ^ k = P.val * (matA - 1) ^ k * Q := by
      intro k
      induction k with
      | zero => simp [hPQ]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc P.val * (matA - 1) ^ k * Q * (P.val * (matA - 1) * Q)
            = P.val * (matA - 1) ^ k * (Q * P.val) * (matA - 1) * Q := by simp [Matrix.mul_assoc]
          _ = P.val * ((matA - 1) ^ k * (matA - 1)) * Q := by rw [hQP, mul_one]; simp [Matrix.mul_assoc]
    rw [hconj, hstep 4, matN_pow_four, mul_zero, zero_mul]
  have hU0 := upper_sub_one_diag_zero hU hWpow 0
  replace hU : ∀ i j : Fin 4, j < i → U i j = 0 := hU
  replace hV : ∀ i j : Fin 4, j < i → V i j = 0 := hV
  have hU1 := upper_sub_one_diag_zero hU hWpow 1
  have hU2 := upper_sub_one_diag_zero hU hWpow 2
  have hAQ : matA * Q = Q * U := by
    dsimp only [U]
    calc matA * Q = (Q * P.val) * matA * Q := by rw [hQP, one_mul]
      _ = Q * (P.val * matA * Q) := by simp [Matrix.mul_assoc]
  have hBQ : matB * Q = Q * V := by
    dsimp only [V]
    calc matB * Q = (Q * P.val) * matB * Q := by rw [hQP, one_mul]
      _ = Q * (P.val * matB * Q) := by simp [Matrix.mul_assoc]
  have hAQ_entry := fun i j => congrFun (congrFun hAQ i) j
  have h10 : Q 1 0 = 0 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_four, hU0,
      hU] using hAQ_entry 0 0
  have h20 : Q 2 0 = 0 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_four, hU0, h10,
      hU] using hAQ_entry 1 0
  have h30 : Q 3 0 = 0 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_four, hU0, h20,
      hU] using hAQ_entry 2 0
  have h21 : Q 2 1 = 0 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_four, hU1, h10,
      hU] using hAQ_entry 1 1
  have h31 : Q 3 1 = 0 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_four, hU1, h20, h21,
      hU] using hAQ_entry 2 1
  have h32 : Q 3 2 = 0 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_four, hU2, h20, h21,
      hU] using hAQ_entry 2 2
  have hQ11 : Q 1 1 = 0 := by
    simpa [matB, Matrix.mul_apply, Fin.sum_univ_four, h20, h21,
      hV] using congrFun (congrFun hBQ 2) 1
  -- Now Q has column 0 supported at row 0, and column 1 has Q 1 1 = Q 2 1 = Q 3 1 = 0,
  -- so row 1 of Q * P = 1 cannot equal 1 at (1, 1)? Look at (P * Q) 1 1 and (Q * P) — use P * Q = 1!
  -- Actually (Q * P) 1 0, better: since Q is upper triangular, P * Q = 1 forces P to be upper triangular,
  -- OR even simpler: look at (P * Q) 1 1? No, look at row 1 of Q * P: no, look at col 0 and col 1 of Q!
  -- Q e_1 = Q 0 1 * e_0 and Q e_0 = Q 0 0 * e_0!
  -- Wait: P * (Q e_0) = e_0 and P * (Q e_1) = e_1!
  -- So Q 0 0 * (P e_0) = e_0 and Q 0 1 * (P e_0) = e_1!
  -- Evaluating at index 1 gives 0 = Q 0 1 * (P 1 0) and Q 0 0 * (P 1 0) = 0,
  -- wait: multiply e_1 = Q 0 1 * (P e_0) by Q 0 0: Q 0 0 * e_1 = Q 0 1 * (Q 0 0 * P e_0) = Q 0 1 * e_0!
  -- Evaluate at coord 0 and coord 1: Q 0 0 = 0 (at coord 1) and Q 0 1 = 0? Wait at coord 1: Q 0 0 * 1 = Q 0 1 * 0 = 0!
  -- Then Q 0 0 = 0 AND Q 1 0 = Q 2 0 = Q 3 0 = 0 => (P * Q) 0 0 = 0 != 1!!
  have hPQ00 : P.val 0 0 * Q 0 0 = 1 := by
    have h := congrFun (congrFun hPQ 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq, h10, h20, h30] at h
    simpa using h
  have hPQ10 : P.val 1 0 * Q 0 0 = 0 := by
    have h := congrFun (congrFun hPQ 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 0),
      h10, h20, h30] at h
    simpa using h
  have hPQ11 : P.val 1 0 * Q 0 1 = 1 := by
    have h := congrFun (congrFun hPQ 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq, hQ11, h21, h31] at h
    simpa using h
  have hQ00_ne : Q 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one hPQ00
  have hP10_zero : P.val 1 0 = 0 := (mul_eq_zero.mp hPQ10).resolve_right hQ00_ne
  rw [hP10_zero, zero_mul] at hPQ11
  exact zero_ne_one hPQ11

private lemma centralizer_not_distinct_diag (C : (Matrix (Fin 4) (Fin 4) ℂ)ˣ)
    (hcomm : Commute C.val matA) : ¬ DistinctDiagonalizable (C.val * matB) := by
  rintro ⟨P, d, hd_inj, hdiag⟩
  have hCA : C.val * matA = matA * C.val := hcomm
  have hCA_entry := fun i j => congrFun (congrFun hCA i) j
  have hC10 : C.val 1 0 = 0 := by
    have h := hCA_entry 0 0
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four] at h
    have : C.val 0 0 = C.val 0 0 + C.val 1 0 := by simpa using h
    exact (add_left_cancel (by simpa [add_zero] using this.symm : C.val 0 0 + C.val 1 0 = C.val 0 0 + 0))
  have hC20 : C.val 2 0 = 0 := by
    have h := hCA_entry 1 0
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four, hC10] at h
    simpa using h.symm
  have hC30 : C.val 3 0 = 0 := by
    have h := hCA_entry 2 0
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four, hC20] at h
    simpa using h.symm
  have hC31 : C.val 3 1 = 0 := by
    have h := hCA_entry 3 2
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four] at h
    have : C.val 3 1 + C.val 3 2 = C.val 3 2 := by simpa using h
    exact add_eq_right.mp this
  have hC32 : C.val 3 2 = 0 := by
    have h := hCA_entry 3 3
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four] at h
    have : C.val 3 2 + C.val 3 3 = C.val 3 3 := by simpa using h
    exact add_eq_right.mp this
  have hC00_11 : C.val 0 0 = C.val 1 1 := by
    have h := hCA_entry 0 1
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four] at h
    have : C.val 0 0 + C.val 0 1 = C.val 0 1 + C.val 1 1 := by simpa using h
    rw [add_comm (C.val 0 0)] at this
    exact add_left_cancel this
  have hC11_22 : C.val 1 1 = C.val 2 2 := by
    have h := hCA_entry 1 2
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four] at h
    have : C.val 1 1 + C.val 1 2 = C.val 1 2 + C.val 2 2 := by simpa using h
    rw [add_comm (C.val 1 1)] at this
    exact add_left_cancel this
  have hC22_33 : C.val 2 2 = C.val 3 3 := by
    have h := hCA_entry 2 3
    simp [matA, Matrix.mul_apply, Fin.sum_univ_four] at h
    have : C.val 2 2 + C.val 2 3 = C.val 2 3 + C.val 3 3 := by simpa using h
    rw [add_comm (C.val 2 2)] at this
    exact add_left_cancel this
  set a : ℂ := C.val 0 0
  have hC33 : C.val 3 3 = a := (hC00_11.trans (hC11_22.trans hC22_33)).symm
  set M := C.val * matB
  have hMcol0 : ∀ r : Fin 4, M r 0 = if r = 0 then a else 0 := by
    intro r
    fin_cases r <;>
      simp [M, matB, Matrix.mul_apply, Fin.sum_univ_four, a, hC10, hC20, hC30]
  have hMrow3 : ∀ c : Fin 4, M 3 c = if c = 3 then a else 0 := by
    intro c
    fin_cases c <;>
      simp [M, matB, Matrix.mul_apply, Fin.sum_univ_four, hC30, hC31, hC32, hC33]
  have hPM : P.val * M = Matrix.diagonal d * P.val := by
    calc P.val * M = P.val * M * ((P⁻¹).val * P.val) := by rw [P.inv_mul, mul_one]
      _ = (P.val * M * (P⁻¹).val) * P.val := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal d * P.val := by rw [hdiag]
  have hMQ : M * (P⁻¹).val = (P⁻¹).val * Matrix.diagonal d := by
    calc M * (P⁻¹).val = ((P⁻¹).val * P.val) * M * (P⁻¹).val := by rw [P.inv_mul, one_mul]
      _ = (P⁻¹).val * (P.val * M * (P⁻¹).val) := by simp [Matrix.mul_assoc]
      _ = (P⁻¹).val * Matrix.diagonal d := by rw [hdiag]
  -- Every k satisfies d k * P k 0 = P k 0 * a, and (P⁻¹) 3 k * d k = a * (P⁻¹) 3 k.
  have hP_eig : ∀ k : Fin 4, (d k - a) * P.val k 0 = 0 := by
    intro k
    have h := congrFun (congrFun hPM k) 0
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hL : (∑ x : Fin 4, P.val k x * M x 0) = P.val k 0 * a := by
      simp [hMcol0]
    have hR : (∑ x : Fin 4, Matrix.diagonal d k x * P.val x 0) = d k * P.val k 0 := by
      simp [Matrix.diagonal_apply]
    rw [hL, hR] at h
    calc (d k - a) * P.val k 0 = d k * P.val k 0 - P.val k 0 * a := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have hQ_eig : ∀ k : Fin 4, (P⁻¹).val 3 k * (d k - a) = 0 := by
    intro k
    have h := congrFun (congrFun hMQ 3) k
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hL : (∑ x : Fin 4, M 3 x * (P⁻¹).val x k) = a * (P⁻¹).val 3 k := by
      simp [hMrow3]
    have hR : (∑ x : Fin 4, (P⁻¹).val 3 x * Matrix.diagonal d x k) = (P⁻¹).val 3 k * d k := by
      simp [Matrix.diagonal_apply]
    rw [hL, hR] at h
    calc (P⁻¹).val 3 k * (d k - a) = (P⁻¹).val 3 k * d k - a * (P⁻¹).val 3 k := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  -- Find i0 with P i0 0 != 0 (since (P⁻¹ * P) 0 0 = 1)
  have hex_i : ∃ i : Fin 4, P.val i 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h00 := congrFun (congrFun P.inv_mul 0) 0
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have hzero : (∑ x : Fin 4, (P⁻¹).val 0 x * P.val x 0) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [hall x, mul_zero]
    rw [hzero] at h00
    exact zero_ne_one h00
  -- Find j0 with (P⁻¹) 3 j0 != 0 (since (P⁻¹ * P) 3 3 = 1)
  have hex_j : ∃ j : Fin 4, (P⁻¹).val 3 j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h33 := congrFun (congrFun P.inv_mul 3) 3
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h33
    have hzero : (∑ x : Fin 4, (P⁻¹).val 3 x * P.val x 3) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [hall x, zero_mul]
    rw [hzero] at h33
    exact zero_ne_one h33
  obtain ⟨i0, hi0⟩ := hex_i
  obtain ⟨j0, hj0⟩ := hex_j
  have hdi0 : d i0 = a := sub_eq_zero.mp ((mul_eq_zero.mp (hP_eig i0)).resolve_right hi0)
  have hdj0 : d j0 = a := sub_eq_zero.mp ((mul_eq_zero.mp (hQ_eig j0)).resolve_left hj0)
  have hij : i0 = j0 := hd_inj (hdi0.trans hdj0.symm)
  subst hij
  have hother : ∀ k : Fin 4, k ≠ i0 → P.val k 0 = 0 := by
    intro k hk
    have hne : d k - a ≠ 0 := sub_ne_zero.mpr (fun heq => hk (hd_inj (heq.trans hdi0.symm)))
    exact (mul_eq_zero.mp (hP_eig k)).resolve_left hne
  have h30 := congrFun (congrFun P.inv_mul 3) 0
  simp only [Matrix.mul_apply, Matrix.one_apply_ne (by decide : (3 : Fin 4) ≠ 0)] at h30
  have hsum : (∑ x : Fin 4, (P⁻¹).val 3 x * P.val x 0) = (P⁻¹).val 3 i0 * P.val i0 0 := by
    rw [Finset.sum_eq_single i0]
    · intro k _ hk
      rw [hother k hk, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  rw [hsum] at h30
  exact mul_ne_zero hj0 hi0 h30

end OMA.P_mo_508592

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508592.main) := by
  intro h
  obtain ⟨C, hcomm, hdiag⟩ :=
    h 4 (by decide) OMA.P_mo_508592.unitA OMA.P_mo_508592.unitB OMA.P_mo_508592.not_simul_tri
  exact OMA.P_mo_508592.centralizer_not_distinct_diag C hcomm hdiag
