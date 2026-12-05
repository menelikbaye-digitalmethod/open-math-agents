import OMAStatements.S_oeis_a006702
import Mathlib

/-! Reduction oeis-a006702.R1 of A006702 (convergents of sqrt n satisfy
b(k+2m) = 2 a(n) b(k+m) - (-1)^m b(k)).

Proved here: the whole linear-recurrence part. From periodicity of the partial quotients
(from index 1, period m) the transfer matrices over one period are all conjugate, so they share
trace T and determinant (-1)^m, and Cayley-Hamilton gives
b(k+2m) = T b(k+m) - (-1)^m b(k) for numerators and denominators and every k, with
T = q_m + p_(m-1) - a_0 q_(m-1).

Left over: H1, Lagrange's theorem (the partial quotients of sqrt n are periodic from index 1),
and H2, the Pell identification: that trace equals twice the least x with x^2 - n y^2 = +-1. -/

namespace OMA.R_oeis_a006702_R1

open OMA.S_oeis_a006702

/-- Lagrange: the partial quotients of `sqrt n` are periodic from index 1. -/
def H1 : Prop := ∀ n : ℕ, ¬ IsSquare n → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
  cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k

/-- Pell: the trace of the period matrix is twice the least solution `x`. -/
def H2 : Prop := ∀ n : ℕ, ¬ IsSquare n →
  convDen (Real.sqrt n) (cfPeriod n) + convNum (Real.sqrt n) (cfPeriod n - 1)
    - cfCoeff (Real.sqrt n) 0 * convDen (Real.sqrt n) (cfPeriod n - 1) = 2 * (a n : ℤ)

lemma ch (X : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (X * X) i j = X.trace * X i j - X.det * (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma tr_conj (c : ℤ) (X Y : Matrix (Fin 2) (Fin 2) ℤ)
    (h : !![c, 1; 1, 0] * X = Y * !![c, 1; 1, 0]) : X.trace = Y.trace := by
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  have e11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e10 e01 e11
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  linear_combination e10 + e01 - c * e11

lemma per (A : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (m : ℕ) (hA : ∀ k, A (k + m) = A k)
    (cA : ℕ → ℤ) (hAc : ∀ k, A k = !![cA k, 1; 1, 0])
    (R : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℤ) (hR0 : ∀ k, R k 0 = 1)
    (hRs : ∀ k j, R k (j + 1) = R k j * A (k + j))
    (V : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (hV : ∀ k, V (k + 1) = V k * A k) :
    (∀ k j, V (k + j) = V k * R k j) ∧
    ∀ k i j, V (k + 2 * m) i j = (R 0 m).trace * V (k + m) i j - (-1 : ℤ) ^ m * V k i j := by
  have L1 : ∀ k j, V (k + j) = V k * R k j := by
    intro k j
    induction j with
    | zero => simp [hR0]
    | succ j ih =>
      show V (k + j + 1) = _
      rw [hV, ih, hRs, mul_assoc]
  have L2 : ∀ j k, R (k + m) j = R k j := by
    intro j
    induction j with
    | zero => intro k; rw [hR0, hR0]
    | succ j ih =>
      intro k
      rw [hRs, hRs, ih, show k + m + j = k + j + m by omega, hA]
  have L3 : ∀ j k, A k * R (k + 1) j = R k (j + 1) := by
    intro j
    induction j with
    | zero => intro k; rw [hR0, hRs, hR0]; simp
    | succ j ih =>
      intro k
      rw [hRs (k + 1) j, ← mul_assoc, ih k, hRs k (j + 1), show k + 1 + j = k + (j + 1) by omega]
  have L4 : ∀ k, (R (k + 1) m).trace = (R k m).trace := by
    intro k
    apply tr_conj (cA k)
    rw [← hAc, L3, hRs, hA]
  have L5 : ∀ k, (R k m).trace = (R 0 m).trace := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [L4, ih]
  have L6 : ∀ k j, (R k j).det = (-1 : ℤ) ^ j := by
    intro k j
    induction j with
    | zero => simp [hR0]
    | succ j ih =>
      rw [hRs, Matrix.det_mul, ih, hAc]
      simp [Matrix.det_fin_two, pow_succ]
  refine ⟨L1, fun k i j => ?_⟩
  have h1 := L1 k m
  have h2 := L1 (k + m) m
  rw [L2] at h2
  have e : V (k + 2 * m) = V k * (R k m * R k m) := by
    rw [show k + 2 * m = k + m + m by ring, h2, h1, mul_assoc]
  have c0 := ch (R k m) 0 j
  have c1 := ch (R k m) 1 j
  rw [L5, L6] at c0 c1
  rw [e, h1]
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two] at c0 c1 ⊢
    linear_combination (V k i 0) * c0 + (V k i 1) * c1
  · simp [Matrix.mul_apply, Fin.sum_univ_two] at c0 c1 ⊢
    linear_combination (V k i 0) * c0 + (V k i 1) * c1

lemma key (c p q : ℕ → ℤ) (m : ℕ) (hm : 0 < m) (T : ℤ)
    (hc : ∀ k, 1 ≤ k → c (k + m) = c k)
    (hp0 : p 0 = c 0) (hp1 : p 1 = c 1 * c 0 + 1)
    (hp : ∀ k, p (k + 2) = c (k + 2) * p (k + 1) + p k)
    (hq0 : q 0 = 1) (hq1 : q 1 = c 1)
    (hq : ∀ k, q (k + 2) = c (k + 2) * q (k + 1) + q k)
    (hT : q m + p (m - 1) - c 0 * q (m - 1) = T) (k : ℕ) :
    p (k + 2 * m) = T * p (k + m) - (-1) ^ m * p k ∧
    q (k + 2 * m) = T * q (k + m) - (-1) ^ m * q k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hT
  obtain ⟨V, hV0, hVs⟩ : ∃ V : ℕ → Matrix (Fin 2) (Fin 2) ℤ, V 0 = !![c 0, 1; 1, 0] ∧
      ∀ j, V (j + 1) = !![p (j + 1), p j; q (j + 1), q j] :=
    ⟨fun j => match j with
      | 0 => !![c 0, 1; 1, 0]
      | j + 1 => !![p (j + 1), p j; q (j + 1), q j], rfl, fun _ => rfl⟩
  obtain ⟨R, hR0, hRs⟩ : ∃ R : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℤ, (∀ k, R k 0 = 1) ∧
      ∀ k j, R k (j + 1) = R k j * !![c (k + j + 1), 1; 1, 0] :=
    ⟨fun k j => Nat.rec 1 (fun i X => X * !![c (k + i + 1), 1; 1, 0]) j,
      fun _ => rfl, fun _ _ => rfl⟩
  have hV : ∀ j, V (j + 1) = V j * !![c (j + 1), 1; 1, 0] := by
    intro j
    cases j with
    | zero =>
      rw [hVs, hV0]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hp0, hp1, hq0, hq1] <;> ring
    | succ j =>
      rw [hVs, hVs]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq] <;> ring
  have hA : ∀ j, (!![c (j + (m' + 1) + 1), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      = !![c (j + 1), 1; 1, 0] := by
    intro j
    rw [show j + (m' + 1) + 1 = j + 1 + (m' + 1) by omega, hc (j + 1) (by omega)]
  obtain ⟨L1, hmain⟩ := per (fun j => !![c (j + 1), 1; 1, 0]) (m' + 1) hA (fun j => c (j + 1))
    (fun _ => rfl) R hR0 hRs V hV
  have htr : (R 0 (m' + 1)).trace = T := by
    have h := L1 0 (m' + 1)
    rw [zero_add, hVs, hV0] at h
    have e10 := congrFun (congrFun h 1) 0
    have e01 := congrFun (congrFun h 0) 1
    have e11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e10 e01 e11
    rw [Matrix.trace_fin_two]
    linear_combination hT - e10 - e01 + c 0 * e11
  have e01 := hmain (k + 1) 0 1
  have e11 := hmain (k + 1) 1 1
  rw [htr, show k + 1 + 2 * (m' + 1) = k + 2 * (m' + 1) + 1 by ring,
    show k + 1 + (m' + 1) = k + (m' + 1) + 1 by ring, hVs, hVs, hVs] at e01 e11
  simp at e01 e11
  exact ⟨by linear_combination e01, by linear_combination e11⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006702.main := by
  intro h1 h2 n hn
  have hmem : cfPeriod n ∈ {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
      cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k} := by
    unfold cfPeriod
    rw [if_neg hn]
    obtain ⟨m0, hm0⟩ := h1 n hn
    exact Nat.sInf_mem ⟨m0, hm0⟩
  have hk := key (cfCoeff (Real.sqrt n)) (convNum (Real.sqrt n)) (convDen (Real.sqrt n))
    (cfPeriod n) hmem.1 (2 * (a n : ℤ)) hmem.2 rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl)
    (h2 n hn)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · exact_mod_cast (hk k).2
  · exact_mod_cast (hk k).1

end OMA.R_oeis_a006702_R1
