import OMAStatements.S_mo_330082
import Mathlib

namespace InvHankel

open Finset Matrix OMA.S_mo_330082

/-- `x^i = Σ_k L i k He_k(x-1)` -/
def L (i k : ℕ) : ℚ := (i.choose k : ℚ) * I (i - k)

lemma L_rec0 (i : ℕ) : L (i+1) 0 = L i 0 + L i 1 := by
  unfold L
  rcases i with _ | i
  · simp [I]
  · simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.add_sub_cancel]
    rw [show I (i+1+1) = I (i+1) + (i+1) * I i from rfl]; push_cast; ring

lemma L_rec (i k : ℕ) : L (i+1) (k+1) = L i k + L i (k+1) + (k+2) * L i (k+2) := by
  unfold L
  rcases Nat.lt_trichotomy i (k+1) with h | h | h
  · rcases Nat.lt_or_ge i k with h' | h'
    · rw [Nat.choose_eq_zero_of_lt (show i+1 < k+1 by omega), Nat.choose_eq_zero_of_lt h',
        Nat.choose_eq_zero_of_lt (show i < k+1 by omega), Nat.choose_eq_zero_of_lt (show i < k+2 by omega)]
      simp
    · obtain rfl : i = k := by omega
      simp [Nat.choose_eq_zero_of_lt]
  · subst h
    rw [Nat.choose_eq_zero_of_lt (show k+1 < k+2 by omega), show k+1+1-(k+1) = 1 by omega,
      show k+1-k = 1 by omega, show k+1-(k+1) = 0 by omega, Nat.choose_succ_self_right,
      Nat.choose_succ_self_right, Nat.choose_self]
    simp [I]
  · obtain ⟨d, rfl⟩ : ∃ d, i = k + 2 + d := ⟨i - (k+2), by omega⟩
    rw [show k+2+d+1-(k+1) = d+2 by omega, show k+2+d-k = d+2 by omega, show k+2+d-(k+1) = d+1 by omega,
      show k+2+d-(k+2) = d by omega, Nat.choose_succ_succ, show I (d+2) = I (d+1) + (d+1) * I d from rfl]
    have hc := Nat.choose_succ_right_eq (k+2+d) (k+1)
    rw [show k+2+d-(k+1) = d+1 by omega] at hc
    have hc' : ((k+2+d).choose (k+1+1) : ℚ) * (k+1+1) = (k+2+d).choose (k+1) * (d+1) := by exact_mod_cast hc
    push_cast
    linear_combination (-(I d : ℚ)) * hc'

def S (N i j : ℕ) : ℚ := ∑ k ∈ range N, (k.factorial : ℚ) * L i k * L j k

lemma L_zero (i k : ℕ) (h : i < k) : L i k = 0 := by
  unfold L; rw [Nat.choose_eq_zero_of_lt h]; simp

lemma S_step (N i j : ℕ) (hi : i + 1 < N) (hj : j + 1 < N) : S N (i+1) j = S N i (j+1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N-1, by omega⟩
  have key : ∀ M, (∑ k ∈ range (M+1), (k.factorial : ℚ) * L (i+1) k * L j k)
      - ∑ k ∈ range (M+1), (k.factorial : ℚ) * L i k * L (j+1) k =
      ((M+1).factorial : ℚ) * (L i (M+1) * L j M - L i M * L j (M+1)) := by
    intro M
    induction M with
    | zero => simp [L_rec0]; ring
    | succ M ih =>
      rw [sum_range_succ _ (M+1), sum_range_succ _ (M+1), L_rec, L_rec, Nat.factorial_succ (M+1)]
      push_cast at ih ⊢
      linear_combination ih
  have := key M
  rw [L_zero i (M+1) (by omega), L_zero j (M+1) (by omega)] at this
  unfold S
  linarith

lemma S_val (N i j : ℕ) (h : i + j < N) : S N i j = I (i+j) := by
  induction i generalizing j with
  | zero =>
    unfold S
    rw [sum_eq_single 0]
    · simp [L, I]
    · intro k _ hk
      rw [L_zero 0 k (by omega)]; ring
    · intro hn; exact absurd (mem_range.2 (by omega)) hn
  | succ i ih =>
    rw [S_step N i j (by omega) (by omega), ih (j+1) (by omega)]
    congr 2; ring

lemma S_trunc (N M i j : ℕ) (hi : i < N) (h : N ≤ M) : S N i j = S M i j := by
  unfold S
  refine sum_subset (range_mono h) fun k _ hk => ?_
  have : N ≤ k := by simpa using hk
  rw [L_zero i k (by omega)]; ring

noncomputable def q (k : ℕ) : Polynomial ℚ := ∏ l ∈ range k, (Polynomial.X - Polynomial.C ((l:ℚ) + 1))

lemma q_deg (k : ℕ) : (q k).natDegree = k := by
  unfold q
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _,
    sum_congr rfl fun (i : ℕ) _ => Polynomial.natDegree_X_sub_C ((i:ℚ)+1)]
  simp

lemma q_monic (k : ℕ) : (q k).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _

lemma q_eval (i k : ℕ) : (q k).eval ((i:ℚ)+1) = k.factorial * (i.choose k : ℚ) := by
  have h : ((i.descFactorial k : ℕ) : ℚ) = ∏ l ∈ range k, ((i:ℚ) - l) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, prod_range_succ, ← ih]
      rcases Nat.lt_or_ge i k with hl | hl
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hl]; simp
      · push_cast [Nat.cast_sub hl]; ring
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, h]
  unfold q
  rw [Polynomial.eval_prod]
  refine prod_congr rfl fun l _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring

end InvHankel

open InvHankel Matrix OMA.S_mo_330082 in
theorem OMA.solution : type_of% @OMA.S_mo_330082.main := by
  intro n
  set Lm : Mat n := fun i j => InvHankel.L i.val j.val with hLm
  set Pm : Mat n := fun i j => (i.val.choose j.val : ℚ) with hPm
  set Tm : Mat n := fun i j => (q j.val).coeff i.val with hTm
  have hL : lower Lm := by
    refine ⟨fun i => ?_, fun i j h => L_zero _ _ h⟩
    simp [hLm, InvHankel.L, I]
  have hP : lower Pm := by
    refine ⟨fun i => by simp [hPm], fun i j h => ?_⟩
    simp only [hPm]
    rw [Nat.choose_eq_zero_of_lt h]; simp
  have hT : lower Tmᵀ := by
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · simp only [transpose_apply, hTm]
      have := q_monic i.val
      unfold Polynomial.Monic Polynomial.leadingCoeff at this
      rwa [q_deg] at this
    · simp only [transpose_apply, hTm]
      have hd : (q i.val).natDegree < j.val := by rw [q_deg]; exact h
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hd
  have hC : lower Lmᵀᵀ := by rw [transpose_transpose]; exact hL
  have eH : H n = Lm * D n * Lmᵀ := by
    ext i j
    rw [mul_apply]
    have hi := i.2
    have hj := j.2
    have : H n i j = S (i.val + j.val + n + 1) i.val j.val := by
      rw [S_val _ _ _ (by omega)]; rfl
    rw [this, ← S_trunc (n+1) _ _ _ hi (by omega)]
    unfold S
    rw [← Fin.sum_univ_eq_sum_range (fun k => (k.factorial : ℚ) * InvHankel.L i.val k * InvHankel.L j.val k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold D
    rw [mul_diagonal, transpose_apply]
    simp only [hLm]; ring
  have eV : V n * Tm = Pm * D n := by
    ext i k
    unfold D
    rw [mul_diagonal, mul_apply]
    have h := q_eval i.val k.val
    rw [Polynomial.eval_eq_sum_range' (n := n+1) (by rw [q_deg]; exact k.2)] at h
    rw [← Fin.sum_univ_eq_sum_range (fun l => (q k.val).coeff l * ((i.val:ℚ)+1) ^ l)] at h
    simp only [hPm]
    rw [mul_comm, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [V, hTm]; ring
  have dl : ∀ A : Mat n, lower A → A.det = 1 := by
    intro A hA
    rw [det_of_lowerTriangular A (by intro i j h; exact hA.2 i j h)]
    exact Finset.prod_eq_one fun i _ => hA.1 i
  refine ⟨Lm, Pm, Lmᵀ, Tm, hL, hP, hC, hT, eH, eV, ?_⟩
  have d1 : (H n).det = (D n).det := by
    rw [eH, det_mul, det_mul, det_transpose, dl Lm hL]; ring
  have d2 : (V n).det = (D n).det := by
    have := congrArg det eV
    rw [det_mul, det_mul, dl Pm hP, ← det_transpose Tm, dl Tmᵀ hT] at this
    linarith
  rw [d1, d2]
