import OMAStatements.S_oeis_a116863
import Mathlib.Tactic

open OMA.S_oeis_a116863 Finset Matrix

private def pad {n : ℕ} (v : Fin n → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => if h : k < n then v ⟨k, h⟩ else 0

private lemma sel_sum {n : ℕ} (k : ℕ) (v : Fin n → ℚ) :
    (∑ j : Fin n, selector k j * v j) = pad v k := by
  cases k with
  | zero => simp [selector, pad]
  | succ k =>
    by_cases hk : k < n
    · rw [sum_eq_single ⟨k, hk⟩] <;> simp +contextual [selector, pad, hk, Fin.ext_iff]
    · simp [selector, pad, hk, fun j : Fin n => show j.val ≠ k by omega]

private lemma mulVec_eq {n : ℕ} {v : Fin n → ℚ} {c : ℚ} (h : cartan n *ᵥ v = fun _ => c) :
    ∀ i : Fin n, v i = c * ((i.val : ℚ) + 1) * ((n : ℚ) - i.val) / 2 := by
  have step (k : ℕ) (hk : k < n) : 2 * pad v (k + 1) - pad v k - pad v (k + 2) = c := by
    have hi := congrFun h ⟨k, hk⟩
    change (∑ j : Fin n,
      (2 * selector (k + 1) j - selector k j - selector (k + 2) j) * v j) = c at hi
    simpa only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, sel_sum] using hi
  let rec lin : (k : ℕ) → k ≤ n + 1 →
      pad v k = (k : ℚ) * pad v 1 - c * k * (k - 1) / 2
    | 0, _ => by simp [pad]
    | 1, _ => by ring
    | k + 2, hk => by
      have s := step k (by omega)
      have h1 := lin (k + 1) (by omega)
      have h0 := lin k (by omega)
      push_cast at h1 ⊢
      linear_combination -s + 2 * h1 - h0
  have htop := lin (n + 1) le_rfl
  have hp0 : pad v (n + 1) = 0 := by simp [pad]
  have hp1 : pad v 1 = c * n / 2 := by
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast at htop
    apply mul_left_cancel₀ hn
    linear_combination -htop + hp0
  intro i
  have hi := lin (i.val + 1) (by omega)
  have hpi : pad v (i.val + 1) = v i := by simp [pad, i.isLt]
  push_cast at hi
  linear_combination -hpi + hi + ((i.val : ℚ) + 1) * hp1

private lemma sum_poly (a : ℚ) : ∀ n : ℕ,
    (∑ i : Fin n, ((i.val : ℚ) + 1) * (a - i.val)) =
      (n : ℚ) * (n + 1) * (3 * a - 2 * n + 2) / 6
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, sum_poly a n]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a116863.main := by
  intro n _
  have hu : IsUnit (cartan n).det := isUnit_iff_ne_zero.mpr fun h0 => by
    obtain ⟨v, hv, hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := cartan n)).2 h0
    exact hv (funext fun i => by simpa using mulVec_eq hz i)
  have heq : cartan n *ᵥ ((cartan n)⁻¹ *ᵥ fun _ => 1) = fun _ => 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hrow (i : Fin n) : (∑ j : Fin n, (cartan n)⁻¹ i j) =
      ((i.val : ℚ) + 1) * ((n : ℚ) - i.val) / 2 := by
    simpa [Matrix.mulVec, dotProduct] using mulVec_eq heq i
  unfold rowSum pyramidal
  simp_rw [hrow, ← sum_div, sum_poly (n : ℚ) n]
  push_cast
  ring
