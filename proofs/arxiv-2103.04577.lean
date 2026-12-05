import OMAStatements.S_arxiv_2103_04577
import Mathlib

open Matrix OMA.S_arxiv_2103_04577

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_04577.main := by
  intro n hn
  let J : Matrix (Fin n) (Fin n) ℝ := of fun _ _ => 1
  let A := J - 1
  refine ⟨A, fun i j => by by_cases h : i = j <;> simp [A, J, h], ?_⟩
  rintro ⟨_, H, ⟨u, rfl⟩, hAP, hHn, hHh⟩
  let U : Matrix (Fin n) (Fin n) ℝ := u.val
  let V : Matrix (Fin n) (Fin n) ℝ := u.inv
  have hUV : U * V = 1 := u.val_inv
  have hVU : V * U = 1 := u.inv_val
  have hJ : J * J = (n : ℝ) • J := by ext; simp [J, mul_apply]
  have hA2 : A * A = ((n : ℝ) - 2) • A + ((n : ℝ) - 1) • 1 := by
    simp only [A, sub_mul, mul_sub, hJ, mul_one, one_mul]; module
  have hH : H = V * A * U := by
    calc H = V * (U * H) := by rw [← Matrix.mul_assoc, hVU, one_mul]
      _ = V * A * U := by rw [← hAP, Matrix.mul_assoc]
  have htr : H.trace = 0 := by
    rw [hH, trace_mul_cycle, hUV, one_mul]
    simp [Matrix.trace, A, J]
  have hdiag (i : Fin n) : H i i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hHn j j).mp htr i (Finset.mem_univ _)
  have hsq : H * H = ((n : ℝ) - 2) • H + ((n : ℝ) - 1) • 1 := by
    have h1 : H * H = V * (A * A) * U := by
      simp only [hH, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U V, hUV, one_mul]
    rw [h1, hA2, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, hVU, ← hH]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hc0 (k : Fin n) (hk : k ≠ i1) : H k i0 = 0 := by
    rcases k with ⟨_ | _ | k, hlt⟩
    · exact hdiag i0
    · exact absurd rfl hk
    · exact hHh _ i0 (by simp [i0])
  have h10 : H i1 i0 = 0 := by
    have e := congrFun (congrFun hsq i1) i0
    have h0 : (H * H) i1 i0 = 0 := by
      rw [mul_apply, Finset.sum_eq_single i1 (fun k _ hk => by simp [hc0 k hk]) (by simp)]
      simp [hdiag]
    rw [h0] at e
    simp [i0, i1, Fin.ext_iff] at e
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact e.resolve_left (by linarith)
  have e := congrFun (congrFun hsq i0) i0
  have h0 : (H * H) i0 i0 = 0 := by
    rw [mul_apply]
    exact Finset.sum_eq_zero fun k _ => by by_cases hk : k = i1 <;> simp [hk, h10, hc0]
  rw [h0] at e
  simp [hdiag] at e
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
