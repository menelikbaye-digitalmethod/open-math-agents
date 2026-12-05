import OMAStatements.S_mo_392047
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.S_mo_392047

open scoped Kronecker

private theorem scaled_cellPoint {n : ℕ} (i : Fin n) (u : UnitInterval) :
    (n : ℝ) * (cellPoint i u : ℝ) = (i.val : ℝ) + (u : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  change (n : ℝ) * (((i.val : ℝ) + (u : ℝ)) / n) = _
  rw [mul_comm, div_mul_cancel₀ _ hn]

private theorem cellCoordinates_cellPoint {n : ℕ} (hn : 0 < n) (i : Fin n)
    (u : UnitInterval) : cellCoordinates hn (cellPoint i u) = (i, u) := by
  have hy : (0 : ℝ) ≤ n * (cellPoint i u : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (cellPoint i u).property.1
  have hi : ⌊(n : ℝ) * (cellPoint i u : ℝ)⌋₊ = i.val := by
    apply (Nat.floor_eq_iff hy).2
    rw [scaled_cellPoint]
    exact ⟨le_add_of_nonneg_right u.property.1, by linarith [u.property.2]⟩
  apply Prod.ext
  · exact Fin.ext hi
  · apply Subtype.ext
    change (n : ℝ) * (cellPoint i u : ℝ) - ↑⌊(n : ℝ) * (cellPoint i u : ℝ)⌋₊ = ↑u
    rw [hi, scaled_cellPoint, add_sub_cancel_left]

private theorem cellPoint_cellCoordinates {n : ℕ} (hn : 0 < n) (x : UnitInterval) :
    cellPoint (cellCoordinates hn x).1 (cellCoordinates hn x).2 = x := by
  apply Subtype.ext
  change (((⌊(n : ℝ) * (x : ℝ)⌋₊ : ℕ) : ℝ) +
    ((n : ℝ) * (x : ℝ) - ↑⌊(n : ℝ) * (x : ℝ)⌋₊)) / n = (x : ℝ)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply (div_eq_iff hn').2
  ring

private theorem transfer_at {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : UnitInterval → ℝ) (i : Fin m) (u : UnitInterval) :
    transfer A f (cellPoint i u) = ∑ j : Fin n, A i j * f (cellPoint j u) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  simp only [transfer, LinearMap.pi_apply, dif_pos hm, cellCoordinates_cellPoint,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

private theorem transfer_zero_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hm : ¬ 0 < m) : transfer A = 0 := by
  ext f x
  simp [transfer, hm]

private theorem transfer_injective (m n : ℕ) : Function.Injective (@transfer m n) := by
  intro A B h
  ext i j
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let f : UnitInterval → ℝ := fun x => if (cellCoordinates hn x).1 = j then 1 else 0
  let u : UnitInterval := ⟨0, le_rfl, zero_lt_one⟩
  have hij := congrArg (fun T : (UnitInterval → ℝ) →ₗ[ℝ] (UnitInterval → ℝ) =>
    T f (cellPoint i u)) h
  simpa [transfer_at, f, cellCoordinates_cellPoint, mul_ite] using hij

private theorem transfer_mul {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin t) ℝ) : transfer (A * B) = (transfer A).comp (transfer B) := by
  by_cases hm : 0 < m
  · ext f x
    rw [← cellPoint_cellCoordinates hm x]
    simp only [LinearMap.comp_apply, transfer_at, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · simp [transfer_zero_rows _ hm]

private theorem cellPoint_refine {n k : ℕ} (i : Fin n) (a : Fin k) (u : UnitInterval) :
    cellPoint (finProdFinEquiv (i, a)) u = cellPoint i (cellPoint a u) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt))
  apply Subtype.ext
  change (((a.val + k * i.val : ℕ) : ℝ) + (u : ℝ)) / ((n * k : ℕ) : ℝ) =
    ((i.val : ℝ) + ((a.val : ℝ) + (u : ℝ)) / k) / n
  push_cast
  field_simp
  ring

private theorem amplify_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (a : Fin k) (j : Fin n) (b : Fin k) :
    amplify A k (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      A i j * (if a = b then 1 else 0) := by
  simp [amplify, Matrix.submatrix_apply, Matrix.one_apply]

private theorem transfer_amplify {m n k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) : transfer (amplify A k) = transfer A := by
  by_cases hm : 0 < m
  · ext f x
    let c := cellCoordinates (Nat.mul_pos hm hk) x
    let pair := finProdFinEquiv.symm c.1
    let i := pair.1
    let a := pair.2
    let u := c.2
    have hx : cellPoint (finProdFinEquiv (i, a)) u = x := by
      change cellPoint (finProdFinEquiv (finProdFinEquiv.symm c.1)) c.2 = x
      rw [Equiv.apply_symm_apply]
      exact cellPoint_cellCoordinates (Nat.mul_pos hm hk) x
    rw [← hx, transfer_at, cellPoint_refine, transfer_at,
      ← (finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single a]
    · rw [amplify_apply, if_pos rfl, mul_one, cellPoint_refine]
    · intro b _ hb
      rw [amplify_apply, if_neg (Ne.symm hb), mul_zero, zero_mul]
    · simp
  · have hmk : ¬ 0 < m * k := by simp [Nat.eq_zero_of_not_pos hm]
    rw [transfer_zero_rows _ hmk, transfer_zero_rows _ hm]

private theorem transfer_cast_rows {m m' n : ℕ} (h : m' = m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    transfer (A.submatrix (Fin.cast h) id) = transfer A := by
  subst m'
  rfl

private theorem transfer_semiTensor {m n p t : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin t) ℝ) (hn : 0 < n) (hp : 0 < p) :
    transfer (semiTensor A B) = (transfer A).comp (transfer B) := by
  have hlcm : 0 < n.lcm p := Nat.lcm_pos hn hp
  have hk : 0 < n.lcm p / n := Nat.div_pos (Nat.le_of_dvd hlcm (Nat.dvd_lcm_left n p)) hn
  have hl : 0 < n.lcm p / p := Nat.div_pos (Nat.le_of_dvd hlcm (Nat.dvd_lcm_right n p)) hp
  rw [semiTensor, transfer_mul, transfer_cast_rows, transfer_amplify hk, transfer_amplify hl]

end OMA.S_mo_392047

open OMA.S_mo_392047 in
theorem OMA.solution : type_of% @OMA.S_mo_392047.main :=
  ⟨transfer_injective, fun _ _ _ _ => transfer_semiTensor⟩
