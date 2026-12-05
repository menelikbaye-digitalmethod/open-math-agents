import OMAStatements.S_mo_499772

open OMA.S_mo_499772
open scoped Matrix BigOperators

private theorem split_sum {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    (∑ j ∈ early n k, a j) + ∑ j ∈ late n k, a j = ∑ j, a j := by
  classical
  simpa [early, late, not_lt] using
    Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n => j.val < k) (f := a)

private theorem row_split {n : ℕ} (Q : RMatrix n) (k : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (Q *ᵥ u) i = (∑ j ∈ early n k, Q i j * u j) + tailDot Q k u i := by
  exact (split_sum k (fun j => Q i j * u j)).symm

private theorem energy_preserved {n : ℕ} (Q : RMatrix n) (hQ : Qᵀ * Q = 1)
    (u : Fin n → ℝ) : (∑ j, ((Q *ᵥ u) j) ^ 2) = ∑ j, (u j) ^ 2 := by
  simp only [pow_two]
  change ((Q *ᵥ u) ⬝ᵥ (Q *ᵥ u)) = u ⬝ᵥ u
  rw [← Matrix.dotProduct_transpose_mulVec Q u (Q *ᵥ u),
    Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

private theorem keeps_goal {n : ℕ} (Q : RMatrix n) (k : ℕ) (ρ : ℝ) (u : Fin n → ℝ)
    (hcost : (∑ j, u j ^ 2) ≤ ρ) (hpos : ∀ i, 0 < (Q *ᵥ u) i) :
    KeepTail Q k ρ u := by
  have he := split_sum k (fun j => u j ^ 2)
  change (∑ j ∈ early n k, u j ^ 2) + tailCost k u = ∑ j, u j ^ 2 at he
  have hnon : 0 ≤ ∑ j ∈ early n k, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrem : (∑ j ∈ early n k, u j ^ 2) ≤ ρ - tailCost k u := by linarith
  refine ⟨by linarith, fun i => (hpos i).trans_le ?_⟩
  rw [row_split Q k u i, upperBound, add_comm]
  exact add_le_add le_rfl ((Real.sum_mul_le_sqrt_mul_sqrt (early n k) (Q i) u).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrem) (Real.sqrt_nonneg _)))

private theorem leaf {n : ℕ} (Q : RMatrix n) (ρ : ℝ) (u : Fin n → ℝ) :
    KeepTail Q 0 ρ u ↔ (∑ j, u j ^ 2) ≤ ρ ∧ ∀ i, 0 < (Q *ᵥ u) i := by
  simp [KeepTail, upperBound, tailCost, tailDot, early, late, Matrix.mulVec, dotProduct]

private theorem tail_depends {n : ℕ} (Q R : RMatrix n) (ρ : ℝ) (k : ℕ) (z z' : Fin n → ℤ)
    (hR : UpperTriangular R) (hz : ∀ j : Fin n, k ≤ j.val → z j = z' j) :
    KeepTail Q k ρ (R *ᵥ toRealVec z) ↔ KeepTail Q k ρ (R *ᵥ toRealVec z') := by
  have hsame (i : Fin n) (hi : i ∈ late n k) :
      (R *ᵥ toRealVec z) i = (R *ᵥ toRealVec z') i := by
    have hik : k ≤ i.val := (Finset.mem_filter.mp hi).2
    change (∑ j, R i j * (z j : ℝ)) = ∑ j, R i j * (z' j : ℝ)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : k ≤ j.val
    · rw [hz j hj]
    · have hji : j < i := by change j.val < i.val; omega
      simp [hR i j hji]
  have hc : tailCost k (R *ᵥ toRealVec z) = tailCost k (R *ᵥ toRealVec z') := by
    exact Finset.sum_congr rfl fun j hj => by rw [hsame j hj]
  have hd (i : Fin n) : tailDot Q k (R *ᵥ toRealVec z) i =
      tailDot Q k (R *ᵥ toRealVec z') i := by
    exact Finset.sum_congr rfl fun j hj => by rw [hsame j hj]
  simp only [KeepTail, upperBound, hc, hd]

private theorem split_late {n : ℕ} (k : Fin n) :
    late n k.val = insert k (late n (k.val + 1)) := by
  ext j
  simp only [late, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem not_mem_later {n : ℕ} (k : Fin n) :
    k ∉ late n (k.val + 1) := by simp [late]

private theorem interval_step (n : ℕ) (R : RMatrix n) (ρ : ℝ) (k : Fin n) (z : Fin n → ℤ)
    (hR : UpperTriangular R) (hdiag : 0 < R k k) :
    let u := R *ᵥ toRealVec z
    let c := tailDot R (k.val + 1) (toRealVec z) k
    let δ := Real.sqrt (ρ - tailCost (k.val + 1) u)
    (tailCost k.val u ≤ ρ ↔ tailCost (k.val + 1) u ≤ ρ ∧
      (-δ - c) / R k k ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ (δ - c) / R k k) := by
  dsimp only
  let u := R *ᵥ toRealVec z
  let c := tailDot R (k.val + 1) (toRealVec z) k
  let d := tailCost (k.val + 1) u
  change tailCost k.val u ≤ ρ ↔
    d ≤ ρ ∧ (-Real.sqrt (ρ - d) - c) / R k k ≤ (z k : ℝ) ∧
      (z k : ℝ) ≤ (Real.sqrt (ρ - d) - c) / R k k
  have hcost : tailCost k.val u = u k ^ 2 + d := by
    simp only [tailCost, split_late k, Finset.sum_insert (not_mem_later k), d]
  have hu : u k = R k k * (z k : ℝ) + c := by
    change (R *ᵥ toRealVec z) k = R k k * (z k : ℝ) + c
    have hz : (∑ j ∈ early n k.val, R k j * toRealVec z j) = 0 := by
      exact Finset.sum_eq_zero fun j hj =>
        by rw [hR k j (Finset.mem_filter.mp hj).2, zero_mul]
    rw [row_split R k.val (toRealVec z) k, hz, zero_add]
    simp only [tailDot, split_late k, Finset.sum_insert (not_mem_later k), toRealVec, c]
  rw [hcost]
  constructor
  · intro h
    have hd : d ≤ ρ := by nlinarith [sq_nonneg (u k)]
    have habs : |u k| ≤ Real.sqrt (ρ - d) := Real.abs_le_sqrt (by linarith)
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    rw [hu] at hlo hhi
    refine ⟨hd, (div_le_iff₀ hdiag).2 ?_, (le_div_iff₀ hdiag).2 ?_⟩ <;> linarith
  · rintro ⟨hd, hlo, hhi⟩
    have hlo' := (div_le_iff₀ hdiag).1 hlo
    have hhi' := (le_div_iff₀ hdiag).1 hhi
    have habs : |u k| ≤ Real.sqrt (ρ - d) := by
      rw [hu, abs_le]
      constructor <;> linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, Real.sq_sqrt (sub_nonneg.mpr hd)] at hsq
    linarith

private theorem positive_lattice_point (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) : ∃ z : Fin n → ℤ, ∀ i, 0 < (A *ᵥ z) i := by
  let v : Fin n → ℤ := fun _ => if 0 < A.det then 1 else -1
  refine ⟨A.adjugate *ᵥ v, fun i => ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  change 0 < A.det * v i
  rcases lt_or_gt_of_ne hA with h | h
  · simp [v, h.not_gt, h]
  · simp [v, h]

theorem OMA.solution : type_of% @OMA.S_mo_499772.main := by
  refine ⟨?_, @tail_depends, interval_step, positive_lattice_point⟩
  intro n Q R ρ z hQ
  rw [← Matrix.mulVec_mulVec, energy_preserved Q hQ]
  constructor
  · rintro ⟨hc, hp⟩ k _
    exact keeps_goal Q k ρ _ hc hp
  · intro h
    exact (leaf Q ρ _).mp (h 0 (Nat.zero_le n))
