import OMAStatements.S_mo_396626

open scoped BigOperators
open Matrix

namespace OMA.S_mo_396626

private def invariant {n : ℕ} (A : Square n) : Prop :=
  (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i, 0 < ∑ j, A i j)

private theorem pivot_pos {n : ℕ} {A : Square (n + 1)} (h : invariant A) :
    0 < A 0 0 := by
  have hsum : (∑ i : Fin n, A 0 i.succ) ≤ 0 :=
    Finset.sum_nonpos fun i _ => h.1 _ _ (Ne.symm (Fin.succ_ne_zero _))
  have hr := h.2 0
  rw [Fin.sum_univ_succ] at hr
  linarith

private theorem next_invariant {n : ℕ} {A : Square (n + 1)} (h : invariant A) :
    invariant (step A) := by
  have hp := pivot_pos h
  have hc (i : Fin n) : A i.succ 0 / A 0 0 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (h.1 _ _ (Fin.succ_ne_zero _)) hp.le
  constructor
  · intro i j hne
    have hij := h.1 i.succ j.succ (fun he => hne (Fin.succ_injective _ he))
    exact sub_nonpos.mpr (hij.trans
      (mul_nonneg_of_nonpos_of_nonpos (hc i) (h.1 _ _ (Ne.symm (Fin.succ_ne_zero _)))))
  · intro i
    have hr := h.2 i.succ
    have h0 := h.2 0
    rw [Fin.sum_univ_succ] at hr h0
    change 0 < (∑ j : Fin n, (A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he :
        (∑ j : Fin n, A i.succ j.succ) - (A i.succ 0 / A 0 0) * (∑ j : Fin n, A 0 j.succ) =
          (A i.succ 0 + ∑ j : Fin n, A i.succ j.succ) -
            (A i.succ 0 / A 0 0) * (A 0 0 + ∑ j : Fin n, A 0 j.succ) := by
      field_simp
      ring
    rw [he]
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (hc i) h0.le).trans_lt hr)

private abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

private def support {n : ℕ} (A : Square n) : Graph n :=
  fun i j => decide (i ≠ j ∧ A i j ≠ 0)

private def fill {n : ℕ} (G : Graph (n + 1)) : Graph n :=
  fun i j => (i != j) && (G i.succ j.succ || (G i.succ 0 && G 0 j.succ))

private def graphWork : (n : ℕ) → Graph n → ℕ
  | 0, _ => 0
  | n + 1, G => operationsAt ((Finset.univ.filter fun i : Fin n => G i.succ 0).card) +
      graphWork n (fill G)

private theorem step_support {n : ℕ} {A : Square (n + 1)} (h : invariant A) :
    support (step A) = fill (support A) := by
  funext i j
  by_cases hij : i = j
  · subst j
    simp [support, fill]
  · have hs : i.succ ≠ j.succ := fun he => hij (Fin.succ_injective _ he)
    have hA := h.1 _ _ hs
    have hB := mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (h.1 _ _ (Fin.succ_ne_zero i)) (pivot_pos h).le)
      (h.1 _ _ (Ne.symm (Fin.succ_ne_zero j)))
    have hsub :
        A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ ≠ 0 ↔
          A i.succ j.succ ≠ 0 ∨ (A i.succ 0 / A 0 0) * A 0 j.succ ≠ 0 := by
      constructor
      · intro hne
        by_contra! hh
        exact hne (by simp [hh.1, hh.2])
      · intro hv he
        have eq := sub_eq_zero.mp he
        have e0 : A i.succ j.succ = 0 := le_antisymm hA (eq.symm ▸ hB)
        rw [e0] at eq
        simp [e0, ← eq] at hv
    have hmul :
        (A i.succ 0 / A 0 0) * A 0 j.succ ≠ 0 ↔ A i.succ 0 ≠ 0 ∧ A 0 j.succ ≠ 0 := by
      simp [div_eq_mul_inv, (pivot_pos h).ne']
    apply Bool.eq_iff_iff.mpr
    simp [support, fill, step, hij, hs, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j), hsub, hmul]

private theorem work_symbolic : ∀ (n : ℕ) (A : Square n), invariant A →
    work n A = graphWork n (support A) := by
  intro n
  induction n with
  | zero => intro A _; rfl
  | succ n ih =>
    intro A h
    rw [work, graphWork, ih _ (next_invariant h), step_support h]
    simp [support, Fin.succ_ne_zero]

private def incidence {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun i e =>
    if i = (edges e).1 then 1 else if i = (edges e).2 then -1 else 0

private def system {n m : ℕ} (edges : Fin m → Fin n × Fin n) : Square n :=
  1 + incidence edges * (incidence edges)ᵀ

private theorem system_posDef {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    (system edges).PosDef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (incidence edges)
  have hs : (incidence edges)ᴴ = (incidence edges)ᵀ := by
    ext i j
    simp
  rw [hs] at h
  exact Matrix.PosDef.one.add_posSemidef h

private def fast : Square 12 :=
  system (![ (0,1), (2,3), (4,5) ] : Fin 3 → Fin 12 × Fin 12)

private def slow : Square 12 :=
  system (![ (0,1), (0,2), (0,3) ] : Fin 3 → Fin 12 × Fin 12)

private def small : Square 6 :=
  system (![ (0,1), (0,2), (1,2), (3,4), (3,5), (4,5) ] : Fin 6 → Fin 6 × Fin 6)

set_option maxHeartbeats 0 in
private theorem fast_invariant : invariant fast := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem slow_invariant : invariant slow := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem small_invariant : invariant small := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

private theorem nnz_fast : nonzeros fast = 18 := by decide +kernel

private theorem nnz_slow : nonzeros slow = 18 := by decide +kernel

private theorem nnz_small : nonzeros small = 18 := by decide +kernel

private theorem work_fast : work 12 fast = 33 := by
  rw [work_symbolic _ _ fast_invariant]
  decide +kernel

private theorem work_slow : work 12 slow = 62 := by
  rw [work_symbolic _ _ slow_invariant]
  decide +kernel

private theorem work_small : work 6 small = 52 := by
  rw [work_symbolic _ _ small_invariant]
  decide +kernel

end OMA.S_mo_396626

open OMA.S_mo_396626

theorem OMA.solution : type_of% @OMA.S_mo_396626.main := by
  exact ⟨fast, slow, small, system_posDef _, system_posDef _, system_posDef _,
    nnz_fast, nnz_slow, nnz_small, work_fast, work_small, work_slow⟩
