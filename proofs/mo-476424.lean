import OMAStatements.S_mo_476424

-- Credit: @marcusbuffett

open OMA.S_mo_476424
open scoped Kronecker

private def P (n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard n H ∧ IsBisymmetric n H

private def f6 (x : ℕ) : ℕ := if x < 3 then x else 8 - x

private def H36 : Matrix (Fin 36) (Fin 36) ℤ := fun i j =>
  if (i ≠ j && (i.1 / 6 == j.1 / 6 || i.1 % 6 == j.1 % 6 ||
    (f6 (i.1 / 6) + f6 (i.1 % 6)) % 6 == (f6 (j.1 / 6) + f6 (j.1 % 6)) % 6)) then 1 else -1

private lemma orth36 : H36 * H36.transpose = (36 : ℤ) • 1 := by decide +kernel
private lemma sym36 : H36.transpose = H36 := by decide +kernel
private lemma anti36 : H36.transpose.submatrix Fin.rev Fin.rev = H36 := by decide +kernel

private lemma rev_e {m n : ℕ} (i : Fin (m * n)) :
    finProdFinEquiv.symm (Fin.rev i) =
      (Fin.rev (finProdFinEquiv.symm i).1, Fin.rev (finProdFinEquiv.symm i).2) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  apply Fin.ext; simp only [Fin.val_rev, finProdFinEquiv_apply_val]
  obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_lt a.isLt
  obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_lt b.isLt
  generalize (a : ℕ) = x, (b : ℕ) = y at *
  rw [ha', hb', show x + a' + 1 - (x + 1) = a' by omega, show y + b' + 1 - (y + 1) = b' by omega]
  exact Nat.sub_eq_of_eq_add (by ring)

private lemma p_mul {m n : ℕ} (hm : P m) (hn : P n) : P (m * n) := by
  obtain ⟨A, ⟨hApm, hAo⟩, hAs, hAa⟩ := hm
  obtain ⟨B, ⟨hBpm, hBo⟩, hBs, hBa⟩ := hn
  let e := (finProdFinEquiv (m := m) (n := n)).symm
  refine ⟨(A ⊗ₖ B).submatrix e e, ⟨fun i j => ?_, ?_⟩,
    fun i j => by simp [Matrix.kroneckerMap_apply, hAs, hBs],
    fun i j => by simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]; rw [rev_e j, rev_e i]; exact congrArg₂ (· * ·) (hAa _ _) (hBa _ _)⟩
  · simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rcases hApm (e i).1 (e j).1 with h1 | h1 <;> rcases hBpm (e i).2 (e j).2 with h2 | h2 <;> simp [h1, h2]
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, hAo, hBo, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    ext i j; simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff, smul_eq_mul]
    split_ifs <;> push_cast <;> ring

private lemma p1 : P 1 :=
  ⟨fun _ _ => 1, ⟨fun _ _ => Or.inl rfl, by decide +kernel⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private lemma p_pow {n : ℕ} (hn : P n) : ∀ k, P (n ^ k)
  | 0 => p1
  | k + 1 => pow_succ n k ▸ p_mul (p_pow hn k) hn

theorem OMA.solution : type_of% @OMA.S_mo_476424.main := by
  refine ⟨?_, fun a b => p_mul (p_pow ?_ a) (p_pow ?_ b)⟩
  · rintro ⟨H, ⟨hpm, horth⟩, hsym, hanti⟩
    have e1 : H 0 0 = H 1 1 := hanti 0 0
    have e2 : H 1 0 = H 0 1 := hsym 1 0
    have h := congrFun (congrFun horth 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply] at h
    norm_num at h; rw [← e1, e2] at h
    rcases hpm 0 0 with h0 | h0 <;> rcases hpm 0 1 with h1 | h1 <;> rw [h0, h1] at h <;> norm_num at h
  · exact ⟨fun i j => if i = j then -1 else 1,
      ⟨fun i j => by dsimp only; split_ifs <;> simp, by decide +kernel⟩,
      fun i j => by simp [eq_comm], fun i j => by simp [Fin.rev_inj, eq_comm]⟩
  · exact ⟨H36, ⟨fun i j => by unfold H36; split_ifs <;> simp, orth36⟩,
      fun i j => congrFun (congrFun sym36 j) i, fun i j => (congrFun (congrFun anti36 i) j).symm⟩
