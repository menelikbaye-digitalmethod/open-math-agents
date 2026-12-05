import OMAStatements.S_oeis_a320099

open Finset Matrix OMA.S_oeis_a320099

private def tEntry (o i : ℕ) : ℤ :=
  ((List.range 16).countP fun m =>
    (List.range 5).all fun r =>
      bit o r + bit i r + bit m r + (if 0 < r then bit m (r - 1) else 0) != 1 : ℤ)

private def tMat : List (List ℤ) :=
  (List.range 32).map fun o => (List.range 32).map (tEntry o)

private def mulL (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  M.map fun row => (row.zipWith (· * ·) v).sum

private def sL : ℕ → List ℤ
  | 0 => 1 :: List.replicate 31 0
  | n + 1 => mulL tMat (sL n)

private def hist : ℕ → List (List ℤ)
  | 0 => [1 :: List.replicate 31 0]
  | n + 1 => match hist n with
    | v :: vs => mulL tMat v :: v :: vs
    | [] => []

private lemma hist_spec (n : ℕ) :
    hist n = sL n :: (match n with | 0 => [] | k + 1 => hist k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist, ih, sL]

private lemma sum_zipWith : ∀ {n : ℕ} {a b : List ℤ}, a.length = n → b.length = n →
    (a.zipWith (· * ·) b).sum = ∑ j : Fin n, a.getD j.1 0 * b.getD j.1 0
  | 0, [], [], _, _ => by simp
  | _ + 1, x :: xs, y :: ys, ha, hb => by
    simp only [List.length_cons, Nat.succ.injEq] at ha hb
    simp [Fin.sum_univ_succ, sum_zipWith ha hb]

private lemma sL_len (n : ℕ) : (sL n).length = 32 := by
  cases n <;> simp [sL, mulL, tMat]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private lemma tEntry_eq : (Matrix.of fun o i : Fin 32 => tEntry o.1 i.1) = transfer := by
  decide +kernel

private lemma sL_eq (n : ℕ) : (fun i : Fin 32 => (sL n).getD i.1 0) = state n := by
  induction n with
  | zero =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [sL, state, Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate,
        j.2, Option.getD_some]
  | succ n ih =>
    funext i
    simp only [state, Matrix.mulVec, dotProduct, ← ih, sL, mulL, tMat]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.2]), Option.getD_some,
      List.getElem_map, List.getElem_map, List.getElem_range]
    rw [sum_zipWith (by simp) (sL_len n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.2]), Option.getD_some,
      List.getElem_map, List.getElem_range, ← congrFun (congrFun tEntry_eq i) j]
    rfl

private def checkRec : List (List ℤ) → Bool
  | [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, _] =>
    (List.range 32).all fun i =>
      v11.getD i 0 == 103 * v10.getD i 0 + 1063 * v9.getD i 0
        - 1873 * v8.getD i 0 - 20274 * v7.getD i 0 + 44071 * v6.getD i 0
        - 10365 * v5.getD i 0 - 20208 * v4.getD i 0 + 5959 * v3.getD i 0
        + 2300 * v2.getD i 0 - 500 * v1.getD i 0
  | _ => false

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private lemma base_check : checkRec (hist 11) = true := by
  decide +kernel

private lemma state_recurrence (k : ℕ) :
    state (k + 11) = (103 : ℤ) • state (k + 10) + (1063 : ℤ) • state (k + 9)
      - (1873 : ℤ) • state (k + 8) - (20274 : ℤ) • state (k + 7)
      + (44071 : ℤ) • state (k + 6) - (10365 : ℤ) • state (k + 5)
      - (20208 : ℤ) • state (k + 4) + (5959 : ℤ) • state (k + 3)
      + (2300 : ℤ) • state (k + 2) - (500 : ℤ) • state (k + 1) := by
  induction k with
  | zero =>
    have h := base_check
    simp only [hist_spec, checkRec, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    funext i
    have hi := h i.1 i.2
    simp only [congrFun (sL_eq _) i] at hi
    simpa [zsmul_eq_mul] using hi
  | succ k ih =>
    have h := congrArg (transfer *ᵥ ·) ih
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simpa [state, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a320099.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have h := congrFun (state_recurrence k) 0
  simp only [Pi.add_apply, Pi.sub_apply, zsmul_eq_mul] at h
  simpa [a, show k + 11 - 1 = k + 10 by omega, show k + 11 - 2 = k + 9 by omega,
    show k + 11 - 3 = k + 8 by omega, show k + 11 - 4 = k + 7 by omega,
    show k + 11 - 5 = k + 6 by omega, show k + 11 - 6 = k + 5 by omega,
    show k + 11 - 7 = k + 4 by omega, show k + 11 - 8 = k + 3 by omega,
    show k + 11 - 9 = k + 2 by omega, show k + 11 - 10 = k + 1 by omega] using h
