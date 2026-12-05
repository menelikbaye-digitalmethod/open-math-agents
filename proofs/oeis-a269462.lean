import OMAStatements.S_oeis_a269462

open OMA.S_oeis_a269462 PowerSeries

-- A word of length n + 1 is a first letter followed by a word of length n.
private theorem card_cons {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (P : List α → Bool) :
    (Finset.univ.filter fun x : Fin (n + 1) → α => P (List.ofFn x) = true).card =
      ∑ c : α, (Finset.univ.filter fun x : Fin n → α => P (c :: List.ofFn x) = true).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ, Fin.consEquiv]

private theorem sum_states {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (A B : ℕ) :
    ∑ c : α, (if c ∈ s then A else B) = s.card * A + (Fintype.card α - s.card) * B := by
  simp [Finset.sum_ite, Finset.filter_notMem_eq_sdiff, Finset.card_univ_sdiff, smul_eq_mul]

-- Counts of the completions of length n from the three kinds of state: no repeat yet; the
-- last repeated value equals the current letter; it differs from the current letter.
private def cnt (k : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | n + 1 => ((k - 1) * (cnt k n).1 + (cnt k n).2.1, (k - 1) * (cnt k n).2.2,
      2 * (cnt k n).2.1 + (k - 2) * (cnt k n).2.2)

private def cls {α : Type} [DecidableEq α] (k n : ℕ) : Option α → α → ℕ
  | none, _ => (cnt k n).1
  | some q, p => if q = p then (cnt k n).2.1 else (cnt k n).2.2

private def F {α : Type} [Fintype α] [DecidableEq α] (r : Option α) (p : α) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin n → α => ok r p (List.ofFn x) = true).card

private theorem F_eq {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) :
    ∀ (r : Option α) (p : α), F r p n = cls (Fintype.card α) n r p := by
  induction n with
  | zero =>
    intro r p
    cases r <;> simp [F, ok, cls, cnt]
  | succ n ih =>
    intro r p
    have key : ∀ c : α, (Finset.univ.filter fun x : Fin n → α =>
        ok r p (c :: List.ofFn x) = true).card =
        if c = p then (if r = some c then 0 else F (some c) c n) else F r c n := by
      intro c
      by_cases hc : c = p <;> by_cases hr : r = some c <;> simp_all [ok, F]
    rw [F, card_cons, Finset.sum_congr rfl (fun c _ => key c)]
    simp only [ih]
    let V := cnt (Fintype.card α) n
    cases r with
    | none =>
      rw [Finset.sum_congr rfl (g := fun c => if c ∈ ({p} : Finset α) then V.2.1 else V.1)
        (fun c _ => by by_cases h : c = p <;> simp [h, cls, V]), sum_states]
      simp [cls, cnt, V, add_comm]
    | some q =>
      by_cases hq : q = p
      · subst q
        rw [Finset.sum_congr rfl (g := fun c => if c ∈ ({p} : Finset α) then 0 else V.2.2)
          (fun c _ => by
            rcases eq_or_ne c p with rfl | h
            · simp
            · simp [h, Ne.symm h, cls, V]), sum_states]
        simp [cls, cnt, V]
      · rw [Finset.sum_congr rfl
          (g := fun c => if c ∈ ({q, p} : Finset α) then V.2.1 else V.2.2)
          (fun c _ => by
            rcases eq_or_ne c p with rfl | h
            · simp [hq, cls, V]
            rcases eq_or_ne c q with rfl | hc
            · simp [h, cls, V]
            · simp [h, hc, Ne.symm hc, cls, V]), sum_states]
        simp [Finset.card_insert_of_notMem, hq, cls, cnt, V]

private theorem a_succ (n : ℕ) : a (n + 1) = 4 * (cnt 4 n).1 := by
  rw [a, card_cons]
  change (∑ c : Fin 4, F none c n) = _
  simp [F_eq, cls]

private theorem cnt_rec (n : ℕ) :
    (cnt 4 (n + 3)).1 + 18 * (cnt 4 n).1 = 5 * (cnt 4 (n + 2)).1 := by
  simp only [cnt]
  norm_num
  ring

private theorem a_rec (n : ℕ) : a (n + 4) + 18 * a (n + 1) = 5 * a (n + 3) := by
  rw [a_succ, a_succ, a_succ]
  have := cnt_rec n
  omega

private theorem a1 : a 1 = 4 := by rw [a_succ]; rfl
private theorem a2 : a 2 = 16 := by rw [a_succ]; rfl
private theorem a3 : a 3 = 60 := by rw [a_succ]; rfl

private theorem gf :
    (1 - 3 * X) * (1 - 2 * X - 6 * X ^ 2) * mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      (4 * X * (1 - X - 5 * X ^ 2) : PowerSeries ℤ) := by
  set s : PowerSeries ℤ := mk (fun n => if n = 0 then 0 else (a n : ℤ)) with hs
  have hd : (1 - 3 * X) * (1 - 2 * X - 6 * X ^ 2) * s =
      s - (s * C (5 : ℤ)) * X ^ 1 + (s * C (18 : ℤ)) * X ^ 3 := by
    simp only [pow_one, map_ofNat]
    ring
  have hn : (4 * X * (1 - X - 5 * X ^ 2) : PowerSeries ℤ) =
      C (4 : ℤ) * X ^ 1 - C (4 : ℤ) * X ^ 2 - C (20 : ℤ) * X ^ 3 := by
    simp only [pow_one, map_ofNat]
    ring
  rw [hd, hn]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_C, hs, coeff_mk]
  rcases n with _ | _ | _ | _ | m <;> simp [a1, a2, a3, Nat.succ_sub_succ_eq_sub, Nat.add_assoc]
  have := a_rec m
  omega

private noncomputable def R (n : ℕ) : ℝ :=
  (-28 * 3 ^ n + (49 - 17 * Real.sqrt 7) * (1 - Real.sqrt 7) ^ n +
    (1 + Real.sqrt 7) ^ n * (49 + 17 * Real.sqrt 7)) / 63

private theorem root_step (x : ℝ) (h : (x - 3) * (x ^ 2 - 2 * x - 6) = 0) (j : ℕ) :
    x ^ (j + 3) = 5 * x ^ (j + 2) - 18 * x ^ j := by
  linear_combination x ^ j * h

private theorem R_rec (j : ℕ) : R (j + 3) = 5 * R (j + 2) - 18 * R j := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [R, R, R, root_step 3 (by norm_num),
    root_step (1 - Real.sqrt 7) (mul_eq_zero.mpr (Or.inr (by linear_combination hs))),
    root_step (1 + Real.sqrt 7) (mul_eq_zero.mpr (Or.inr (by linear_combination hs)))]
  ring

private theorem closed (m : ℕ) :
    (a (m + 1) : ℝ) = R (m + 1) ∧ (a (m + 2) : ℝ) = R (m + 2) ∧ (a (m + 3) : ℝ) = R (m + 3) := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, R, eq_div_iff (by norm_num)]; push_cast; linear_combination (-34) * hs
    · rw [a2, R, eq_div_iff (by norm_num)]; push_cast; linear_combination (-166) * hs
    · rw [a3, R, eq_div_iff (by norm_num)]; push_cast
      linear_combination (-(34 * Real.sqrt 7 ^ 2 + 634)) * hs
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    have hr : ((a (m + 4) : ℕ) : ℝ) + 18 * (a (m + 1) : ℝ) = 5 * (a (m + 3) : ℝ) := by
      exact_mod_cast a_rec m
    change (a (m + 4) : ℝ) = R (m + 1 + 3)
    rw [R_rec, ← h1, ← h3]
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a269462.main := by
  refine ⟨gf, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m => exact (closed m).1
