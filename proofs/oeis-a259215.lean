import OMAStatements.S_oeis_a259215

-- Original proof by @ceejcake.

open OMA.S_oeis_a259215 PowerSeries

private abbrev Row := Fin 2 → Fin 2

private def Tr (p c : Row) : Prop := goodPattern [p 0, p 1, c 1, c 0]

private instance (p c : Row) : Decidable (Tr p c) := by unfold Tr; infer_instance

private theorem card_cons {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ c : α, (Finset.univ.filter fun y : Fin n → α => P (Fin.cons c y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]
  simp only [Finset.card_filter]
  congr! 3

private theorem valid_cons (n : ℕ) (c : Row) (y : Fin (n + 1) → Row) :
    valid (n + 1) (Fin.cons c y) ↔ Tr c (y 0) ∧ valid n y := by
  unfold valid Tr
  rw [Fin.forall_fin_succ]
  simp [Fin.cons_succ]

private theorem valid_zero (y : Fin 1 → Row) : valid 0 y := fun i => i.elim0

-- Number of continuations y of length n + 1 after the row p.
private def D (n : ℕ) (p : Row) : ℕ :=
  (Finset.univ.filter fun y : Fin (n + 1) → Row => Tr p (y 0) ∧ valid n y).card

private theorem sum_row (g : Row → ℕ) :
    ∑ c : Row, g c = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
  have h : (Finset.univ : Finset Row) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private def cnt : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | n + 1 => ((cnt n).1 + (cnt n).2.1, (cnt n).1, 2 * (cnt n).2.2)

private def val (n : ℕ) (p : Row) : ℕ :=
  if p = ![0, 0] then (cnt n).1 else if p = ![1, 1] then (cnt n).2.1 else (cnt n).2.2

private theorem row_cases (p : Row) :
    p = ![0, 0] ∨ p = ![0, 1] ∨ p = ![1, 0] ∨ p = ![1, 1] := by
  revert p; decide

/-- Adjacent rows agree in whether their bits match, and cannot both be 11. -/
private theorem tr_iff : ∀ p c : Row, Tr p c ↔
    (p 0 = p 1 ↔ c 0 = c 1) ∧ (p 0 = 0 ∨ p 1 = 0 ∨ c 0 = 0 ∨ c 1 = 0) := by
  decide

private theorem step (m : ℕ) (p : Row) :
    ∑ c : Row, (if Tr p c then val m c else 0) = val (m + 1) p := by
  rw [sum_row]
  rcases row_cases p with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [tr_iff, val, cnt] <;> omega

private theorem D_succ (n : ℕ) (p : Row) :
    D (n + 1) p = ∑ c : Row, (if Tr p c then D n c else 0) := by
  rw [D, card_cons]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.cons_zero, valid_cons]
  by_cases h : Tr p c <;> simp [h, D]

private theorem D_eq (n : ℕ) : ∀ p : Row, D n p = val (n + 1) p := by
  induction n with
  | zero =>
    intro p
    rw [← step, D, card_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : val 0 c = 1 := by unfold val; split_ifs <;> rfl
    rw [h1]
    by_cases h : Tr p c
    · simp [h, valid_zero]
    · simp [h]
  | succ n ih =>
    intro p
    rw [D_succ, ← step]
    simp only [ih]

private def A' (m : ℕ) : ℕ := (cnt m).1 + (cnt m).2.1 + 2 * (cnt m).2.2

private theorem a_succ (n : ℕ) : a (n + 1) = A' (n + 1) := by
  rw [a, card_cons]
  have h : ∀ c : Row, (Finset.univ.filter fun y : Fin (n + 1) → Row =>
      valid (n + 1) (Fin.cons c y)).card = val (n + 1) c := by
    intro c
    rw [← D_eq]
    simp only [valid_cons, D]
  simp only [h]
  rw [sum_row]
  simp (disch := decide) [val, A']
  ring

private theorem A'_rec (m : ℕ) : A' (m + 3) + A' (m + 1) + 2 * A' m = 3 * A' (m + 2) := by
  simp only [A', cnt]
  ring

private theorem a_rec (m : ℕ) : a (m + 4) + a (m + 2) + 2 * a (m + 1) = 3 * a (m + 3) := by
  rw [a_succ, a_succ, a_succ, a_succ]
  exact A'_rec (m + 1)

private theorem a1 : a 1 = 7 := by rw [a_succ]; rfl
private theorem a2 : a 2 = 13 := by rw [a_succ]; rfl
private theorem a3 : a 3 = 24 := by rw [a_succ]; rfl

private theorem gf :
    (1 - 2 * X) * (1 - X - X ^ 2) * mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      (X * (7 - 8 * X - 8 * X ^ 2) : PowerSeries ℤ) := by
  let s : PowerSeries ℤ := mk (fun n => if n = 0 then 0 else (a n : ℤ))
  have hd : (1 - 2 * X) * (1 - X - X ^ 2) * s =
      s - C 3 * (X ^ 1 * s) + X ^ 2 * s + C 2 * (X ^ 3 * s) := by
    simp only [map_ofNat]
    ring
  have hn : (X * (7 - 8 * X - 8 * X ^ 2) : PowerSeries ℤ) =
      C 7 * X ^ 1 - C 8 * X ^ 2 - C 8 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  change _ * s = _
  rw [hd, hn]
  ext n
  simp only [s, map_add, map_sub, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow, coeff_mk]
  by_cases h : n < 4
  · interval_cases n <;> norm_num [a1, a2, a3]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp (disch := omega) [Nat.add_sub_assoc]
    have := a_rec m
    omega


private noncomputable def T (n : ℕ) : ℝ :=
  2 ^ (1 + n) + (((1 - Real.sqrt 5) / 2) ^ n * (-2 + Real.sqrt 5) +
    ((1 + Real.sqrt 5) / 2) ^ n * (2 + Real.sqrt 5)) / Real.sqrt 5

private theorem T_eq (n : ℕ) :
    2 ^ (1 + n) + ((2 : ℝ) ^ (-(n : ℤ)) * ((1 - Real.sqrt 5) ^ n * (-2 + Real.sqrt 5) +
      (1 + Real.sqrt 5) ^ n * (2 + Real.sqrt 5))) / Real.sqrt 5 = T n := by
  rw [T, zpow_neg, zpow_natCast, div_pow, div_pow]
  ring

private theorem cnt_fib (n : ℕ) : cnt n = ((n + 2).fib, (n + 1).fib, 2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cnt (n + 1) = ((n + 1 + 2).fib, (n + 2).fib, 2 ^ (n + 1))
    simp only [cnt, ih, Nat.fib_add_two (n := n + 1), pow_succ]
    rw [Nat.add_comm ((n + 2).fib) ((n + 1).fib), Nat.mul_comm 2]

private theorem A'_fib (n : ℕ) : A' n = (n + 3).fib + 2 ^ (n + 1) := by
  change A' n = (n + 1 + 2).fib + 2 ^ (n + 1)
  simp only [A', cnt_fib, Nat.fib_add_two (n := n + 1), pow_succ]
  rw [Nat.add_comm ((n + 2).fib) ((n + 1).fib), Nat.mul_comm 2]

theorem OMA.solution : type_of% @OMA.S_oeis_a259215.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [T_eq, a_succ, A'_fib]
  push_cast
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : ((1 + Real.sqrt 5) / 2) ^ 3 = 2 + Real.sqrt 5 := by
    linear_combination ((3 + Real.sqrt 5) / 8) * hs
  have hm : ((1 - Real.sqrt 5) / 2) ^ 3 = 2 - Real.sqrt 5 := by
    linear_combination ((3 - Real.sqrt 5) / 8) * hs
  simp only [T, Real.coe_fib_eq, Real.goldenRatio, Real.goldenConj, pow_add, hp, hm]
  ring
