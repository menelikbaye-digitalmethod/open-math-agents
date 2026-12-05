import OMAStatements.S_oeis_a269761

/-! Proof of the formulas of OEIS A269761. The pairs of an array with rows y_0, ..., y_L have weight
W = Sum hw(y_i) + Sum vw(y_i, y_(i+1)); prepending a row s adds hw(s) + vw(s, y_0). So the number N(L, s, j) of
row sequences starting with s of weight j ∈ {0, 1} satisfies a linear recursion over the states (s, j); the
states are grouped into 4 classes with the same number of successors in each class (checked by decide), giving
class counts V n c with an explicit linear recursion. a(n+1) is a fixed combination U n of them; the recurrence
follows by linear algebra (as in the merged G1-generated proofs, e.g. proofs/oeis-a224141.lean), and the g.f. and
the closed form follow from the recurrence and the initial values. -/

namespace OMAA269761Helpers

open OMA.S_oeis_a269761


/-- The rows of the array. -/
abbrev R := Fin 2 → Fin (5 + 1)

/-- 1 when the horizontal pair of the row totals 5. -/
def hw (r : R) : ℕ := if (r 0 : ℕ) + r 1 = 5 then 1 else 0

/-- The number of vertical pairs between consecutive rows r, s totalling 5. -/
def vw (r s : R) : ℕ := ∑ j : Fin 2, if (r j : ℕ) + s j = 5 then 1 else 0

/-- The weight (number of pairs totalling 5) of a sequence of L + 1 rows. -/
def W {L : ℕ} (y : Fin (L + 1) → R) : ℕ := (∑ i, hw (y i)) + ∑ i : Fin L, vw (y i.castSucc) (y i.succ)

lemma pairs_eq (L : ℕ) (x : Fin (L + 1) → R) : pairs (L + 1) x = W x := rfl

lemma W_cons (L : ℕ) (s : R) (y : Fin (L + 1) → R) :
    W (Fin.cons s y : Fin (L + 2) → R) = hw s + vw s (y 0) + W y := by
  have h1 : ∑ i : Fin (L + 2), hw ((Fin.cons s y : Fin (L + 2) → R) i) = hw s + ∑ i : Fin (L + 1), hw (y i) := by
    rw [Fin.sum_univ_succ (n := L + 1)]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have h2 : ∑ i : Fin (L + 1), vw ((Fin.cons s y : Fin (L + 2) → R) i.castSucc)
      ((Fin.cons s y : Fin (L + 2) → R) i.succ) = vw s (y 0) + ∑ i : Fin L, vw (y i.castSucc) (y i.succ) := by
    rw [Fin.sum_univ_succ (n := L)]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]
  unfold W
  rw [h1, h2]
  ring

/-- N L s j: the number of sequences of L + 1 rows starting with s, of weight j. -/
def N (L : ℕ) (s : R) (j : ℕ) : ℕ := ∑ y : Fin (L + 1) → R, if y 0 = s ∧ W y = j then 1 else 0

lemma W_one (y : Fin 1 → R) : W y = hw (y 0) := by
  simp [W]

lemma N_zero (s : R) (j : ℕ) : N 0 s j = if hw s = j then 1 else 0 := by
  unfold N
  simp only [W_one]
  rw [Finset.sum_eq_single (fun _ => s)]
  · simp
  · intro y _ hy
    rw [if_neg]
    rintro ⟨h0, -⟩
    apply hy
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma N_succ (L : ℕ) (s : R) (j : ℕ) (hj : j < 2) :
    N (L + 1) s j = ∑ t : R, ∑ j' ∈ Finset.range 2, if hw s + vw s t + j' = j then N L t j' else 0 := by
  have lhs : N (L + 1) s j = ∑ y : Fin (L + 1) → R, if hw s + vw s (y 0) + W y = j then 1 else 0 := by
    unfold N
    rw [← (Fin.consEquiv (fun _ : Fin (L + 2) => R)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single s]
    · show (if (Fin.cons s y : Fin (L + 2) → R) 0 = s ∧ W (Fin.cons s y : Fin (L + 2) → R) = j then 1 else 0) = _
      rw [Fin.cons_zero, W_cons]
      simp
    · intro r _ hr
      show (if (Fin.cons r y : Fin (L + 2) → R) 0 = s ∧ W (Fin.cons r y : Fin (L + 2) → R) = j then 1 else 0) = 0
      rw [Fin.cons_zero, if_neg (fun h => hr h.1)]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [lhs]
  unfold N
  have e : ∀ t : R, ∀ j' ∈ Finset.range 2, (if hw s + vw s t + j' = j then
      ∑ y : Fin (L + 1) → R, (if y 0 = t ∧ W y = j' then 1 else 0) else 0) =
      ∑ y : Fin (L + 1) → R, if y 0 = t ∧ W y = j' ∧ hw s + vw s t + j' = j then 1 else 0 := by
    intro t j' _
    split_ifs with hc
    · apply Finset.sum_congr rfl; intro y _
      by_cases hy : y 0 = t ∧ W y = j'
      · rw [if_pos hy, if_pos ⟨hy.1, hy.2, hc⟩]
      · rw [if_neg hy, if_neg (fun h => hy ⟨h.1, h.2.1⟩)]
    · symm; apply Finset.sum_eq_zero; intro y _
      rw [if_neg (fun h => hc h.2.2)]
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (e t))]
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (y 0)]
  · by_cases hw2 : W y < 2
    · rw [Finset.sum_eq_single (W y)]
      · by_cases hc : hw s + vw s (y 0) + W y = j
        · rw [if_pos hc, if_pos ⟨rfl, rfl, hc⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.2.2)]
      · intro j' _ hj'; rw [if_neg (fun h => hj' h.2.1.symm)]
      · intro h; exact absurd (Finset.mem_range.mpr hw2) h
    · rw [if_neg (by omega)]
      symm
      apply Finset.sum_eq_zero; intro j' hj'
      rw [if_neg]; intro h; have := Finset.mem_range.mp hj'; omega
  · intro t _ ht
    apply Finset.sum_eq_zero; intro j' _
    rw [if_neg (fun h => ht h.1.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Index of a row in the class table. -/
def code (r : R) : ℕ := (r 0 : ℕ) + (5 + 1) * (r 1 : ℕ)

/-- The class of a state (first row s, weight j): states of one class have the same number of successors in each
class. -/
def cls (s : R) (j : ℕ) : ℕ := ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List ℕ).getD (2 * code s + j) 0

/-- Mt i c: the number of successors in class c of a state of class i. -/
def Mt (i c : ℕ) : ℕ :=
  (([[21, 0, 4, 0],
    [8, 21, 2, 4],
    [0, 0, 0, 0],
    [20, 0, 5, 0]] : List (List ℕ)).getD i []).getD c 0

/-- V n c: the count N n s j of a state (s, j) of class c. -/
def V : ℕ → ℕ → ℕ
  | 0, c => ([1, 0, 0, 1] : List ℕ).getD c 0
  | n + 1, 0 => 21 * V n 0 + 4 * V n 2
  | n + 1, 1 => 8 * V n 0 + 21 * V n 1 + 2 * V n 2 + 4 * V n 3
  | n + 1, 3 => 20 * V n 0 + 5 * V n 2
  | _ + 1, _ => 0

theorem cls_lt : ∀ s : R, ∀ j < 2, cls s j < 4 := by decide +kernel

theorem cnt : ∀ s : R, ∀ j < 2, ∀ c < 4,
    (∑ t : R, ∑ j' ∈ Finset.range 2, if hw s + vw s t + j' = j ∧ cls t j' = c then 1 else 0) =
      Mt (cls s j) c := by
  decide +kernel

theorem cnt0 : ∀ s : R, ∀ j < 2, (if hw s = j then 1 else 0) = V 0 (cls s j) := by decide +kernel

theorem tcnt : ∀ c < 4, (Finset.univ.filter (fun s : R => cls s 1 = c)).card = ([0, 30, 0, 6] : List ℕ).getD c 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step (n : ℕ) : ∀ i < 4, (∑ c ∈ Finset.range 4, Mt i c * V n c) = V (n + 1) i := by
  intro i hi
  interval_cases i <;> simp [Finset.sum_range_succ, Mt, V]

theorem regroup (s : R) (j : ℕ) (g : ℕ → ℕ) :
    (∑ t : R, ∑ j' ∈ Finset.range 2, if hw s + vw s t + j' = j then g (cls t j') else 0) =
      ∑ c ∈ Finset.range 4, (∑ t : R, ∑ j' ∈ Finset.range 2,
        if hw s + vw s t + j' = j ∧ cls t j' = c then 1 else 0) * g c := by
  have h1 : ∀ t : R, ∀ j' ∈ Finset.range 2, (if hw s + vw s t + j' = j then g (cls t j') else 0) =
      ∑ c ∈ Finset.range 4, if hw s + vw s t + j' = j ∧ cls t j' = c then g c else 0 := by
    intro t j' hj'
    rw [Finset.sum_eq_single (cls t j')]
    · by_cases hc : hw s + vw s t + j' = j <;> simp [hc]
    · intro c _ hc; rw [if_neg (fun h => hc h.2.symm)]
    · intro h; exact absurd (Finset.mem_range.mpr (cls_lt t j' (Finset.mem_range.mp hj'))) h
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (h1 t))]
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j' _
  split_ifs <;> simp

theorem N_eq (n : ℕ) : ∀ s : R, ∀ j < 2, N n s j = V n (cls s j) := by
  induction n with
  | zero => intro s j hj; rw [N_zero]; exact cnt0 s j hj
  | succ n ih =>
    intro s j hj
    rw [N_succ n s j hj]
    have e : ∀ t : R, ∀ j' ∈ Finset.range 2, (if hw s + vw s t + j' = j then N n t j' else 0) =
        if hw s + vw s t + j' = j then V n (cls t j') else 0 := by
      intro t j' hj'
      rw [ih t j' (Finset.mem_range.mp hj')]
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (e t)), regroup, ← step n (cls s j) (cls_lt s j hj)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [cnt s j hj c (Finset.mem_range.mp hc)]

/-- U n: the number of arrays with n + 1 rows and exactly one pair. -/
def U (n : ℕ) : ℕ := 30 * V n 1 + 6 * V n 3

theorem a_eq (n : ℕ) : a (n + 1) = U n := by
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h1 : (∑ x : Fin (n + 1) → Fin 2 → Fin 6, if pairs (n + 1) x = 1 then 1 else 0) =
      ∑ s : R, N n s 1 := by
    unfold N
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (y 0)]
    · rw [pairs_eq]; by_cases h : W y = 1 <;> simp [h]
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp only [fun s => N_eq n s 1 (by norm_num)]
  have h2 : (∑ s : R, V n (cls s 1)) = ∑ c ∈ Finset.range 4, (Finset.univ.filter (fun s : R => cls s 1 = c)).card * V n c := by
    have h3 : ∀ s : R, V n (cls s 1) = ∑ c ∈ Finset.range 4, if cls s 1 = c then V n c else 0 := by
      intro s
      rw [Finset.sum_eq_single (cls s 1)]
      · simp
      · intro c _ hc; rw [if_neg (fun h => hc h.symm)]
      · intro h; exact absurd (Finset.mem_range.mpr (cls_lt s 1 (by norm_num))) h
    rw [Finset.sum_congr rfl (fun s _ => h3 s), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [h2]
  have h4 : ∀ c ∈ Finset.range 4, (Finset.univ.filter (fun s : R => cls s 1 = c)).card * V n c =
      ([0, 30, 0, 6] : List ℕ).getD c 0 * V n c := by
    intro c hc; rw [tcnt c (Finset.mem_range.mp hc)]
  rw [Finset.sum_congr rfl h4]
  simp [Finset.sum_range_succ, U]

theorem up0 (n : ℕ) : U n = 30 * V n 1 + 6 * V n 3 := rfl

theorem up1 (n : ℕ) : U (n + 1) = 360 * V n 0 + 630 * V n 1 + 90 * V n 2 + 120 * V n 3 := by
  rw [up0 (n + 1)]
  simp only [V]
  ring

theorem up2 (n : ℕ) : U (n + 2) = 15000 * V n 0 + 13230 * V n 1 + 3300 * V n 2 + 2520 * V n 3 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, up1 (n + 1)]
  simp only [V]
  ring

theorem up3 (n : ℕ) : U (n + 3) = 471240 * V n 0 + 277830 * V n 1 + 99060 * V n 2 + 52920 * V n 3 := by
  rw [show n + 3 = (n + 1) + 2 from rfl, up2 (n + 1)]
  simp only [V]
  ring

theorem kry (n : ℕ) :
    (150 * (V n 2 : ℚ) = 0) := by
  induction n with
  | zero => norm_num [V]
  | succ n ih =>
    have h0 := ih
    simp only [V]; push_cast; linear_combination (0 : ℚ) * h0

theorem a_v1 : a 1 = 6 := by
  rw [show a 1 = U 0 from a_eq _]; decide +kernel

theorem a_v2 : a 2 = 480 := by
  rw [show a 2 = U 1 from a_eq _]; decide +kernel

theorem a_v3 : a 3 = 17520 := by
  rw [show a 3 = U 2 from a_eq _]; decide +kernel

set_option maxHeartbeats 0 in
theorem a_rec : ∀ m : ℕ, 4 ≤ m → (a m : ℤ) = 42 * (a (m - 1) : ℤ) - 441 * (a (m - 2) : ℤ) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega]
  rw [show a (k + 4) = U (k + 3) from a_eq _, show a (k + 3) = U (k + 2) from a_eq _, show a (k + 2) = U (k + 1) from a_eq _]
  rw [up3 k, up2 k, up1 k]
  push_cast
  have h := (kry k)
  have hz : 150 * (V k 2 : ℤ) = 0 := by exact_mod_cast h
  linear_combination hz

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have e1 : F' * ((1 - 21 * PowerSeries.X) ^ 2) = F' - PowerSeries.C (42 : ℚ) * (PowerSeries.X ^ 1 * F') + PowerSeries.C (441 : ℚ) * (PowerSeries.X ^ 2 * F') := by
    simp only [map_ofNat, map_one]
    ring
  have e2 : (6 * PowerSeries.X * (1 + 38 * PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries ℚ) = PowerSeries.C (6 : ℚ) * PowerSeries.X ^ 1 + PowerSeries.C (228 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (6 : ℚ) * PowerSeries.X ^ 3 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  simp only [F', map_sub, map_add, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
  by_cases hn : n ≤ 3
  · interval_cases n <;> norm_num [a_v1, a_v2, a_v3]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    have h := a_rec (j + 4) (by omega)
    rw [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega] at h
    have q : (a (j + 4) : ℚ) = 42 * (a (j + 3) : ℚ) - 441 * (a (j + 2) : ℚ) := by exact_mod_cast h
    simp
    linear_combination q

theorem a_v4 : a 4 = 524160 := by
  rw [show a 4 = U 3 from a_eq _]; decide +kernel


theorem cl_nat : ∀ m : ℕ, (a (m + 3) : ℚ) = 80 * 3 * 21 ^ m * (31 * (m : ℚ) + 73) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
    · norm_num [a_v3]
    · norm_num [a_v4]
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
      have h1 := ih (q + 1) (by omega)
      have h2 := ih q (by omega)
      have hr := a_rec (q + 2 + 3) (by omega)
      rw [show q + 2 + 3 - 1 = q + 1 + 3 by omega, show q + 2 + 3 - 2 = q + 3 by omega] at hr
      have hq : (a (q + 2 + 3) : ℚ) = 42 * (a (q + 1 + 3) : ℚ) - 441 * (a (q + 3) : ℚ) := by exact_mod_cast hr
      rw [hq, h1, h2]
      push_cast
      ring

theorem closed0 : ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = 80 * (3 : ℚ) ^ ((n : ℤ) - 2) * (7 : ℚ) ^ ((n : ℤ) - 3) * (31 * (n : ℚ) - 20) := by
  intro n hn
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · rw [a_v2]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [cl_nat m, show ((m + 3 : ℕ) : ℤ) - 3 = (m : ℤ) by push_cast; ring,
      show ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
    push_cast
    rw [show (21 : ℚ) = 3 * 7 by norm_num, mul_pow]
    ring

end OMAA269761Helpers

open OMA.S_oeis_a269761 OMAA269761Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a269761.main :=
  ⟨a_rec, gf_eq, closed0⟩
