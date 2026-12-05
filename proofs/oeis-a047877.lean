import OMAStatements.S_oeis_a047877
import Mathlib

/-!
# A047877: Wu's recurrence and generating function for half the antidiagonal sums of the
knight-distance array of the quarter board

1. `T i j = f i j` for an explicit `f` (`T_eq`): `f` grows by at most 1 along a knight's move
   (`f_lip`), so no square is reached in fewer than `f` moves; and every square but the corner
   has a neighbour on the board with `f` one less (`descent`), so `f` moves suffice.
2. With F(n) = Sum_{i=0..n} f(i, n-i): for n ≥ 5 the antidiagonal i + j = n splits into two outer
   parts, where f(i, n-i) = (n - 2i) - 2*floor((n - 3i)/4) for i ≤ n/3, and a middle part where
   f is the constant n - 2*floor(n/3). Moving the outer part by a knight's move gives
   F(n+3) = F(n) + 4n + 8 - 2*floor(n/3) - 4*floor((n+3)/4) (`F_step`).
3. a(n) = F(n)/2 in ℚ (`a_eq_F`). The recurrence is linear arithmetic from four instances of
   `F_step`; the generating function follows from the recurrence and the values a(0), ..., a(14).

Controls: the entry's terms a(0), ..., a(15), and entries of A049604 (`T_controls`).
-/

namespace OMA.S_oeis_a047877

/-- The closed form of the knight distance on the quarter board. -/
def f (i j : ℕ) : ℕ :=
  if i + j = 1 then 3
  else if 2 * j ≤ i then (i - j) - 2 * ((i - 2 * j) / 4)
  else if 2 * i ≤ j then (j - i) - 2 * ((j - 2 * i) / 4)
  else if j ≤ i then (if i ≤ j ∧ i ≤ 2 then 4 else (i - j) + 2 * ((2 * j - i + 2) / 3))
  else (j - i) + 2 * ((2 * i - j + 2) / 3)

set_option maxHeartbeats 2000000 in
lemma f_symm (i j : ℕ) : f i j = f j i := by
  unfold f; split_ifs <;> omega

lemma knight_cases {i j i' j' : ℕ} (h : KnightMove (i, j) (i', j')) :
    ((i' = i + 1 ∨ i = i' + 1) ∧ (j' = j + 2 ∨ j = j' + 2)) ∨
    ((i' = i + 2 ∨ i = i' + 2) ∧ (j' = j + 1 ∨ j = j' + 1)) := by
  simp only [KnightMove] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; constructor <;> omega
  · right; constructor <;> omega

lemma km_mk {i j i' j' : ℕ}
    (h : ((i' + 1 = i ∨ i + 1 = i') ∧ (j' + 2 = j ∨ j + 2 = j')) ∨
         ((i' + 2 = i ∨ i + 2 = i') ∧ (j' + 1 = j ∨ j + 1 = j'))) :
    KnightMove (i', j') (i, j) := by
  simp only [KnightMove]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; constructor <;> omega
  · right; constructor <;> omega

set_option maxHeartbeats 2000000 in
lemma lip1 (i j : ℕ) : f (i + 1) (j + 2) ≤ f i j + 1 := by
  unfold f; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma lip2 (i j : ℕ) : f i j ≤ f (i + 1) (j + 2) + 1 := by
  unfold f; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma lip3 (i j : ℕ) : f (i + 1) j ≤ f i (j + 2) + 1 := by
  unfold f; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma lip4 (i j : ℕ) : f i (j + 2) ≤ f (i + 1) j + 1 := by
  unfold f; split_ifs <;> omega

lemma lip5 (i j : ℕ) : f (i + 2) (j + 1) ≤ f i j + 1 := by
  rw [f_symm (i + 2) (j + 1), f_symm i j]; exact lip1 j i

lemma lip6 (i j : ℕ) : f i j ≤ f (i + 2) (j + 1) + 1 := by
  rw [f_symm (i + 2) (j + 1), f_symm i j]; exact lip2 j i

lemma lip7 (i j : ℕ) : f (i + 2) j ≤ f i (j + 1) + 1 := by
  rw [f_symm (i + 2) j, f_symm i (j + 1)]; exact lip4 j i

lemma lip8 (i j : ℕ) : f i (j + 1) ≤ f (i + 2) j + 1 := by
  rw [f_symm (i + 2) j, f_symm i (j + 1)]; exact lip3 j i

/-- `f` grows by at most 1 along a knight's move. -/
lemma f_lip {i j i' j' : ℕ} (h : KnightMove (i, j) (i', j')) : f i' j' ≤ f i j + 1 := by
  rcases knight_cases h with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2
  · exact lip1 _ _
  · exact lip3 _ _
  · exact lip4 _ _
  · exact lip2 _ _
  · exact lip5 _ _
  · exact lip7 _ _
  · exact lip8 _ _
  · exact lip6 _ _

lemma lower : ∀ (k : ℕ) (p : ℕ × ℕ), Reachable k p → f p.1 p.2 ≤ k
  | 0, p, h => by
    have hp : p = (0, 0) := h
    subst hp
    decide
  | k + 1, p, h => by
    have h' : ∃ q : ℕ × ℕ, Reachable k q ∧ KnightMove q p := h
    obtain ⟨q, hq, hm⟩ := h'
    have h1 := lower k q hq
    have h2 := f_lip (i := q.1) (j := q.2) (i' := p.1) (j' := p.2) hm
    omega

set_option maxHeartbeats 2000000 in
lemma descentA (i j : ℕ) (h : 2 * j + 2 ≤ i) : f i (j + 1) + 1 = f (i + 2) j := by
  unfold f; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma descentB (i j : ℕ) (h : j ≤ i + 1) (h' : i < 2 * j + 4) (e1 : ¬(i = 1 ∧ j = 0))
    (e2 : ¬(i = 1 ∧ j = 1)) (e3 : ¬(i = 2 ∧ j = 2)) : f i j + 1 = f (i + 2) (j + 1) := by
  unfold f; split_ifs <;> omega

lemma descent_ge (i j : ℕ) (hji : j ≤ i) (h0 : 0 < i) :
    ∃ i' j', KnightMove (i', j') (i, j) ∧ f i' j' + 1 = f i j := by
  by_cases h1 : i = 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h1; exact ⟨3, 1, km_mk (by omega), by decide⟩
  by_cases h2 : i = 2 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h2; exact ⟨1, 2, km_mk (by omega), by decide⟩
  by_cases h3 : i = 3 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h3; exact ⟨4, 2, km_mk (by omega), by decide⟩
  by_cases h4 : i = 3 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h4; exact ⟨1, 2, km_mk (by omega), by decide⟩
  by_cases h5 : i = 1 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h5; exact ⟨3, 2, km_mk (by omega), by decide⟩
  by_cases h6 : i = 3 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := h6; exact ⟨1, 3, km_mk (by omega), by decide⟩
  by_cases h7 : i = 4 ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := h7; exact ⟨3, 1, km_mk (by omega), by decide⟩
  by_cases h8 : 2 * j + 4 ≤ i
  · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 2 := ⟨i - 2, by omega⟩
    exact ⟨i0, j + 1, km_mk (by omega), descentA i0 j (by omega)⟩
  · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 2 := ⟨i - 2, by omega⟩
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
    exact ⟨i0, j0, km_mk (by omega),
      descentB i0 j0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- Every square but the corner has a neighbour on the board with `f` one less. -/
lemma descent (i j : ℕ) (h : ¬(i = 0 ∧ j = 0)) :
    ∃ i' j', KnightMove (i', j') (i, j) ∧ f i' j' + 1 = f i j := by
  rcases Nat.le_total j i with hji | hij
  · exact descent_ge i j hji (by omega)
  · obtain ⟨i', j', hm, hf⟩ := descent_ge j i hij (by omega)
    have hk := knight_cases hm
    refine ⟨j', i', km_mk (by omega), ?_⟩
    rw [f_symm j' i', f_symm i j]; exact hf

lemma f_eq_zero {i j : ℕ} (h : f i j = 0) : i = 0 ∧ j = 0 := by
  unfold f at h; split_ifs at h <;> omega

lemma reach : ∀ (k i j : ℕ), f i j = k → Reachable k (i, j)
  | 0, i, j, h => by
    obtain ⟨rfl, rfl⟩ := f_eq_zero h
    show ((0 : ℕ), (0 : ℕ)) = (0, 0)
    rfl
  | k + 1, i, j, h => by
    have hne : ¬(i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      have h00 : f 0 0 = 0 := by decide
      omega
    obtain ⟨i', j', hm, hf⟩ := descent i j hne
    show ∃ q : ℕ × ℕ, Reachable k q ∧ KnightMove q (i, j)
    exact ⟨(i', j'), reach k i' j' (by omega), hm⟩

/-- The knight distance on the quarter board is `f`. -/
lemma T_eq (i j : ℕ) : T i j = f i j := by
  have hmem : f i j ∈ {k : ℕ | Reachable k (i, j)} := reach _ i j rfl
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · exact lower _ (i, j) (Nat.sInf_mem ⟨_, hmem⟩)

/-- Controls: entries of A049604 (its rows 0, 3, 2, 3, 2, ... and 3, 4, 1, 2, 3, ...). -/
lemma T_controls : T 0 0 = 0 ∧ T 0 1 = 3 ∧ T 0 2 = 2 ∧ T 0 3 = 3 ∧ T 0 4 = 2 ∧ T 1 0 = 3 ∧
    T 1 1 = 4 ∧ T 1 2 = 1 ∧ T 1 3 = 2 ∧ T 2 2 = 4 ∧ T 3 3 = 2 ∧ T 4 4 = 4 := by
  simp only [T_eq]
  decide

/-- The antidiagonal sums of `f`. -/
def F (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), f i (n - i)

lemma a_eq_F (n : ℕ) : a n = (1 / 2) * (F n : ℚ) := by
  simp only [a, F, T_eq, Nat.cast_sum]

/-- The value of `f` at `(i, n - i)` for `i ≤ n / 3`. -/
def G (n i : ℕ) : ℕ := (n - 2 * i) - 2 * ((n - 3 * i) / 4)

/-- The outer part of the antidiagonal sum. -/
def L (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n / 3 + 1), G n i

lemma split3 (h : ℕ → ℕ) (n m : ℕ) (hm : 2 * m + 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), h i =
      ∑ i ∈ Finset.range (m + 1), h i + ∑ i ∈ Finset.Ico (m + 1) (n - m), h i +
        ∑ i ∈ Finset.range (m + 1), h (n - i) := by
  have h1 := Finset.sum_Ico_consecutive h (Nat.zero_le (m + 1)) (show m + 1 ≤ n - m by omega)
  have h2 := Finset.sum_Ico_consecutive h (Nat.zero_le (n - m)) (show n - m ≤ n + 1 by omega)
  have h3 := Finset.sum_Ico_reflect h 0 (show m + 1 ≤ n + 1 by omega)
  have e : n + 1 - (m + 1) = n - m := by omega
  rw [e, Nat.sub_zero] at h3
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← h2, ← h1, h3]

set_option maxHeartbeats 2000000 in
lemma F_eq (n : ℕ) (hn : 5 ≤ n) :
    F n = 2 * L n + (n - 2 * (n / 3) - 1) * (n - 2 * (n / 3)) := by
  have hs := split3 (fun i => f i (n - i)) n (n / 3) (by omega)
  beta_reduce at hs
  have hL : ∑ i ∈ Finset.range (n / 3 + 1), f i (n - i) =
      ∑ i ∈ Finset.range (n / 3 + 1), G n i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n / 3 + 1 := Finset.mem_range.mp hi
    unfold f G; split_ifs <;> omega
  have hR : ∑ i ∈ Finset.range (n / 3 + 1), f (n - i) (n - (n - i)) =
      ∑ i ∈ Finset.range (n / 3 + 1), G n i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n / 3 + 1 := Finset.mem_range.mp hi
    unfold f G; split_ifs <;> omega
  have hc : ∀ i ∈ Finset.Ico (n / 3 + 1) (n - n / 3), f i (n - i) = n - 2 * (n / 3) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    unfold f; split_ifs <;> omega
  have hM : ∑ i ∈ Finset.Ico (n / 3 + 1) (n - n / 3), f i (n - i) =
      (n - 2 * (n / 3) - 1) * (n - 2 * (n / 3)) := by
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    congr 1
    omega
  unfold F L
  rw [hs, hL, hR, hM]
  ring

lemma L_step (n : ℕ) : L (n + 3) = L n + (n / 3 + 1) + (n + 3 - 2 * ((n + 3) / 4)) := by
  unfold L
  have e : (n + 3) / 3 + 1 = (n / 3 + 1) + 1 := by omega
  have hc : ∀ i ∈ Finset.range (n / 3 + 1), G (n + 3) (i + 1) = G n i + 1 := by
    intro i hi
    have hi' : i < n / 3 + 1 := Finset.mem_range.mp hi
    unfold G; omega
  have g0 : G (n + 3) 0 = n + 3 - 2 * ((n + 3) / 4) := by unfold G; omega
  rw [e, Finset.sum_range_succ', Finset.sum_congr rfl hc, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, g0]

lemma F_step (n : ℕ) (hn : 5 ≤ n) :
    F (n + 3) = F n + (4 * n + 8 - 2 * (n / 3) - 4 * ((n + 3) / 4)) := by
  obtain ⟨c, hc⟩ : ∃ c, n - 2 * (n / 3) = c + 1 := ⟨n - 2 * (n / 3) - 1, by omega⟩
  have e1 : n + 3 - 2 * ((n + 3) / 3) = c + 2 := by omega
  have e2 : n - 2 * (n / 3) - 1 = c := by omega
  have e3 : n + 3 - 2 * ((n + 3) / 3) - 1 = c + 1 := by omega
  have hp : (c + 1) * (c + 2) = c * (c + 1) + 2 * (c + 1) := by ring
  rw [F_eq (n + 3) (by omega), F_eq n hn, L_step, e3, e1, e2, hc, hp]
  generalize c * (c + 1) = P
  omega

lemma F_rec (n : ℕ) (hn : 14 < n) :
    (F n : ℤ) = 2 * F (n - 3) + F (n - 4) - F (n - 6) - 2 * F (n - 7) + F (n - 10) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have h1 : F (k + 3) = F k + (4 * k + 8 - 2 * (k / 3) - 4 * ((k + 3) / 4)) :=
    F_step k (by omega)
  have h2 : F (k + 6) =
      F (k + 3) + (4 * (k + 3) + 8 - 2 * ((k + 3) / 3) - 4 * ((k + 3 + 3) / 4)) :=
    F_step (k + 3) (by omega)
  have h3 : F (k + 7) =
      F (k + 4) + (4 * (k + 4) + 8 - 2 * ((k + 4) / 3) - 4 * ((k + 4 + 3) / 4)) :=
    F_step (k + 4) (by omega)
  have h4 : F (k + 10) =
      F (k + 7) + (4 * (k + 7) + 8 - 2 * ((k + 7) / 3) - 4 * ((k + 7 + 3) / 4)) :=
    F_step (k + 7) (by omega)
  have e1 : k + 10 - 3 = k + 7 := by omega
  have e2 : k + 10 - 4 = k + 6 := by omega
  have e3 : k + 10 - 6 = k + 4 := by omega
  have e4 : k + 10 - 7 = k + 3 := by omega
  have e5 : k + 10 - 10 = k := by omega
  rw [e1, e2, e3, e4, e5]
  omega

lemma recurrence (n : ℕ) (hn : 14 < n) :
    a n = 2 * a (n - 3) + a (n - 4) - a (n - 6) - 2 * a (n - 7) + a (n - 10) := by
  have h := F_rec n hn
  have hq : (F n : ℚ) = 2 * F (n - 3) + F (n - 4) - F (n - 6) - 2 * F (n - 7) + F (n - 10) := by
    exact_mod_cast h
  rw [a_eq_F, a_eq_F, a_eq_F, a_eq_F, a_eq_F, a_eq_F, hq]
  ring

/-! Controls: the entry's listed terms a(0), ..., a(15). -/

lemma F_0 : F 0 = 0 := by decide +kernel
lemma F_1 : F 1 = 6 := by decide +kernel
lemma F_2 : F 2 = 8 := by decide +kernel
lemma F_3 : F 3 = 8 := by decide +kernel
lemma F_4 : F 4 = 12 := by decide +kernel
lemma F_5 : F 5 = 18 := by decide +kernel
lemma F_6 : F 6 = 22 := by decide +kernel
lemma F_7 : F 7 = 28 := by decide +kernel
lemma F_8 : F 8 = 36 := by decide +kernel
lemma F_9 : F 9 = 42 := by decide +kernel
lemma F_10 : F 10 = 52 := by decide +kernel
lemma F_11 : F 11 = 64 := by decide +kernel
lemma F_12 : F 12 = 68 := by decide +kernel
lemma F_13 : F 13 = 82 := by decide +kernel
lemma F_14 : F 14 = 98 := by decide +kernel
lemma F_15 : F 15 = 104 := by decide +kernel

lemma a_0 : a 0 = 0 := by rw [a_eq_F, F_0]; norm_num
lemma a_1 : a 1 = 3 := by rw [a_eq_F, F_1]; norm_num
lemma a_2 : a 2 = 4 := by rw [a_eq_F, F_2]; norm_num
lemma a_3 : a 3 = 4 := by rw [a_eq_F, F_3]; norm_num
lemma a_4 : a 4 = 6 := by rw [a_eq_F, F_4]; norm_num
lemma a_5 : a 5 = 9 := by rw [a_eq_F, F_5]; norm_num
lemma a_6 : a 6 = 11 := by rw [a_eq_F, F_6]; norm_num
lemma a_7 : a 7 = 14 := by rw [a_eq_F, F_7]; norm_num
lemma a_8 : a 8 = 18 := by rw [a_eq_F, F_8]; norm_num
lemma a_9 : a 9 = 21 := by rw [a_eq_F, F_9]; norm_num
lemma a_10 : a 10 = 26 := by rw [a_eq_F, F_10]; norm_num
lemma a_11 : a 11 = 32 := by rw [a_eq_F, F_11]; norm_num
lemma a_12 : a 12 = 34 := by rw [a_eq_F, F_12]; norm_num
lemma a_13 : a 13 = 41 := by rw [a_eq_F, F_13]; norm_num
lemma a_14 : a 14 = 49 := by rw [a_eq_F, F_14]; norm_num
lemma a_15 : a 15 = 52 := by rw [a_eq_F, F_15]; norm_num

open PowerSeries in
lemma gf :
    PowerSeries.mk a * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 + 2 * X ^ 3 - 1) =
      X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 + 2 * X ^ 4
        - 4 * X ^ 2 - 4 * X - 3) := by
  have el : PowerSeries.mk a * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 + 2 * X ^ 3 - 1) =
      PowerSeries.mk a * X ^ 10
        - C (2 : ℚ) * (PowerSeries.mk a * X ^ 7)
        - PowerSeries.mk a * X ^ 6
        + PowerSeries.mk a * X ^ 4
        + C (2 : ℚ) * (PowerSeries.mk a * X ^ 3)
        - PowerSeries.mk a := by
    simp only [map_ofNat]; ring
  have er : (X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 + 2 * X ^ 4
        - 4 * X ^ 2 - 4 * X - 3) : PowerSeries ℚ) =
      C (5 : ℚ) * X ^ 14 - C (4 : ℚ) * X ^ 14 + C (5 : ℚ) * X ^ 12 - C (4 : ℚ) * X ^ 12
        - C (5 : ℚ) * X ^ 10 + C (4 : ℚ) * X ^ 10 - C (2 : ℚ) * X ^ 9
        - C (4 : ℚ) * X ^ 8 - C (5 : ℚ) * X ^ 7 + C (4 : ℚ) * X ^ 7
        + C (5 : ℚ) * X ^ 6 - C (4 : ℚ) * X ^ 6 + C (2 : ℚ) * X ^ 5
        - C (4 : ℚ) * X ^ 3 - C (4 : ℚ) * X ^ 2 - C (3 : ℚ) * X ^ 1 := by
    simp only [map_ofNat]; ring
  rw [el, er]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C, PowerSeries.coeff_mk]
  by_cases hn : n < 15
  · interval_cases n <;>
      norm_num [a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13, a_14]
  · have hrec := recurrence n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    linarith

end OMA.S_oeis_a047877

theorem OMA.solution : type_of% @OMA.S_oeis_a047877.main :=
  ⟨OMA.S_oeis_a047877.recurrence, OMA.S_oeis_a047877.gf⟩
