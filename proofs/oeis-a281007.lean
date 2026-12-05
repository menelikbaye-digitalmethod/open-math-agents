import OMAStatements.S_oeis_a281007
import Mathlib

open OMA.S_oeis_a281007

theorem OMA.a281007_row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem OMA.a281007_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a281007_row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp only [Nat.succ_eq_add_one] at this
    linarith

/-- For a divisor `i` of `j`: `i (i + 1) ≤ 2 j` iff `i² < 2 j`. -/
theorem OMA.a281007_hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

theorem OMA.a281007_width (j : ℕ) :
    srsDiagWidth j =
      (((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j)).card : ℤ) -
        (((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card : ℤ) := by
  unfold srsDiagWidth srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (if i % 2 = 1 ∧ i ∣ j then (1 : ℤ) else 0) - (if i % 2 = 0 ∧ i ∣ (j - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

theorem OMA.a281007_P (j : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a281007_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (OMA.a281007_hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    exact ⟨⟨h1, (OMA.a281007_hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem OMA.a281007_N (j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a281007_le] at hi ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
    obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    have hh : 1 ≤ h := by omega
    rw [show 2 * h / 2 = h by omega] at h4 ⊢
    have hle : h ≤ j := by nlinarith
    obtain ⟨t, ht⟩ := h4
    have hj' : j = h * (2 * t + 1) := by
      have : j = (j - h) + h := by omega
      rw [this, ht]
      ring
    refine ⟨⟨Dvd.intro _ hj'.symm, by omega⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have : h * (2 * t + 1) = h * (2 * s) := by rw [← hj', hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh this
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a281007_le] at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · refine ⟨⟨by omega, by nlinarith⟩, by omega, ?_⟩
      rw [show 2 * h / 2 = h by omega]
      refine ⟨t, ?_⟩
      rw [ht]
      have : h * (2 * t + 1) = 2 * h * t + h := by ring
      omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter] at hi
    show 2 * (i / 2) = i
    omega
  · intro h _
    show 2 * h / 2 = h
    omega

theorem OMA.a281007_E (j : ℕ) (hj : 1 ≤ j) :
    (j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j)).card =
      (j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j)).card := by
  apply Finset.card_nbij' (fun h => 2 * h) (fun e => e / 2)
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hh ⊢
    obtain ⟨⟨_, h0⟩, h3, h4⟩ := hh
    exact ⟨⟨h3, h0⟩, by omega, by nlinarith⟩
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨h1, h0⟩, h3, h4⟩ := he
    obtain ⟨h, rfl⟩ : ∃ h, e = 2 * h := ⟨e / 2, by omega⟩
    rw [show 2 * h / 2 = h by omega]
    exact ⟨⟨dvd_trans (Dvd.intro_left 2 rfl) h1, h0⟩, h1, by nlinarith⟩
  · intro h _
    show 2 * h / 2 = h
    omega
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    show 2 * (e / 2) = e
    omega

theorem OMA.a281007_main (j : ℕ) (hj : 1 ≤ j) : srsDiagWidth j = (numMiddleDivisors j : ℤ) := by
  rw [OMA.a281007_width, OMA.a281007_P j hj, OMA.a281007_N j hj]
  unfold numMiddleDivisors
  have hS := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => 2 * e * e < j)
  have hS2 := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => e % 2 = 0)
  have hT := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => 2 * e * e < j))
    (fun e => 2 * e ∣ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hS hS2 hT
  have e1 : j.divisors.filter (fun e => e * e < 2 * j ∧ 2 * e * e < j) =
      j.divisors.filter (fun e => 2 * e * e < j) := by
    apply Finset.filter_congr
    intro e _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by nlinarith, h⟩
  have e2 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (2 * e * e < j)) =
      j.divisors.filter (fun d => j ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * j) := by
    apply Finset.filter_congr
    intro e _
    rw [pow_two]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by nlinarith⟩
  have e3 : j.divisors.filter (fun e => e * e < 2 * j ∧ e % 2 = 0) =
      j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e4 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (e % 2 = 0)) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) := by
    apply Finset.filter_congr
    intro e _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by omega⟩
  have e5 : j.divisors.filter (fun e => 2 * e * e < j ∧ 2 * e ∣ j) =
      j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e6 : j.divisors.filter (fun e => 2 * e * e < j ∧ ¬ (2 * e ∣ j)) =
      j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  rw [e1, e2] at hS
  rw [e3, e4] at hS2
  rw [e5, e6] at hT
  have hE := OMA.a281007_E j hj
  omega

/-- The run state after reading a list. -/
def OMA.a281007_fin : Bool → List ℤ → Bool
  | b, [] => b
  | _, x :: xs => OMA.a281007_fin (decide (0 < x)) xs

theorem OMA.a281007_app : ∀ (M N : List ℤ) (b : Bool),
    countPosRunsAux b (M ++ N) = countPosRunsAux b M + countPosRunsAux (OMA.a281007_fin b M) N := by
  intro M
  induction M with
  | nil =>
    intro N b
    simp [countPosRunsAux, OMA.a281007_fin]
  | cons x xs ih =>
    intro N b
    rw [List.cons_append, countPosRunsAux, countPosRunsAux, OMA.a281007_fin]
    by_cases hx : 0 < x
    · rw [if_pos hx, if_pos hx, ih N true, show decide (0 < x) = true from decide_eq_true hx]
      ring
    · rw [if_neg hx, if_neg hx, ih N false, show decide (0 < x) = false from decide_eq_false hx]

theorem OMA.a281007_fin_snoc : ∀ (M : List ℤ) (b : Bool) (z : ℤ),
    OMA.a281007_fin b (M ++ [z]) = decide (0 < z) := by
  intro M
  induction M with
  | nil =>
    intro b z
    rfl
  | cons x xs ih =>
    intro b z
    rw [List.cons_append, OMA.a281007_fin, ih]

theorem OMA.a281007_one (b : Bool) (x : ℤ) :
    countPosRunsAux b [x] = if 0 < x ∧ b = false then 1 else 0 := by
  rw [countPosRunsAux]
  by_cases hx : 0 < x <;> cases b <;> simp [hx, countPosRunsAux]

/-- A palindrome with centre `c`: the parity of the number of positive runs. -/
theorem OMA.a281007_pal (c : ℤ) : ∀ (xs : List ℤ) (b : Bool),
    countPosRunsAux b (xs ++ c :: xs.reverse) % 2 =
      ((if 0 < c then 1 else 0) + (if b = true ∧ 0 < (xs ++ [c]).headD 0 then 1 else 0)) % 2 := by
  intro xs
  induction xs with
  | nil =>
    intro b
    simp only [List.nil_append, List.reverse_nil, List.headD_cons]
    rw [OMA.a281007_one]
    by_cases hc : 0 < c <;> cases b <;> simp [hc]
  | cons x xs ih =>
    intro b
    have e : (x :: xs) ++ c :: (x :: xs).reverse = [x] ++ ((xs ++ c :: xs.reverse) ++ [x]) := by
      simp
    have hfin : OMA.a281007_fin (decide (0 < x)) (xs ++ c :: xs.reverse) =
        decide (0 < (xs ++ [c]).headD 0) := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have e2 : (y :: ys) ++ c :: (y :: ys).reverse = ((y :: ys) ++ c :: ys.reverse) ++ [y] := by
          simp
        rw [e2, OMA.a281007_fin_snoc]
        rfl
    rw [e, OMA.a281007_app, OMA.a281007_app, OMA.a281007_one, OMA.a281007_one]
    have h1 : OMA.a281007_fin b [x] = decide (0 < x) := rfl
    rw [h1, hfin]
    have ihx := ih (decide (0 < x))
    simp only [List.cons_append, List.headD_cons]
    generalize (xs ++ [c]).headD 0 = H at ihx ⊢
    generalize countPosRunsAux (decide (0 < x)) (xs ++ c :: xs.reverse) = K at ihx ⊢
    by_cases hx : 0 < x <;> by_cases hh : 0 < H <;> by_cases hc : 0 < c <;> cases b <;>
      simp [hx, hh, hc] at ihx ⊢ <;> omega

theorem OMA.a281007_tail (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ srsLegTail j (srsRowLen j) ∧ srsLegTail j (srsRowLen j + 1) = 0 ∧ 1 ≤ srsRowLen j := by
  obtain ⟨h1, h2⟩ := OMA.a281007_row j
  have hr : 1 ≤ srsRowLen j := (OMA.a281007_le j 1).mpr (by omega)
  refine ⟨?_, ?_, hr⟩
  · unfold srsLegTail
    rw [if_pos ⟨hr, h1⟩]
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have : srsRowLen j * (srsRowLen j + 1) ≤ 2 * (j + 1) := by omega
    omega
  · unfold srsLegTail
    rw [if_neg]
    intro h
    have := h.2
    linarith

theorem OMA.a281007_half (j : ℕ) (hj : 1 ≤ j) :
    ∃ xs : List ℤ, srsWidthsHalf j = xs ++ [srsDiagWidth j] := by
  obtain ⟨t1, t2, hr⟩ := OMA.a281007_tail j hj
  obtain ⟨m, hm⟩ : ∃ m, srsRowLen j = m + 1 := ⟨srsRowLen j - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, srsLegTail j (m + 1) - srsLegTail j (m + 1 + 1) = q + 1 := by
    rw [hm] at t1 t2
    exact ⟨srsLegTail j (m + 1) - srsLegTail j (m + 1 + 1) - 1, by omega⟩
  unfold srsWidthsHalf srsDiagWidth
  rw [hm, List.range_succ, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hq, List.replicate_succ']
  exact ⟨_, (List.append_assoc _ _ _).symm⟩

theorem OMA.a281007_parity (j : ℕ) (hj : 1 ≤ j) :
    srsNumParts j % 2 = 1 ↔ 0 < numMiddleDivisors j := by
  obtain ⟨xs, hxs⟩ := OMA.a281007_half j hj
  have hm := OMA.a281007_main j hj
  unfold srsNumParts srsWidthsFull
  simp only []
  rw [hxs, List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons,
    List.append_assoc, List.singleton_append, OMA.a281007_pal, hm]
  simp only [Bool.false_eq_true, false_and, if_false, add_zero]
  by_cases h : 0 < numMiddleDivisors j
  · have h' : (0 : ℤ) < (numMiddleDivisors j : ℤ) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ ((0 : ℤ) < (numMiddleDivisors j : ℤ)) := by exact_mod_cast h
    simp [h, h']

theorem OMA.solution : type_of% @OMA.S_oeis_a281007.main := by
  intro n hn
  have hp : (fun j => 1 ≤ j ∧ srsNumParts j % 2 = 1) = (fun j => 1 ≤ j ∧ 0 < numMiddleDivisors j) := by
    funext j
    apply propext
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨a1, (OMA.a281007_parity j a1).mp a2⟩
    · rintro ⟨a1, a2⟩
      exact ⟨a1, (OMA.a281007_parity j a1).mpr a2⟩
  unfold a a_srs
  rw [hp]
  generalize Nat.nth (fun j => 1 ≤ j ∧ 0 < numMiddleDivisors j) (n - 1) = J
  rcases Nat.eq_zero_or_pos J with h | h
  · subst h
    decide
  · rw [OMA.a281007_main J h]
