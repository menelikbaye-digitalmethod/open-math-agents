import OMAStatements.S_oeis_a353657

open OMA.S_oeis_a353657

private lemma lucas_succ (k : ℕ) : lucas (k + 1) = Nat.fib k + Nat.fib (k + 2) := by
  simp [lucas]

private lemma fib_pos : ∀ k : ℕ, 1 ≤ Nat.fib (k + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    rw [Nat.fib_add_two]
    have := fib_pos (k + 1)
    omega

private lemma fib_le_succ : ∀ k : ℕ, Nat.fib k ≤ Nat.fib (k + 1)
  | 0 => by decide
  | k + 1 => by
    rw [Nat.fib_add_two]
    omega

private lemma fib_mono {i j : ℕ} (h : i ≤ j) : Nat.fib i ≤ Nat.fib j := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (fib_le_succ m)

private lemma lucas_mono {i j : ℕ} (h : i ≤ j) : lucas i ≤ lucas j := by
  unfold lucas
  have h1 := fib_mono (Nat.sub_le_sub_right h 1)
  have h2 := fib_mono (Nat.add_le_add_right h 1)
  omega

private lemma le_fib_add_two : ∀ n : ℕ, n + 1 ≤ Nat.fib (n + 2)
  | 0 => by decide
  | n + 1 => by
    rw [Nat.fib_add_two]
    have h1 := fib_pos n
    have h2 := le_fib_add_two n
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

private lemma gFib_eq {n k : ℕ} (hk : 2 ≤ k) (hle : Nat.fib k ≤ n) (hlt : n < Nat.fib (k + 1)) :
    gFib n = Nat.fib k := by
  unfold gFib
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    apply fib_mono
    by_contra hjk
    have h1 : Nat.fib (k + 1) ≤ Nat.fib j := fib_mono (by omega)
    omega
  · apply Finset.le_sup (f := Nat.fib)
    simp only [Finset.mem_filter, Finset.mem_range]
    have hkb : k - 2 + 1 ≤ Nat.fib (k - 2 + 2) := le_fib_add_two (k - 2)
    have hk2 : k - 2 + 2 = k := by omega
    rw [hk2] at hkb
    exact ⟨by omega, hk, hle⟩

private lemma gLucas_eq {n k : ℕ} (hk : 1 ≤ k) (hle : lucas k ≤ n) (hlt : n < lucas (k + 1)) :
    gLucas n = lucas k := by
  unfold gLucas
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    apply lucas_mono
    by_contra hjk
    have h1 : lucas (k + 1) ≤ lucas j := lucas_mono (by omega)
    omega
  · apply Finset.le_sup (f := lucas)
    simp only [Finset.mem_filter, Finset.mem_range]
    have hkb : k - 1 + 1 ≤ Nat.fib (k - 1 + 2) := le_fib_add_two (k - 1)
    have hkl : lucas k = Nat.fib (k - 1) + Nat.fib (k + 1) := rfl
    have hk1 : k - 1 + 2 = k + 1 := by omega
    rw [hk1] at hkb
    exact ⟨by omega, hk, hle⟩

private lemma gFib_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ gFib n := by
  unfold gFib
  have h : Nat.fib 2 ≤ ((Finset.range (n + 2)).filter (fun k => 2 ≤ k ∧ Nat.fib k ≤ n)).sup Nat.fib := by
    apply Finset.le_sup (f := Nat.fib)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, le_rfl, ?_⟩
    change 1 ≤ n
    exact hn
  simpa using h

private lemma gLucas_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ gLucas n := by
  unfold gLucas
  have h : lucas 1 ≤ ((Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ lucas k ≤ n)).sup lucas := by
    apply Finset.le_sup (f := lucas)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, le_rfl, ?_⟩
    change 1 ≤ n
    exact hn
  simpa [lucas] using h

private lemma cnt_zero (f : ℕ) (b : Bool) : cnt f b 0 = 0 := by
  cases f <;> simp [cnt]

private lemma cnt_fuel_eq : ∀ n b f1 f2, n ≤ f1 → n ≤ f2 → cnt f1 b n = cnt f2 b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b f1 f2 h1 h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cnt_zero]
    · cases f1 with
      | zero => omega
      | succ f1 =>
        cases f2 with
        | zero => omega
        | succ f2 =>
          have hn0 : n ≠ 0 := by omega
          simp only [cnt, hn0, ↓reduceIte]
          congr 1
          set step := if b then gFib n else gLucas n
          have hstep : 1 ≤ step := by
            cases b
            · exact gLucas_pos hn
            · exact gFib_pos hn
          exact ih (n - step) (by omega) (!b) f1 f2 (by omega) (by omega)

private lemma cnt_step_true {n : ℕ} (hn : 1 ≤ n) :
    cnt n true n = 1 + cnt (n - gFib n) false (n - gFib n) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [cnt, Nat.succ_ne_zero, ↓reduceIte, Bool.not_true]
    congr 1
    have hpos := gFib_pos hn
    exact cnt_fuel_eq (m + 1 - gFib (m + 1)) false m (m + 1 - gFib (m + 1)) (by omega) le_rfl

private lemma cnt_step_false {n : ℕ} (hn : 1 ≤ n) :
    cnt n false n = 1 + cnt (n - gLucas n) true (n - gLucas n) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [cnt, Nat.succ_ne_zero, ↓reduceIte, Bool.not_false]
    congr 1
    have hpos := gLucas_pos hn
    exact cnt_fuel_eq (m + 1 - gLucas (m + 1)) true m (m + 1 - gLucas (m + 1)) (by omega) le_rfl

private lemma fib_add_four_eq_lucas_add_fib (k : ℕ) :
    Nat.fib (k + 4) = lucas (k + 2) + Nat.fib k := by
  rw [lucas_succ]
  have h1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private lemma lucas_add_two (k : ℕ) :
    lucas (k + 3) = lucas (k + 1) + lucas (k + 2) := by
  simp only [lucas_succ, Nat.add_assoc, Nat.reduceAdd]
  have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  omega

private lemma fib_add_lucas (k : ℕ) :
    Nat.fib (k + 1) + lucas (k + 1) = Nat.fib (k + 3) + Nat.fib k := by
  rw [lucas_succ]
  have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  omega

private lemma gLucas_flip {m r : ℕ} (hr : r < Nat.fib (m + 2)) :
    gLucas (lucas (m + 8) + r) = lucas (m + 8) := by
  apply gLucas_eq (by omega) (by omega)
  have h1 := lucas_add_two (m + 6)
  have h2 := lucas_succ (m + 6)
  have h3 : Nat.fib (m + 2) ≤ Nat.fib (m + 6) := fib_mono (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private lemma cnt_fib7_false {m r : ℕ} (hr : r < Nat.fib (m + 2)) :
    cnt (Nat.fib (m + 7) + r) false (Nat.fib (m + 7) + r) = 2 + cnt r false r := by
  have hN1 : 1 ≤ Nat.fib (m + 7) + r := by
    have := fib_pos (m + 6); simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  have hgL : gLucas (Nat.fib (m + 7) + r) = lucas (m + 5) := by
    have h1 := fib_add_four_eq_lucas_add_fib (m + 3)
    have h2 := lucas_add_two (m + 3)
    have h3 := lucas_succ (m + 3)
    have h4 : Nat.fib (m + 2) ≤ Nat.fib (m + 5) := fib_mono (by omega)
    apply gLucas_eq (by omega) (by simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hrem1 : Nat.fib (m + 7) + r - lucas (m + 5) = Nat.fib (m + 3) + r := by
    have h1 := fib_add_four_eq_lucas_add_fib (m + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hN2 : 1 ≤ Nat.fib (m + 3) + r := by
    have := fib_pos (m + 2); simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  have hgF : gFib (Nat.fib (m + 3) + r) = Nat.fib (m + 3) := by
    have h1 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    apply gFib_eq (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hrem2 : Nat.fib (m + 3) + r - Nat.fib (m + 3) = r := by omega
  rw [cnt_step_false hN1, hgL, hrem1, cnt_step_true hN2, hgF, hrem2]
  omega

private lemma a_flip {m r : ℕ} (hr : r < Nat.fib (m + 2)) :
    a (lucas (m + 8) + r) = 2 - a r := by
  have hN : 1 ≤ lucas (m + 8) + r := by
    have h1 := lucas_succ (m + 7)
    have h2 := fib_pos (m + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hfalse : cnt (lucas (m + 8) + r) false (lucas (m + 8) + r) = 1 + cnt r true r := by
    rw [cnt_step_false hN, gLucas_flip hr]
    simp
  have hgF : gFib (lucas (m + 8) + r) = Nat.fib (m + 9) := by
    have h1 := lucas_succ (m + 7)
    have h2 : Nat.fib (m + 10) = Nat.fib (m + 8) + Nat.fib (m + 9) := Nat.fib_add_two
    have h3 : Nat.fib (m + 8) = Nat.fib (m + 6) + Nat.fib (m + 7) := Nat.fib_add_two
    have h4 : Nat.fib (m + 2) ≤ Nat.fib (m + 6) := fib_mono (by omega)
    apply gFib_eq (by omega) (by simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hrem : lucas (m + 8) + r - Nat.fib (m + 9) = Nat.fib (m + 7) + r := by
    have h1 := lucas_succ (m + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have htrue : cnt (lucas (m + 8) + r) true (lucas (m + 8) + r) = 3 + cnt r false r := by
    rw [cnt_step_true hN, hgF, hrem, cnt_fib7_false hr]
    omega
  unfold a
  rw [htrue, hfalse]
  push_cast
  omega

private lemma a_shift {m r : ℕ} (hr : r < Nat.fib (m + 2)) :
    a (Nat.fib (m + 12) + lucas (m + 8) + r) = a r - 2 := by
  set M := Nat.fib (m + 12) + lucas (m + 8) + r
  have hM : 1 ≤ M := by
    have := fib_pos (m + 11); simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  have hgF1 : gFib M = Nat.fib (m + 12) := by
    have h1 : Nat.fib (m + 13) = Nat.fib (m + 11) + Nat.fib (m + 12) := Nat.fib_add_two
    have h2 : Nat.fib (m + 11) = Nat.fib (m + 9) + Nat.fib (m + 10) := Nat.fib_add_two
    have h3 : Nat.fib (m + 10) = Nat.fib (m + 8) + Nat.fib (m + 9) := Nat.fib_add_two
    have h4 : Nat.fib (m + 8) = Nat.fib (m + 6) + Nat.fib (m + 7) := Nat.fib_add_two
    have h5 := lucas_succ (m + 7)
    have h6 : Nat.fib (m + 2) ≤ Nat.fib (m + 6) := fib_mono (by omega)
    apply gFib_eq (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hM1 : 1 ≤ lucas (m + 8) + r := by
    have h1 := lucas_succ (m + 7)
    have h2 := fib_pos (m + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have htrue : cnt M true M = 2 + cnt r true r := by
    have hrem1 : M - Nat.fib (m + 12) = lucas (m + 8) + r := by omega
    rw [cnt_step_true hM, hgF1, hrem1, cnt_step_false hM1, gLucas_flip hr]
    simp only [Nat.add_sub_cancel_left]
    omega
  have hgL1 : gLucas M = lucas (m + 10) := by
    have h1 := fib_add_four_eq_lucas_add_fib (m + 8)
    have h2 := lucas_add_two (m + 8)
    have h3 := lucas_add_two (m + 6)
    have h4 := lucas_succ (m + 6)
    have h5 : Nat.fib (m + 2) ≤ Nat.fib (m + 6) := fib_mono (by omega)
    apply gLucas_eq (by omega) (by simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  set M2 := Nat.fib (m + 8) + lucas (m + 8) + r
  have hrem2 : M - lucas (m + 10) = M2 := by
    have h1 := fib_add_four_eq_lucas_add_fib (m + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hM2 : 1 ≤ M2 := by
    have := fib_pos (m + 7); simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  have hgF2 : gFib M2 = Nat.fib (m + 10) := by
    have h1 := fib_add_lucas (m + 7)
    have h2 : Nat.fib (m + 11) = Nat.fib (m + 9) + Nat.fib (m + 10) := Nat.fib_add_two
    have h3 : Nat.fib (m + 9) = Nat.fib (m + 7) + Nat.fib (m + 8) := Nat.fib_add_two
    have h4 : Nat.fib (m + 2) ≤ Nat.fib (m + 8) := fib_mono (by omega)
    apply gFib_eq (by omega) (by simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hrem3 : M2 - Nat.fib (m + 10) = Nat.fib (m + 7) + r := by
    have h1 := fib_add_lucas (m + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have hfalse : cnt M false M = 4 + cnt r false r := by
    rw [cnt_step_false hM, hgL1, hrem2, cnt_step_true hM2, hgF2, hrem3, cnt_fib7_false hr]
    omega
  unfold a
  rw [htrue, hfalse]
  push_cast
  omega

private lemma a_one : a 1 = 0 := by decide

private lemma a_seven : a 7 = 2 := by decide

private lemma exists_a_eq_neg_two_mul : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = -2 * (k : ℤ)
  | 0 => ⟨1, le_rfl, by simpa using a_one⟩
  | k + 1 => by
    rcases exists_a_eq_neg_two_mul k with ⟨n, hn, han⟩
    have hr : n < Nat.fib (n + 1 + 2) := by
      have := le_fib_add_two (n + 1)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    refine ⟨Nat.fib (n + 1 + 12) + lucas (n + 1 + 8) + n, by omega, ?_⟩
    rw [a_shift hr, han]
    push_cast
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a353657.main := by
  have hbelow : ∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ a n < M := by
    intro M
    rcases exists_a_eq_neg_two_mul (M.natAbs + 1) with ⟨n, hn, han⟩
    refine ⟨n, hn, ?_⟩
    omega
  refine ⟨?_, ?_, hbelow⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨N, hN⟩
    have h7 : 7 < Nat.fib (N + 4 + 2) := by
      have h1 : Nat.fib 6 ≤ Nat.fib (N + 4 + 2) := fib_mono (by omega)
      have h2 : Nat.fib 6 = 8 := by decide
      omega
    have hmem : lucas (N + 4 + 8) + 7 ∈ {n : ℕ | 1 ≤ n ∧ a n = 0} := by
      refine ⟨by omega, ?_⟩
      rw [a_flip h7, a_seven]
      norm_num
    have hle : lucas (N + 4 + 8) + 7 ≤ N := hN hmem
    have hlb : N + 4 + 8 ≤ lucas (N + 4 + 8) := by
      have h1 := lucas_succ (N + 11)
      have h2 := le_fib_add_two (N + 11)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    omega
  · intro M
    rcases hbelow (2 - M) with ⟨n, hn, han⟩
    have hr : n < Nat.fib (n + 1 + 2) := by
      have := le_fib_add_two (n + 1)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    refine ⟨lucas (n + 1 + 8) + n, by omega, ?_⟩
    rw [a_flip hr]
    omega
