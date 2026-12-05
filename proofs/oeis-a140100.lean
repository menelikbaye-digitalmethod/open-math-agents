import OMAStatements.S_oeis_a140100

open OMA.S_oeis_a140100

namespace Greedy140100

-- The two sets are represented by the positions of the true bits.
private def ins (bits i : ℕ) : ℕ := bits ||| (1 <<< i)

private def scan (bad : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if bad m then scan bad fuel (m + 1) else m

private structure State where
  x : ℕ
  y : ℕ
  d : ℕ
  used : ℕ
  forbidden : ℕ
  bound : ℕ

private def initial : State := ⟨1, 2, 1, 7, 10, 3⟩

-- Start at the previous X and the previous least positive allowed difference.
-- Every occupied bit is at most bound, so each scan has a clear endpoint.
private def advance (s : State) : State :=
  let fuel := s.bound + 1
  let x := scan s.used.testBit fuel s.x
  let d := scan s.forbidden.testBit fuel s.d
  let e := scan (fun e => s.used.testBit (x + e) || s.forbidden.testBit e) fuel d
  let y := x + e
  ⟨x, y, d, ins (ins s.used x) y, ins (ins s.forbidden e) (y + x),
    max s.bound (y + x)⟩

private def iterate : ℕ → State → State
  | 0, s => s
  | n + 1, s => iterate n (advance s)

private theorem ins_spec (bits i j : ℕ) :
    (ins bits i).testBit j = true ↔ bits.testBit j = true ∨ j = i := by
  simp [ins, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr (by omega)
  · exact Or.inl h
  · exact Or.inr (by omega)

private theorem scan_spec (bad : ℕ → Bool) (fuel m : ℕ)
    (h : bad (m + fuel) = false) :
    m ≤ scan bad fuel m ∧ bad (scan bad fuel m) = false ∧
      ∀ j, m ≤ j → j < scan bad fuel m → bad j = true := by
  induction fuel generalizing m with
  | zero => exact ⟨le_rfl, h, fun j hj hk => (not_lt_of_ge hj hk).elim⟩
  | succ fuel ih =>
    cases hm : bad m with
    | false =>
      simpa [scan, hm] using (show m ≤ m ∧ bad m = false ∧
        ∀ j, m ≤ j → j < m → bad j = true from
        ⟨le_rfl, hm, fun j hj hk => (not_lt_of_ge hj hk).elim⟩)
    | true =>
      have h' : bad (m + 1 + fuel) = false := by
        rwa [show m + 1 + fuel = m + (fuel + 1) by omega]
      obtain ⟨ha, hb, hc⟩ := ih (m + 1) h'
      simp only [scan, hm, if_true]
      exact ⟨by omega, hb, fun j hj hk => by
        by_cases he : j = m
        · simpa [he] using hm
        · exact hc j (by omega) hk⟩

private def Valid (s : State) : Prop :=
  0 < s.x ∧ 0 < s.d ∧
  (∀ j, 0 < j → j < s.x → s.used.testBit j = true) ∧
  (∀ j, 0 < j → j < s.d → s.forbidden.testBit j = true) ∧
  (∀ j, s.bound < j → s.used.testBit j = false ∧ s.forbidden.testBit j = false)

private theorem initial_valid : Valid initial := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro j hj hk
    change j < 1 at hk
    omega
  · intro j hj hk
    change j < 1 at hk
    omega
  · intro j hj
    change 3 < j at hj
    change (ins (ins (ins 0 0) 1) 2).testBit j = false ∧
      (ins (ins 0 1) 3).testBit j = false
    simp only [← Bool.not_eq_true, ins_spec, Nat.zero_testBit, Bool.false_eq_true, false_or]
    omega

private theorem advance_spec (s : State) (hs : Valid s) :
    Valid (advance s) ∧
    IsLeast {x : ℕ | 0 < x ∧ s.used.testBit x = false} (advance s).x ∧
    IsLeast {y : ℕ | (advance s).x < y ∧ s.used.testBit y = false ∧
      s.forbidden.testBit (y - (advance s).x) = false} (advance s).y := by
  obtain ⟨hx, hd, hu, hf, hb⟩ := hs
  let fuel := s.bound + 1
  let x := scan s.used.testBit fuel s.x
  let d := scan s.forbidden.testBit fuel s.d
  let bad := fun e => s.used.testBit (x + e) || s.forbidden.testBit e
  let e := scan bad fuel d
  let y := x + e
  obtain ⟨hxx, hx0, hxmin⟩ := scan_spec s.used.testBit fuel s.x (hb _ (by dsimp [fuel]; omega)).1
  obtain ⟨hdd, hd0, hdmin⟩ := scan_spec s.forbidden.testBit fuel s.d (hb _ (by dsimp [fuel]; omega)).2
  have hbad : bad (d + fuel) = false := by
    dsimp only [bad]
    rw [(hb _ (by dsimp [fuel]; omega)).1, (hb _ (by dsimp [fuel]; omega)).2]
    rfl
  obtain ⟨hde, he0, hemin⟩ := scan_spec bad fuel d hbad
  change s.x ≤ x at hxx
  change s.d ≤ d at hdd
  change d ≤ e at hde
  have hxy : x < y := by dsimp only [y]; omega
  have hul (j : ℕ) (hj : 0 < j) (hk : j < x) : s.used.testBit j = true := by
    by_cases hh : j < s.x
    · exact hu j hj hh
    · exact hxmin j (by omega) hk
  have hfl (j : ℕ) (hj : 0 < j) (hk : j < d) : s.forbidden.testBit j = true := by
    by_cases hh : j < s.d
    · exact hf j hj hh
    · exact hdmin j (by omega) hk
  change Valid ⟨x, y, d, ins (ins s.used x) y, ins (ins s.forbidden e) (y + x),
    max s.bound (y + x)⟩ ∧ _
  refine ⟨⟨hx.trans_le hxx, hd.trans_le hdd, ?_, ?_, ?_⟩, ⟨⟨hx.trans_le hxx, hx0⟩, ?_⟩, ?_⟩
  · intro j hj hk
    exact (ins_spec ..).2 (.inl ((ins_spec ..).2 (.inl (hul j hj hk))))
  · intro j hj hk
    exact (ins_spec ..).2 (.inl ((ins_spec ..).2 (.inl (hfl j hj hk))))
  · intro j hj
    change max s.bound (y + x) < j at hj
    have hsb : s.bound < j := lt_of_le_of_lt (le_max_left ..) hj
    have hyx : y + x < j := lt_of_le_of_lt (le_max_right ..) hj
    have hey : e ≤ y := by dsimp only [y]; omega
    change (ins (ins s.used x) y).testBit j = false ∧
      (ins (ins s.forbidden e) (y+x)).testBit j = false
    simp only [← Bool.not_eq_true, ins_spec, (hb _ hsb).1, (hb _ hsb).2,
      Bool.false_eq_true, false_or]
    omega
  · intro j hj
    change 0 < j ∧ s.used.testBit j = false at hj
    change x ≤ j
    by_contra! h
    simp [hul j hj.1 h] at hj
  · have hy : y - x = e := by dsimp only [y]; omega
    change bad e = false at he0
    refine ⟨⟨hxy, ?_⟩, ?_⟩
    · change s.used.testBit y = false ∧ s.forbidden.testBit (y-x) = false
      rw [hy]
      exact Bool.or_eq_false_iff.mp he0
    · intro j hj
      change x < j ∧ s.used.testBit j = false ∧ s.forbidden.testBit (j-x) = false at hj
      change y ≤ j
      by_contra! h
      have hje : j - x < e := by omega
      by_cases hjd : j - x < d
      · simp [hfl _ (by omega) hjd] at hj
      · have hh := hemin (j-x) (by omega) hje
        change bad (j-x) = true at hh
        have hsum : x + (j-x) = j := by omega
        simp [bad, hsum, hj.2.1, hj.2.2] at hh

private theorem iterate_succ (n : ℕ) (s : State) :
    iterate (n+1) s = advance (iterate n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (advance s)

private def X : ℕ → ℕ
  | 0 => 0
  | k+1 => (iterate k initial).x

private def Y : ℕ → ℕ
  | 0 => 0
  | k+1 => (iterate k initial).y

private theorem next_bits (s : State) (j : ℕ) :
    let a := advance s
    ((a.used.testBit j = true ↔ s.used.testBit j = true ∨ j = a.x ∨ j = a.y) ∧
     (a.forbidden.testBit j = true ↔ s.forbidden.testBit j = true ∨
       j = a.y - a.x ∨ j = a.y + a.x)) := by
  dsimp [advance]
  simp [ins_spec, or_assoc]

private theorem used_succ (n j : ℕ) (hn : 1 ≤ n) :
    Used X Y (n+1) j ↔ Used X Y n j ∨ j = X n ∨ j = Y n := by
  unfold Used
  constructor
  · rintro (h | ⟨k, hk, hkn, hm⟩)
    · exact .inl (.inl h)
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hkn) with hl | he
      · exact .inl (.inr ⟨k, hk, hl, hm⟩)
      · subst k
        exact .inr hm
  · rintro ((h | ⟨k, hk, hkn, hm⟩) | hm)
    · exact .inl h
    · exact .inr ⟨k, hk, by omega, hm⟩
    · exact .inr ⟨n, hn, by omega, hm⟩

private theorem forbidden_succ (n j : ℕ) (hn : 1 ≤ n) :
    Forbidden X Y (n+1) j ↔ Forbidden X Y n j ∨ j = Y n - X n ∨ j = Y n + X n := by
  unfold Forbidden
  constructor
  · rintro ⟨k, hk, hkn, hm⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hkn) with hl | he
    · exact .inl ⟨k, hk, hl, hm⟩
    · subst k
      exact .inr hm
  · rintro (⟨k, hk, hkn, hm⟩ | hm)
    · exact ⟨k, hk, by omega, hm⟩
    · exact ⟨n, hn, by omega, hm⟩

private theorem state_spec (k : ℕ) :
    Valid (iterate k initial) ∧
    (∀ j, (iterate k initial).used.testBit j = true ↔ Used X Y (k+2) j) ∧
    (∀ j, (iterate k initial).forbidden.testBit j = true ↔ Forbidden X Y (k+2) j) := by
  induction k with
  | zero =>
    refine ⟨initial_valid, ?_, ?_⟩
    · intro j
      change (ins (ins (ins 0 0) 1) 2).testBit j = true ↔ Used X Y 2 j
      simp only [ins_spec, Nat.zero_testBit, Bool.false_eq_true, false_or]
      unfold Used
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr ⟨1, by decide, by decide, .inl h⟩
        · exact .inr ⟨1, by decide, by decide, .inr h⟩
      · rintro (h | ⟨k, hk, hl, hm⟩)
        · exact .inl (.inl h)
        · have he : k = 1 := by omega
          subst k
          exact hm.elim (fun h => .inl (.inr h)) Or.inr
    · intro j
      change (ins (ins 0 1) 3).testBit j = true ↔ Forbidden X Y 2 j
      simp only [ins_spec, Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · exact fun h => ⟨1, by decide, by decide, h⟩
      · rintro ⟨k, hk, hl, hm⟩
        have he : k = 1 := by omega
        subst k
        exact hm
  | succ k ih =>
    obtain ⟨hv, hu, hf⟩ := ih
    rw [iterate_succ]
    refine ⟨(advance_spec _ hv).1, ?_, ?_⟩
    · intro j
      rw [(next_bits (iterate k initial) j).1, hu,
        used_succ (k+2) j (by omega)]
      change (_ ∨ j = _ ∨ j = _) ↔
        (_ ∨ j = (iterate (k+1) initial).x ∨ j = (iterate (k+1) initial).y)
      rw [iterate_succ]
    · intro j
      rw [(next_bits (iterate k initial) j).2, hf,
        forbidden_succ (k+2) j (by omega)]
      change (_ ∨ j = _ ∨ j = _) ↔
        (_ ∨ j = (iterate (k+1) initial).y - (iterate (k+1) initial).x ∨
          j = (iterate (k+1) initial).y + (iterate (k+1) initial).x)
      rw [iterate_succ]

private theorem greedy : IsGreedyPair X Y := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨hv, hu, hf⟩ := state_spec k
  have h := (advance_spec _ hv).2
  change IsLeast _ (iterate (k+1) initial).x ∧ IsLeast _ (iterate (k+1) initial).y
  rw [iterate_succ]
  have hx : X (k+2) = (advance (iterate k initial)).x :=
    congrArg State.x (iterate_succ k initial)
  simpa only [← Bool.not_eq_true, hu, hf, hx] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem computed : X 23427 = 36163 := by
  decide +kernel

private theorem exists_root :
    ∃ t : ℝ, (1839286755 : ℝ) / 10^9 ≤ t ∧ t ≤ (1839286756 : ℝ) / 10^9 ∧
      t ^ 3 = t ^ 2 + t + 1 := by
  let a : ℝ := 1839286755 / 10^9
  let b : ℝ := 1839286756 / 10^9
  let f : ℝ → ℝ := fun t => t^3 - (t^2 + t + 1)
  have hab : a ≤ b := by norm_num [a, b]
  have hf : Continuous f := by fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f a) (f b) := by
    constructor <;> norm_num [f, a, b]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hf.continuousOn hz
  exact ⟨t, ht.1, ht.2, sub_eq_zero.mp hft⟩

end Greedy140100

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a140100.main) := by
  intro h
  open Greedy140100 in
  obtain ⟨t, ha, hb, ht⟩ := exists_root
  have h1 : 1 < t := lt_of_lt_of_le (by norm_num) ha
  have hp : 0 < t := by linarith
  have hl : (12737 : ℝ) ≤ 23427 / t := by
    apply (le_div_iff₀ hp).2
    calc
      (12737 : ℝ) * t ≤ 12737 * ((1839286756 : ℝ) / 10^9) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ ≤ 23427 := by norm_num
  have hu : (23427 : ℝ) / t < 12738 := by
    apply (div_lt_iff₀ hp).2
    calc
      (23427 : ℝ) < 12738 * ((1839286755 : ℝ) / 10^9) := by norm_num
      _ ≤ 12738 * t := mul_le_mul_of_nonneg_left ha (by norm_num)
  have hf : ⌊(23427 : ℝ) * (1 + 1 / t)⌋ = 36164 := by
    apply Int.floor_eq_iff.mpr
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
    constructor <;> norm_num <;> linarith
  have hc := h Greedy140100.X Greedy140100.Y Greedy140100.greedy t h1 ht 23427 (by decide)
  change (Greedy140100.X 23427 : ℤ) - ⌊(23427 : ℝ) * (1 + 1 / t)⌋ = 0 ∨
    (Greedy140100.X 23427 : ℤ) - ⌊(23427 : ℝ) * (1 + 1 / t)⌋ = 1 at hc
  rw [Greedy140100.computed, hf] at hc
  norm_num at hc
