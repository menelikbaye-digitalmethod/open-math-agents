import OMAStatements.S_oeis_a357377

-- Reduction oeis-a357377.R2 of A357377: a(0) = 0; for n > 0, a(n) is the smallest positive number not occurring earlier such that |a(n) - a(n-1)| does not appear in the s
-- Credit: @elavif
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The fixed points below 116 are settled here by a kernel computation of a(0), ..., a(115):
-- what remains is the permutation claim (H1) and the absence of fixed points from 116 on (H2).

namespace OMA.R_oeis_a357377_R2

open OMA.S_oeis_a357377

/-- The sequence is a permutation of the positive integers. -/
def H1 : Prop := Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}

/-- No fixed point from 116 on. -/
def H2 : Prop := ∀ n : ℕ, 116 ≤ n → a n ≠ n

/-- Decimal digits of a number below 1000, in closed form. -/
lemma dstr_lt_1000 (x : ℕ) (hx : x < 1000) :
    dstr x = if x < 10 then [x] else if x < 100 then [x / 10, x % 10]
      else [x / 100, x / 10 % 10, x % 10] := by
  unfold dstr
  rcases Nat.eq_zero_or_pos x with rfl | h0
  · simp
  rw [if_neg (by omega)]
  have h10 : 1 < 10 := by norm_num
  by_cases h1 : x < 10
  · simp [h1, Nat.digits_of_lt 10 x (by omega) h1]
  by_cases h2 : x < 100
  · rw [if_neg h1, if_pos h2, Nat.digits_def' h10 h0,
      Nat.digits_of_lt 10 (x / 10) (by omega) (by omega)]
    simp
  · rw [if_neg h1, if_neg h2, Nat.digits_def' h10 h0, Nat.digits_def' h10 (by omega),
      Nat.digits_of_lt 10 (x / 10 / 10) (by omega) (by omega)]
    simp [Nat.div_div_eq_div_mul]

/-- A bounded search that agrees with `dstr` below 1000 computes `next`. -/
lemma next_eq_of_find (f : ℕ → List ℕ) (hf : ∀ x, x < 1000 → dstr x = f x) (l : List ℕ)
    (hl : ∀ y ∈ l, y < 1000) (m : ℕ)
    (h : (List.range' 1 999).find? (fun k => !(l.contains k) &&
      !decide (f (Int.natAbs ((k : ℤ) - (l.headD 0 : ℤ))) <:+: l.reverse.flatMap f)) = some m) :
    next l = m ∧ m < 1000 := by
  rw [List.find?_range'_eq_some] at h
  obtain ⟨hm, hmr, hlt⟩ := h
  rw [List.mem_range'_1] at hmr
  have hh : l.headD 0 < 1000 := by
    cases l with
    | nil => simp
    | cons y t => exact hl y (by simp)
  have hflat : l.reverse.flatMap dstr = l.reverse.flatMap f :=
    List.flatMap_congr fun y hy => hf y (hl y (List.mem_reverse.mp hy))
  have key : ∀ k, 1 ≤ k → k < 1000 →
      (k ∈ {m | 0 < m ∧ m ∉ l ∧ ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ))))
        (l.reverse.flatMap dstr)} ↔
      (!(l.contains k) && !decide (f (Int.natAbs ((k : ℤ) - (l.headD 0 : ℤ))) <:+:
        l.reverse.flatMap f)) = true) := by
    intro k hk1 hk2
    simp only [Set.mem_ofPred_eq, hflat]
    rw [hf _ (by omega)]
    simp
    omega
  refine ⟨?_, by omega⟩
  have hmS := (key m hmr.1 (by omega)).mpr hm
  apply le_antisymm (Nat.sInf_le hmS)
  by_contra hcon
  push Not at hcon
  have hS := Nat.sInf_mem ⟨m, hmS⟩
  have hpos : 1 ≤ sInf _ := hS.1
  have := (key _ hpos (by omega)).mp hS
  have := hlt _ hpos hcon
  simp_all

/-- Iterating a search that computes `next` gives every `terms n`. -/
lemma terms_of_run (step : List ℕ → Option ℕ)
    (hstep : ∀ l m, (∀ y ∈ l, y < 1000) → step l = some m → next l = m ∧ m < 1000) :
    ∀ k L, Nat.rec (motive := fun _ => Option (List ℕ)) (some [0])
        (fun _ o => o.bind fun l => (step l).map (· :: l)) k = some L →
      (∀ y ∈ L, y < 1000) ∧ ∀ n, n ≤ k → terms n = L.drop (k - n) := by
  intro k
  induction k with
  | zero =>
    intro L hL
    obtain rfl : [0] = L := Option.some.inj hL
    refine ⟨by simp, fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    rfl
  | succ k ih =>
    intro L hL
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
    obtain ⟨L', hL', m, hm, rfl⟩ := hL
    obtain ⟨hb, ht⟩ := ih L' hL'
    obtain ⟨hn, hm1000⟩ := hstep L' m hb hm
    refine ⟨by simp_all, fun n hn' => ?_⟩
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · rw [ht n (by omega), show k + 1 - n = (k - n) + 1 by omega]
      rfl
    · obtain rfl : n = k + 1 := by omega
      simp [terms, ht k le_rfl, hn]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357377.main := by
  intro h1 h2
  have hrun := terms_of_run
    (fun l => (List.range' 1 999).find? (fun k => !(l.contains k) &&
      !decide ((fun x => if x < 10 then [x] else if x < 100 then [x / 10, x % 10]
        else [x / 100, x / 10 % 10, x % 10]) (Int.natAbs ((k : ℤ) - (l.headD 0 : ℤ))) <:+:
        l.reverse.flatMap (fun x => if x < 10 then [x] else if x < 100 then [x / 10, x % 10]
          else [x / 100, x / 10 % 10, x % 10]))))
    (fun l m hl hm => next_eq_of_find _ dstr_lt_1000 l hl m hm) 115
    [115, 77, 200, 162, 72, 202, 164, 126, 88, 160, 122, 84, 156, 118, 80, 180, 142, 104, 66,
      185, 147, 109, 71, 188, 150, 112, 74, 174, 136, 98, 60, 140, 102, 64, 124, 86, 48, 108, 70,
      32, 92, 54, 16, 143, 105, 67, 51, 35, 73, 57, 41, 113, 97, 81, 65, 49, 33, 110, 94, 78, 62,
      46, 30, 68, 52, 36, 85, 69, 53, 37, 75, 59, 43, 27, 63, 47, 31, 61, 45, 29, 58, 42, 26, 55,
      39, 23, 50, 34, 18, 56, 40, 24, 8, 44, 28, 20, 12, 4, 22, 14, 10, 6, 2, 25, 21, 19, 17, 15,
      13, 11, 9, 7, 5, 3, 1, 0] (by decide +kernel)
  refine ⟨h1, ?_⟩
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases Nat.lt_or_ge n 116 with hn | hn
  · rw [a, hrun.2 n (by omega)]
    revert n
    decide
  · simp only [h2 n hn, false_iff]
    omega

end OMA.R_oeis_a357377_R2
