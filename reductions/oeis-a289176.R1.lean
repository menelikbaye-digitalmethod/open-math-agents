import OMAStatements.S_oeis_a289176

/-! Prefix stabilization and a uniform bound for the positions in A289176. -/
-- Credit: @kyka776

namespace OMA.R_oeis_a289176_R1

open OMA.S_oeis_a289176 Filter

/-- The scan restricted to tokens determined without any letters past the input. -/
private def stableStep : List ℕ → List ℕ
  | 0 :: 0 :: t => [0, 0, 1, 0] ++ stableStep t
  | 0 :: 1 :: t => [1, 0, 0] ++ stableStep t
  | 1 :: 0 :: t => [0, 1, 1] ++ stableStep t
  | x :: y :: t => x :: stableStep (y :: t)
  | _ => []

private theorem prepend_prefix {α : Type*} (p : List α) {u v : List α}
    (h : u <+: v) : p ++ u <+: p ++ v := by
  obtain ⟨suffix, hs⟩ := h
  exact ⟨suffix, by simp only [List.append_assoc, hs]⟩

private theorem stable_on_append (l t : List ℕ) :
    stableStep l <+: stableStep (l ++ t) ∧ stableStep l <+: step (l ++ t) := by
  induction l using List.twoStepInduction with
  | nil => simp [stableStep]
  | singleton a => cases a <;> simp [stableStep]
  | cons_cons a b l ihTail ihCons =>
      obtain ⟨htStable, htStep⟩ := ihTail
      obtain ⟨hcStable, hcStep⟩ := ihCons b
      rcases a with _ | _ | a <;> rcases b with _ | _ | b
      all_goals
        simp only [List.cons_append, Nat.zero_add, stableStep, step, List.nil_append]
        first
        | exact ⟨prepend_prefix [0, 0, 1, 0] htStable, prepend_prefix [0, 0, 1, 0] htStep⟩
        | exact ⟨prepend_prefix [1, 0, 0] htStable, prepend_prefix [1, 0, 0] htStep⟩
        | exact ⟨prepend_prefix [0, 1, 1] htStable, prepend_prefix [0, 1, 1] htStep⟩
        | exact ⟨prepend_prefix [_] hcStable, prepend_prefix [_] hcStep⟩

private theorem stable_mono {l t : List ℕ} (h : l <+: t) : stableStep l <+: stableStep t := by
  obtain ⟨s, rfl⟩ := h
  exact (stable_on_append l s).1

private theorem stable_prefix_step {l t : List ℕ} (h : l <+: t) : stableStep l <+: step t := by
  obtain ⟨s, rfl⟩ := h
  exact (stable_on_append l s).2

private theorem stable_length (l : List ℕ) : l.length ≤ (stableStep l).length + 1 := by
  induction l using List.twoStepInduction with
  | nil => decide
  | singleton a => cases a <;> simp [stableStep]
  | cons_cons a b l ihTail ihCons =>
      have h := ihCons b
      rcases a with _ | _ | a <;> rcases b with _ | _ | b
      all_goals
        simp only [Nat.zero_add, stableStep, List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega

private def stableWord : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => stableStep (stableWord k)

private theorem stableWord_starts (k : ℕ) : ∃ t, stableWord k = 0 :: 0 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨1 :: 0 :: stableStep t, ?_⟩
    simp [stableWord, ht, stableStep]

private theorem stableWord_length (k : ℕ) : k + 2 ≤ (stableWord k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨t, ht⟩ := stableWord_starts k
    have hl := stable_length t
    simp only [ht, List.length_cons] at ih
    simp only [stableWord, ht, stableStep, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem stableWord_next (k : ℕ) : stableWord k <+: stableWord (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ k ih => exact stable_mono ih

private theorem stableWord_mono {i k : ℕ} (h : i ≤ k) : stableWord i <+: stableWord k := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih => exact ih.trans (stableWord_next k)

private theorem stableWord_prefix_w (k : ℕ) : stableWord k <+: w k := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    rw [stableWord, w, Function.iterate_succ_apply', ← w]
    exact stable_prefix_step ih

private def fixedWord (i : ℕ) : ℕ := (stableWord i)[i]?.getD 0

/-- The suffix whose image cannot yet be emitted. -/
private def pending : List ℕ → List ℕ
  | 0 :: 0 :: t => pending t
  | 0 :: 1 :: t => pending t
  | 1 :: 0 :: t => pending t
  | _ :: b :: t => pending (b :: t)
  | l => l

private theorem stable_split (l t : List ℕ) :
    stableStep (l ++ t) = stableStep l ++ stableStep (pending l ++ t) := by
  induction l using List.twoStepInduction with
  | nil => simp [stableStep, pending]
  | singleton a => cases a <;> simp [stableStep, pending]
  | cons_cons a b l ihTail ihCons =>
    have hb := ihCons b
    rcases a with _ | _ | a <;> rcases b with _ | _ | b
    all_goals
      simp only [List.cons_append, Nat.zero_add, stableStep, pending,
        List.nil_append] at hb ⊢
      first | rw [ihTail] | rw [hb]

private inductive Tile
  | zeroPair | zeroOne | oneZero | one

private def tileLetters : Tile → List ℕ
  | .zeroPair => [0, 0, 1, 0]
  | .zeroOne => [1, 0, 0]
  | .oneZero => [0, 1, 1]
  | .one => [1]

private def Binary (l : List ℕ) : Prop := ∀ j ∈ l, j = 0 ∨ j = 1

private theorem stable_is_tiled (l : List ℕ) (hl : Binary l) :
    ∃ tiles : List Tile, stableStep l = tiles.flatMap tileLetters := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨[], rfl⟩
  | singleton a => cases a <;> refine ⟨[], ?_⟩ <;> simp [stableStep]
  | cons_cons a b l ihTail ihCons =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have htail : Binary l := fun j hj => hl j (by simp [hj])
    have hcons : Binary (b :: l) := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨t, ht⟩ := ihTail htail
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨.zeroPair :: t, by simp only [stableStep, ht, List.flatMap_cons, tileLetters]⟩
    · exact ⟨.zeroOne :: t, by simp only [stableStep, ht, List.flatMap_cons, tileLetters]⟩
    · exact ⟨.oneZero :: t, by simp only [stableStep, ht, List.flatMap_cons, tileLetters]⟩
    · obtain ⟨s, hs⟩ := ihCons 1 hcons
      exact ⟨.one :: s, by simp only [stableStep, hs, List.flatMap_cons, tileLetters, List.cons_append,
        List.nil_append]⟩

private theorem stableWord_binary (k : ℕ) : Binary (stableWord k) := by
  induction k with
  | zero => simp [Binary, stableWord]
  | succ k ih =>
    obtain ⟨l, hl⟩ := stable_is_tiled _ ih
    intro j hj
    rw [stableWord, hl, List.mem_flatMap] at hj
    obtain ⟨b, _, hb⟩ := hj
    cases b <;> simp [tileLetters] at hb <;> tauto

/-- The bound holds on a full output and on every prefix ending at a 1. -/
private def Good (l : List ℕ) : Prop :=
  2 * l.length ≤ 7 * l.count 1 ∧
  ∀ i : Fin l.length, l[i.val]? = some 1 →
    2 * (i.val + 1) ≤ 7 * (l.take (i.val + 1)).count 1

private theorem good_append {l r : List ℕ} (hl : Good l) (hr : Good r) : Good (l ++ r) := by
  rcases hl with ⟨hll, hlp⟩
  rcases hr with ⟨hrl, hrp⟩
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.count_append]
    omega
  · intro i hi
    by_cases h : i.val < l.length
    · rw [List.getElem?_append_left h] at hi
      rw [List.take_append_of_le_length (by omega : i.val + 1 ≤ l.length)]
      exact hlp ⟨i.val, h⟩ hi
    · have hlt : i.val - l.length < r.length := by
        have hi' := i.isLt
        simp only [List.length_append] at hi'
        omega
      rw [List.getElem?_append_right (by omega : l.length ≤ i.val)] at hi
      have hp := hrp ⟨i.val - l.length, hlt⟩ hi
      have eq : i.val + 1 - l.length = (i.val - l.length) + 1 := by omega
      rw [List.take_append, List.take_of_length_le (by omega : l.length ≤ i.val + 1), List.count_append, eq]
      change 2 * ((i.val - l.length) + 1) ≤
        7 * (r.take ((i.val - l.length) + 1)).count 1 at hp
      omega

private def Pending (l : List ℕ) : Prop := l = [] ∨ l = [0] ∨ l = [1]

private theorem tile_transition (p : List ℕ) (hp : Pending p) (b : Tile) :
    Good (stableStep (p ++ tileLetters b)) ∧ Pending (pending (p ++ tileLetters b)) := by
  rcases hp with rfl | rfl | rfl <;> cases b <;> unfold Good Pending <;> decide +kernel

private theorem good_of_tiles (l : List Tile) (p : List ℕ) (hp : Pending p) :
    Good (stableStep (p ++ l.flatMap tileLetters)) := by
  induction l generalizing p with
  | nil =>
    rcases hp with rfl | rfl | rfl <;> unfold Good <;> decide +kernel
  | cons b l ih =>
    have h := tile_transition p hp b
    rw [List.flatMap_cons, ← List.append_assoc, stable_split]
    exact good_append h.1 (ih _ h.2)

private theorem good_stableWord (k : ℕ) : Good (stableWord (k + 2)) := by
  obtain ⟨l, hl⟩ := stable_is_tiled _ (stableWord_binary k)
  have h := good_of_tiles l [] (Or.inl rfl)
  simpa only [stableWord, hl, List.nil_append] using h

private theorem fixedWord_get {i k : ℕ} (hi : i < (stableWord k).length) :
    (stableWord k)[i]? = some (fixedWord i) := by
  have hprefix {m n : ℕ} (h : m ≤ n) (hidx : i < (stableWord m).length) :
      (stableWord n)[i]? = (stableWord m)[i]? := by
    obtain ⟨t, ht⟩ := stableWord_mono h
    rw [← ht, List.getElem?_append_left hidx]
  have hleft := hprefix (le_max_left k i) hi
  have hlen : i < (stableWord i).length := by have := stableWord_length i; omega
  have hright := hprefix (le_max_right k i) hlen
  rw [← hleft, hright]
  simp [fixedWord, List.getElem?_eq_getElem hlen]

private theorem count_take_fixedWord (k n : ℕ) (hn : n ≤ (stableWord k).length) :
    ((stableWord k).take n).count 1 = Nat.count (fun i => fixedWord i = 1) n := by
  induction n with
  | zero => simp [Nat.count_zero]
  | succ n ih =>
    have hprefix := fixedWord_get (k := k) (i := n) (by omega)
    rw [List.take_add_one, hprefix, List.count_append, ih (by omega), Nat.count_succ]
    by_cases h : fixedWord n = 1 <;> simp [h]

private theorem infinite_ones : (Set.ofPred (fun i => fixedWord i = 1)).Infinite := by
  intro hfin
  let k := 7 * hfin.toFinset.card
  let l := stableWord (k + 2)
  have h := (good_stableWord k).1
  change 2 * l.length ≤ 7 * l.count 1 at h
  have hlen : k + 4 ≤ l.length := by simpa [l] using stableWord_length (k + 2)
  have hcount := count_take_fixedWord (k + 2) l.length (le_refl _)
  change (l.take l.length).count 1 = Nat.count (fun i => fixedWord i = 1) l.length at hcount
  rw [List.take_length] at hcount
  have hle := Nat.count_le_card hfin l.length
  omega

private theorem fixedWord_positions (n : ℕ) (hn : 1 ≤ n) :
    n ≤ a fixedWord n ∧ 2 * a fixedWord n ≤ 7 * n := by
  let i := Nat.nth (fun j => fixedWord j = 1) (n - 1)
  change n ≤ i + 1 ∧ 2 * (i + 1) ≤ 7 * n
  have hlen : i < (stableWord (i + 2)).length := by
    have := stableWord_length (i + 2)
    omega
  have hmem : fixedWord i = 1 := Nat.nth_mem_of_infinite infinite_ones _
  have hp := (good_stableWord i).2 ⟨i, hlen⟩ (by rw [fixedWord_get hlen, hmem])
  change 2 * (i + 1) ≤ 7 * ((stableWord (i + 2)).take (i + 1)).count 1 at hp
  rw [count_take_fixedWord _ _ (by omega)] at hp
  have hc : Nat.count (fun j => fixedWord j = 1) (i + 1) = n - 1 + 1 :=
    Nat.count_nth_succ_of_infinite infinite_ones _
  have hle := Nat.count_le (p := fun j => fixedWord j = 1) (n := i + 1)
  omega

/-- The exact fixed word exists and its nth 1 is at a position between n and 7n/2. -/
private theorem exists_fixed_point_with_bounds : ∃ x : ℕ → ℕ, IsFixedPoint x ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ a x n ∧ 2 * a x n ≤ 7 * n := by
  have hfixed : IsFixedPoint fixedWord := by
    intro i
    refine Filter.eventually_atTop.2 ⟨i, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := stableWord_prefix_w k
    have hi : i < (stableWord k).length := by have := stableWord_length k; omega
    rw [← hs, List.getElem?_append_left hi, fixedWord_get hi]
  exact ⟨fixedWord, hfixed, fixedWord_positions⟩

/-- Convergence of the position-to-index ratio for the exact fixed word. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, IsFixedPoint x → ∃ m : ℝ,
    Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (nhds m)

/-- The interval containing any limit of the position-to-index ratio. -/
def H2 : Prop :=
  ∀ (x : ℕ → ℕ) (m : ℝ), IsFixedPoint x →
    Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (nhds m) →
    (18 : ℝ) / 10 ≤ m ∧ m < (19 : ℝ) / 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289176.main := by
  intro hlim hinterval
  obtain ⟨x, hfix, hpos⟩ := exists_fixed_point_with_bounds
  obtain ⟨m, hm⟩ := hlim x hfix
  obtain ⟨hmlo, hmhi⟩ := hinterval x m hfix hm
  refine ⟨x, hfix, m, hmlo, hmhi, hm, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hpos n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlowR : (n : ℝ) ≤ a x n := by exact_mod_cast hlo
  have hhighR : 2 * (a x n : ℝ) ≤ 7 * n := by exact_mod_cast hhi
  have hl : 1 ≤ (a x n : ℝ) / n := (le_div_iff₀ hnR).mpr (by simpa using hlowR)
  have hu : (a x n : ℝ) / n ≤ 7 / 2 := (div_le_iff₀ hnR).mpr (by linarith)
  constructor <;> linarith

end OMA.R_oeis_a289176_R1
