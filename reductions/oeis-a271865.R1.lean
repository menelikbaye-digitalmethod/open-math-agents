import OMAStatements.S_oeis_a271865

/-!
A271865 reverses a block immediately after the frozen prefix. After
`m * (m + 1)` reversals the next address is one. During that cycle the width
indices rise from zero through `m + 1`, then fall to one.

For a still moving entry, its rank is its distance from the end of the
frozen prefix. Desk note 527593 by nijv describes its one step recurrence. Here the support of all preceding reversals gives an explicit
interval of possible ranks at each valley. Following those ranks through
one cycle and the next ascending segment yields a finite coverage test.
-/

namespace OMA.R_oeis_a271865_R1

open OMA.S_oeis_a271865

/-- At arbitrarily late valleys, the complete sweep takes every rank in the
incoming interval to zero or to a uniformly bounded rank. Rank zero records
an entry that has reached the fixed prefix. -/
def H1 : Prop :=
  let advance (r j : ℕ) := if r = 0 then 0 else if r ≤ term j then term j - r else r - 1
  ∃ B : ℕ, ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    ∀ d ≤ (Finset.range (m + 1)).sup (fun j => term j - (j + 1)) + 1,
      (List.range (2 * (m + 1))).foldl
        (fun r j => advance r (min j (2 * (m + 1) - j))) d ≤ B

/-- Reading the widths in increasing index order eventually consumes every
fixed finite interval of starting ranks. -/
def H2 : Prop :=
  let advance (r j : ℕ) := if r = 0 then 0 else if r ≤ term j then term j - r else r - 1
  ∀ B : ℕ, ∃ L : ℕ, ∀ d ≤ B, (List.range L).foldl advance d = 0

section Proof

private theorem reversal_involutive (s w : ℕ) :
    Function.Involutive (fun i : ℕ => if s ≤ i ∧ i < s + w then 2 * s + w - 1 - i else i) := by
  intro i
  by_cases h : s ≤ i ∧ i < s + w
  · have h' : s ≤ 2 * s + w - 1 - i ∧ 2 * s + w - 1 - i < s + w := by omega
    simp only [if_pos h, if_pos h']
    omega
  · simp only [if_neg h]

private theorem state_bijective (n : ℕ) : Function.Bijective (state n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih =>
    have eqv : state (n + 1) = state n ∘ (fun i =>
        if n + 2 ≤ i ∧ i < n + 2 + state n (address (n + 1))
        then 2 * (n + 2) + state n (address (n + 1)) - 1 - i else i) := by
      funext i
      by_cases h : n + 2 ≤ i ∧ i < n + 2 + state n (address (n + 1)) <;> simp [state, h]
    rw [eqv]
    exact ih.comp (reversal_involutive (n + 2) (state n (address (n + 1)))).bijective

private theorem state_zero (n : ℕ) : state n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [state] using ih

private theorem frozen (n i : ℕ) (h : i ≤ n) : state n (i + 1) = term i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hi : i ≤ n
    · simpa [state, show ¬(n + 2 ≤ i + 1) by omega] using ih hi
    · have : i = n + 1 := by omega
      subst i
      rfl

theorem term_injective : Function.Injective term := by
  intro i j hij
  let n := max i j
  have eqv : state n (i + 1) = state n (j + 1) := by
    rw [frozen n i (le_max_left _ _), frozen n j (le_max_right _ _), hij]
  have := (state_bijective n).1 eqv
  omega

private theorem term_pos (i : ℕ) : 0 < term i := by
  have h := (state_bijective i).1
  have hz := state_zero i
  change 0 < state i (i + 1)
  by_contra! hle
  have : i + 1 = 0 := h (by omega)
  omega

private theorem address_le (l : ℕ) (hl : 0 < l) : address l ≤ l := by
  by_cases h : l ≤ 4
  · interval_cases l <;> norm_num [address, Nat.dist]
  · have hs : (4 * l).sqrt < l := Nat.sqrt_lt.mpr (by nlinarith)
    dsimp [address]
    omega

private theorem address_valley_bound (m l : ℕ) (hl : l ≤ m * (m + 1)) :
    address l ≤ m + 1 ∧ l + address l ≤ m * (m + 1) + 2 := by
  let p := ((4 * l).sqrt + 1) / 2
  have hs : (4 * l).sqrt < 2 * m + 1 := Nat.sqrt_lt.mpr (by nlinarith)
  have hp : p ≤ m := by dsimp [p]; omega
  change p + 1 - Nat.dist (l - 1) (p ^ 2) ≤ m + 1 ∧
    l + (p + 1 - Nat.dist (l - 1) (p ^ 2)) ≤ m * (m + 1) + 2
  refine ⟨by omega, ?_⟩
  have hpp : p ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hp 2
  by_cases h : p ^ 2 ≤ l - 1
  · rw [Nat.dist_eq_sub_of_le_right h]
    have hb : p ^ 2 + p ≤ m * (m + 1) := by nlinarith
    omega
  · have hb : m ^ 2 + m = m * (m + 1) := by ring
    omega

private theorem address_on_sweep (m j : ℕ) (hj : j < 2 * (m + 1)) :
    address (m * (m + 1) + j + 1) = min j (2 * (m + 1) - j) + 1 := by
  let l := m * (m + 1) + j + 1
  have hlo : 2 * m + 1 ≤ (4 * l).sqrt := Nat.le_sqrt.mpr (by dsimp [l]; nlinarith)
  have hhi : (4 * l).sqrt < 2 * m + 3 := Nat.sqrt_lt.mpr (by dsimp [l]; nlinarith)
  have hp : ((4 * l).sqrt + 1)/2 = m + 1 := by omega
  change ((4 * l).sqrt + 1)/2 + 1 - Nat.dist (l - 1) ((((4 * l).sqrt + 1)/2) ^ 2) = _
  rw [hp]
  have hbase : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
  rw [hbase]
  dsimp [l]
  by_cases h : j ≤ m + 1
  · rw [Nat.dist_eq_sub_of_le (by omega), Nat.min_eq_left (by omega)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.min_eq_right (by omega)]
    omega

private theorem sweep_width (m j : ℕ) (hj : j < 2 * (m + 1)) :
    state (m * (m + 1) + j) (address (m * (m + 1) + j + 1)) = term (min j (2 * (m + 1) - j)) := by
  rw [address_on_sweep m j hj]
  apply frozen
  have := min_le_left j (2 * (m + 1) - j)
  omega

private theorem tail_fixed (t b : ℕ)
    (h : ∀ l < t, l + 1 + state l (address (l + 1)) ≤ b) (i : ℕ) (hi : b < i) :
    state t i = i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hb := h t (by omega)
    have hout : ¬ i < t + 2 + state t (address (t + 1)) := by omega
    simpa [state, hout] using ih (fun l hl => h l (by omega))

private theorem valley_tail (m i : ℕ)
    (hi : m * (m + 1) + 2 + (Finset.range (m + 1)).sup (fun j => term j - (j + 1)) < i) :
    state (m * (m + 1)) i = i := by
  apply tail_fixed _ _ _ i hi
  intro l hl
  obtain ⟨ha, hb⟩ := address_valley_bound m (l + 1) (by omega)
  have hc := address_le (l + 1) (by omega)
  cases h : address (l + 1) with
  | zero => rw [state_zero]; omega
  | succ j =>
    rw [frozen l j (by omega)]
    have hj : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have he := Finset.le_sup (f := fun j => term j - (j + 1)) hj
    omega

private theorem carry_one (z n d : ℕ) (hd : 0 < d) (hmiss : term (n + 1) ≠ z)
    (hpos : state n (n + 1 + d) = z) :
    let w := state n (address (n + 1))
    let r := if d ≤ w then w - d else d - 1
    0 < r ∧ state (n + 1) (n + 2 + r) = z := by
  let w := state n (address (n + 1))
  let r := if d ≤ w then w - d else d - 1
  change 0 < r ∧ state (n + 1) (n + 2 + r) = z
  have hnext : state (n + 1) (n + 2 + r) = z := by
    change (if n + 2 ≤ n + 2 + r ∧ n + 2 + r < n + 2 + w
      then state n (2 * (n + 2) + w - 1 - (n + 2 + r)) else state n (n + 2 + r)) = z
    by_cases hw : d ≤ w
    · have hr : r = w - d := if_pos hw
      rw [if_pos (by omega), show 2 * (n + 2) + w - 1 - (n + 2 + r) = n + 1 + d by omega]
      exact hpos
    · have hr : r = d - 1 := if_neg hw
      rw [if_neg (by omega), show n + 2 + r = n + 1 + d by omega]
      exact hpos
  refine ⟨?_, hnext⟩
  by_contra! h
  have hz : r = 0 := by omega
  rw [hz, Nat.add_zero] at hnext
  exact hmiss hnext

private theorem carry_window (z t d : ℕ) (hd : 0 < d)
    (hpos : state t (t + 1 + d) = z) (act : ℕ → ℕ → ℕ) (L : ℕ)
    (hmiss : ∀ i ≤ t + L, term i ≠ z)
    (ha : ∀ j < L, ∀ v, 0 < v →
      act v j = if v ≤ state (t + j) (address (t + j + 1)) then
        state (t + j) (address (t + j + 1)) - v else v - 1) :
    let r := (List.range L).foldl act d
    0 < r ∧ state (t + L) (t + L + 1 + r) = z := by
  induction L with
  | zero => exact ⟨hd, hpos⟩
  | succ L ih =>
    obtain ⟨hr, hs⟩ := ih (fun i hi => hmiss i (by omega)) (fun j hj => ha j (by omega))
    have h := carry_one z (t + L) _ hr (hmiss _ (by omega)) hs
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ha L (by omega) _ hr]
    exact h

private theorem valley_position (m z : ℕ) (hz : 0 < z) (hold : z ≤ m * (m + 1) + 1)
    (hmiss : ∀ j ≤ m * (m + 1), term j ≠ z) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (Finset.range (m + 1)).sup (fun j => term j - (j + 1)) + 1 ∧
      state (m * (m + 1)) (m * (m + 1) + 1 + d) = z := by
  let t := m * (m + 1)
  obtain ⟨i, hi⟩ := (state_bijective t).2 z
  have hfront : t + 1 < i := by
    cases i with
    | zero => rw [state_zero] at hi; omega
    | succ j =>
      by_contra! h
      have hle : j ≤ t := by omega
      exact hmiss j hle ((frozen t j hle).symm.trans hi)
  have htail : i ≤ t + 2 + (Finset.range (m + 1)).sup (fun j => term j - (j + 1)) := by
    by_contra! h
    have he := valley_tail m i h
    change state t i = i at he
    change z ≤ t + 1 at hold
    omega
  refine ⟨i - (t + 1), by omega, by omega, ?_⟩
  change state t (t + 1 + (i - (t + 1))) = z
  rwa [show t + 1 + (i - (t + 1)) = i by omega]

/-- A bounded width lets a backward trace stop as soon as all earlier
reversals lie strictly to its left. The proposed widths are themselves
checked against the trace at the time their labels become fixed. -/
private theorem trace_correct (M C : ℕ) (label : ℕ → ℕ) (trace : ℕ → ℕ → ℕ)
    (hzero : label 0 = 0) (hinit : ∀ i, trace 0 i = i)
    (hstep : ∀ l < M, ∀ i, trace (l + 1) i =
      if l + 1 + C < i then i else
      if l + 2 ≤ i ∧ i < l + 2 + label (address (l + 1))
      then trace l (2 * (l + 2) + label (address (l + 1)) - 1 - i) else trace l i)
    (hwidth : ∀ l < M, label (address (l + 1)) ≤ C)
    (hrecord : ∀ n < M, trace n (n + 1) = label (n + 1)) :
    ∀ n < M, term n = label (n + 1) := by
  have verified (n : ℕ) (hn : n < M) :
      (∀ i, state n i = trace n i) ∧ term n = label (n + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have earlier (l : ℕ) (hl : l < n) : state l (address (l + 1)) = label (address (l + 1)) := by
        have ha := address_le (l + 1) (by omega)
        cases he : address (l + 1) with
        | zero => rw [state_zero, hzero]
        | succ j =>
          have hj : j ≤ l := by omega
          exact (frozen l j hj).trans (ih j (by omega) (by omega)).2
      have ht (i : ℕ) : state n i = trace n i := by
        cases n with
        | zero => exact (hinit i).symm
        | succ l =>
          rw [hstep l (by omega)]
          split
          · rename_i hi
            apply tail_fixed (l + 1) (l + 1 + C) _ i hi
            intro j hj
            rw [earlier j hj]
            have := hwidth j (by omega)
            omega
          · have h := (ih l (by omega) (by omega)).1
            simp only [state, earlier l (by omega)]
            split <;> apply h
      exact ⟨ht, (ht (n + 1)).trans (hrecord n hn)⟩
  exact fun n hn => (verified n hn).2

end Proof

/-- A finite test for covering every positive label through a valley.
Only the first m + 3 widths occur in the two scans. -/
theorem cover_at_valley (m e B L : ℕ) (width : ℕ → ℕ)
    (hwidth : ∀ j ≤ m + 2, term j = width j) (hL : L ≤ m + 3)
    (he : ∀ j ≤ m, width j ≤ j + 1 + e) :
    let advance (r j : ℕ) := if r = 0 then 0 else if r ≤ width j then width j - r else r - 1
    (∀ d ≤ e + 1, (List.range (2 * (m + 1))).foldl
      (fun r j => advance r (min j (2 * (m + 1) - j))) d ≤ B) →
    (∀ d ≤ B, (List.range L).foldl advance d = 0) →
    ∀ z : ℕ, 0 < z → z ≤ m * (m + 1) + 1 → ∃ i ≤ (m + 1) * (m + 2) + L, term i = z := by
  intro advance hreturn hclear z hz hold
  by_contra hn
  have missing (i : ℕ) (hi : i ≤ (m + 1) * (m + 2) + L) : term i ≠ z := fun heq => hn ⟨i, hi, heq⟩
  have htime : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 2) := by ring
  obtain ⟨d, hd, hcap, hstart⟩ := valley_position m z hz hold (fun i hi => missing i (by omega))
  have hsup : (Finset.range (m + 1)).sup (fun j => term j - (j + 1)) ≤ e := by
    apply Finset.sup_le
    intro j hj
    have h : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hwidth j (by omega)]
    have := he j h
    omega
  let sweep (r j : ℕ) := advance r (min j (2 * (m + 1) - j))
  let last := (List.range (2 * (m + 1))).foldl sweep d
  have hlast := carry_window z (m * (m + 1)) d hd hstart sweep (2 * (m + 1))
      (fun i hi => missing i (by omega)) (by
    intro j hj v hv
    rw [sweep_width m j hj, hwidth _ (by omega)]
    simp [sweep, advance, hv.ne'])
  change 0 < last ∧ state (m * (m + 1) + 2 * (m + 1)) (m * (m + 1) + 2 * (m + 1) + 1 + last) = z at hlast
  rw [htime] at hlast
  have hb : last ≤ B := hreturn d (by omega)
  have hnext := carry_window z ((m + 1) * (m + 2)) last hlast.1 hlast.2 advance L missing (by
    intro j hj v hv
    have hw := sweep_width (m + 1) j (by omega)
    rw [min_eq_left (by omega), hwidth _ (by omega)] at hw
    rw [hw]
    simp [advance, hv.ne'])
  have hzero : (List.range L).foldl advance last = 0 := hclear last hb
  exact (Nat.ne_of_gt hnext.1) hzero

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Every positive label through 40201 occurs. At the valley with m = 200
there are at most sixteen possible incoming ranks. This sweep consumes
all sixteen. The table is verified by tracing every entry back to the
identity permutation. -/
theorem initial_coverage : ∀ z : ℕ, 0 < z → z ≤ 40201 → ∃ i ≤ 40602, term i = z := by
  let entries : Array ℕ := #[
    0, 1, 2, 4, 3, 6, 9, 7, 8, 10, 13, 5, 15, 12, 14, 16,
    19, 11, 23, 20, 17, 22, 18, 24, 27, 21, 31, 35, 28, 32, 34, 26,
    33, 29, 37, 25, 41, 45, 39, 47, 30, 44, 46, 42, 40, 36, 49, 43,
    53, 57, 51, 58, 50, 61, 54, 52, 60, 55, 59, 38, 63, 56, 67, 71,
    65, 72, 75, 70, 74, 77, 62, 69, 76, 48, 66, 64, 79, 68, 83, 87,
    81, 88, 91, 95, 80, 93, 78, 90, 85, 92, 89, 86, 94, 84, 97, 82,
    101, 105, 99, 106, 109, 113, 104, 115, 111, 108, 112, 100, 73, 107, 110, 96,
    114, 102, 117, 98, 121, 125, 119, 126, 129, 133, 124, 137, 127, 120, 135, 131,
    136, 128, 103, 132, 134, 122, 130, 116, 139, 123, 143, 147, 141, 148, 151, 155,
    146, 159, 153, 161, 157, 154, 142, 144, 160, 158, 149, 118, 152, 140, 145, 150,
    163, 138, 167, 171, 165, 172, 175, 179, 170, 183, 177, 184, 169, 187, 176, 168,
    185, 162, 186, 166, 180, 164, 178, 174, 156, 181, 189, 173, 193, 197, 191, 198,
    201, 205, 196, 209, 203, 210, 213, 202, 211, 215, 207, 204]
  let label (i : ℕ) := entries.getD i 0
  let trace : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun l previous i =>
    let w := label (address (l + 1))
    if l + 1 + 32 < i then i else if l + 2 ≤ i ∧ i < l + 2 + w
    then previous (2 * (l + 2) + w - 1 - i) else previous i)
  have small : ∀ l : Fin 203, label (address (l.val + 1)) ≤ 32 := by
    dsimp only [label, entries]
    decide +kernel
  have replay : ∀ n : Fin 203, trace n.val (n.val + 1) = label (n.val + 1) := by
    dsimp only [trace, label, entries]
    decide +kernel
  have correct := trace_correct 203 32 label trace (by rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun l hl => small ⟨l, hl⟩) (fun n hn => replay ⟨n, hn⟩)
  let width (j : ℕ) := label (j + 1)
  have excess : ∀ j : Fin 201, width j.val ≤ j.val + 1 + 15 := by
    dsimp only [width, label, entries]
    decide +kernel
  let advance (r j : ℕ) := if r = 0 then 0 else if r ≤ width j then width j - r else r - 1
  have cleared : ∀ d : Fin 17, (List.range 402).foldl
      (fun r j => advance r (min j (402 - j))) d.val = 0 := by
    dsimp only [advance, width, label, entries]
    decide +kernel
  apply cover_at_valley 200 15 0 0 width (fun j hj => correct j (by omega)) (by decide)
    (fun j hj => excess ⟨j, by omega⟩)
  · intro d hd
    exact Nat.le_of_eq (cleared ⟨d, by omega⟩)
  · intro d hd
    exact hd.antisymm (Nat.zero_le _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271865.main := by
  intro hreturn hclear
  obtain ⟨B, hB⟩ := hreturn
  obtain ⟨L, hL⟩ := hclear B
  refine ⟨term_injective, ?_⟩
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact term_pos i
  intro hz
  by_cases hsmall : z ≤ 40201
  · obtain ⟨i, _, hi⟩ := initial_coverage z hz hsmall
    exact ⟨i, hi⟩
  obtain ⟨m, hm, hbound⟩ := hB (max z L)
  have hmz : z ≤ m := (le_max_left _ _).trans hm
  have hmL : L ≤ m := (le_max_right _ _).trans hm
  let e := (Finset.range (m + 1)).sup (fun j => term j - (j + 1))
  have he (j : ℕ) (hj : j ≤ m) : term j ≤ j + 1 + e := by
    have h : term j - (j + 1) ≤ e :=
      Finset.le_sup (f := fun j => term j - (j + 1)) (Finset.mem_range.mpr (by omega))
    omega
  obtain ⟨i, _, hi⟩ := cover_at_valley m e B L term (fun _ _ => rfl) (by omega) he
    hbound hL z hz (by nlinarith)
  exact ⟨i, hi⟩

end OMA.R_oeis_a271865_R1
