import OMAStatements.S_oeis_a175498

namespace Proof_S_oeis_a175498

open OMA.S_oeis_a175498

private theorem diff_length (l : List ℕ) : (diffs l).length = l.length - 1 := by
  simp [diffs, List.length_zipWith]

private theorem diff_cons_cons (x y : ℕ) (l : List ℕ) :
    diffs (x :: y :: l) = ((y : ℤ) - x) :: diffs (y :: l) := rfl

private theorem diff_at (l : List ℕ) (i : ℕ) (h : i < (diffs l).length) :
    (diffs l)[i] = (l.getD (i + 1) 0 : ℤ) - (l.getD i 0 : ℤ) := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] | [_] => simp [diff_length] at h
    | x :: y :: l => rfl
  | succ i ih =>
    match l with
    | [] | [_] => simp [diff_length] at h
    | x :: y :: l =>
      have h' : i < (diffs (y :: l)).length := by
        rw [diff_cons_cons] at h
        simpa using h
      exact ih (y :: l) h'

private theorem diff_mem {l : List ℕ} {d : ℤ} :
    d ∈ diffs l ↔ ∃ i, i + 1 < l.length ∧
      d = (l.getD (i + 1) 0 : ℤ) - (l.getD i 0 : ℤ) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [diff_length] at hi; omega, diff_at l i hi⟩
  · rintro ⟨i, hi, rfl⟩
    have h : i < (diffs l).length := by rw [diff_length]; omega
    exact ⟨i, h, diff_at l i h⟩

private theorem diff_bounds {l : List ℕ} {B : ℕ} (hb : ∀ x ∈ l, x ≤ B)
    {d : ℤ} (hd : d ∈ diffs l) : -(B : ℤ) ≤ d ∧ d ≤ B := by
  obtain ⟨i, hi, rfl⟩ := diff_mem.mp hd
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (show i < l.length by omega)]
  have h₁ := hb _ (List.getElem_mem hi)
  have h₂ := hb _ (List.getElem_mem (show i < l.length by omega))
  omega

private theorem diff_append_cons (l : List ℕ) (x : ℕ) (s : List ℕ) (hl : l ≠ []) :
    diffs (l ++ x :: s) =
      diffs l ++ ((x : ℤ) - l.getLastD 0) :: diffs (x :: s) := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    cases l with
    | nil => simp [diffs, List.getLastD]
    | cons z l =>
      simpa [diff_cons_cons, List.getLastD] using
        congrArg (((z : ℤ) - y) :: ·) (ih (by simp))

private theorem last_mem (l : List ℕ) (hl : l ≠ []) : l.getLastD 0 ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]
  exact List.getLast_mem hl

private theorem exists_bound (l : List ℕ) : ∃ B : ℕ, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max y B, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (hB x hx).trans (le_max_right _ _)

private def allowed (l : List ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∉ l ∧ ((x : ℤ) - l.getLastD 0) ∉ diffs l}

private theorem next_eq (l : List ℕ) : next l = sInf (allowed l) := by
  unfold next allowed
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, diff_mem, not_exists, not_and]

private theorem allowed_nonempty (l : List ℕ) (hl : l ≠ []) : (allowed l).Nonempty := by
  obtain ⟨B, hB⟩ := exists_bound l
  have hp := hB _ (last_mem l hl)
  refine ⟨2 * B + 1, by omega, fun h => ?_, fun h => ?_⟩
  · have := hB _ h
    omega
  · have := (diff_bounds hB h).2
    omega

private theorem next_allowed (l : List ℕ) (hl : l ≠ []) : next l ∈ allowed l := by
  rw [next_eq]
  exact Nat.sInf_mem (allowed_nonempty l hl)

private theorem next_le {l : List ℕ} {x : ℕ} (h : x ∈ allowed l) : next l ≤ x := by
  rw [next_eq]
  exact Nat.sInf_le h

private theorem terms_length (m : ℕ) : (terms m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [terms, ih]

private theorem terms_ne_nil (m : ℕ) : terms m ≠ [] := by
  intro h
  have := terms_length m
  simp [h] at this

private theorem terms_valid (m : ℕ) :
    (terms m).Nodup ∧ (diffs (terms m)).Nodup ∧ ∀ x ∈ terms m, 0 < x := by
  induction m with
  | zero => simp [terms, diffs]
  | succ m ih =>
    obtain ⟨hn, hd, hp⟩ := ih
    have h := next_allowed (terms m) (terms_ne_nil m)
    rcases h with ⟨hpos, hmem, hdiff⟩
    rw [terms, diff_append_cons _ _ _ (terms_ne_nil m)]
    change ((terms m) ++ [next (terms m)]).Nodup ∧
      (diffs (terms m) ++ [(next (terms m) : ℤ) - (terms m).getLastD 0]).Nodup ∧ _
    refine ⟨?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hn, by simp, fun x hx y hy eq => hmem ?_⟩
      rw [List.mem_singleton] at hy
      rwa [eq, hy] at hx
    · refine List.nodup_append.mpr ⟨hd, by simp, fun x hx y hy eq => hdiff ?_⟩
      rw [List.mem_singleton] at hy
      rwa [eq, hy] at hx
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hp x hx
      · simpa [List.mem_singleton.mp hx] using hpos

private theorem range_mem {B x : ℕ} : x ∈ List.range' 1 B ↔ 0 < x ∧ x ≤ B := by
  simp only [List.mem_range', one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hx
    exact ⟨x - 1, by omega, by omega⟩

private theorem earliest_prefix {n : ℕ} {P : List ℕ} (hP : IsLexEarliest n P)
    (m : ℕ) (s : List ℕ) (hQ : IsDistinctDiffPerm n (terms m ++ s)) :
    ∃ t, P = terms m ++ t := by
  have hPl : P.length = n := by simpa using hP.1.1.length_eq
  have hPn : P.Nodup := hP.1.1.nodup_iff.mpr (List.nodup_range' 1)
  have hPx : ∀ x ∈ P, 0 < x := fun x hx => (range_mem.mp (hP.1.1.mem_iff.mp hx)).1
  have hQl : (terms m ++ s).length = n := by simpa using hQ.1.length_eq
  induction m generalizing s with
  | zero =>
    cases P with
    | nil => simp [terms] at hQl hPl; omega
    | cons x xs =>
      have hpos := hPx x (by simp)
      by_cases hx : x = 1
      · exact ⟨xs, by simp [terms, hx]⟩
      have hlt : 1 < x := by omega
      have hlex : List.Lex (· < ·) (terms 0 ++ s) (x :: xs) := List.Lex.rel hlt
      have hne : terms 0 ++ s ≠ x :: xs := by simp [terms, Ne.symm hx]
      exact False.elim (asymm hlex (hP.2 _ hQ hne))
  | succ m ih =>
    let x := next (terms m)
    have hQ' : IsDistinctDiffPerm n (terms m ++ x :: s) := by
      simpa [terms, x, List.append_assoc] using hQ
    obtain ⟨t, ht⟩ := ih (x :: s) hQ' (by simpa [terms, x, List.append_assoc] using hQl)
    cases t with
    | nil =>
      simp only [List.length_append, terms_length] at hQl
      rw [ht] at hPl
      simp [terms_length] at hPl
      omega
    | cons y ys =>
      rw [ht] at hPn
      have hy : y ∈ allowed (terms m) := by
        refine ⟨hPx y (by simp [ht]), ?_, ?_⟩
        · have hd := (List.nodup_append.mp hPn).2.2
          exact fun hm => hd y hm y (by simp) rfl
        · have hd := hP.1.2
          rw [ht, diff_append_cons _ _ _ (terms_ne_nil m)] at hd
          have hh := (List.nodup_append.mp hd).2.2
          exact fun hm => hh _ hm _ (by simp) rfl
      by_cases he : x = y
      · exact ⟨ys, by simpa [terms, List.append_assoc, ← he, x] using ht⟩
      have hlt : x < y := lt_of_le_of_ne (next_le hy) he
      have hlex : List.Lex (· < ·) (terms m ++ x :: s) P :=
        ht ▸ (List.Lex.rel hlt).append_left (· < ·) (terms m)
      have hne : terms m ++ x :: s ≠ P := by simp [ht, he]
      exact False.elim (asymm hlex (hP.2 _ hQ' hne))

private theorem term_index (j i : ℕ) (h : i ≤ j) : (terms j)[i]? = some (a (i + 1)) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    rw [terms]
    by_cases hij : i ≤ j
    · rw [List.getElem?_append_left (by rw [terms_length]; omega)]
      exact ih hij
    · have : i = j + 1 := by omega
      subst i
      rw [List.getElem?_append_right (by rw [terms_length])]
      simp [terms_length, a, terms]

/-- Alternate a sequence of low entries with one of high entries. -/
private def weave (s r : ℕ) (lo hi : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (2 * s + r) => if i.val % 2 = 0 then lo (i.val / 2) else hi (i.val / 2))

private theorem weave_length (s r : ℕ) (lo hi : ℕ → ℕ) :
    (weave s r lo hi).length = 2 * s + r := List.length_ofFn

private theorem weave_at (s r : ℕ) (lo hi : ℕ → ℕ) (i : ℕ) (h : i < 2 * s + r) :
    (weave s r lo hi).getD i 0 = if i % 2 = 0 then lo (i / 2) else hi (i / 2) := by
  rw [List.getD_eq_getElem _ _ (by rw [weave_length]; exact h)]
  unfold weave
  rw [List.getElem_ofFn]

private theorem weave_mem {s r : ℕ} {lo hi : ℕ → ℕ} {v : ℕ} (hr : r ≤ 1)
    (hv : v ∈ weave s r lo hi) :
    (∃ i < s + r, v = lo i) ∨ (∃ i < s, v = hi i) := by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hv
  have h' := h
  rw [weave_length] at h'
  have hv := weave_at s r lo hi i h'
  rw [List.getD_eq_getElem _ _ h] at hv
  by_cases he : i % 2 = 0
  · exact Or.inl ⟨i / 2, by omega, by simpa only [if_pos he] using hv⟩
  · exact Or.inr ⟨i / 2, by omega, by simpa only [if_neg he] using hv⟩

private theorem weave_nodup {s r : ℕ} {lo hi : ℕ → ℕ} (hr : r ≤ 1)
    (hlo : ∀ i j, i < s + r → j < s + r → lo i = lo j → i = j)
    (hhi : ∀ i j, i < s → j < s → hi i = hi j → i = j)
    (hsep : ∀ i j, i < s + r → j < s → lo i ≠ hi j) :
    (weave s r lo hi).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi'⟩ ⟨j, hj'⟩ h
  change (weave s r lo hi)[i] = (weave s r lo hi)[j] at h
  have hi'' := hi'
  have hj'' := hj'
  rw [weave_length] at hi'' hj''
  rw [← List.getD_eq_getElem _ 0 hi', ← List.getD_eq_getElem _ 0 hj',
    weave_at _ _ _ _ _ hi'', weave_at _ _ _ _ _ hj''] at h
  apply Fin.ext
  change i = j
  split at h <;> split at h
  · have := hlo (i / 2) (j / 2) (by omega) (by omega) h
    omega
  · exact (hsep (i / 2) (j / 2) (by omega) (by omega) h).elim
  · exact (hsep (j / 2) (i / 2) (by omega) (by omega) h.symm).elim
  · have := hhi (i / 2) (j / 2) (by omega) (by omega) h
    omega

private def rise (lo hi : ℕ → ℕ) (i : ℕ) : ℤ := (hi i : ℤ) - lo i

private def fall (lo hi : ℕ → ℕ) (i : ℕ) : ℤ := (lo (i + 1) : ℤ) - hi i

private theorem weave_diff_at {s r : ℕ} {lo hi : ℕ → ℕ} (hr : r ≤ 1)
    (i : ℕ) (h : i < (diffs (weave s r lo hi)).length) :
    (i % 2 = 0 ∧ i / 2 < s ∧ (diffs (weave s r lo hi))[i] = rise lo hi (i / 2)) ∨
      (i % 2 = 1 ∧ i / 2 < s ∧ i / 2 + 1 < s + r ∧
        (diffs (weave s r lo hi))[i] = fall lo hi (i / 2)) := by
  have h' := h
  rw [diff_length, weave_length] at h'
  rw [diff_at, weave_at _ _ _ _ _ (by omega), weave_at _ _ _ _ _ (by omega)]
  by_cases he : i % 2 = 0
  · have hf : (i + 1) % 2 ≠ 0 := by omega
    have hd : (i + 1) / 2 = i / 2 := by omega
    exact Or.inl ⟨he, by omega, by simp only [he, if_true, if_neg hf, hd, rise]⟩
  · have hf : (i + 1) % 2 = 0 := by omega
    have hd : (i + 1) / 2 = i / 2 + 1 := by omega
    exact Or.inr ⟨by omega, by omega, by omega, by simp only [if_neg he, hf, if_true, hd, fall]⟩

private theorem weave_diff_mem {s r : ℕ} {lo hi : ℕ → ℕ} {v : ℤ} (hr : r ≤ 1)
    (hv : v ∈ diffs (weave s r lo hi)) :
    (∃ i < s, v = rise lo hi i) ∨ (∃ i < s, i + 1 < s + r ∧ v = fall lo hi i) := by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hv
  rcases weave_diff_at hr i h with ⟨_, hi, he⟩ | ⟨_, hi, hj, he⟩
  · exact Or.inl ⟨_, hi, he⟩
  · exact Or.inr ⟨_, hi, hj, he⟩

private theorem weave_diff_nodup {s r : ℕ} {lo hi : ℕ → ℕ} (hr : r ≤ 1)
    (hup : ∀ i < s, 0 < rise lo hi i)
    (hdn : ∀ i < s, i + 1 < s + r → fall lo hi i < 0)
    (hu : ∀ i j, i < s → j < s → rise lo hi i = rise lo hi j → i = j)
    (hd : ∀ i j, i < s → j < s → i + 1 < s + r → j + 1 < s + r →
      fall lo hi i = fall lo hi j → i = j) :
    (diffs (weave s r lo hi)).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi'⟩ ⟨j, hj'⟩ h
  change (diffs (weave s r lo hi))[i] = (diffs (weave s r lo hi))[j] at h
  apply Fin.ext
  change i = j
  rcases weave_diff_at hr i hi' with ⟨hip, hi, hie⟩ | ⟨hip, hi, hil, hie⟩ <;>
    rcases weave_diff_at hr j hj' with ⟨hjp, hj, hje⟩ | ⟨hjp, hj, hjl, hje⟩ <;>
    rw [hie, hje] at h
  · have := hu _ _ hi hj h
    omega
  · exact (ne_of_gt (lt_trans (hdn _ hj hjl) (hup _ hi)) h).elim
  · exact (ne_of_lt (lt_trans (hdn _ hi hil) (hup _ hj)) h).elim
  · have := hd _ _ hi hj hil hjl h
    omega

private def holes (l : List ℕ) (B : ℕ) : List ℕ :=
  (List.range' 1 B).filter (fun x => decide (x ∉ l))

private theorem hole_mem {l : List ℕ} {B x : ℕ} :
    x ∈ holes l B ↔ (0 < x ∧ x ≤ B) ∧ x ∉ l := by
  simp only [holes, List.mem_filter, range_mem, decide_eq_true_eq]

private theorem holes_sorted (l : List ℕ) (B : ℕ) :
    (holes l B).Pairwise (· < ·) :=
  (List.pairwise_lt_range' 1).sublist List.filter_sublist

private theorem holes_count {l : List ℕ} (hl : l.Nodup) {B : ℕ}
    (hb : ∀ x ∈ l, 0 < x ∧ x ≤ B) : B = l.length + (holes l B).length := by
  let present := (List.range' 1 B).filter (fun x => decide (x ∈ l))
  have hp : present.length = l.length := by
    apply List.Perm.length_eq
    apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_range' 1).sublist List.filter_sublist) hl
    apply Finset.ext
    intro x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, range_mem]
    exact ⟨And.right, fun h => ⟨hb x h, h⟩⟩
  have he := List.length_eq_length_filter_add (l := List.range' 1 B)
    (fun x => decide (x ∈ l))
  change (List.range' 1 B).length = present.length + _ at he
  rw [List.length_range', hp] at he
  simpa [holes] using he

/-- Increasing the small-entry cutoff by one removes two places from the
central part. This lets its length be a multiple of four or one more. -/
private theorem choose_cutoff {l : List ℕ} (hl : l.Nodup) {B₀ n : ℕ}
    (hb : ∀ x ∈ l, 0 < x ∧ x ≤ B₀) (hn : 100 * (B₀ + 2) ≤ n) :
    ∃ B t r : ℕ, B₀ ≤ B ∧ 10 * (B + 1) ≤ t ∧ r ≤ 1 ∧
      n = B + (holes l B).length + 1 + 4 * t + r := by
  let k₀ := (holes l B₀).length
  let u := n - (B₀ + k₀ + 1)
  have hc₀ : B₀ = l.length + k₀ := holes_count hl hb
  have hu : u = n - (B₀ + k₀ + 1) := rfl
  by_cases hr : u % 4 < 2
  · exact ⟨B₀, u / 4, u % 4, le_rfl, by omega, by omega, by omega⟩
  · have hc₁ : B₀ + 1 = l.length + (holes l (B₀ + 1)).length :=
      holes_count hl (fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩)
    exact ⟨B₀ + 1, u / 4, u % 4 - 2, by omega, by omega, by omega, by omega⟩

/-- Visit the odd ranks in order, then the even ranks in order. -/
private def highRank (t i : ℕ) : ℕ :=
  if i < t then 2 * i + 1 else 2 * (i - t)

private theorem highRank_lt {t i : ℕ} (hi : i < 2 * t) : highRank t i < 2 * t := by
  unfold highRank
  split <;> omega

private theorem highRank_inj {t i j : ℕ} (h : highRank t i = highRank t j) : i = j := by
  unfold highRank at h
  split at h <;> split at h <;> omega

/-- Insert a gap at the high entry already used immediately after the given list. -/
private def skipHigh (H z : ℕ) : ℕ :=
  z + if H ≤ z then 1 else 0

private theorem skipHigh_mono (H : ℕ) : StrictMono (skipHigh H) := by
  intro i j hij
  unfold skipHigh
  split <;> split <;> omega

private theorem skipHigh_bounds (H z : ℕ) :
    z ≤ skipHigh H z ∧ skipHigh H z ≤ z + 1 ∧ skipHigh H z ≠ H := by
  unfold skipHigh
  split <;> omega

private def centralHigh (b t r H i : ℕ) : ℕ := skipHigh H (b + 2 * t + r + highRank t i)

private def centralGap (b t r H i : ℕ) : ℤ := (centralHigh b t r H i : ℤ) - (b + i : ℕ)

private theorem centralGap_bounds {b t r H i : ℕ} (hi : i < 2 * t) :
    (t : ℤ) + r ≤ centralGap b t r H i ∧ centralGap b t r H i ≤ 3 * t + r + 1 := by
  unfold centralGap centralHigh skipHigh highRank
  split <;> split <;> omega

/-- Relative to the distance between the starts of the two intervals, the
odd ranks give positive offsets and the even ranks give nonpositive offsets.
Within each run the gaps increase, including across the skipped high entry. -/
private theorem centralGap_inj {b t r H i j : ℕ} (hi : i < 2 * t) (hj : j < 2 * t)
    (h : centralGap b t r H i = centralGap b t r H j) : i = j := by
  unfold centralGap centralHigh skipHigh at h
  simp only [highRank] at h
  split at h <;> split at h <;> split at h <;> split at h <;> omega

private theorem diff_cons_of_ne (x : ℕ) (l : List ℕ) (hl : l ≠ []) :
    diffs (x :: l) = ((l.getD 0 0 : ℤ) - x) :: diffs l := by
  cases l with
  | nil => contradiction
  | cons y ys => rfl

/- Complete a valid finite list using unused small entries and then two intervals.
The small unused entries are taken in increasing order, interleaved with the
largest entries in decreasing order. Once the small entries are exhausted,
the lows are consecutive and the highs follow the odd ranks, then the even
ranks. The two kinds of interleaving use disjoint ranges of difference
magnitudes. An initial high H joins the given list to the interleaving.
Both differences involving H lie strictly between those two ranges. -/
set_option maxHeartbeats 2000000 in
private theorem complete_at {l : List ℕ} (hl : l ≠ []) (hu : l.Nodup)
    (hd : (diffs l).Nodup) {B n t r : ℕ} (hb : ∀ x ∈ l, 0 < x ∧ x ≤ B)
    (ht : 10 * (B + 1) ≤ t) (hr : r ≤ 1)
    (hn : n = B + (holes l B).length + 1 + 4 * t + r) :
    ∃ tail, IsDistinctDiffPerm n (l ++ tail) := by
  let L := holes l B
  let k := L.length
  let s := k + 2 * t
  let b := B + 1
  let base := b + 2 * t + r
  let H := n - (B + k + 3)
  let lo : ℕ → ℕ := fun i => if i < k then L.getD i 0 else b + (i - k)
  let hi : ℕ → ℕ := fun i => if i < k then n - i else centralHigh b t r H (i - k)
  have hcount : B = l.length + k := holes_count hu hb
  change n = B + k + 1 + 4 * t + r at hn
  have hs : s = k + 2 * t := rfl
  have hb' : b = B + 1 := rfl
  have hbase : base = b + 2 * t + r := rfl
  have hH : H = n - (B + k + 3) := rfl
  have hHrange : base ≤ H ∧ H ≤ n - k := by omega

  have hole_valid (i : ℕ) (h : i < k) : (0 < L.getD i 0 ∧ L.getD i 0 ≤ B) ∧
      L.getD i 0 ∉ l := by
    rw [List.getD_eq_getElem _ _ h]
    exact hole_mem.mp (List.getElem_mem h)

  have lo_valid (i : ℕ) (h : i < s + r) : 0 < lo i ∧ lo i < base ∧ lo i ∉ l := by
    dsimp only [lo]
    split
    · rename_i hk
      obtain ⟨⟨hpos, hle⟩, hm⟩ := hole_valid i hk
      exact ⟨hpos, by omega, hm⟩
    · refine ⟨by omega, by omega, fun hm => ?_⟩
      have := (hb _ hm).2
      omega

  have lo_small (i : ℕ) (h : i ≤ k) : lo i ≤ b := by
    dsimp only [lo]
    split
    · rename_i hk
      have := (hole_valid i hk).1.2
      omega
    · omega

  have lo_increasing (i j : ℕ) (hij : i < j) (hj : j < s + r) : lo i < lo j := by
    dsimp only [lo]
    by_cases hjk : j < k
    · have hik : i < k := by omega
      rw [if_pos hik, if_pos hjk, List.getD_eq_getElem _ _ hik, List.getD_eq_getElem _ _ hjk]
      exact List.pairwise_iff_getElem.mp (holes_sorted l B) i j hik hjk hij
    · rw [if_neg hjk]
      split
      · rename_i hik
        have := (hole_valid i hik).1.2
        omega
      · omega

  have hi_valid (i : ℕ) (h : i < s) : base ≤ hi i ∧ hi i ≤ n ∧ hi i ≠ H := by
    dsimp only [hi]
    split
    · omega
    · have hh := skipHigh_bounds H (base + highRank t (i - k))
      have hq := highRank_lt (t := t) (i := i - k) (by omega)
      change base ≤ skipHigh H (base + highRank t (i - k)) ∧
        skipHigh H (base + highRank t (i - k)) ≤ n ∧
        skipHigh H (base + highRank t (i - k)) ≠ H
      exact ⟨by omega, by omega, hh.2.2⟩

  have hi_injective (i j : ℕ) (h₁ : i < s) (h₂ : j < s) (he : hi i = hi j) : i = j := by
    dsimp only [hi] at he
    by_cases hik : i < k <;> by_cases hjk : j < k
    · rw [if_pos hik, if_pos hjk] at he
      omega
    · rw [if_pos hik, if_neg hjk] at he
      have hq := highRank_lt (t := t) (i := j - k) (by omega)
      have hh := (skipHigh_bounds H (base + highRank t (j - k))).2.1
      change n - i = skipHigh H (base + highRank t (j - k)) at he
      omega
    · rw [if_neg hik, if_pos hjk] at he
      have hq := highRank_lt (t := t) (i := i - k) (by omega)
      have hh := (skipHigh_bounds H (base + highRank t (i - k))).2.1
      change skipHigh H (base + highRank t (i - k)) = n - j at he
      omega
    · rw [if_neg hik, if_neg hjk] at he
      have he' := (skipHigh_mono H).injective he
      have hq : highRank t (i - k) = highRank t (j - k) := by
        change base + highRank t (i - k) = base + highRank t (j - k) at he'
        omega
      have := highRank_inj hq
      omega

  let z := weave s r lo hi
  have hz : z.length = 2 * s + r := weave_length s r lo hi
  have hzn : z ≠ [] := by
    intro h
    rw [h, List.length_nil] at hz
    omega
  have hz0 : z.getD 0 0 = lo 0 := by
    change (weave s r lo hi).getD 0 0 = lo 0
    rw [weave_at _ _ _ _ _ (by omega)]
    rfl
  have hznd : z.Nodup := by
    apply weave_nodup hr
    · intro i j h₁ h₂ he
      rcases lt_trichotomy i j with h | h | h
      · exact (ne_of_lt (lo_increasing i j h h₂) he).elim
      · exact h
      · exact (ne_of_gt (lo_increasing j i h h₁) he).elim
    · exact hi_injective
    · intro i j h₁ h₂ he
      have := (lo_valid i h₁).2.1
      have := (hi_valid j h₂).1
      omega

  have hzmem (x : ℕ) (hx : x ∈ z) : (0 < x ∧ x ≤ n) ∧ x ∉ l ∧ x ≠ H := by
    rcases weave_mem hr hx with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · obtain ⟨hp, hq, hd⟩ := lo_valid i h
      exact ⟨⟨hp, by omega⟩, hd, by omega⟩
    · obtain ⟨hp, hq, hd⟩ := hi_valid i h
      refine ⟨⟨by omega, hq⟩, fun hm => ?_, hd⟩
      have := (hb _ hm).2
      omega

  refine ⟨H :: z, ?_, ?_⟩
  · have hN : (l ++ H :: z).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hu, List.nodup_cons.mpr ⟨fun hm => (hzmem H hm).2.2 rfl, hznd⟩, ?_⟩
      intro x hx y hy he
      subst y
      rcases List.mem_cons.mp hy with h | hm
      · have := (hb x hx).2
        omega
      · exact (hzmem x hm).2.1 hx
    have hsub : (l ++ H :: z) ⊆ List.range' 1 n := by
      intro x hx
      apply range_mem.mpr
      rcases List.mem_append.mp hx with hx | hx
      · have h := hb x hx
        omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact (hzmem x hx).1
    apply (List.subperm_of_subset hN hsub).perm_of_length_le
    simp only [List.length_range', List.length_append, List.length_cons, hz]
    omega

  let E : ℤ := (n : ℤ) - B - k
  let M : ℤ := 3 * (t : ℤ) + 3
  have band_sep : (B : ℤ) < M ∧ M < E := by dsimp [M, E]; omega
  have up_large (i : ℕ) (h : i < k) : E ≤ rise lo hi i := by
    have hh := lo_small i (by omega)
    have hk : hi i = n - i := if_pos h
    unfold rise
    rw [hk]
    dsimp [E]
    omega
  have down_large (i : ℕ) (h : i < k) : fall lo hi i ≤ -E := by
    have hh := lo_small (i + 1) (by omega)
    have hk : hi i = n - i := if_pos h
    unfold fall
    rw [hk]
    dsimp [E]
    omega
  have up_formula (i : ℕ) (h : k ≤ i) : rise lo hi i = centralGap b t r H (i - k) := by
    have hl' : lo i = b + (i - k) := if_neg (by omega)
    have hh' : hi i = centralHigh b t r H (i - k) := if_neg (by omega)
    unfold rise centralGap
    rw [hl', hh']
  have up_middle (i : ℕ) (hi' : i < s) (h : k ≤ i) :
      (t : ℤ) + r ≤ rise lo hi i ∧ rise lo hi i ≤ M := by
    rw [up_formula i h]
    have hg := centralGap_bounds (b := b) (r := r) (H := H) (i := i - k)
      (t := t) (by omega)
    dsimp [M]
    omega
  have down_formula (i : ℕ) (h : k ≤ i) : fall lo hi i = 1 - rise lo hi i := by
    have h₁ : lo i = b + (i - k) := if_neg (by omega)
    have h₂ : lo (i + 1) = b + (i + 1 - k) := if_neg (by omega)
    unfold fall rise
    rw [h₁, h₂]
    omega
  have up_inj (i j : ℕ) (h₁ : i < s) (h₂ : j < s)
      (he : rise lo hi i = rise lo hi j) : i = j := by
    by_cases hik : i < k <;> by_cases hjk : j < k
    · have hhi : hi i = n - i := if_pos hik
      have hhj : hi j = n - j := if_pos hjk
      unfold rise at he
      rw [hhi, hhj] at he
      rcases lt_trichotomy i j with hh | hh | hh
      · have := lo_increasing i j hh (by omega)
        omega
      · exact hh
      · have := lo_increasing j i hh (by omega)
        omega
    · have := up_large i hik
      have := (up_middle j h₂ (by omega)).2
      omega
    · have := (up_middle i h₁ (by omega)).2
      have := up_large j hjk
      omega
    · rw [up_formula i (by omega), up_formula j (by omega)] at he
      have := centralGap_inj (by omega) (by omega) he
      omega
  have down_inj (i j : ℕ) (h₁ : i < s) (h₂ : j < s)
      (h₃ : i + 1 < s + r) (h₄ : j + 1 < s + r)
      (he : fall lo hi i = fall lo hi j) : i = j := by
    by_cases hik : i < k <;> by_cases hjk : j < k
    · have hhi : hi i = n - i := if_pos hik
      have hhj : hi j = n - j := if_pos hjk
      unfold fall at he
      rw [hhi, hhj] at he
      rcases lt_trichotomy i j with hh | hh | hh
      · have := lo_increasing (i + 1) (j + 1) (by omega) h₄
        omega
      · exact hh
      · have := lo_increasing (j + 1) (i + 1) (by omega) h₃
        omega
    · have := down_large i hik
      have := (up_middle j h₂ (by omega)).2
      rw [down_formula j (by omega)] at he
      omega
    · have := (up_middle i h₁ (by omega)).2
      have := down_large j hjk
      rw [down_formula i (by omega)] at he
      omega
    · rw [down_formula i (by omega), down_formula j (by omega)] at he
      exact up_inj i j h₁ h₂ (by omega)

  have hzd : (diffs z).Nodup := by
    refine weave_diff_nodup hr ?_ ?_ up_inj down_inj
    · intro i h
      by_cases hik : i < k
      · have := up_large i hik
        omega
      · have := (up_middle i h (by omega)).1
        omega
    · intro i h _
      by_cases hik : i < k
      · have := down_large i hik
        omega
      · rw [down_formula i (by omega)]
        have := (up_middle i h (by omega)).1
        omega

  have bands (d : ℤ) (hm : d ∈ diffs z) :
      d ≤ -E ∨ (-M ≤ d ∧ d < -(B : ℤ)) ∨ ((B : ℤ) < d ∧ d ≤ M) ∨ E ≤ d := by
    rcases weave_diff_mem hr hm with ⟨i, h, rfl⟩ | ⟨i, h, _, rfl⟩
    · by_cases hik : i < k
      · exact Or.inr (Or.inr (Or.inr (up_large i hik)))
      · have := up_middle i h (by omega)
        exact Or.inr (Or.inr (Or.inl ⟨by omega, this.2⟩))
    · by_cases hik : i < k
      · exact Or.inl (down_large i hik)
      · have := up_middle i h (by omega)
        rw [down_formula i (by omega)]
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)

  let e₁ : ℤ := (H : ℤ) - l.getLastD 0
  let e₂ : ℤ := (lo 0 : ℤ) - H
  have ep : M < e₁ ∧ e₁ < E := by
    have hp := (hb _ (last_mem l hl)).2
    dsimp [e₁, M, E]
    omega
  have en : -E < e₂ ∧ e₂ < -M := by
    have hp := lo_small 0 (by omega)
    dsimp [e₂, M, E]
    omega
  rw [diff_append_cons _ _ _ hl, diff_cons_of_ne _ _ hzn, hz0]
  change (diffs l ++ e₁ :: e₂ :: diffs z).Nodup
  apply List.nodup_append.mpr
  refine ⟨hd, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hzd⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with h | h
      · omega
      · rcases bands _ h with h | h | h | h <;> omega
    · intro h
      rcases bands _ h with h | h | h | h <;> omega
  · intro x hx y hy he
    subst y
    have hh := diff_bounds (fun _ hm => (hb _ hm).2) hx
    rcases List.mem_cons.mp hy with h | h
    · omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · rcases bands _ h with h | h | h | h <;> omega

private theorem complete {l : List ℕ} (hl : l ≠ []) (hu : l.Nodup)
    (hd : (diffs l).Nodup) (hp : ∀ x ∈ l, 0 < x) :
    ∃ N, ∀ n, N ≤ n → ∃ tail, IsDistinctDiffPerm n (l ++ tail) := by
  obtain ⟨B₀, hB⟩ := exists_bound l
  refine ⟨100 * (B₀ + 2), fun n hn => ?_⟩
  obtain ⟨B, t, r, hb, ht, hr, hs⟩ :=
    choose_cutoff hu (fun x hx => ⟨hp x hx, hB x hx⟩) hn
  exact complete_at hl hu hd (fun x hx => ⟨hp x hx, (hB x hx).trans hb⟩) ht hr hs

end Proof_S_oeis_a175498

theorem OMA.solution : type_of% @OMA.S_oeis_a175498.main := by
  open OMA.S_oeis_a175498 Proof_S_oeis_a175498 in
  intro m
  obtain ⟨hu, hd, hp⟩ := terms_valid m
  obtain ⟨N, hN⟩ := complete (terms_ne_nil m) hu hd hp
  refine ⟨N, fun n hn P hP i hi => ?_⟩
  obtain ⟨s, hs⟩ := hN n hn
  obtain ⟨t, ht⟩ := earliest_prefix hP m s hs
  rw [ht, List.getElem?_append_left (by rw [terms_length]; omega)]
  exact term_index m i (by omega)
