import OMAStatements.S_oeis_a079559

namespace OMA.S_oeis_a079559

open Finset

/-! ## Shared closed form `F k` -/

private def F (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, min (2 ^ j) (k + 1 - j)

private lemma F_zero : F 0 = 0 := by
  simp [F]

private lemma F_succ (k : ℕ) :
    F (k + 1) = F k + ((Finset.range (k + 1)).filter (fun t => k + 1 ≤ 2 ^ (t + 1) + t)).card := by
  unfold F
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  have hlast : min (2 ^ (k + 1)) (k + 1 + 1 - (k + 1)) = 1 := by
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  rw [hlast]
  have hsplit :
      ∑ j ∈ Finset.Icc 1 k, min (2 ^ j) (k + 1 + 1 - j) =
      ∑ j ∈ Finset.Icc 1 k, (min (2 ^ j) (k + 1 - j) + if k + 1 - j < 2 ^ j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib]
  have hcard :
      ((Finset.range (k + 1)).filter (fun t => k + 1 ≤ 2 ^ (t + 1) + t)).card =
      (∑ j ∈ Finset.Icc 1 k, if k + 1 - j < 2 ^ j then 1 else 0) + 1 := by
    rw [Finset.range_eq_Ico, Finset.sum_boole, Nat.cast_id]
    have hsplitR :
        (Finset.Ico 0 (k + 1)).filter (fun t => k + 1 ≤ 2 ^ (t + 1) + t) =
        insert k ((Finset.Ico 0 k).filter (fun t => k + 1 ≤ 2 ^ (t + 1) + t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro ⟨⟨_, ht⟩, hle⟩
        by_cases htk : t = k
        · exact Or.inl htk
        · exact Or.inr ⟨⟨Nat.zero_le _, by omega⟩, hle⟩
      · rintro (rfl | ⟨⟨_, ht⟩, hle⟩)
        · refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
          have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
          omega
        · exact ⟨⟨Nat.zero_le _, by omega⟩, hle⟩
    rw [hsplitR, Finset.card_insert_of_notMem (by simp)]
    congr 1
    apply Finset.card_bij (fun t _ => t + 1)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro t₁ _ t₂ _ h; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have h1 : j - 1 + 1 = j := by omega
      rw [h1]
      exact ⟨⟨Nat.zero_le _, by omega⟩, by omega⟩
  omega

/-! ## Part 1: `A006697 k = F k + 1` -/

private def w (m : ℕ) : List Bool := σ^[m] [true]

private lemma σ_append (u v : List Bool) : σ (u ++ v) = σ u ++ σ v := by
  simp [σ, List.flatMap_append]

private lemma w_zero : w 0 = [true] := rfl

private lemma w_succ (m : ℕ) : w (m + 1) = w m ++ w m ++ [false] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : w (m + 2) = σ (w (m + 1)) := Function.iterate_succ_apply' σ (m + 1) [true]
    have hstep0 : σ (w m) = w (m + 1) := (Function.iterate_succ_apply' σ m [true]).symm
    conv_lhs => rw [hstep, ih, σ_append, σ_append, hstep0]
    rfl

private lemma w_length (m : ℕ) : (w m).length = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [w_succ, List.length_append, List.length_append, List.length_singleton, ih]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

private lemma two_pow_succ_ge (m : ℕ) : m + 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

private lemma w_prefix_succ (m : ℕ) : w m <+: w (m + 1) := by
  rw [w_succ]
  exact ⟨w m ++ [false], by simp [List.append_assoc]⟩

private lemma w_prefix_mono {m n : ℕ} (h : m ≤ n) : w m <+: w n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (w_prefix_succ _)

private lemma w_head_true (m : ℕ) : ∃ r, w m = true :: r := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    rcases ih with ⟨r, hr⟩
    rw [w_succ, hr]
    exact ⟨r ++ (true :: r) ++ [false], rfl⟩

private lemma w_head_true_true {m : ℕ} (hm : 1 ≤ m) : ∃ r, w m = true :: true :: r := by
  have hpre : w 1 <+: w m := w_prefix_mono hm
  rcases hpre with ⟨s, hs⟩
  have hw1 : w 1 = [true, true, false] := rfl
  rw [hw1] at hs
  exact ⟨false :: s, hs.symm⟩

private lemma w_end_true_rep (m : ℕ) :
    ∃ p, w m = p ++ [true] ++ List.replicate m false := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    rcases ih with ⟨p, hp⟩
    refine ⟨w m ++ p, ?_⟩
    rw [w_succ, hp, List.replicate_succ']
    simp [List.append_assoc]

private lemma w_suffix_rep (m : ℕ) : List.replicate m false <:+ w m := by
  rcases w_end_true_rep m with ⟨p, hp⟩
  exact ⟨p ++ [true], by rw [hp, List.append_assoc]⟩

private lemma not_prefix_of_head_ne {a b : Bool} {l₁ l₂ : List Bool}
    (hne : a ≠ b) : ¬ (a :: l₁ <+: b :: l₂) := by
  rintro ⟨t, ht⟩
  injection ht with h _
  exact hne h

private lemma not_suffix_of_last_ne {l₁ l₂ : List Bool} {a b : Bool}
    (hne : a ≠ b) : ¬ (l₁ ++ [a] <:+ l₂ ++ [b]) := by
  rintro ⟨t, ht⟩
  have h := congrArg List.getLast? ht
  simp at h
  exact hne h

/-- Helper: decomposing an infix of `A ++ B` into inside `A`, inside `B`, or crossing the boundary. -/
private lemma infix_append_cases {α : Type*} {u A B : List α} (h : u <:+: A ++ B) :
    u <:+: A ∨ u <:+: B ∨
      ∃ s₁ s₂ : List α, s₁ ≠ [] ∧ s₂ ≠ [] ∧ u = s₁ ++ s₂ ∧ s₁ <:+ A ∧ s₂ <+: B := by
  rcases h with ⟨l, r, hlr⟩
  by_cases hl : l.length + u.length ≤ A.length
  · left
    have h1 : (l ++ u ++ r).take (l.length + u.length) = l ++ u := by
      rw [List.take_left' (by simp)]
    have h2 : A.take (l.length + u.length) = l ++ u := by
      rw [← h1, hlr, List.take_append_of_le_length hl]
    refine ⟨l, A.drop (l.length + u.length), ?_⟩
    rw [← h2, List.take_append_drop]
  · by_cases hl2 : A.length ≤ l.length
    · right; left
      have hB : (l ++ u ++ r).drop A.length = B := by
        rw [hlr, List.drop_left]
      rw [List.append_assoc, List.drop_append_of_le_length hl2] at hB
      exact ⟨l.drop A.length, r, by simpa [List.append_assoc] using hB⟩
    · right; right
      have hlt1 : l.length < A.length := by omega
      have hlt2 : A.length < l.length + u.length := by omega
      set k := A.length - l.length
      have hk1 : 0 < k := by omega
      have hk2 : k < u.length := by omega
      refine ⟨u.take k, u.drop k, ?_, ?_, (List.take_append_drop k u).symm, ?_, ?_⟩
      · intro hemp
        have := congrArg List.length hemp
        rw [List.length_take, List.length_nil] at this; omega
      · intro hemp
        have := congrArg List.length hemp
        rw [List.length_drop, List.length_nil] at this; omega
      · refine ⟨l, ?_⟩
        have h1 : (l ++ u ++ r).take A.length = A := by rw [hlr, List.take_left]
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
            List.take_append_of_le_length (by omega)] at h1
        exact h1
      · refine ⟨r, ?_⟩
        have h1 : (l ++ u ++ r).drop A.length = B := by rw [hlr, List.drop_left]
        rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
            List.nil_append, List.drop_append_of_le_length (by omega)] at h1
        exact h1

/-- Maximum run of consecutive `false` in `w m` has length at most `m`. -/
private lemma no_rep_false_succ_in_w (m : ℕ) : ¬ (List.replicate (m + 1) false <:+: w m) := by
  induction m with
  | zero =>
    rintro ⟨l, r, h⟩
    have hmem : false ∈ w 0 := by rw [← h]; simp
    simp [w_zero] at hmem
  | succ m ih =>
    intro h
    rw [w_succ] at h
    rcases infix_append_cases h with h1 | h2 | ⟨s₁, s₂, hs₁, hs₂, heq, hsuf, hpre⟩
    · rcases infix_append_cases h1 with ha | hb | ⟨t₁, t₂, ht₁, ht₂, hteq, _, htpre⟩
      · exact ih (List.IsInfix.trans (by
          refine ⟨[], [false], ?_⟩; simp [List.replicate_succ']) ha)
      · exact ih (List.IsInfix.trans (by
          refine ⟨[], [false], ?_⟩; simp [List.replicate_succ']) hb)
      · -- `t₂` is a nonempty prefix of `w m`, so it starts with `true`, but `t₂` is a suffix of `replicate (m+2) false`!
        rcases w_head_true m with ⟨r, hr⟩
        rcases htpre with ⟨q, hq⟩
        rw [hr] at hq
        cases t₂ with
        | nil => exact ht₂ rfl
        | cons b bs =>
          have hb : b = true := by injection hq
          have hmem : b ∈ List.replicate (m + 2) false := by
            rw [hteq]; simp
          rw [List.mem_replicate] at hmem
          rw [hb] at hmem
          exact Bool.noConfusion hmem.2
    · -- `replicate (m + 2) false <:+: [false]` impossible since length `m + 2 ≥ 2 > 1`
      have hle := h2.length_le
      simp at hle
    · -- `s₂` is a nonempty prefix of `[false]`, so `s₂ = [false]`, hence `s₁ = replicate (m+1) false` and `s₁ <:+ w m ++ w m`
      have hs₂len : s₂.length ≤ 1 := by
        have := hpre.length_le; simpa using this
      cases s₂ with
      | nil => exact hs₂ rfl
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hs₂len
        | nil =>
          have hs₁eq : s₁ = List.replicate (m + 1) false := by
            have h1 := congrArg List.length heq
            simp at h1
            have h2 := congrArg (List.take (m + 1)) heq
            rw [List.take_replicate, Nat.min_eq_left (by omega),
                List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h2
            exact h2.symm
          rw [hs₁eq] at hsuf
          -- `replicate (m + 1) false <:+ w m ++ w m` implies `replicate (m + 1) false <:+: w m`
          -- because `w m` has length ≥ 1 and ends with `replicate m false`, while if `m+1 ≤ (w m).length` it is a suffix of `w m`!
          have hwlen : m + 1 ≤ (w m).length ∨ (w m).length < m + 1 := le_or_gt _ _
          rcases hwlen with hle | hgt
          · rcases hsuf with ⟨t, ht⟩
            have hdrop := congrArg (fun l => l.drop (t.length)) ht
            -- directly: suffix of `A ++ B` with length ≤ B.length is suffix of `B`
            have hsufB : List.replicate (m + 1) false <:+ w m := by
              have hlen1 : (w m ++ w m).length = (t ++ List.replicate (m + 1) false).length := by rw [ht]
              simp only [List.length_append, List.length_replicate] at hlen1
              refine ⟨(w m).take ((w m).length - (m + 1)), ?_⟩
              have hdrop2 := congrArg (fun l => l.drop (w m).length) ht
              rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hdrop2
              have h3 : t.drop (w m).length = (w m).take ((w m).length - (m + 1)) := by
                have h4 := congrArg (fun l => l.take ((w m).length - (m + 1))) hdrop2
                rw [List.take_append_of_le_length (by simp; omega),
                    List.take_of_length_le (by simp; omega)] at h4
                exact h4
              rw [← h3]
              exact hdrop2
            exact ih hsufB.isInfix
          · -- `(w m).length < m + 1`: impossible since `2^(m+1) - 1 ≥ m + 1` for all `m`!
            have hpow := two_pow_succ_ge m
            rw [w_length] at hgt
            omega

/-- Any `u <:+ A ++ B` with `u.length ≤ B.length` satisfies `u <:+ B`. -/
private lemma suffix_of_suffix_append_of_le {α : Type*} {u A B : List α}
    (h : u <:+ A ++ B) (hle : u.length ≤ B.length) : u <:+ B := by
  rcases h with ⟨t, ht⟩
  have hlen : t.length + u.length = A.length + B.length := by
    have := congrArg List.length ht; simpa using this
  have hdrop := congrArg (List.drop A.length) ht
  rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hdrop
  exact ⟨t.drop A.length, hdrop⟩

/-- Any `u <:+ A ++ B` with `B.length ≤ u.length` has `B <:+ u` and `u.take (u.length - B.length) <:+ A`. -/
private lemma suffix_append_of_ge {α : Type*} {u A B : List α}
    (h : u <:+ A ++ B) (hge : B.length ≤ u.length) :
    ∃ s, u = s ++ B ∧ s <:+ A := by
  rcases h with ⟨t, ht⟩
  have hlen : t.length + u.length = A.length + B.length := by
    have := congrArg List.length ht; simpa using this
  have hA : t ++ u.take (A.length - t.length) = A := by
    have h1 := congrArg (List.take A.length) ht
    rw [List.take_left, List.take_append, List.take_of_length_le (by omega)] at h1
    exact h1
  have hB : u.drop (A.length - t.length) = B := by
    have h1 := congrArg (List.drop A.length) ht
    rw [List.drop_left, List.drop_append, List.drop_of_length_le (by omega), List.nil_append] at h1
    exact h1
  refine ⟨u.take (A.length - t.length), ?_, ⟨t, hA⟩⟩
  rw [← hB, List.take_append_drop]

/-- Two suffixes of the same list are comparable by suffix order. -/
private lemma suffix_or_suffix_of_suffix {α : Type*} {u v L : List α}
    (hu : u <:+ L) (hv : v <:+ L) : u <:+ v ∨ v <:+ u := by
  rcases hu with ⟨tu, htu⟩
  rcases hv with ⟨tv, htv⟩
  have hlen : tu.length + u.length = tv.length + v.length := by
    have := congrArg List.length (htu.trans htv.symm); simpa using this
  by_cases hle : u.length ≤ v.length
  · left
    have hd := congrArg (List.drop tv.length) (htu.trans htv.symm)
    rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hd
    exact ⟨tu.drop tv.length, hd⟩
  · right
    have hd := congrArg (List.drop tu.length) (htv.trans htu.symm)
    rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hd
    exact ⟨tv.drop tu.length, hd⟩

/-- A prefix of a list `A ++ B` of length `≤ A.length` is a prefix of `A`. -/
private lemma prefix_of_prefix_append_of_le {α : Type*} {u A B : List α}
    (h : u <+: A ++ B) (hle : u.length ≤ A.length) : u <+: A := by
  rcases h with ⟨r, hr⟩
  refine ⟨r.take (A.length - u.length), ?_⟩
  have h1 := congrArg (List.take A.length) hr
  rw [List.take_left, List.take_append, List.take_of_length_le hle] at h1
  exact h1

/-- If `v` is a suffix of `w m` with `v.length = k` and `v <:+ replicate t false ++ w t`?
Helper: `t + 2 ≤ 2 ^ (t + 1)` so `(w t).length ≥ t + 1`. -/
private lemma len_w_ge (t : ℕ) : t + 1 ≤ (w t).length := by
  rw [w_length]
  have hpow : t + 2 ≤ 2 ^ (t + 1) := by
    induction t with
    | zero => decide
    | succ k ih =>
      have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      omega
  omega

/-- Helper: if `l` ends with `true :: replicate t false` and `l <:+ replicate r false` (for any `r`), contradiction. -/
private lemma not_suffix_replicate_false {p : List Bool} {t r : ℕ} :
    ¬ (p ++ [true] ++ List.replicate t false <:+ List.replicate r false) := by
  rintro ⟨q, hq⟩
  have hmem : true ∈ List.replicate r false := by rw [← hq]; simp
  rw [List.mem_replicate] at hmem
  exact Bool.noConfusion hmem.2

/-- Helper: `p ++ [true] ++ replicate t false` cannot be a suffix of `l ++ replicate (t+1) false`. -/
private lemma not_end_true_rep_suffix_rep_succ {p l : List Bool} {t : ℕ} :
    ¬ (p ++ [true] ++ List.replicate t false <:+ l ++ List.replicate (t + 1) false) := by
  intro h
  have hlen : (List.replicate (t + 1) false).length ≤ (p ++ [true] ++ List.replicate t false).length := by
    simp
  rcases suffix_append_of_ge h hlen with ⟨s, hs, _⟩
  have hrev := congrArg List.reverse hs
  rw [List.replicate_succ] at hrev
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.reverse_replicate, List.append_assoc] at hrev
  have h3 := List.append_cancel_left hrev
  injection h3 with htf _
  exact Bool.noConfusion htf

/-- Lemma A: Every occurrence of `u ++ [false]` (where `u = p ++ [true] ++ replicate t false`) in `w m`
has either `u <:+ replicate t false ++ w t` or `[true] ++ replicate t false ++ w t <:+ u`. -/
private lemma false_ext_ctx :
    ∀ m t (p : List Bool),
      p ++ [true] ++ List.replicate t false ++ [false] <:+: w m →
      (p ++ [true] ++ List.replicate t false) <:+ List.replicate t false ++ w t ∨
      ([true] ++ List.replicate t false ++ w t) <:+ (p ++ [true] ++ List.replicate t false) := by
  intro m
  induction m with
  | zero =>
    intro t p h
    have hmem : false ∈ w 0 := by
      rcases h with ⟨l, r, hlr⟩
      rw [← hlr]; simp
    simp [w_zero] at hmem
  | succ m ih =>
    intro t p h
    set u := p ++ [true] ++ List.replicate t false
    have huf : u ++ [false] = p ++ [true] ++ List.replicate (t + 1) false := by
      simp [u, List.replicate_succ', List.append_assoc]
    -- Check `m < t`: impossible because `replicate (t + 1) false <:+: w (m + 1)` implies `t + 1 ≤ m + 1`
    by_cases hmt : m < t
    · exfalso
      have hrep : List.replicate (m + 2) false <:+: w (m + 1) := by
        have h1 : List.replicate (m + 2) false <:+: List.replicate (t + 1) false := by
          refine ⟨[], List.replicate (t + 1 - (m + 2)) false, ?_⟩
          rw [List.nil_append, ← List.replicate_add, show m + 2 + (t + 1 - (m + 2)) = t + 1 by omega]
        have h2 : List.replicate (t + 1) false <:+: u ++ [false] := by
          rw [huf]; exact ⟨p ++ [true], [], by simp⟩
        exact h1.trans (h2.trans h)
      exact no_rep_false_succ_in_w (m + 1) hrep
    · -- Now `t ≤ m`. Split `m = t` vs `t + 1 ≤ m`.
      by_cases hmeq : m = t
      · subst hmeq
        -- `w (m + 1) = w m ++ w m ++ [false]`.
        -- `u ++ [false]` contains `replicate (m + 1) false`, which cannot occur in `w m ++ w m`!
        rw [w_succ] at h
        rcases infix_append_cases h with h1 | h2 | ⟨s₁, s₂, hs₁, hs₂, heq, hsuf, hpre⟩
        · -- Inside `w m ++ w m`: impossible since `replicate (m + 1) false` cannot occur in `w m ++ w m`!
          exfalso
          have hrep : List.replicate (m + 1) false <:+: w m ++ w m := by
            have hsub : List.replicate (m + 1) false <:+: u ++ [false] := by
              rw [huf]; exact ⟨p ++ [true], [], by simp⟩
            exact hsub.trans h1
          rcases infix_append_cases hrep with ha | hb | ⟨t₁, t₂, _, ht₂, hteq, _, htpre⟩
          · exact no_rep_false_succ_in_w m ha
          · exact no_rep_false_succ_in_w m hb
          · rcases w_head_true m with ⟨r, hr⟩
            rcases htpre with ⟨q, hq⟩
            rw [hr] at hq
            cases t₂ with
            | nil => exact ht₂ rfl
            | cons b bs =>
              have hb : b = true := by injection hq
              have hmem : b ∈ List.replicate (m + 1) false := by rw [hteq]; simp
              rw [List.mem_replicate] at hmem
              rw [hb] at hmem
              exact Bool.noConfusion hmem.2
        · exfalso
          have hle := h2.length_le; simp [u] at hle; omega
        · -- Crossing `(w m ++ w m) | [false]`: `s₂ = [false]`, so `s₁ = u` and `u <:+ w m ++ w m`!
          have hs₂len : s₂.length ≤ 1 := by have := hpre.length_le; simpa using this
          cases s₂ with
          | nil => exact absurd rfl hs₂
          | cons b bs =>
            cases bs with
            | cons _ _ => simp at hs₂len
            | nil =>
              have hs₁u : s₁ = u := by
                have hlen : s₁.length = u.length := by
                  have := congrArg List.length heq; simp at this; omega
                have htake := congrArg (List.take u.length) heq
                rw [List.take_left, List.take_append_of_le_length (by omega),
                    List.take_of_length_le (by omega)] at htake
                exact htake.symm
              rw [hs₁u] at hsuf
              -- `u <:+ w m ++ w m`, and `w m = q ++ [true] ++ replicate m false`
              rcases w_end_true_rep m with ⟨q, hq⟩
              have hv : ([true] ++ List.replicate m false ++ w m) <:+ w m ++ w m := by
                refine ⟨q, ?_⟩
                conv_rhs => lhs; rw [hq]
                simp [List.append_assoc]
              rcases suffix_or_suffix_of_suffix hsuf hv with hle | hge
              · -- `u <:+ [true] ++ replicate m false ++ w m`
                by_cases heqlen : u.length = ([true] ++ List.replicate m false ++ w m).length
                · right
                  rcases hle with ⟨d, hd⟩
                  have hdlen : d.length = 0 := by
                    have := congrArg List.length hd
                    simp only [List.length_append] at this heqlen
                    omega
                  rw [List.eq_nil_of_length_eq_zero hdlen, List.nil_append] at hd
                  rw [hd]
                · left
                  have hlt : u.length ≤ (List.replicate m false ++ w m).length := by
                    have := hle.length_le; simp at this heqlen ⊢; omega
                  have hle' : u <:+ [true] ++ (List.replicate m false ++ w m) := by
                    simpa [List.append_assoc] using hle
                  exact suffix_of_suffix_append_of_le hle' hlt
              · exact Or.inr hge
      · -- Now `t + 1 ≤ m`!
        have htm : t + 1 ≤ m := by omega
        rw [w_succ] at h
        rcases infix_append_cases h with h1 | h2 | ⟨s₁, s₂, hs₁, hs₂, heq, hsuf_outer, hpre⟩
        · rcases infix_append_cases h1 with ha | hb | ⟨s₁, s₂, hs₁, hs₂, heq, _, hpre⟩
          · exact ih t p ha
          · exact ih t p hb
          · -- Crossing `w m | w m`: `s₁ ++ s₂ = u ++ [false] = p ++ [true] ++ replicate (t+1) false`.
            -- First show `s₂.length ≥ t + 2`!
            have hs₂_ge : t + 2 ≤ s₂.length := by
              by_contra hlt
              push_neg at hlt
              rcases w_head_true_true (by omega : 1 ≤ m) with ⟨r, hr⟩
              rcases hpre with ⟨q, hq⟩
              rw [hr] at hq
              -- `s₂` is a nonempty prefix of `true :: true :: r` of length ≤ `t + 1`,
              -- AND `s₂` is a suffix of `p ++ [true] ++ replicate (t+1) false` of length ≤ `t+1`,
              -- so `s₂ <:+ replicate (t+1) false`, contradicting `s₂` starting with `true`!
              have hs₂_suf : s₂ <:+ List.replicate (t + 1) false := by
                have h1 : s₂ <:+ (p ++ [true]) ++ List.replicate (t + 1) false := by
                  refine ⟨s₁, ?_⟩
                  rw [← heq, huf, List.append_assoc]
                exact suffix_of_suffix_append_of_le h1 (by simp; omega)
              cases s₂ with
              | nil => exact hs₂ rfl
              | cons b bs =>
                have hb : b = true := by injection hq
                rcases hs₂_suf with ⟨d, hd⟩
                have hmem : b ∈ List.replicate (t + 1) false := by rw [← hd]; simp
                rw [List.mem_replicate] at hmem
                rw [hb] at hmem
                exact Bool.noConfusion hmem.2
            -- Write `s₂ = p₂ ++ [true] ++ replicate (t+1) false`!
            have hs₂_form : ∃ p₂, s₂ = p₂ ++ [true] ++ List.replicate t false ++ [false] := by
              have hsuf2 : [true] ++ List.replicate (t + 1) false <:+ s₂ := by
                have h1 : [true] ++ List.replicate (t + 1) false <:+ s₁ ++ s₂ := by
                  rw [← heq, huf]; exact ⟨p, by simp [List.append_assoc]⟩
                exact suffix_of_suffix_append_of_le h1 (by simp; omega)
              rcases hsuf2 with ⟨p₂, hp₂⟩
              refine ⟨p₂, ?_⟩
              rw [← hp₂, List.replicate_succ']
              simp [List.append_assoc]
            rcases hs₂_form with ⟨p₂, hp₂⟩
            -- Apply IH to `s₂ <:+: w m`!
            have ih2 := ih t p₂ (hp₂ ▸ hpre.isInfix)
            have hu₂_suf : p₂ ++ [true] ++ List.replicate t false <:+ u := by
              refine ⟨s₁, ?_⟩
              have h1 : s₁ ++ (p₂ ++ [true] ++ List.replicate t false) ++ [false] = u ++ [false] := by
                rw [List.append_assoc, ← hp₂, ← heq]
              exact List.append_cancel_right h1
            rcases ih2 with hle | hge
            · -- Show this branch is impossible because `s₂ <+: w m`, `w (t+1) <+: w m`,
              -- so `s₂.length ≥ (w (t+1)).length`, contradicting `u₂.length ≤ t + (w t).length`!
              exfalso
              have hwt1 : w (t + 1) <+: w m := w_prefix_mono htm
              have hs₂_lt : s₂.length < (w (t + 1)).length := by
                have h1 := hle.length_le
                have h2 : s₂.length = (p₂ ++ [true] ++ List.replicate t false).length + 1 := by
                  rw [hp₂, List.length_append, List.length_singleton]
                have h3 : (w (t + 1)).length = 2 * (w t).length + 1 := by
                  rw [w_succ]; simp; omega
                have h4 := len_w_ge t
                simp only [List.length_append, List.length_singleton, List.length_replicate] at h1 h2
                omega
              -- Since both `s₂` and `w (t+1)` are prefixes of `w m` and `s₂.length < (w (t+1)).length`,
              -- `s₂` is a prefix of `w t ++ w t`!
              have hs₂_pre_wt1 : s₂ <+: w (t + 1) := by
                rcases hpre with ⟨r₁, hr₁⟩
                rcases hwt1 with ⟨r₂, hr₂⟩
                have ht1 := congrArg (List.take (w (t + 1)).length) (hr₁.trans hr₂.symm)
                rw [List.take_left, List.take_append, List.take_of_length_le (by omega)] at ht1
                exact ⟨r₁.take ((w (t + 1)).length - s₂.length), ht1⟩
              rw [w_succ] at hs₂_pre_wt1
              have hs₂_pre_ww : s₂ <+: w t ++ w t :=
                prefix_of_prefix_append_of_le hs₂_pre_wt1 (by
                  rw [w_succ] at hs₂_lt; simp at hs₂_lt ⊢; omega)
              -- Then `replicate (t + 1) false <:+: s₂ <:+: w t ++ w t`, impossible!
              have hrep : List.replicate (t + 1) false <:+: w t ++ w t := by
                have hsub : List.replicate (t + 1) false <:+: s₂ := by
                  rw [hp₂, List.append_assoc, show List.replicate t false ++ [false] = List.replicate (t + 1) false by
                    rw [List.replicate_succ']]
                  exact ⟨p₂ ++ [true], [], by simp [List.append_assoc]⟩
                exact hsub.trans hs₂_pre_ww.isInfix
              rcases infix_append_cases hrep with ha | hb | ⟨x₁, x₂, _, hx₂, hxeq, _, hxpre⟩
              · exact no_rep_false_succ_in_w t ha
              · exact no_rep_false_succ_in_w t hb
              · rcases w_head_true t with ⟨r, hr⟩
                rcases hxpre with ⟨q, hq⟩
                rw [hr] at hq
                cases x₂ with
                | nil => exact hx₂ rfl
                | cons b bs =>
                  have hb : b = true := by injection hq
                  have hmem : b ∈ List.replicate (t + 1) false := by rw [hxeq]; simp
                  rw [List.mem_replicate] at hmem
                  rw [hb] at hmem
                  exact Bool.noConfusion hmem.2
            · exact Or.inr (hge.trans hu₂_suf)
        · exfalso; have := h2.length_le; simp [u] at this; omega
        · -- Crossing `(w m ++ w m) | [false]`: then `u ++ [false]` ends at the end of `w (m + 1)`.
          -- Impossible since `w (m + 1)` ends with `replicate (m + 1) false` and `m + 1 ≥ t + 2`!
          exfalso
          have hs₂len : s₂.length ≤ 1 := by have := hpre.length_le; simpa using this
          cases s₂ with
          | nil => exact hs₂ rfl
          | cons b bs =>
            cases bs with
            | cons _ _ => simp at hs₂len
            | nil =>
              have hs₁u : s₁ = u := by
                have hlen : s₁.length = u.length := by
                  have := congrArg List.length heq; simp at this; omega
                have htake := congrArg (List.take u.length) heq
                rw [List.take_left, List.take_append_of_le_length (by omega),
                    List.take_of_length_le (by omega)] at htake
                exact htake.symm
              -- `u <:+ w m ++ w m`, and `w m` ends with `replicate m false` (and `m ≥ t + 1`)!
              rcases w_end_true_rep m with ⟨q, hq⟩
              have hwm_end : ∃ l, w m ++ w m = l ++ List.replicate (t + 1) false := by
                refine ⟨w m ++ q ++ [true] ++ List.replicate (m - (t + 1)) false, ?_⟩
                conv_lhs => rhs; rw [hq]
                rw [show List.replicate m false =
                    List.replicate (m - (t + 1)) false ++ List.replicate (t + 1) false by
                  rw [← List.replicate_add, show m - (t + 1) + (t + 1) = m by omega]]
                simp [List.append_assoc]
              rcases hwm_end with ⟨l, hl⟩
              rw [hs₁u, hl] at hsuf_outer
              exact not_end_true_rep_suffix_rep_succ hsuf_outer

/-- Helper: `p ++ [true] ++ replicate t false ++ [true]` cannot occur in `w m` for `m ≤ t`. -/
private lemma no_true_rep_true_in_w_le :
    ∀ m t (p : List Bool), m ≤ t →
      ¬ (p ++ [true] ++ List.replicate t false ++ [true] <:+: w m) := by
  intro m
  induction m with
  | zero =>
    intro t p _ h
    have := h.length_le; simp [w_zero] at this; omega
  | succ m ih =>
    intro t p hmt h
    by_cases hlt : m + 1 < t
    · have hrep : List.replicate (m + 2) false <:+: w (m + 1) := by
        have h1 : List.replicate (m + 2) false <:+: List.replicate t false := by
          refine ⟨[], List.replicate (t - (m + 2)) false, ?_⟩
          rw [List.nil_append, ← List.replicate_add, show m + 2 + (t - (m + 2)) = t by omega]
        have h2 : List.replicate t false <:+: p ++ [true] ++ List.replicate t false ++ [true] :=
          ⟨p ++ [true], [true], by simp [List.append_assoc]⟩
        exact h1.trans (h2.trans h)
      exact no_rep_false_succ_in_w (m + 1) hrep
    · -- `t = m + 1`!
      have hteq : t = m + 1 := by omega
      subst hteq
      rw [w_succ] at h
      rcases infix_append_cases h with h1 | h2 | ⟨s₁, s₂, _, hs₂, heq, _, hpre⟩
      · -- Inside `w m ++ w m`: `replicate (m + 1) false` cannot occur in `w m ++ w m`!
        have hrep : List.replicate (m + 1) false <:+: w m ++ w m :=
          List.IsInfix.trans ⟨p ++ [true], [true], by simp [List.append_assoc]⟩ h1
        rcases infix_append_cases hrep with ha | hb | ⟨x₁, x₂, _, hx₂, hxeq, _, hxpre⟩
        · exact no_rep_false_succ_in_w m ha
        · exact no_rep_false_succ_in_w m hb
        · rcases w_head_true m with ⟨r, hr⟩
          rcases hxpre with ⟨q, hq⟩
          rw [hr] at hq
          cases x₂ with
          | nil => exact hx₂ rfl
          | cons b bs =>
            have hb : b = true := by injection hq
            have hmem : b ∈ List.replicate (m + 1) false := by rw [hxeq]; simp
            rw [List.mem_replicate] at hmem
            rw [hb] at hmem
            exact Bool.noConfusion hmem.2
      · have := h2.length_le; simp at this; omega
      · -- `s₂` is a nonempty prefix of `[false]`, so `s₂ = [false]`, contradicting `heq` ending in `true`!
        have hs₂len : s₂.length ≤ 1 := by have := hpre.length_le; simpa using this
        cases s₂ with
        | nil => exact hs₂ rfl
        | cons b bs =>
          cases bs with
          | cons _ _ => simp at hs₂len
          | nil =>
            rcases hpre with ⟨q, hq⟩
            have hb : b = false := by injection hq
            subst hb
            have hlast := congrArg List.getLast? heq
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
            simp at hlast

/-- Lemma B: Every occurrence of `u ++ [true]` (where `u = p ++ [true] ++ replicate t false`) in `w m`
has either `u <:+ replicate t false ++ w t` or `[false] ++ replicate t false ++ w t <:+ u`. -/
private lemma true_ext_ctx :
    ∀ m t (p : List Bool),
      p ++ [true] ++ List.replicate t false ++ [true] <:+: w m →
      (p ++ [true] ++ List.replicate t false) <:+ List.replicate t false ++ w t ∨
      ([false] ++ List.replicate t false ++ w t) <:+ (p ++ [true] ++ List.replicate t false) := by
  intro m
  induction m with
  | zero =>
    intro t p h
    have := h.length_le; simp [w_zero] at this; omega
  | succ m ih =>
    intro t p h
    set u := p ++ [true] ++ List.replicate t false
    by_cases hmt : m < t
    · exact absurd h (no_true_rep_true_in_w_le (m + 1) t p (by omega))
    · by_cases hmeq : m = t
      · subst hmeq
        -- `w (m + 1) = w m ++ w m ++ [false]`.
        -- `u ++ [true]` ends with `true`, so it must sit inside `w m ++ w m`.
        rw [w_succ] at h
        rcases infix_append_cases h with h1 | h2 | ⟨_, s₂, _, hs₂, heq, _, hpre⟩
        · rcases infix_append_cases h1 with ha | hb | ⟨s₁, s₂, hs₁, hs₂, heq, hsuf, hpre⟩
          · exact absurd ha (no_true_rep_true_in_w_le m m p le_rfl)
          · exact absurd hb (no_true_rep_true_in_w_le m m p le_rfl)
          · -- Crossing `w m | w m`:
            -- If `s₂.length ≥ 2`, then either `s₂.length ≤ m + 1` (impossible, starts with `true` vs `false`)
            -- or `s₂.length ≥ m + 2`, so `[true] ++ replicate m false ++ [true] <:+: s₂ <:+: w m`, impossible!
            by_cases hs₂1 : s₂.length = 1
            · -- `s₂ = [true]`, so `s₁ = u` and `u <:+ w m <:+ replicate m false ++ w m`!
              have hs₁u : s₁ = u := by
                have hlen : s₁.length = u.length := by
                  have := congrArg List.length heq; simp at this; omega
                have htake := congrArg (List.take u.length) heq
                rw [List.take_left, List.take_append_of_le_length (by omega),
                    List.take_of_length_le (by omega)] at htake
                exact htake.symm
              rw [hs₁u] at hsuf
              left
              exact hsuf.trans ⟨List.replicate m false, rfl⟩
            · exfalso
              have hs₂_ge2 : 2 ≤ s₂.length := by
                cases s₂ with
                | nil => exact absurd rfl hs₂
                | cons _ bs =>
                  cases bs with
                  | nil => simp at hs₂1
                  | cons _ _ => simp
              by_cases hs₂_le : s₂.length ≤ m + 1
              · -- `s₂ <:+ replicate m false ++ [true]` with `2 ≤ s₂.length ≤ m + 1`, so `s₂` starts with `false`!
                have hs₂_suf : s₂ <:+ List.replicate m false ++ [true] := by
                  have hsub : s₂ <:+ (p ++ [true]) ++ (List.replicate m false ++ [true]) := by
                    refine ⟨s₁, ?_⟩
                    rw [← heq]; simp [u, List.append_assoc]
                  exact suffix_of_suffix_append_of_le hsub (by simp; omega)
                rcases w_head_true m with ⟨r, hr⟩
                rcases hpre with ⟨q, hq⟩
                rw [hr] at hq
                cases s₂ with
                | nil => exact hs₂ rfl
                | cons b bs =>
                  have hb : b = true := by injection hq
                  rcases hs₂_suf with ⟨d, hd⟩
                  have hlen : d.length < m := by
                    have := congrArg List.length hd; simp at this hs₂_ge2; omega
                  have htake := congrArg (fun l => l[d.length]?) hd
                  rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at htake
                  rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at htake
                  simp [hlen, hb] at htake
              · -- `s₂.length ≥ m + 2`, so `[true] ++ replicate m false ++ [true] <:+ s₂ <:+: w m`!
                have hsuf2 : [true] ++ List.replicate m false ++ [true] <:+ s₂ := by
                  have hsub : [true] ++ List.replicate m false ++ [true] <:+ s₁ ++ s₂ := by
                    rw [← heq]; exact ⟨p, by simp [u, List.append_assoc]⟩
                  exact suffix_of_suffix_append_of_le hsub (by simp; omega)
                rcases hsuf2 with ⟨p₂, hp₂⟩
                have hseq : p₂ ++ [true] ++ List.replicate m false ++ [true] = s₂ := by
                  simpa [List.append_assoc] using hp₂
                exact no_true_rep_true_in_w_le m m p₂ le_rfl (hseq ▸ hpre.isInfix)
        · exfalso; have := h2.length_le; simp [u] at this; omega
        · exfalso
          have hs₂len : s₂.length ≤ 1 := by have := hpre.length_le; simpa using this
          cases s₂ with
          | nil => exact hs₂ rfl
          | cons b bs =>
            cases bs with
            | cons _ _ => simp at hs₂len
            | nil =>
              rcases hpre with ⟨q, hq⟩
              have hb : b = false := by injection hq
              have hlast := congrArg List.getLast? heq
              simp [hb] at hlast
      · -- Now `t + 1 ≤ m`!
        have htm : t + 1 ≤ m := by omega
        rw [w_succ] at h
        rcases infix_append_cases h with h1 | h2 | ⟨_, s₂, _, hs₂, heq, _, hpre⟩
        · rcases infix_append_cases h1 with ha | hb | ⟨s₁, s₂, hs₁, hs₂, heq, hsuf, hpre⟩
          · exact ih t p ha
          · exact ih t p hb
          · -- Crossing `w m | w m`:
            -- Case 1: `s₂.length = 1` → `s₁ = u <:+ w m`, impossible since `w m` ends with `replicate (t+1) false`!
            by_cases hs₂1 : s₂.length = 1
            · exfalso
              have hs₁u : s₁ = u := by
                have hlen : s₁.length = u.length := by
                  have := congrArg List.length heq; simp at this; omega
                have htake := congrArg (List.take u.length) heq
                rw [List.take_left, List.take_append_of_le_length (by omega),
                    List.take_of_length_le (by omega)] at htake
                exact htake.symm
              rw [hs₁u] at hsuf
              rcases w_end_true_rep m with ⟨q, hq⟩
              have hwm : w m = (q ++ [true] ++ List.replicate (m - (t + 1)) false) ++
                  List.replicate (t + 1) false := by
                rw [hq, show List.replicate m false =
                    List.replicate (m - (t + 1)) false ++ List.replicate (t + 1) false by
                  rw [← List.replicate_add, show m - (t + 1) + (t + 1) = m by omega]]
                simp [List.append_assoc]
              rw [hwm] at hsuf
              exact not_end_true_rep_suffix_rep_succ hsuf
            · -- `s₂.length ≥ 2`
              have hs₂_ge2 : 2 ≤ s₂.length := by
                cases s₂ with
                | nil => exact absurd rfl hs₂
                | cons _ bs =>
                  cases bs with
                  | nil => simp at hs₂1
                  | cons _ _ => simp
              by_cases hs₂_le : s₂.length ≤ t + 1
              · -- `s₂ <:+ replicate t false ++ [true]` with `2 ≤ s₂.length ≤ t + 1`: starts with `false`, contradiction!
                exfalso
                have hs₂_suf : s₂ <:+ List.replicate t false ++ [true] := by
                  have hsub : s₂ <:+ (p ++ [true]) ++ (List.replicate t false ++ [true]) := by
                    refine ⟨s₁, ?_⟩
                    rw [← heq]; simp [u, List.append_assoc]
                  exact suffix_of_suffix_append_of_le hsub (by simp; omega)
                rcases w_head_true m with ⟨r, hr⟩
                rcases hpre with ⟨q, hq⟩
                rw [hr] at hq
                cases s₂ with
                | nil => exact hs₂ rfl
                | cons b bs =>
                  have hb : b = true := by injection hq
                  rcases hs₂_suf with ⟨d, hd⟩
                  have hlen : d.length < t := by
                    have := congrArg List.length hd; simp at this hs₂_ge2; omega
                  have htake := congrArg (fun l => l[d.length]?) hd
                  rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at htake
                  rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at htake
                  simp [hlen, hb] at htake
              · -- `s₂.length ≥ t + 2`! So `s₂ = p₂ ++ [true] ++ replicate t false ++ [true]`.
                have hsuf2 : [true] ++ List.replicate t false ++ [true] <:+ s₂ := by
                  have hsub : [true] ++ List.replicate t false ++ [true] <:+ s₁ ++ s₂ := by
                    rw [← heq]; exact ⟨p, by simp [u, List.append_assoc]⟩
                  exact suffix_of_suffix_append_of_le hsub (by simp; omega)
                rcases hsuf2 with ⟨p₂, hp₂⟩
                have hs₂_eq : s₂ = p₂ ++ [true] ++ List.replicate t false ++ [true] := by
                  rw [← hp₂]; simp [List.append_assoc]
                have hu₂_eq : s₁ ++ (p₂ ++ [true] ++ List.replicate t false) = u := by
                  have h1 : s₁ ++ (p₂ ++ [true] ++ List.replicate t false) ++ [true] = u ++ [true] := by
                    rw [List.append_assoc, ← hs₂_eq, ← heq]
                  exact List.append_cancel_right h1
                -- Apply IH to `s₂ <:+: w m`!
                have ih2 := ih t p₂ (hs₂_eq ▸ hpre.isInfix)
                rcases ih2 with hle | hge
                · -- `u₂ <:+ replicate t false ++ w t`, AND `s₂ = u₂ ++ [true] <+: w m`!
                  set u₂ := p₂ ++ [true] ++ List.replicate t false
                  -- First show `u₂ = w t`!
                  -- 1) `u₂.length ≥ (w t).length` (otherwise `s₂.length ≤ (w t).length`, so `s₂ <+: w t`, impossible!)
                  have hu₂_ge : (w t).length ≤ u₂.length := by
                    by_contra hlt
                    push_neg at hlt
                    have hwt_pre : w t <+: w m := w_prefix_mono (by omega)
                    have hs₂_le_wt : s₂.length ≤ (w t).length := by
                      rw [hs₂_eq]
                      simp only [List.length_append, List.length_singleton, List.length_replicate] at hlt ⊢
                      omega
                    have hs₂_pre_wt : s₂ <+: w t := by
                      rcases hpre with ⟨r₁, hr₁⟩
                      rcases hwt_pre with ⟨r₂, hr₂⟩
                      have ht1 := congrArg (List.take (w t).length) (hr₁.trans hr₂.symm)
                      rw [List.take_left, List.take_append, List.take_of_length_le hs₂_le_wt] at ht1
                      exact ⟨r₁.take ((w t).length - s₂.length), ht1⟩
                    exact no_true_rep_true_in_w_le t t p₂ le_rfl (hs₂_eq ▸ hs₂_pre_wt.isInfix)
                  -- 2) `u₂.length ≤ (w t).length` (otherwise `u₂ <:+ replicate t false ++ w t` with `u₂.length > (w t).length`
                  -- starts with `false`, contradicting `s₂ = u₂ ++ [true] <+: w m` starting with `true`!)
                  have hu₂_le : u₂.length ≤ (w t).length := by
                    by_contra hgt
                    push_neg at hgt
                    rcases hle with ⟨d, hd⟩
                    have hdlen : d.length < t := by
                      have := congrArg List.length hd; simp at this; omega
                    rcases w_head_true m with ⟨r, hr⟩
                    rcases hpre with ⟨q, hq⟩
                    rw [hr, hs₂_eq] at hq
                    have hu₂_head : u₂[0]? = some true := by
                      have hq' : u₂ ++ [true] ++ q = true :: r := hq
                      cases h_u₂ : u₂ with
                      | nil => simp [u₂] at h_u₂
                      | cons b bs =>
                        rw [h_u₂] at hq'
                        simp only [List.cons_append] at hq'
                        have : b = true := by injection hq'
                        simp [this]
                    have htake := congrArg (fun l => l[d.length]?) hd
                    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, hu₂_head] at htake
                    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at htake
                    simp [hdlen] at htake
                  have hu₂_wt : u₂ = w t := by
                    have h1 := suffix_of_suffix_append_of_le hle hu₂_le
                    rcases h1 with ⟨d, hd⟩
                    have hd0 : d.length = 0 := by
                      have := congrArg List.length hd; simp at this; omega
                    rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
                    exact hd
                  -- Now `u = s₁ ++ w t` and `s₁ <:+ w m` where `w m` ends with `replicate (t + 1) false`!
                  rw [hu₂_wt] at hu₂_eq
                  have hs₁_rep : s₁ <:+ List.replicate t false ∨ List.replicate (t + 1) false <:+ s₁ := by
                    rcases w_end_true_rep m with ⟨q, hq⟩
                    have hwm : List.replicate (t + 1) false <:+ w m := by
                      refine ⟨q ++ [true] ++ List.replicate (m - (t + 1)) false, ?_⟩
                      rw [hq, show List.replicate m false =
                          List.replicate (m - (t + 1)) false ++ List.replicate (t + 1) false by
                        rw [← List.replicate_add, show m - (t + 1) + (t + 1) = m by omega]]
                      simp [List.append_assoc]
                    rcases suffix_or_suffix_of_suffix hsuf hwm with hle' | hge'
                    · by_cases hs₁_eq : s₁.length = t + 1
                      · right
                        rcases hle' with ⟨d, hd⟩
                        have hd0 : d.length = 0 := by
                          have := congrArg List.length hd; simp at this; omega
                        rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
                        rw [hd]
                      · left
                        have hlt' : s₁.length ≤ t := by
                          have := hle'.length_le; simp at this; omega
                        have hle'' : s₁ <:+ [false] ++ List.replicate t false := by
                          simpa [List.replicate_succ] using hle'
                        exact suffix_of_suffix_append_of_le hle'' (by simp; omega)
                    · exact Or.inr hge'
                  rcases hs₁_rep with hs₁_le | hs₁_ge
                  · left
                    rcases hs₁_le with ⟨d, hd⟩
                    refine ⟨d, ?_⟩
                    rw [← hu₂_eq, ← List.append_assoc, hd]
                  · right
                    rcases hs₁_ge with ⟨d, hd⟩
                    refine ⟨d, ?_⟩
                    rw [← hu₂_eq, ← hd, List.replicate_succ]
                    simp [List.append_assoc]
                · right
                  exact hge.trans ⟨s₁, hu₂_eq⟩
        · exfalso; have := h2.length_le; simp [u] at this; omega
        · exfalso
          have hs₂len : s₂.length ≤ 1 := by have := hpre.length_le; simpa using this
          cases s₂ with
          | nil => exact hs₂ rfl
          | cons b bs =>
            cases bs with
            | cons _ _ => simp at hs₂len
            | nil =>
              rcases hpre with ⟨q, hq⟩
              have hb : b = false := by injection hq
              have hlast := congrArg List.getLast? heq
              simp [hb] at hlast



/-! ### Exact right-special factor characterization -/

private def IsFac (u : List Bool) : Prop := ∃ m : ℕ, u <:+: w m
private def IsRS (u : List Bool) : Prop := IsFac (u ++ [true]) ∧ IsFac (u ++ [false])

private def rsWord (k t : ℕ) : List Bool :=
  (List.replicate t false ++ w t).drop (2 ^ (t + 1) + t - 1 - k)

private lemma rsWord_len {k t : ℕ} (hk : k ≤ 2 ^ (t + 1) + t - 1) :
    (rsWord k t).length = k := by
  unfold rsWord
  rw [List.length_drop, List.length_append, List.length_replicate, w_length]
  have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
  omega

private lemma rsWord_suffix {k t : ℕ} :
    rsWord k t <:+ List.replicate t false ++ w t :=
  List.drop_suffix _ _

private lemma rsWord_isRS {k t : ℕ} : IsRS (rsWord k t) := by
  constructor
  · -- `rsWord k t ++ [true] <:+: w (t + 2)`
    refine ⟨t + 2, ?_⟩
    have hsuf : rsWord k t ++ [true] <:+ List.replicate t false ++ w t ++ [true] := by
      rcases rsWord_suffix (k := k) (t := t) with ⟨d, hd⟩
      exact ⟨d, by rw [← List.append_assoc, hd]⟩
    have hinf : List.replicate t false ++ w t ++ [true] <:+: w (t + 2) := by
      rcases w_end_true_rep (t + 1) with ⟨q, hq⟩
      rcases w_head_true t with ⟨r, hr⟩
      have hpre1 : List.replicate t false <:+ w (t + 1) := by
        refine ⟨q ++ [true] ++ [false], ?_⟩
        rw [hq, List.replicate_succ]
        simp [List.append_assoc]
      rcases hpre1 with ⟨a, ha⟩
      refine ⟨a, r ++ [false, false], ?_⟩
      rw [w_succ (t + 1)]
      conv_rhs => lhs; lhs; rw [← ha]
      conv_rhs => lhs; rhs; rw [w_succ t]; lhs; rhs; rw [hr]
      simp [List.append_assoc]
    exact hsuf.isInfix.trans hinf
  · -- `rsWord k t ++ [false] <:+: w (t + 1)`
    refine ⟨t + 1, ?_⟩
    have hsuf : rsWord k t ++ [false] <:+ List.replicate t false ++ w t ++ [false] := by
      rcases rsWord_suffix (k := k) (t := t) with ⟨d, hd⟩
      exact ⟨d, by rw [← List.append_assoc, hd]⟩
    have hinf : List.replicate t false ++ w t ++ [false] <:+: w (t + 1) := by
      rw [w_succ t]
      rcases w_suffix_rep t with ⟨a, ha⟩
      refine ⟨a, [], ?_⟩
      rw [List.append_nil, ← List.append_assoc, ← List.append_assoc, ha]
    exact hsuf.isInfix.trans hinf

/-- Trailing `false` count of a list of `Bool`. -/
private def trailingFalse (l : List Bool) : ℕ :=
  (l.reverse.takeWhile (fun b => !b)).length

private lemma trailingFalse_replicate (n : ℕ) :
    trailingFalse (List.replicate n false) = n := by
  unfold trailingFalse
  simp [List.reverse_replicate, List.takeWhile_replicate]

private lemma trailingFalse_append_true_rep (p : List Bool) (t : ℕ) :
    trailingFalse (p ++ [true] ++ List.replicate t false) = t := by
  unfold trailingFalse
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.reverse_replicate, List.append_assoc]
  rw [List.takeWhile_append_of_pos (by intro b hb; rw [List.mem_replicate] at hb; simp [hb.2])]
  simp

private lemma rsWord_trailingFalse {k t : ℕ} (htk : t ≤ k) (hk : k ≤ 2 ^ (t + 1) + t - 1) :
    trailingFalse (rsWord k t) = t := by
  by_cases heq : t = k
  · subst heq
    have hrep : rsWord t t = List.replicate t false := by
      have hsuf1 : rsWord t t <:+ List.replicate t false ++ w t := rsWord_suffix
      have hsuf2 : List.replicate t false <:+ List.replicate t false ++ w t :=
        (w_suffix_rep t).trans ⟨List.replicate t false, rfl⟩
      rcases suffix_or_suffix_of_suffix hsuf1 hsuf2 with h1 | h2
      · rcases h1 with ⟨d, hd⟩
        have hd0 : d.length = 0 := by
          have := congrArg List.length hd
          rw [List.length_append, List.length_replicate, rsWord_len hk] at this
          omega
        rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
        exact hd
      · rcases h2 with ⟨d, hd⟩
        have hd0 : d.length = 0 := by
          have := congrArg List.length hd
          rw [List.length_append, List.length_replicate, rsWord_len hk] at this
          omega
        rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
        exact hd.symm
    rw [hrep, trailingFalse_replicate]
  · -- `t < k`: `rsWord k t` has `[true] ++ replicate t false` as a suffix!
    have hsuf1 : rsWord k t <:+ List.replicate t false ++ w t := rsWord_suffix
    rcases w_end_true_rep t with ⟨q, hq⟩
    have hsuf2 : [true] ++ List.replicate t false <:+ List.replicate t false ++ w t := by
      refine ⟨List.replicate t false ++ q, ?_⟩
      rw [hq]; simp [List.append_assoc]
    rcases suffix_or_suffix_of_suffix hsuf1 hsuf2 with h1 | h2
    · rcases h1 with ⟨d, hd⟩
      have hd0 : d.length = 0 := by
        have := congrArg List.length hd
        rw [List.length_append, rsWord_len hk] at this
        simp only [List.length_append, List.length_singleton, List.length_replicate] at this
        omega
      rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
      rw [hd]
      simpa using trailingFalse_append_true_rep [] t
    · rcases h2 with ⟨p, hp⟩
      rw [← hp, ← List.append_assoc]
      exact trailingFalse_append_true_rep p t

/-- Decomposition of any list into either all `false` or `p ++ [true] ++ replicate t false`. -/
private lemma list_bool_split_trailing (u : List Bool) :
    u = List.replicate u.length false ∨
      ∃ p t, u = p ++ [true] ++ List.replicate t false := by
  induction u using List.reverseRecOn with
  | nil => left; rfl
  | append_singleton l b ih =>
    cases b with
    | true =>
      right
      exact ⟨l, 0, by simp⟩
    | false =>
      rcases ih with hl | ⟨p, t, hp⟩
      · left
        rw [List.length_append, List.length_singleton, List.replicate_succ']
        congr 1
      · right
        exact ⟨p, t + 1, by rw [hp, List.replicate_succ']; simp [List.append_assoc]⟩

private lemma isRS_iff_exists_rsWord {k : ℕ} {u : List Bool} (hlen : u.length = k) :
    IsRS u ↔ ∃ t ≤ k, k ≤ 2 ^ (t + 1) + t - 1 ∧ u = rsWord k t := by
  constructor
  · rintro ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩⟩
    rcases list_bool_split_trailing u with hall | ⟨p, t, rfl⟩
    · refine ⟨k, le_rfl, ?_, ?_⟩
      · have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        omega
      · rw [hall, hlen]
        have hsuf1 : rsWord k k <:+ List.replicate k false ++ w k := rsWord_suffix
        have hsuf2 : List.replicate k false <:+ List.replicate k false ++ w k :=
          (w_suffix_rep k).trans ⟨List.replicate k false, rfl⟩
        have hlen1 : (rsWord k k).length = k := rsWord_len (by
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide); omega)
        rcases suffix_or_suffix_of_suffix hsuf1 hsuf2 with ha | hb
        · rcases ha with ⟨d, hd⟩
          have hd0 : d.length = 0 := by
            have := congrArg List.length hd
            rw [List.length_append, hlen1, List.length_replicate] at this; omega
          rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
          exact hd.symm
        · rcases hb with ⟨d, hd⟩
          have hd0 : d.length = 0 := by
            have := congrArg List.length hd
            rw [List.length_append, hlen1, List.length_replicate] at this; omega
          rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
          exact hd
    · have htk : t ≤ k := by simp at hlen; omega
      have hA := false_ext_ctx m₂ t p h₂
      have hB := true_ext_ctx m₁ t p h₁
      have hsuf : p ++ [true] ++ List.replicate t false <:+ List.replicate t false ++ w t := by
        rcases hA with hA1 | hA2
        · exact hA1
        · rcases hB with hB1 | hB2
          · exact hB1
          · exfalso
            rcases suffix_or_suffix_of_suffix hA2 hB2 with h1 | h2
            · rcases h1 with ⟨d, hd⟩
              have hd0 : d.length = 0 := by
                have := congrArg List.length hd
                simp only [List.length_append, List.length_singleton, List.length_replicate] at this; omega
              rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
              simp at hd
            · rcases h2 with ⟨d, hd⟩
              have hd0 : d.length = 0 := by
                have := congrArg List.length hd
                simp only [List.length_append, List.length_singleton, List.length_replicate] at this; omega
              rw [List.eq_nil_of_length_eq_zero hd0, List.nil_append] at hd
              simp at hd
      have hk : k ≤ 2 ^ (t + 1) + t - 1 := by
        have := hsuf.length_le
        rw [hlen, List.length_append, List.length_replicate, w_length] at this
        have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
        omega
      refine ⟨t, htk, hk, ?_⟩
      rcases hsuf with ⟨d, hd⟩
      have hdlen : d.length = 2 ^ (t + 1) + t - 1 - k := by
        have := congrArg List.length hd
        rw [List.length_append, hlen, List.length_append, List.length_replicate, w_length] at this
        have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
        omega
      unfold rsWord
      rw [← hdlen, ← hd, List.drop_left]
  · rintro ⟨t, _, _, rfl⟩
    exact rsWord_isRS

/-- Every factor of `w` has at least one right extension (`u ++ [true]` or `u ++ [false]`). -/
private lemma isFac_has_right_ext {u : List Bool} (h : IsFac u) :
    IsFac (u ++ [true]) ∨ IsFac (u ++ [false]) := by
  rcases h with ⟨m, l, r, hlr⟩
  cases r with
  | nil =>
    right
    refine ⟨m + 1, w m ++ l, [], ?_⟩
    rw [List.append_nil] at hlr
    rw [w_succ, List.append_nil, ← hlr]
    simp [List.append_assoc]
  | cons b bs =>
    cases b with
    | true =>
      left
      exact ⟨m, l, bs, by rw [← hlr]; simp [List.append_assoc]⟩
    | false =>
      right
      exact ⟨m, l, bs, by rw [← hlr]; simp [List.append_assoc]⟩

private lemma isFac_init_of_append {u : List Bool} {b : Bool} (h : IsFac (u ++ [b])) :
    IsFac u := by
  rcases h with ⟨m, l, r, hlr⟩
  exact ⟨m, l, b :: r, by rw [← hlr]; simp [List.append_assoc]⟩

private lemma set_list_bool_len_eq_range (k : ℕ) :
    {u : List Bool | u.length = k} = Set.range (List.ofFn : (Fin k → Bool) → List Bool) := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · intro hu
    refine ⟨fun i => u[i.val]'(by rw [hu]; exact i.isLt), ?_⟩
    apply List.ext_getElem (by simp [hu])
    intro i h1 h2; simp
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn

private lemma finite_list_bool_len (k : ℕ) :
    ({u : List Bool | u.length = k}).Finite := by
  rw [set_list_bool_len_eq_range]
  exact Set.finite_range _

private lemma finite_facs (k : ℕ) :
    {u : List Bool | u.length = k ∧ IsFac u}.Finite :=
  (finite_list_bool_len k).subset (fun _ hu => hu.1)

private lemma A006697_zero : A006697 0 = 1 := by
  have hset : {u : List Bool | u.length = 0 ∧ ∃ m : ℕ, u <:+: σ^[m] [true]} = {[]} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, 0, List.nil_infix⟩
  unfold A006697
  rw [hset, Set.ncard_singleton]

private lemma A006697_succ (k : ℕ) :
    A006697 (k + 1) = A006697 k +
      ((Finset.range (k + 1)).filter (fun t => k + 1 ≤ 2 ^ (t + 1) + t)).card := by
  set S0 : Set (List Bool) := {u | u.length = k ∧ IsFac u}
  set S1 : Set (List Bool) := {v | v.length = k + 1 ∧ IsFac v}
  set ST : Set (List Bool) := {u | u.length = k ∧ IsFac (u ++ [true])}
  set SF : Set (List Bool) := {u | u.length = k ∧ IsFac (u ++ [false])}
  have hfin0 : S0.Finite := finite_facs k
  have hfinT : ST.Finite := hfin0.subset (fun u hu => ⟨hu.1, isFac_init_of_append hu.2⟩)
  have hfinF : SF.Finite := hfin0.subset (fun u hu => ⟨hu.1, isFac_init_of_append hu.2⟩)
  have hS1_eq : S1 = (fun u => u ++ [true]) '' ST ∪ (fun u => u ++ [false]) '' SF := by
    ext v
    simp only [S1, ST, SF, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hvlen, hvfac⟩
      cases v using List.reverseRecOn with
      | nil => simp at hvlen
      | append_singleton u b =>
        simp at hvlen
        cases b with
        | true => exact Or.inl ⟨u, ⟨hvlen, hvfac⟩, rfl⟩
        | false => exact Or.inr ⟨u, ⟨hvlen, hvfac⟩, rfl⟩
    · rintro (⟨u, ⟨hu, hf⟩, rfl⟩ | ⟨u, ⟨hu, hf⟩, rfl⟩)
      · exact ⟨by simp [hu], hf⟩
      · exact ⟨by simp [hu], hf⟩
  have hdisj : Disjoint ((fun u => u ++ [true]) '' ST) ((fun u => u ++ [false]) '' SF) := by
    rw [Set.disjoint_left]
    rintro v ⟨u₁, _, rfl⟩ ⟨u₂, _, heq⟩
    have := congrArg List.getLast? heq
    simp at this
  have hS1_card : S1.ncard = ST.ncard + SF.ncard := by
    rw [hS1_eq, Set.ncard_union_eq hdisj (hfinT.image _) (hfinF.image _),
        Set.ncard_image_of_injective _ (fun _ _ h => List.append_cancel_right h),
        Set.ncard_image_of_injective _ (fun _ _ h => List.append_cancel_right h)]
  have hS0_eq : S0 = ST ∪ SF := by
    ext u
    simp only [S0, ST, SF, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hu, hf⟩
      rcases isFac_has_right_ext hf with ht | hf'
      · exact Or.inl ⟨hu, ht⟩
      · exact Or.inr ⟨hu, hf'⟩
    · rintro (⟨hu, ht⟩ | ⟨hu, hf'⟩)
      · exact ⟨hu, isFac_init_of_append ht⟩
      · exact ⟨hu, isFac_init_of_append hf'⟩
  have hinc : (ST ∪ SF).ncard + (ST ∩ SF).ncard = ST.ncard + SF.ncard :=
    Set.ncard_union_add_ncard_inter ST SF hfinT hfinF
  have hRS_card : (ST ∩ SF).ncard =
      ((Finset.range (k + 1)).filter (fun t => k + 1 ≤ 2 ^ (t + 1) + t)).card := by
    set Tfin : Finset ℕ := (Finset.range (k + 1)).filter (fun t => k + 1 ≤ 2 ^ (t + 1) + t)
    have himg : ST ∩ SF = (rsWord k) '' (Tfin : Set ℕ) := by
      ext u
      simp only [ST, SF, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe,
          Tfin, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hu, ht⟩, ⟨_, hf⟩⟩
        have hrs := (isRS_iff_exists_rsWord hu).mp ⟨ht, hf⟩
        rcases hrs with ⟨t, htk, hkle, rfl⟩
        have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
        exact ⟨t, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨t, ⟨htk, hkle⟩, rfl⟩
        have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
        have hlen := rsWord_len (k := k) (t := t) (by omega)
        have hrs := rsWord_isRS (k := k) (t := t)
        exact ⟨⟨hlen, hrs.1⟩, ⟨hlen, hrs.2⟩⟩
    rw [himg, Set.ncard_image_of_injOn]
    · exact Set.ncard_coe_finset Tfin
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Tfin, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
      have h1 : 1 ≤ 2 ^ (t₁ + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (t₂ + 1) := Nat.one_le_pow _ _ (by decide)
      have ht1 := rsWord_trailingFalse (k := k) (t := t₁) (by omega) (by omega)
      have ht2 := rsWord_trailingFalse (k := k) (t := t₂) (by omega) (by omega)
      rw [heq] at ht1
      omega
  change S1.ncard = S0.ncard + _
  rw [hS1_card, hS0_eq, ← hinc, hRS_card]

private lemma A006697_eq_F_add_one (k : ℕ) : A006697 k = F k + 1 := by
  induction k with
  | zero => rw [A006697_zero, F_zero]
  | succ k ih => rw [A006697_succ, F_succ, ih]; omega

/-! ## Part 2: `A094913 k = F k` -/

/-! ### Upper bound: `distinctInfixes w ≤ F w.length` -/

private lemma card_list_bool_len (j : ℕ) :
    ({u : List Bool | u.length = j}).ncard = 2 ^ j := by
  rw [set_list_bool_len_eq_range, ← Set.image_univ,
      Set.ncard_image_of_injective _ List.ofFn_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]

private lemma infixes_of_len_finite (w : List Bool) (j : ℕ) :
    ({u : List Bool | u.length = j ∧ u <:+: w}).Finite :=
  (finite_list_bool_len j).subset (fun _ h => h.1)

private lemma infixes_of_len_le_pow (w : List Bool) (j : ℕ) :
    ({u : List Bool | u.length = j ∧ u <:+: w}).ncard ≤ 2 ^ j := by
  rw [← card_list_bool_len j]
  exact Set.ncard_le_ncard (fun _ h => h.1) (finite_list_bool_len j)

private lemma infixes_of_len_subset_windows (w : List Bool) (j : ℕ) (hj : j ≤ w.length) :
    {u : List Bool | u.length = j ∧ u <:+: w} =
      (fun i : ℕ => (w.drop i).take j) '' (Finset.range (w.length + 1 - j) : Set ℕ) := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨hu, l, r, hlr⟩
    have hl : l.length < w.length + 1 - j := by
      have := congrArg List.length hlr; simp [hu] at this; omega
    refine ⟨l.length, hl, ?_⟩
    rw [← hlr, List.append_assoc, List.drop_left, List.take_left' hu]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨by simp; omega, w.take i, w.drop (i + j), ?_⟩
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private lemma infixes_of_len_le_sub (w : List Bool) (j : ℕ) (hj : j ≤ w.length) :
    ({u : List Bool | u.length = j ∧ u <:+: w}).ncard ≤ w.length + 1 - j := by
  rw [infixes_of_len_subset_windows w j hj]
  calc ((fun i : ℕ => (w.drop i).take j) '' (Finset.range (w.length + 1 - j) : Set ℕ)).ncard
      ≤ (Finset.range (w.length + 1 - j) : Set ℕ).ncard :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = w.length + 1 - j := by rw [Set.ncard_coe_finset, Finset.card_range]

private lemma distinctInfixes_eq_sum (w : List Bool) :
    distinctInfixes w =
      ∑ j ∈ Finset.Icc 1 w.length, ({u : List Bool | u.length = j ∧ u <:+: w}).ncard := by
  unfold distinctInfixes
  have hbi : {u : List Bool | u ≠ [] ∧ u <:+: w} =
      ⋃ j ∈ (Finset.Icc 1 w.length : Set ℕ), {u : List Bool | u.length = j ∧ u <:+: w} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hinf⟩
      have hpos : 1 ≤ u.length := by cases u with | nil => exact absurd rfl hne | cons _ _ => simp
      exact ⟨u.length, ⟨hpos, hinf.length_le⟩, rfl, hinf⟩
    · rintro ⟨j, ⟨hj1, _⟩, rfl, hinf⟩
      exact ⟨by intro h; simp [h] at hj1, hinf⟩
  rw [hbi]
  have hdisj : (Finset.Icc 1 w.length : Set ℕ).PairwiseDisjoint
      (fun j => {u : List Bool | u.length = j ∧ u <:+: w}) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro u ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  -- Prove by induction on the finset
  have hgen : ∀ (s : Finset ℕ) (f : ℕ → Set (List Bool)),
      (s : Set ℕ).PairwiseDisjoint f → (∀ j ∈ s, (f j).Finite) →
      (⋃ j ∈ (s : Set ℕ), f j).ncard = ∑ j ∈ s, (f j).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert a s ha ih =>
      intro f hd hf
      have hbi' : (⋃ j ∈ (insert a s : Finset ℕ), f j) = f a ∪ ⋃ j ∈ (s : Set ℕ), f j := by
        ext x; simp
      change (⋃ j ∈ (insert a s : Finset ℕ), f j).ncard = _
      rw [hbi', Finset.sum_insert ha]
      have hdisj_a : Disjoint (f a) (⋃ j ∈ (s : Set ℕ), f j) := by
        rw [Set.disjoint_iUnion₂_right]
        intro j hj
        exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h => ha (h ▸ hj))
      have hfin_a : (f a).Finite := hf a (Finset.mem_insert_self a s)
      have hfin_s : (⋃ j ∈ (s : Set ℕ), f j).Finite :=
        (Finset.finite_toSet s).biUnion (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      rw [Set.ncard_union_eq hdisj_a hfin_a hfin_s,
          ih f (hd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx))
            (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
  exact hgen (Finset.Icc 1 w.length) _ hdisj (fun j _ => infixes_of_len_finite w j)

private lemma distinctInfixes_le_F (w : List Bool) :
    distinctInfixes w ≤ F w.length := by
  rw [distinctInfixes_eq_sum, F]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ w.length := (Finset.mem_Icc.mp hj).2
  exact le_min (infixes_of_len_le_pow w j) (infixes_of_len_le_sub w j hle)

/-! ### Finite balanced digraphs: cycle extraction, Eulerian tour, and trail extension -/

section Digraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private def Balanced (src dst : E → V) (S : Finset E) : Prop :=
  ∀ v : V, (S.filter (fun e => dst e = v)).card = (S.filter (fun e => src e = v)).card

private def IsTrail (src dst : E → V) (L : List E) : Prop :=
  L.Nodup ∧ L.IsChain (fun e₁ e₂ => dst e₁ = src e₂)

private def IsClosedTrail (src dst : E → V) (L : List E) : Prop :=
  IsTrail src dst L ∧ ∃ h : L ≠ [], dst (L.getLast h) = src (L.head h)

private lemma trail_degree_balance (src dst : E → V) (L : List E) (hL : L ≠ [])
    (hch : L.IsChain (fun e₁ e₂ => dst e₁ = src e₂)) (v : V) :
    (L.filter (fun e => decide (dst e = v))).length + (if src (L.head hL) = v then 1 else 0) =
    (L.filter (fun e => decide (src e = v))).length + (if dst (L.getLast hL) = v then 1 else 0) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons e₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, List.filter_cons, List.filter_nil,
        List.length_nil]
      by_cases h1 : dst e₁ = v <;> by_cases h2 : src e₁ = v <;> simp [h1, h2]
    | cons e₂ rest' =>
      have hne : e₂ :: rest' ≠ [] := List.cons_ne_nil _ _
      have h12 : dst e₁ = src e₂ := List.isChain_cons_cons.mp hch |>.1
      have hch' : (e₂ :: rest').IsChain (fun a b => dst a = src b) := List.isChain_cons_cons.mp hch |>.2
      have hrec := ih hne hch'
      simp only [List.head_cons, List.getLast_cons hne, List.filter_cons] at hrec ⊢
      by_cases h1 : dst e₁ = v <;> by_cases h2 : src e₁ = v
      · simp [h1, h2, ← h12] at hrec ⊢; omega
      · simp [h1, h2, ← h12] at hrec ⊢; omega
      · simp [h1, h2, ← h12] at hrec ⊢; omega
      · simp [h1, h2, ← h12] at hrec ⊢; omega

private lemma closedTrail_balanced (src dst : E → V) (C : List E)
    (hC : IsClosedTrail src dst C) : Balanced src dst C.toFinset := by
  rcases hC with ⟨⟨hnodup, hch⟩, hne, hcl⟩
  intro v
  have hbal := trail_degree_balance src dst C hne hch v
  rw [hcl] at hbal
  have hlen : (C.filter (fun e => dst e = v)).length = (C.filter (fun e => src e = v)).length := by
    omega
  have hcard : ∀ (p : E → Bool), (C.toFinset.filter (fun e => p e)).card = (C.filter p).length := by
    intro p
    rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hnodup.filter p)]
  have h1 := hcard (fun e => decide (dst e = v))
  have h2 := hcard (fun e => decide (src e = v))
  simp only [decide_eq_true_eq] at h1 h2
  rw [h1, h2]
  exact hlen

private lemma balanced_sdiff (src dst : E → V) {S : Finset E} {C : List E}
    (hS : Balanced src dst S) (hC : IsClosedTrail src dst C) (hsub : C.toFinset ⊆ S) :
    Balanced src dst (S \ C.toFinset) := by
  have hCb := closedTrail_balanced src dst C hC
  intro v
  have hdisj : ∀ (p : E → Prop) [DecidablePred p],
      ((S \ C.toFinset).filter p).card + (C.toFinset.filter p).card = (S.filter p).card := by
    intro p _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
    congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨he, _⟩, hp⟩ | ⟨he, hp⟩)
      · exact ⟨he, hp⟩
      · exact ⟨hsub he, hp⟩
    · rintro ⟨he, hp⟩
      by_cases hmem : e ∈ C.toFinset
      · exact Or.inr ⟨hmem, hp⟩
      · exact Or.inl ⟨⟨he, hmem⟩, hp⟩
  have h1 := hdisj (fun e => dst e = v)
  have h2 := hdisj (fun e => src e = v)
  have h3 := hS v
  have h4 := hCb v
  omega

/-- Extract a closed trail starting with `e₀` inside any balanced edge set `S` containing `e₀`. -/
private lemma extract_closed_trail (src dst : E → V) (S : Finset E)
    (hS : Balanced src dst S) (e₀ : E) (he₀ : e₀ ∈ S) :
    ∃ C : List E, IsClosedTrail src dst C ∧ (∀ e ∈ C, e ∈ S) ∧ C.head? = some e₀ := by
  -- Strong induction on `n = S.card - P.length` starting from `P = [e₀]`
  suffices haux : ∀ n (P : List E), IsTrail src dst P → (∀ e ∈ P, e ∈ S) →
      P.head? = some e₀ → S.card - P.length ≤ n →
      ∃ C : List E, IsClosedTrail src dst C ∧ (∀ e ∈ C, e ∈ S) ∧ C.head? = some e₀ by
    exact haux S.card [e₀] ⟨List.nodup_singleton e₀, List.isChain_singleton e₀⟩
      (by simp [he₀]) rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro P ⟨hnodup, hch⟩ hsub hhead hle
    have hne : P ≠ [] := by intro h; simp [h] at hhead
    have hcard : P.toFinset.card = S.card := by
      have h1 : P.toFinset ⊆ S := fun e he => hsub e (List.mem_toFinset.mp he)
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hnodup] at h2 ⊢
      omega
    have hPeq : P.toFinset = S :=
      Finset.eq_of_subset_of_card_le (fun e he => hsub e (List.mem_toFinset.mp he)) (by omega)
    -- Since `P.toFinset = S`, `P` is balanced at every vertex, hence `dst P.getLast = src P.head`!
    have hcl : dst (P.getLast hne) = src (P.head hne) := by
      by_contra hneq
      have hbal := trail_degree_balance src dst P hne hch (dst (P.getLast hne))
      have h1 : src (P.head hne) ≠ dst (P.getLast hne) := Ne.symm hneq
      simp only [if_neg h1, ↓reduceIte] at hbal
      have hSbal := hS (dst (P.getLast hne))
      rw [← hPeq] at hSbal
      have hcard' : ∀ (p : E → Prop) [DecidablePred p],
          (P.toFinset.filter p).card = (P.filter (fun e => decide (p e))).length := by
        intro p _
        have hfeq : P.toFinset.filter p = (P.filter (fun e => decide (p e))).toFinset := by
          ext e; simp
        rw [hfeq, List.toFinset_card_of_nodup (hnodup.filter _)]
      have hc1 := hcard' (fun e => dst e = dst (P.getLast hne))
      have hc2 := hcard' (fun e => src e = dst (P.getLast hne))
      rw [hc1, hc2] at hSbal
      omega
    exact ⟨P, ⟨⟨hnodup, hch⟩, hne, hcl⟩, hsub, hhead⟩
  | succ n ih =>
    intro P ⟨hnodup, hch⟩ hsub hhead hle
    have hne : P ≠ [] := by intro h; simp [h] at hhead
    by_cases hcl : dst (P.getLast hne) = src (P.head hne)
    · exact ⟨P, ⟨⟨hnodup, hch⟩, hne, hcl⟩, hsub, hhead⟩
    · -- There is an unused edge in `S` leaving `u = dst (P.getLast hne)`!
      set u := dst (P.getLast hne)
      have hbal := trail_degree_balance src dst P hne hch u
      have hneq : src (P.head hne) ≠ u := Ne.symm hcl
      have hequ : dst (P.getLast hne) = u := rfl
      rw [if_neg hneq, if_pos hequ] at hbal
      have hcard' : ∀ (p : E → Prop) [DecidablePred p],
          (P.toFinset.filter p).card = (P.filter (fun e => decide (p e))).length := by
        intro p _
        have hfeq : P.toFinset.filter p = (P.filter (fun e => decide (p e))).toFinset := by
          ext e; simp
        rw [hfeq, List.toFinset_card_of_nodup (hnodup.filter _)]
      have hc1 := hcard' (fun e => dst e = u)
      have hc2 := hcard' (fun e => src e = u)
      have hsubF : P.toFinset ⊆ S := fun e he => hsub e (List.mem_toFinset.mp he)
      have hle_dst : (P.toFinset.filter (fun e => dst e = u)).card ≤
          (S.filter (fun e => dst e = u)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsubF)
      have hlt_src : (P.toFinset.filter (fun e => src e = u)).card <
          (S.filter (fun e => src e = u)).card := by
        rw [← hS u, hc2]; rw [hc1] at hle_dst; omega
      have hex : ∃ e' ∈ S, src e' = u ∧ e' ∉ P := by
        by_contra hall
        push_neg at hall
        have hsub' : S.filter (fun e => src e = u) ⊆ P.toFinset.filter (fun e => src e = u) := by
          intro e he
          simp only [Finset.mem_filter, List.mem_toFinset] at he ⊢
          exact ⟨hall e he.1 he.2, he.2⟩
        have := Finset.card_le_card hsub'
        omega
      rcases hex with ⟨e', he'S, he'src, he'nP⟩
      have hP'nodup : (P ++ [e']).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton e', fun a ha b hb => by
          simp at hb; subst hb; exact fun h => he'nP (h ▸ ha)⟩
      have hP'ch : (P ++ [e']).IsChain (fun a b => dst a = src b) := by
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton e', ?_⟩
        intro a ha b hb
        rw [List.getLast?_eq_some_getLast hne] at ha
        injection ha with ha; subst ha
        simp at hb; subst hb
        exact he'src.symm
      have hP'head : (P ++ [e']).head? = some e₀ := by
        cases P with
        | nil => exact absurd rfl hne
        | cons x xs => simpa using hhead
      have hP'sub : ∀ e ∈ P ++ [e'], e ∈ S := by
        intro e he; simp at he; rcases he with h | rfl; exact hsub e h; exact he'S
      have hP'le : S.card - (P ++ [e']).length ≤ n := by
        have hPlen : P.length < S.card := by
          have : P.toFinset ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsubF, fun h => by
            rw [← h] at he'S; exact he'nP (List.mem_toFinset.mp he'S)⟩
          have hlt := Finset.card_lt_card this
          rwa [List.toFinset_card_of_nodup hnodup] at hlt
        simp; omega
      exact ih (P ++ [e']) ⟨hP'nodup, hP'ch⟩ hP'sub hP'head hP'le

/-- Rotate a closed trail `T` so that it starts with a given edge `e ∈ T`. -/
private lemma rotate_closed_trail (src dst : E → V) {T : List E}
    (hT : IsClosedTrail src dst T) {e : E} (he : e ∈ T) :
    ∃ T' : List E, IsClosedTrail src dst T' ∧ T'.head? = some e ∧
      T'.length = T.length ∧ (∀ x, x ∈ T' ↔ x ∈ T) := by
  rcases List.append_of_mem he with ⟨l₁, l₂, rfl⟩
  rcases hT with ⟨⟨hnodup, hch⟩, hne, hcl⟩
  set T' := (e :: l₂) ++ l₁
  have hmem : ∀ x, x ∈ T' ↔ x ∈ l₁ ++ e :: l₂ := by
    intro x; simp [T']; tauto
  have hlen : T'.length = (l₁ ++ e :: l₂).length := by simp [T']; omega
  have hhead : T'.head? = some e := rfl
  have hnodup' : T'.Nodup := by
    rw [List.nodup_append] at hnodup ⊢
    rcases hnodup with ⟨h1, h2, hd⟩
    exact ⟨h2, h1, fun a ha b hb h => hd b hb a ha h.symm⟩
  have hch_split := List.isChain_append.mp hch
  have hch1 : l₁.IsChain (fun a b => dst a = src b) := hch_split.1
  have hch2 : (e :: l₂).IsChain (fun a b => dst a = src b) := hch_split.2.1
  have hch_link := hch_split.2.2
  have hne2 : e :: l₂ ≠ [] := List.cons_ne_nil _ _
  have hT'ne : T' ≠ [] := List.append_ne_nil_of_left_ne_nil hne2 _
  have hch' : T'.IsChain (fun a b => dst a = src b) := by
    rw [List.isChain_append]
    refine ⟨hch2, hch1, ?_⟩
    intro a ha b hb
    cases l₁ with
    | nil => simp at hb
    | cons x xs =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have hlast : (x :: xs ++ e :: l₂).getLast hne = (e :: l₂).getLast hne2 :=
        List.getLast_append_of_ne_nil _ hne2
      rw [List.getLast?_eq_some_getLast hne2] at ha
      injection ha with ha; subst ha
      rw [← hlast, hcl]
      rfl
  have hcl' : dst (T'.getLast hT'ne) = src (T'.head hT'ne) := by
    cases l₁ with
    | nil =>
      simpa [T'] using hcl
    | cons x xs =>
      have hne1 : x :: xs ≠ [] := List.cons_ne_nil _ _
      have hlast : T'.getLast hT'ne = (x :: xs).getLast hne1 :=
        List.getLast_append_of_ne_nil _ hne1
      rw [hlast]
      have hlink := hch_link ((x :: xs).getLast hne1)
        (Option.mem_def.mpr (List.getLast?_eq_some_getLast hne1)) e (Option.mem_def.mpr rfl)
      exact hlink
  exact ⟨T', ⟨⟨hnodup', hch'⟩, hT'ne, hcl'⟩, hhead, hlen, hmem⟩

/-- Splice two edge-disjoint closed trails `T` and `D` that share a vertex (`src e = src d`). -/
private lemma splice_closed_trails (src dst : E → V) {T D : List E}
    (hT : IsClosedTrail src dst T) (hD : IsClosedTrail src dst D)
    (hdisj : ∀ x, x ∈ T → x ∉ D)
    {e : E} (he : e ∈ T) (hd : ∃ hDne : D ≠ [], src (D.head hDne) = src e) :
    ∃ T' : List E, IsClosedTrail src dst T' ∧
      T'.length = T.length + D.length ∧ (∀ x, x ∈ T' ↔ x ∈ T ∨ x ∈ D) := by
  rcases rotate_closed_trail src dst hT he with ⟨T₁, hT₁, hT₁head, hT₁len, hT₁mem⟩
  rcases hT₁ with ⟨⟨hn1, hch1⟩, hne1, hcl1⟩
  rcases hD with ⟨⟨hn2, hch2⟩, hne2, hcl2⟩
  rcases hd with ⟨_, hsrc⟩
  have hT₁_src : src (T₁.head hne1) = src e := by
    have : T₁.head hne1 = e := by
      rw [List.head?_eq_some_head hne1] at hT₁head; injection hT₁head
    rw [this]
  refine ⟨T₁ ++ D, ?_, by simp [hT₁len], fun x => by simp [hT₁mem]⟩
  have hnodup : (T₁ ++ D).Nodup := by
    rw [List.nodup_append]
    exact ⟨hn1, hn2, fun a ha b hb h => hdisj a ((hT₁mem a).mp ha) (h ▸ hb)⟩
  have hch : (T₁ ++ D).IsChain (fun a b => dst a = src b) := by
    rw [List.isChain_append]
    refine ⟨hch1, hch2, ?_⟩
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast hne1] at ha; injection ha with ha; subst ha
    rw [List.head?_eq_some_head hne2] at hb; injection hb with hb; subst hb
    rw [hcl1, hT₁_src, hsrc]
  have hne : T₁ ++ D ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hcl : dst ((T₁ ++ D).getLast hne) = src ((T₁ ++ D).head hne) := by
    rw [List.getLast_append_of_ne_nil _ hne2, hcl2, hsrc, ← hT₁_src,
        List.head_append_of_ne_nil hne1]
  exact ⟨⟨hnodup, hch⟩, hne, hcl⟩

/-- Eulerian cycle theorem for strongly connected balanced finite digraphs. -/
private lemma exists_euler_cycle (src dst : E → V)
    (hBal : Balanced src dst Finset.univ)
    (hNonempty : Nonempty E)
    (hConn : ∀ u v : V, ∃ P : List E, P.IsChain (fun a b => dst a = src b) ∧
      (P = [] ∧ u = v ∨ ∃ h : P ≠ [], src (P.head h) = u ∧ dst (P.getLast h) = v)) :
    ∃ T : List E, IsClosedTrail src dst T ∧ ∀ e : E, e ∈ T := by
  -- Helper: strong induction on `(Finset.univ \ T.toFinset).card`
  suffices haux : ∀ n (T : List E), IsClosedTrail src dst T →
      (Finset.univ \ T.toFinset).card ≤ n →
      ∃ T' : List E, IsClosedTrail src dst T' ∧ ∀ e : E, e ∈ T' by
    rcases hNonempty with ⟨e₀⟩
    rcases extract_closed_trail src dst Finset.univ hBal e₀ (Finset.mem_univ e₀) with ⟨T₀, hT₀, _, _⟩
    exact haux (Fintype.card E) T₀ hT₀ (by
      calc (Finset.univ \ T₀.toFinset).card ≤ (Finset.univ : Finset E).card :=
            Finset.card_le_card Finset.sdiff_subset
        _ = Fintype.card E := Finset.card_univ)
  intro n
  induction n with
  | zero =>
    intro T hT hle
    have hemp : Finset.univ \ T.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨T, hT, fun e => ?_⟩
    by_contra hne
    have : e ∈ Finset.univ \ T.toFinset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simpa using hne⟩
    rw [hemp] at this
    exact Finset.notMem_empty e this
  | succ n ih =>
    intro T hT hle
    set S := Finset.univ \ T.toFinset
    by_cases hSemp : S = ∅
    · refine ⟨T, hT, fun e => ?_⟩
      by_contra hne
      have : e ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simpa using hne⟩
      rw [hSemp] at this
      exact Finset.notMem_empty e this
    · -- Find an edge `e₁ ∈ S` whose `src e₁` is `src e` for some `e ∈ T`!
      have hex_bridge : ∃ e₁ ∈ S, ∃ e ∈ T, src e₁ = src e := by
        rcases Finset.nonempty_iff_ne_empty.mpr hSemp with ⟨e_any, he_any⟩
        rcases hT.2 with ⟨hTne, _⟩
        set v₀ := src (T.head hTne)
        rcases hConn v₀ (src e_any) with ⟨P, hPch, hP⟩
        rcases hP with ⟨_, heqv⟩ | ⟨hPne, hPhead, hPlast⟩
        · exact ⟨e_any, he_any, T.head hTne, List.head_mem hTne, heqv.symm⟩
        · -- Walk along `P` from `v₀` (visited by `T`) to `src e_any`; either `src e_any` is visited by `T`
          -- or there is a first edge of `P` whose `src` is visited by `T` and which is NOT in `T`!
          by_cases hlast : ∃ e ∈ T, src e = src e_any
          · rcases hlast with ⟨e, heT, hsrc⟩
            exact ⟨e_any, he_any, e, heT, hsrc.symm⟩
          · -- Prove by induction on `P`: if `src P.head` is in `src '' T` and `dst P.getLast` is NOT in `src '' T`,
            -- then some edge `e₁ ∈ P` has `e₁ ∈ S` and `src e₁ ∈ src '' T`!
            have hTclosed_vert : ∀ e ∈ T, ∃ e' ∈ T, src e' = dst e := by
              intro e he
              rcases rotate_closed_trail src dst hT he with ⟨T₁, ⟨⟨_, hch1⟩, hne1, hcl1⟩, hhead1, _, hmem1⟩
              cases T₁ with
              | nil => exact absurd rfl hne1
              | cons a rest =>
                simp at hhead1; subst hhead1
                cases rest with
                | nil =>
                  exact ⟨a, he, hcl1.symm⟩
                | cons b bs =>
                  have hab : dst a = src b := (List.isChain_cons_cons.mp hch1).1
                  exact ⟨b, (hmem1 b).mp (by simp), hab.symm⟩
            have hwalk : ∀ (Q : List E) (hQne : Q ≠ []),
                Q.IsChain (fun a b => dst a = src b) →
                (∃ e ∈ T, src e = src (Q.head hQne)) →
                ¬ (∃ e ∈ T, src e = dst (Q.getLast hQne)) →
                ∃ e₁ ∈ S, ∃ e ∈ T, src e₁ = src e := by
              intro Q
              induction Q with
              | nil => intro h; exact absurd rfl h
              | cons q qs ihQ =>
                intro _ hQch hstart hnotend
                by_cases hqT : q ∈ T
                · rcases hTclosed_vert q hqT with ⟨e', he'T, hsrc'⟩
                  cases qs with
                  | nil =>
                    exact absurd ⟨e', he'T, hsrc'⟩ hnotend
                  | cons q₂ qs₂ =>
                    have hq12 : dst q = src q₂ := (List.isChain_cons_cons.mp hQch).1
                    exact ihQ (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hQch).2
                      ⟨e', he'T, hsrc'.trans hq12⟩ hnotend
                · rcases hstart with ⟨e, heT, hsrc⟩
                  exact ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, by simpa using hqT⟩,
                    e, heT, hsrc.symm⟩
            exact hwalk P hPne hPch
              ⟨T.head hTne, List.head_mem hTne, hPhead.symm⟩
              (by rwa [hPlast])
      rcases hex_bridge with ⟨e₁, he₁S, e, heT, hsrc⟩
      have hSbal : Balanced src dst S := balanced_sdiff src dst hBal hT (Finset.subset_univ _)
      rcases extract_closed_trail src dst S hSbal e₁ he₁S with ⟨D, hD, hDsub, hDhead⟩
      have hDne : D ≠ [] := hD.2.1
      have hDhead_eq : D.head hDne = e₁ := by
        rw [List.head?_eq_some_head hDne] at hDhead; injection hDhead
      have hdisj : ∀ x, x ∈ T → x ∉ D := by
        intro x hxT hxD
        have hxS := hDsub x hxD
        simp [S] at hxS
        exact hxS hxT
      rcases splice_closed_trails src dst hT hD hdisj heT ⟨hDne, by rw [hDhead_eq, hsrc]⟩ with
        ⟨T', hT', hT'len, hT'mem⟩
      have hlt : (Finset.univ \ T'.toFinset).card < S.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and] at hx ⊢
          intro hxT; exact hx ((hT'mem x).mpr (Or.inl hxT))
        · intro heq
          have he₁_in : e₁ ∈ Finset.univ \ T'.toFinset := by rw [heq]; exact he₁S
          simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and] at he₁_in
          exact he₁_in ((hT'mem e₁).mpr (Or.inr (hDhead_eq ▸ List.head_mem hDne)))
      exact ih T' hT' (by omega)

/-- Extend a closed trail `T` that already visits every vertex of a balanced graph
to a trail of any length `L` with `T.length ≤ L ≤ Fintype.card E`. -/
private lemma extend_spanning_closed_trail (src dst : E → V)
    (hBal : Balanced src dst Finset.univ)
    (L : ℕ) (hL : L ≤ Fintype.card E)
    (T₀ : List E) (hT₀ : IsClosedTrail src dst T₀)
    (hSpan₀ : ∀ v : V, ∃ e ∈ T₀, src e = v)
    (hT₀le : T₀.length ≤ L) :
    ∃ P : List E, IsTrail src dst P ∧ P.length = L ∧
      ∀ v : V, ∃ e ∈ P, src e = v := by
  suffices haux : ∀ n (T : List E), IsClosedTrail src dst T →
      (∀ v : V, ∃ e ∈ T, src e = v) → T.length ≤ L → L - T.length ≤ n →
      ∃ P : List E, IsTrail src dst P ∧ P.length = L ∧ ∀ v : V, ∃ e ∈ P, src e = v by
    exact haux (L - T₀.length) T₀ hT₀ hSpan₀ hT₀le le_rfl
  intro n
  induction n with
  | zero =>
    intro T hT hSpan hTle hdiff
    exact ⟨T, hT.1, by omega, hSpan⟩
  | succ n ih =>
    intro T hT hSpan hTle hdiff
    by_cases heq : T.length = L
    · exact ⟨T, hT.1, heq, hSpan⟩
    · set S := Finset.univ \ T.toFinset
      have hSnonempty : S.Nonempty := by
        apply Finset.card_pos.mp
        have hsum := Finset.card_sdiff_add_card_eq_card (s := T.toFinset) (t := Finset.univ) (Finset.subset_univ _)
        rw [Finset.card_univ, List.toFinset_card_of_nodup hT.1.1] at hsum
        change S.card + T.length = Fintype.card E at hsum
        omega
      rcases hSnonempty with ⟨e₁, he₁S⟩
      have hSbal : Balanced src dst S := balanced_sdiff src dst hBal hT (Finset.subset_univ _)
      rcases extract_closed_trail src dst S hSbal e₁ he₁S with ⟨D, hD, hDsub, hDhead⟩
      have hDne : D ≠ [] := hD.2.1
      have hDhead_eq : D.head hDne = e₁ := by
        rw [List.head?_eq_some_head hDne] at hDhead; injection hDhead
      have hdisj : ∀ x, x ∈ T → x ∉ D := by
        intro x hxT hxD
        have hxS := hDsub x hxD
        simp [S] at hxS; exact hxS hxT
      rcases hSpan (src e₁) with ⟨e, heT, hsrc⟩
      by_cases hsum : T.length + D.length ≤ L
      · rcases splice_closed_trails src dst hT hD hdisj heT ⟨hDne, by rw [hDhead_eq, hsrc]⟩ with
          ⟨T', hT', hT'len, hT'mem⟩
        have hDpos : 0 < D.length := List.length_pos_of_ne_nil hDne
        exact ih T' hT' (fun v => by
          rcases hSpan v with ⟨ev, hevT, hveq⟩
          exact ⟨ev, (hT'mem ev).mpr (Or.inl hevT), hveq⟩) (by omega) (by omega)
      · -- `T.length < L < T.length + D.length`: rotate `T` to start at `e`, append `D.take (L - T.length)`!
        rcases rotate_closed_trail src dst hT heT with ⟨T₁, ⟨⟨hn1, hch1⟩, hne1, hcl1⟩, hT₁head, hT₁len, hT₁mem⟩
        set r := L - T.length
        have hrpos : 0 < r := by omega
        have hrlt : r < D.length := by omega
        set D' := D.take r
        have hD'ne : D' ≠ [] := by
          intro h; have := congrArg List.length h; simp [D', Nat.min_eq_left (le_of_lt hrlt)] at this; omega
        have hD'head : D'.head hD'ne = e₁ := by
          have h1 : D'[0]'(List.length_pos_of_ne_nil hD'ne) = D[0]'(List.length_pos_of_ne_nil hDne) :=
            List.getElem_take
          rw [← List.head_eq_getElem hD'ne, ← List.head_eq_getElem hDne] at h1
          rw [h1, hDhead_eq]
        have hT₁_src : src (T₁.head hne1) = src e := by
          have : T₁.head hne1 = e := by
            rw [List.head?_eq_some_head hne1] at hT₁head; injection hT₁head
          rw [this]
        refine ⟨T₁ ++ D', ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hn1, hD.1.1.take, fun a ha b hb h => ?_⟩
          exact hdisj a ((hT₁mem a).mp ha) (h ▸ List.mem_of_mem_take hb)
        · rw [List.isChain_append]
          refine ⟨hch1, hD.1.2.take r, ?_⟩
          intro a ha b hb
          rw [List.getLast?_eq_some_getLast hne1] at ha; injection ha with ha; subst ha
          rw [List.head?_eq_some_head hD'ne] at hb; injection hb with hb; subst hb
          rw [hcl1, hT₁_src, hD'head, hsrc]
        · simp [D', hT₁len, Nat.min_eq_left (le_of_lt hrlt)]; omega
        · intro v
          rcases hSpan v with ⟨ev, hevT, hveq⟩
          exact ⟨ev, List.mem_append_left D' ((hT₁mem ev).mpr hevT), hveq⟩

end Digraph

/-! ### De Bruijn graphs `G_m` and bit encoding -/

private def toBits : (m : ℕ) → ℕ → List Bool
  | 0, _ => []
  | m + 1, n => toBits m (n / 2) ++ [n % 2 == 1]

private lemma toBits_length (m n : ℕ) : (toBits m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [toBits, ih]

private lemma toBits_mod (m n : ℕ) : toBits m (n % 2 ^ m) = toBits m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [toBits]
    congr 1
    · have hdiv : n % 2 ^ (m + 1) / 2 = (n / 2) % 2 ^ m := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [hdiv, ih]
    · have hmod : n % 2 ^ (m + 1) % 2 = n % 2 := by
        have hdvd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
        exact Nat.mod_mod_of_dvd n hdvd
      rw [hmod]

private lemma toBits_succ_cons (m n : ℕ) :
    toBits (m + 1) n = (n / 2 ^ m % 2 == 1) :: toBits m (n % 2 ^ m) := by
  induction m generalizing n with
  | zero => simp [toBits]
  | succ m ih =>
    rw [toBits, ih (n / 2)]
    simp only [List.cons_append]
    congr 1
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
    · rw [toBits_mod, toBits_mod]
      rfl

private lemma toBits_inj {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : toBits m a = toBits m b) : a = b := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    simp only [toBits] at h
    have h1 := List.append_inj_left' h (by simp [toBits_length])
    have h2 := List.append_inj_right' h (by simp [toBits_length])
    simp only [List.cons.injEq, and_true] at h2
    have hdiv : a / 2 = b / 2 := ih (by omega) (by omega) h1
    have hmod : a % 2 = b % 2 := by
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> simp [ha, hb] at h2 ⊢
    omega

private lemma toBits_surj (m : ℕ) (u : List Bool) (hu : u.length = m) :
    ∃ n < 2 ^ m, toBits m n = u := by
  induction m generalizing u with
  | zero =>
    cases u with
    | nil => exact ⟨0, by decide, rfl⟩
    | cons _ _ => simp at hu
  | succ m ih =>
    cases u using List.reverseRecOn with
    | nil => simp at hu
    | append_singleton l b =>
      simp at hu
      rcases ih l hu with ⟨n, hn, hnl⟩
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      refine ⟨2 * n + if b then 1 else 0, ?_, ?_⟩
      · cases b <;> simp <;> omega
      · cases b
        · simp [toBits, hnl]
        · simp [toBits, hnl, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]

private def dbSrc (m : ℕ) (e : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨e.val / 2, by have := e.isLt; have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := (by ring); omega⟩

private def dbDst (m : ℕ) (e : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨e.val % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))⟩

private lemma db_balanced (m : ℕ) : Balanced (dbSrc m) (dbDst m) Finset.univ := by
  intro v
  have h1 : (Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbSrc m e = v)).card = 2 := by
    have hset : Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbSrc m e = v) =
        {⟨2 * v.val, by have := v.isLt; rw [pow_succ]; omega⟩,
         ⟨2 * v.val + 1, by have := v.isLt; rw [pow_succ]; omega⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, dbSrc, Fin.ext_iff]
      omega
    rw [hset, Finset.card_pair]
    intro h; injection h with h; omega
  have h2 : (Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbDst m e = v)).card = 2 := by
    have hset : Finset.univ.filter (fun e : Fin (2 ^ (m + 1)) => dbDst m e = v) =
        {⟨v.val, by have := v.isLt; rw [pow_succ]; omega⟩,
         ⟨v.val + 2 ^ m, by have := v.isLt; rw [pow_succ]; omega⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, dbDst, Fin.ext_iff]
      have hv := v.isLt
      have he := e.isLt
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      constructor
      · intro hm
        have hlt2 : e.val / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by linarith)
        have hdm := Nat.div_add_mod e.val (2 ^ m)
        have hq : e.val / 2 ^ m = 0 ∨ e.val / 2 ^ m = 1 := by
          revert hlt2; generalize e.val / 2 ^ m = q; intro hq; omega
        rcases hq with h0 | h1
        · left; rw [h0] at hdm; omega
        · right; rw [h1] at hdm; omega
      · rintro (h | h)
        · rw [h, Nat.mod_eq_of_lt hv]
        · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    rw [hset, Finset.card_pair]
    intro h; injection h with h
    have : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
    omega
  rw [h1, h2]

private lemma db_connected (m : ℕ) (u v : Fin (2 ^ m)) :
    ∃ P : List (Fin (2 ^ (m + 1))), P.IsChain (fun a b => dbDst m a = dbSrc m b) ∧
      (P = [] ∧ u = v ∨ ∃ h : P ≠ [], dbSrc m (P.head h) = u ∧ dbDst m (P.getLast h) = v) := by
  by_cases huv : u = v
  · exact ⟨[], List.isChain_nil, Or.inl ⟨rfl, huv⟩⟩
  · -- Shift in the `m` bits of `v` one by one starting from `u`!
    -- Build `step j` for `j = 0..m`: `val j = (u * 2^j + v / 2^(m - j)) % 2^m`.
    -- Actually easier: prove by induction on `k` that for any `u`, there is a path of length `k`
    -- from `u` to `(u * 2^k + r) % 2^m` for any `r < 2^k`!
    suffices hstep : ∀ k (u : Fin (2 ^ m)) (r : ℕ), r < 2 ^ k → 0 < k →
        ∃ P : List (Fin (2 ^ (m + 1))), P.IsChain (fun a b => dbDst m a = dbSrc m b) ∧
          ∃ h : P ≠ [], dbSrc m (P.head h) = u ∧
            (dbDst m (P.getLast h)).val = (u.val * 2 ^ k + r) % 2 ^ m by
      by_cases hm : m = 0
      · subst hm
        have hu := u.isLt; have hv := v.isLt
        exact absurd (Fin.ext (by simp at hu hv; omega)) huv
      · rcases hstep m u v.val v.isLt (by omega) with ⟨P, hPch, hPne, hPs, hPd⟩
        refine ⟨P, hPch, Or.inr ⟨hPne, hPs, Fin.ext ?_⟩⟩
        rw [hPd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro u r hr _
      cases k with
      | zero =>
        have hr2 : r < 2 := by simpa using hr
        let e : Fin (2 ^ (m + 1)) := ⟨2 * u.val + r, by have := u.isLt; rw [pow_succ]; omega⟩
        refine ⟨[e], List.isChain_singleton e, List.cons_ne_nil _ _, Fin.ext ?_, ?_⟩
        · change (2 * u.val + r) / 2 = u.val; omega
        · change (2 * u.val + r) % 2 ^ m = (u.val * 2 ^ 1 + r) % 2 ^ m
          congr 1; ring
      | succ k' =>
        have hq : r / 2 < 2 ^ (k' + 1) := by
          have h1 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
          omega
        rcases ih u (r / 2) hq (by omega) with ⟨P, hPch, hPne, hPs, hPd⟩
        set w := dbDst m (P.getLast hPne)
        let e : Fin (2 ^ (m + 1)) := ⟨2 * w.val + r % 2, by have := w.isLt; rw [pow_succ]; omega⟩
        refine ⟨P ++ [e], ?_, List.append_ne_nil_of_left_ne_nil hPne _, ?_, ?_⟩
        · rw [List.isChain_append]
          refine ⟨hPch, List.isChain_singleton e, fun a ha b hb => ?_⟩
          rw [List.getLast?_eq_some_getLast hPne] at ha; injection ha with ha; subst ha
          simp at hb; subst hb
          exact Fin.ext (by change w.val = (2 * w.val + r % 2) / 2; omega)
        · rw [List.head_append_of_ne_nil hPne]; exact hPs
        · rw [List.getLast_append_singleton]
          change (2 * w.val + r % 2) % 2 ^ m = (u.val * 2 ^ (k' + 2) + r) % 2 ^ m
          rw [hPd, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          congr 1
          have h1 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
          have h2 : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
          calc 2 * (u.val * 2 ^ (k' + 1) + r / 2) + r % 2
              = u.val * (2 * 2 ^ (k' + 1)) + (2 * (r / 2) + r % 2) := by ring
            _ = u.val * 2 ^ (k' + 2) + r := by rw [← h1, ← h2]

/-- Every `G_m` (`m ≥ 1`) has a Hamiltonian closed trail (length `2^m`, visiting all `2^m` vertices). -/
private lemma db_hamiltonian_cycle (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : List (Fin (2 ^ (m + 1))), IsClosedTrail (dbSrc m) (dbDst m) H ∧
      H.length = 2 ^ m ∧ ∀ v : Fin (2 ^ m), ∃ e ∈ H, dbSrc m e = v := by
  cases m with
  | zero => omega
  | succ m' =>
    -- Use Eulerian cycle of `G_{m'}` (edges = `Fin (2^(m'+1))` = vertices of `G_{m'+1}`!)
    have hneE : Nonempty (Fin (2 ^ (m' + 1))) := ⟨⟨0, by positivity⟩⟩
    rcases exists_euler_cycle (dbSrc m') (dbDst m') (db_balanced m') hneE (db_connected m') with
      ⟨C, ⟨⟨hCnodup, hCch⟩, hCne, hCcl⟩, hCall⟩
    have hClen : C.length = 2 ^ (m' + 1) := by
      have h1 : C.toFinset = Finset.univ := by
        ext e; simp [hCall e]
      have h2 := congrArg Finset.card h1
      rw [List.toFinset_card_of_nodup hCnodup, Finset.card_univ, Fintype.card_fin] at h2
      exact h2
    -- Map consecutive pairs `(v_i, v_{i+1})` (cyclically) of `C` to edges of `G_{m'+1}`:
    -- edge `lift v₁ v₂ := 2 * v₁ + v₂ % 2` has `dbSrc (m'+1) = v₁` and `dbDst (m'+1) = v₂`
    -- whenever `dbDst m' v₁ = dbSrc m' v₂`!
    let liftEdge : Fin (2 ^ (m' + 1)) → Fin (2 ^ (m' + 1)) → Fin (2 ^ (m' + 2)) :=
      fun v₁ v₂ => ⟨2 * v₁.val + v₂.val % 2, by
        have := v₁.isLt; have hpow : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := (by ring); omega⟩
    have hlift_src : ∀ v₁ v₂, dbSrc (m' + 1) (liftEdge v₁ v₂) = v₁ := fun v₁ v₂ =>
      Fin.ext (by change (2 * v₁.val + v₂.val % 2) / 2 = v₁.val; omega)
    have hlift_dst : ∀ v₁ v₂, dbDst m' v₁ = dbSrc m' v₂ →
        dbDst (m' + 1) (liftEdge v₁ v₂) = v₂ := by
      intro v₁ v₂ hlink
      apply Fin.ext
      change (2 * v₁.val + v₂.val % 2) % 2 ^ (m' + 1) = v₂.val
      have h1 : v₁.val % 2 ^ m' = v₂.val / 2 := congrArg Fin.val hlink
      have hv2 := v₂.isLt
      have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
      have hdiv : (2 * v₁.val) % (2 * 2 ^ m') = 2 * (v₁.val % 2 ^ m') := Nat.mul_mod_mul_left 2 v₁.val (2 ^ m')
      have hlt : 2 * (v₁.val % 2 ^ m') + v₂.val % 2 < 2 ^ (m' + 1) := by omega
      have hmod1 : (2 * v₁.val) % 2 ^ (m' + 1) = 2 * (v₁.val % 2 ^ m') := by
        simpa [← hpow] using hdiv
      have hmod2 : (v₂.val % 2) % 2 ^ (m' + 1) = v₂.val % 2 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod, hmod1, hmod2, Nat.mod_eq_of_lt hlt]
      omega
    -- Build `H` of length `C.length` using `List.ofFn`!
    let H : List (Fin (2 ^ (m' + 2))) :=
      List.ofFn (fun i : Fin C.length =>
        liftEdge (C[i.val]) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hCne))))
    have hHlen : H.length = 2 ^ (m' + 1) := by simp [H, hClen]
    have hCpos : 0 < C.length := List.length_pos_of_ne_nil hCne
    have hHne : H ≠ [] := by
      intro h; have := congrArg List.length h; rw [hHlen] at this; simp at this
    have hClink : ∀ i : ℕ, (hi : i < C.length) →
        dbDst m' C[i] = dbSrc m' (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos)) := by
      intro i hi
      by_cases hlast : i + 1 < C.length
      · have hidx : C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[i + 1]'hlast := by
          congr 1; exact Nat.mod_eq_of_lt hlast
        rw [hidx]
        exact List.isChain_iff_getElem.mp hCch i hlast
      · have hieq : i = C.length - 1 := by omega
        have hmod : (i + 1) % C.length = 0 := by
          rw [show i + 1 = C.length by omega, Nat.mod_self]
        have hidx0 : C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[0]'hCpos := by
          congr 1
        rw [hidx0]
        have h1 : C[i] = C.getLast hCne := by
          rw [List.getLast_eq_getElem]; congr 1
        have h2 : C[0]'hCpos = C.head hCne := (List.head_eq_getElem hCne).symm
        rw [h1, h2]
        exact hCcl
    refine ⟨H, ⟨⟨?_, ?_⟩, hHne, ?_⟩, hHlen, ?_⟩
    · -- `H.Nodup` (since `dbSrc (m'+1) H[i] = C[i]` and `C.Nodup`!)
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hi' : i < C.length := by simpa [H] using hi
      have hj' : j < C.length := by simpa [H] using hj
      have hsrc := congrArg (dbSrc (m' + 1)) heq
      simp only [H, List.getElem_ofFn, hlift_src] at hsrc
      have hij := List.nodup_iff_injective_getElem.mp hCnodup
        (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hsrc
      exact Fin.ext (by simpa using congrArg Fin.val hij)
    · -- `H.IsChain`
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i + 1 < C.length := by simpa [H] using hi
      simp only [H, List.getElem_ofFn]
      rw [hlift_dst _ _ (hClink i (by omega)), hlift_src]
      congr 1; exact Nat.mod_eq_of_lt hi'
    · -- Closed: `dbDst (H.getLast) = dbSrc (H.head)`
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      simp only [H, List.length_ofFn, List.getElem_ofFn]
      rw [hlift_dst _ _ (hClink (C.length - 1) (by omega)), hlift_src]
      have hmod : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel hCpos, Nat.mod_self]
      congr 1
    · -- Visits every vertex `v : Fin (2^(m'+1))`
      intro v
      have hvC := hCall v
      rcases List.getElem_of_mem hvC with ⟨i, hi, rfl⟩
      refine ⟨H[i]'(by simp [H, hi]), List.getElem_mem _, ?_⟩
      simp [H, hlift_src]

/-- Every `m ≥ 1` and `L` with `2^m - 1 ≤ L ≤ 2^(m+1)` admits a trail of length `L` in `G_m`
whose vertices cover all `2^m` vertices! -/
private lemma db_spanning_trail (m L : ℕ) (hm : 1 ≤ m) (hL1 : 2 ^ m - 1 ≤ L) (hL2 : L ≤ 2 ^ (m + 1)) :
    ∃ P : List (Fin (2 ^ (m + 1))), IsTrail (dbSrc m) (dbDst m) P ∧ P.length = L ∧
      ∃ hP : P ≠ [], ∀ v : Fin (2 ^ m),
        (∃ e ∈ P, dbSrc m e = v) ∨ dbDst m (P.getLast hP) = v := by
  rcases db_hamiltonian_cycle m hm with ⟨H, hH, hHlen, hHspan⟩
  by_cases hdrop : L = 2 ^ m - 1
  · -- Drop the last edge of `H`!
    set P := H.dropLast
    have hH2 : 2 ≤ H.length := by
      rw [hHlen]
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using this
    have hPlen : P.length = L := by rw [List.length_dropLast, hHlen, hdrop]
    have hPne : P ≠ [] := by intro h; simp [h] at hPlen; omega
    have hHsplit : H = P ++ [H.getLast hH.2.1] := (List.dropLast_append_getLast hH.2.1).symm
    have hPnodup : P.Nodup := (List.nodup_append.mp (hHsplit ▸ hH.1.1)).1
    have hPch : P.IsChain (fun a b => dbDst m a = dbSrc m b) :=
      (List.isChain_append.mp (hHsplit ▸ hH.1.2)).1
    refine ⟨P, ⟨hPnodup, hPch⟩, hPlen, hPne, fun v => ?_⟩
    rcases hHspan v with ⟨e, heH, rfl⟩
    rw [hHsplit, List.mem_append, List.mem_singleton] at heH
    rcases heH with heP | rfl
    · exact Or.inl ⟨e, heP, rfl⟩
    · right
      have hlink := (List.isChain_append.mp (hHsplit ▸ hH.1.2)).2.2
        (P.getLast hPne) (Option.mem_def.mpr (List.getLast?_eq_some_getLast hPne))
        (H.getLast hH.2.1) (Option.mem_def.mpr rfl)
      exact hlink
  · have hHle : H.length ≤ L := by omega
    rcases extend_spanning_closed_trail (dbSrc m) (dbDst m) (db_balanced m) L
        (by simpa [Fintype.card_fin] using hL2) H hH hHspan hHle with
      ⟨P, hP, hPlen, hPspan⟩
    have hPne : P ≠ [] := by
      intro h; simp [h] at hPlen
      have : 2 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm; simpa using this
      omega
    exact ⟨P, hP, hPlen, hPne, fun v => Or.inl (hPspan v)⟩

/-- Convert a nonempty trail in `G_m` to a binary word of length `m + P.length`. -/
private def trailWord (m : ℕ) (P : List (Fin (2 ^ (m + 1)))) (hP : P ≠ []) : List Bool :=
  toBits m (dbSrc m (P.head hP)).val ++ P.map (fun e => e.val % 2 == 1)

private lemma trailWord_length (m : ℕ) (P : List (Fin (2 ^ (m + 1)))) (hP : P ≠ []) :
    (trailWord m P hP).length = m + P.length := by
  simp [trailWord, toBits_length]

private lemma trailWord_drop_one (m : ℕ) (e₁ e₂ : Fin (2 ^ (m + 1))) (rest : List (Fin (2 ^ (m + 1))))
    (hlink : dbDst m e₁ = dbSrc m e₂) :
    (trailWord m (e₁ :: e₂ :: rest) (List.cons_ne_nil _ _)).drop 1 =
      trailWord m (e₂ :: rest) (List.cons_ne_nil _ _) := by
  change (toBits m (dbSrc m e₁).val ++ (e₁.val % 2 == 1) ::
      (e₂ :: rest).map (fun e => e.val % 2 == 1)).drop 1 =
      toBits m (dbSrc m e₂).val ++ (e₂ :: rest).map (fun e => e.val % 2 == 1)
  have h2 : toBits m (dbSrc m e₁).val ++ (e₁.val % 2 == 1) ::
      (e₂ :: rest).map (fun e => e.val % 2 == 1) =
      toBits (m + 1) e₁.val ++ (e₂ :: rest).map (fun e => e.val % 2 == 1) := by
    simp [toBits, dbSrc, List.append_assoc]
  rw [h2, toBits_succ_cons, List.cons_append, List.drop_succ_cons, List.drop_zero]
  have hdst : e₁.val % 2 ^ m = (dbSrc m e₂).val := congrArg Fin.val hlink
  rw [hdst]

private lemma trailWord_window_succ (m : ℕ) (P : List (Fin (2 ^ (m + 1)))) (hP : P ≠ [])
    (hch : P.IsChain (fun a b => dbDst m a = dbSrc m b))
    (i : ℕ) (hi : i < P.length) :
    ((trailWord m P hP).drop i).take (m + 1) = toBits (m + 1) (P[i]).val := by
  induction P generalizing i with
  | nil => exact absurd rfl hP
  | cons e₁ rest ih =>
    cases i with
    | zero =>
      simp only [List.drop_zero, List.getElem_cons_zero]
      unfold trailWord
      simp only [List.head_cons, List.map_cons]
      have h2 : toBits m (dbSrc m e₁).val ++ (e₁.val % 2 == 1) ::
          rest.map (fun e => e.val % 2 == 1) =
          toBits (m + 1) e₁.val ++ rest.map (fun e => e.val % 2 == 1) := by
        simp [toBits, dbSrc, List.append_assoc]
      rw [h2, List.take_left' (toBits_length (m + 1) e₁.val)]
    | succ i' =>
      cases rest with
      | nil => simp at hi
      | cons e₂ rest' =>
        have h12 : dbDst m e₁ = dbSrc m e₂ := (List.isChain_cons_cons.mp hch).1
        have hch' : (e₂ :: rest').IsChain (fun a b => dbDst m a = dbSrc m b) :=
          (List.isChain_cons_cons.mp hch).2
        rw [List.getElem_cons_succ, show i' + 1 = 1 + i' by omega, ← List.drop_drop,
            trailWord_drop_one m e₁ e₂ rest' h12]
        exact ih (List.cons_ne_nil _ _) hch' i' (by simpa using hi)

private lemma trailWord_has_src (m : ℕ) (P : List (Fin (2 ^ (m + 1)))) (hP : P ≠ [])
    (hch : P.IsChain (fun a b => dbDst m a = dbSrc m b))
    {e : Fin (2 ^ (m + 1))} (he : e ∈ P) :
    toBits m (dbSrc m e).val <:+: trailWord m P hP := by
  rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
  have hwin := trailWord_window_succ m P hP hch i hi
  have hinf1 : toBits (m + 1) P[i].val <:+: trailWord m P hP := by
    rw [← hwin]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hinf2 : toBits m (dbSrc m P[i]).val <:+: toBits (m + 1) P[i].val := by
    exact ⟨[], [P[i].val % 2 == 1], by simp [toBits, dbSrc]⟩
  exact hinf2.trans hinf1

private lemma trailWord_has_dst_last (m : ℕ) (P : List (Fin (2 ^ (m + 1)))) (hP : P ≠ [])
    (hch : P.IsChain (fun a b => dbDst m a = dbSrc m b)) :
    toBits m (dbDst m (P.getLast hP)).val <:+: trailWord m P hP := by
  have hi : P.length - 1 < P.length := Nat.sub_lt (List.length_pos_of_ne_nil hP) Nat.one_pos
  have hwin := trailWord_window_succ m P hP hch (P.length - 1) hi
  rw [← List.getLast_eq_getElem hP] at hwin
  have hinf1 : toBits (m + 1) (P.getLast hP).val <:+: trailWord m P hP := by
    rw [← hwin]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hinf2 : toBits m (dbDst m (P.getLast hP)).val <:+: toBits (m + 1) (P.getLast hP).val := by
    rw [toBits_succ_cons]
    exact ⟨[(P.getLast hP).val / 2 ^ m % 2 == 1], [], by simp [dbDst]⟩
  exact hinf2.trans hinf1

/-- Lower bound: for every `k`, there exists `w` of length `k` with `distinctInfixes w = F k`. -/
private lemma exists_word_distinctInfixes_eq_F (k : ℕ) :
    ∃ w : List Bool, w.length = k ∧ distinctInfixes w = F k := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨[], rfl, ?_⟩
    rw [F_zero]
    unfold distinctInfixes
    have hemp : {u : List Bool | u ≠ [] ∧ u <:+: []} = ∅ := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hne hinf; exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hinf.length_le))
    rw [hemp, Set.ncard_empty]
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨[true], rfl, ?_⟩
      have hF1 : F 1 = 1 := by simp [F]
      rw [hF1]
      unfold distinctInfixes
      have hset : {u : List Bool | u ≠ [] ∧ u <:+: [true]} = {[true]} := by
        ext u
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hne, l, r, hlr⟩
          cases u with
          | nil => exact absurd rfl hne
          | cons b bs =>
            have hlen := congrArg List.length hlr
            simp at hlen
            have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hl0 hr0 hbs0
            simpa using hlr
        · rintro rfl; exact ⟨by simp, List.infix_rfl⟩
      rw [hset, Set.ncard_singleton]
    · -- Now `k ≥ 2`! Pick the largest `m ≥ 1` with `2^m + m - 1 ≤ k` (so `k < 2^(m+1) + m`).
      have hex_m : ∃ m : ℕ, 1 ≤ m ∧ 2 ^ m + m - 1 ≤ k ∧ k < 2 ^ (m + 1) + m := by
        have hlt : ∃ M, k < 2 ^ (M + 1) + M := ⟨k, by
          have : k < 2 ^ (k + 1) := lt_trans (Nat.lt_two_pow_self (n := k))
            (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
          omega⟩
        let m := Nat.find hlt
        have hm_lt : k < 2 ^ (m + 1) + m := Nat.find_spec hlt
        have hm_pos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0] at hm_lt
          omega
        have hm_ge : 2 ^ m + m - 1 ≤ k := by
          have hprev := Nat.find_min hlt (show m - 1 < m by omega)
          have h1 : m - 1 + 1 = m := by omega
          rw [h1] at hprev
          omega
        exact ⟨m, hm_pos, hm_ge, hm_lt⟩
      rcases hex_m with ⟨m, hm1, hlo, hhi⟩
      set L := k - m
      have hL1 : 2 ^ m - 1 ≤ L := by omega
      have hL2 : L ≤ 2 ^ (m + 1) := by omega
      rcases db_spanning_trail m L hm1 hL1 hL2 with ⟨P, ⟨hPnodup, hPch⟩, hPlen, hPne, hPspan⟩
      set w := trailWord m P hPne
      have hmk : m ≤ k := by have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide); omega
      have hwlen : w.length = k := by rw [trailWord_length, hPlen]; omega
      refine ⟨w, hwlen, ?_⟩
      rw [distinctInfixes_eq_sum, hwlen, F]
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      by_cases hjm : j ≤ m
      · -- Every binary word of length `j` appears in `w`!
        have hpow_le : 2 ^ j ≤ k + 1 - j := by
          have h1 : 2 ^ j + j ≤ 2 ^ m + m := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hjm
            omega
          omega
        rw [min_eq_left hpow_le]
        have hfull : {u : List Bool | u.length = j ∧ u <:+: w} = {u : List Bool | u.length = j} := by
          ext u
          simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro hu
          -- Pad `u` to length `m` with `false`s, find vertex `v` with `toBits m v = u ++ rep`,
          -- and `toBits m v <:+: w`!
          have hpadlen : (u ++ List.replicate (m - j) false).length = m := by simp [hu]; omega
          rcases toBits_surj m (u ++ List.replicate (m - j) false) hpadlen with ⟨n, hn, hnbits⟩
          have hv : toBits m n <:+: w := by
            rcases hPspan ⟨n, hn⟩ with ⟨e, heP, hsrc⟩ | hdst
            · have hsrc' : (dbSrc m e).val = n := congrArg Fin.val hsrc
              rw [← hsrc']; exact trailWord_has_src m P hPne hPch heP
            · have hdst' : (dbDst m (P.getLast hPne)).val = n := congrArg Fin.val hdst
              rw [← hdst']; exact trailWord_has_dst_last m P hPne hPch
          rw [hnbits] at hv
          exact List.IsInfix.trans ⟨[], List.replicate (m - j) false, by simp⟩ hv
        rw [hfull, card_list_bool_len]
      · -- `j ≥ m + 1`: all `k + 1 - j` windows of length `j` in `w` are pairwise distinct!
        have hjm1 : m + 1 ≤ j := by omega
        have hsub_le : k + 1 - j ≤ 2 ^ j := by
          have h1 : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hjm1
          omega
        rw [min_eq_right hsub_le]
        rw [infixes_of_len_subset_windows w j (by omega), hwlen, Set.ncard_image_of_injOn]
        · rw [Set.ncard_coe_finset, Finset.card_range]
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
          have hi₁' : i₁ < P.length := by omega
          have hi₂' : i₂ < P.length := by omega
          -- Take prefix of length `m + 1` of both sides!
          have htake := congrArg (List.take (m + 1)) heq
          rw [List.take_take, List.take_take, Nat.min_eq_left hjm1] at htake
          rw [trailWord_window_succ m P hPne hPch i₁ hi₁',
              trailWord_window_succ m P hPne hPch i₂ hi₂'] at htake
          have hval := toBits_inj (P[i₁]).isLt (P[i₂]).isLt htake
          have hfin : P[i₁] = P[i₂] := Fin.ext hval
          have hinj := List.nodup_iff_injective_getElem.mp hPnodup
            (a₁ := ⟨i₁, hi₁'⟩) (a₂ := ⟨i₂, hi₂'⟩) hfin
          exact congrArg Fin.val hinj

private lemma A094913_eq_F (k : ℕ) : A094913 k = F k := by
  unfold A094913
  apply le_antisymm
  · apply csSup_le
    · rcases exists_word_distinctInfixes_eq_F k with ⟨w, hw, hdw⟩
      exact ⟨F k, w, hw, hdw⟩
    · rintro d ⟨w, hw, rfl⟩
      rw [← hw]
      exact distinctInfixes_le_F w
  · apply le_csSup
    · refine ⟨F k, ?_⟩
      rintro d ⟨w, hw, rfl⟩
      rw [← hw]
      exact distinctInfixes_le_F w
    · rcases exists_word_distinctInfixes_eq_F k with ⟨w, hw, hdw⟩
      exact ⟨w, hw, hdw⟩

private theorem main_proof : ∀ k : ℕ, A006697 k = A094913 k + 1 := by
  intro k
  rw [A006697_eq_F_add_one, A094913_eq_F]

end OMA.S_oeis_a079559

theorem OMA.solution : type_of% @OMA.S_oeis_a079559.main :=
  OMA.S_oeis_a079559.main_proof
