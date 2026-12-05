import OMAStatements.S_oeis_a276168
import Mathlib

open OMA.S_oeis_a276168

private theorem margin_cons_lower (c : ℕ) (w : List ℕ) :
    (c : ℤ) - margin w ≤ margin (c :: w) := by
  exact le_max_left _ _

private theorem mem_scores {n : ℕ} {s : ℤ} :
    s ∈ scores n ↔ ∃ w, w.Perm (coins n) ∧ margin w = s := by
  simp only [scores, List.mem_toFinset, List.mem_map, List.mem_permutations]

private theorem worst_mem_scores (n : ℕ) : worst n ∈ scores n :=
  Finset.min'_mem _ _

private theorem best_mem_scores (n : ℕ) : best n ∈ scores n :=
  Finset.max'_mem _ _

private theorem split_winning_path (k : ℕ) (w : List ℕ) (hw : w.length = k) :
    ∃ u v : List ℕ, (u ++ v).Perm w ∧ u.length = (k + 1) / 2 ∧ v.length = k / 2 ∧
      play k w = (u.sum : ℤ) - (v.sum : ℤ) := by
  induction k generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    exact ⟨[], [], .refl _, rfl, rfl, rfl⟩
  | succ k ih =>
    have chooseSide (z : List ℕ) (hzw : z.Perm w)
        (hscore : play (k + 1) w = (z.headD 0 : ℤ) - play k z.tail) :
        ∃ u v : List ℕ, (u ++ v).Perm w ∧ u.length = (k + 1 + 1) / 2 ∧
          v.length = (k + 1) / 2 ∧ play (k + 1) w = (u.sum : ℤ) - (v.sum : ℤ) := by
      have hz := hzw.length_eq.trans hw
      cases z with
      | nil => simp at hz
      | cons c xs =>
        have hlen : xs.length = k := by simpa using hz
        obtain ⟨u, v, huv, hu, hv, hs⟩ := ih xs hlen
        refine ⟨c :: v, u, ?_, ?_, hu, ?_⟩
        · exact (((List.perm_append_comm (l₁ := v) (l₂ := u)).cons c).trans (huv.cons c)).trans hzw
        · simp only [List.length_cons]
          omega
        · simp only [List.headD_cons, List.tail_cons, hs, List.sum_cons, Nat.cast_add] at hscore ⊢
          omega
    rw [play] at *
    rcases le_total ((w.headD 0 : ℤ) - play k w.tail)
        ((w.reverse.headD 0 : ℤ) - play k w.reverse.tail) with h | h
    · exact chooseSide w.reverse w.reverse_perm (max_eq_right h)
    · exact chooseSide w (.refl _) (max_eq_left h)

private def adjustment (f : ℕ → ℕ) (w : List ℕ) : ℤ :=
  (w.map fun (x : ℕ) => |(x : ℤ) - (f x : ℤ)|).sum

private theorem adjustment_reverse (f : ℕ → ℕ) (w : List ℕ) :
    adjustment f w.reverse = adjustment f w := by
  simp [adjustment]

private theorem game_lipschitz (f : ℕ → ℕ) (fuel : ℕ) (w : List ℕ) :
    |play fuel w - play fuel (w.map f)| ≤ adjustment f w := by
  induction fuel generalizing w with
  | zero =>
    simp only [play, sub_self, abs_zero]
    apply List.sum_nonneg
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _
  | succ k ih =>
    let old (z : List ℕ) := (z.headD 0 : ℤ) - play k z.tail
    let new (z : List ℕ) := ((z.map f).headD 0 : ℤ) - play k ((z.map f).tail)
    have optionError (z : List ℕ) : |old z - new z| ≤ adjustment f z := by
      cases z with
      | nil => simp [old, new, adjustment]
      | cons x xs =>
        simp only [old, new, List.headD_cons, List.tail_cons, List.map_cons, adjustment,
          List.sum_cons]
        have hx := abs_le.mp (le_refl |(x : ℤ) - (f x : ℤ)|)
        have hy := abs_le.mp (ih xs)
        unfold adjustment at hy
        exact abs_le.mpr ⟨by omega, by omega⟩
    have hl := abs_le.mp (optionError w)
    have hr := abs_le.mp (optionError w.reverse)
    rw [adjustment_reverse] at hr
    rw [play, play, ← List.map_reverse]
    change |max (old w) (old w.reverse) - max (new w) (new w.reverse)| ≤ adjustment f w
    apply abs_le.mpr
    have h₁ : max (old w) (old w.reverse) ≤ max (new w) (new w.reverse) + adjustment f w :=
      max_le (by have := le_max_left (new w) (new w.reverse); omega)
        (by have := le_max_right (new w) (new w.reverse); omega)
    have h₂ : max (new w) (new w.reverse) ≤ max (old w) (old w.reverse) + adjustment f w :=
      max_le (by have := le_max_left (old w) (old w.reverse); omega)
        (by have := le_max_right (old w) (old w.reverse); omega)
    exact ⟨by omega, by omega⟩

private theorem margin_lipschitz (f : ℕ → ℕ) (w : List ℕ) :
    |margin w - margin (w.map f)| ≤ adjustment f w := by
  simpa [margin] using game_lipschitz f w.length w

private theorem coins_append (n : ℕ) : coins (n + 1) = coins n ++ [n + 1] := by
  simp [coins, List.range_succ, Nat.succ_eq_add_one]

private theorem coins_nodup (n : ℕ) : (coins n).Nodup := by
  exact (List.nodup_range (n := n)).map Nat.succ_injective

private theorem mem_coins {x n : ℕ} : x ∈ coins n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [coins, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨x - 1, by omega, by omega⟩

private theorem coins_sum (n : ℕ) : 2 * ((coins n).sum : ℤ) = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coins_append, List.sum_append, List.sum_singleton]
    simp only [Nat.cast_succ, Nat.cast_add]
    nlinarith

private theorem sorted_sum_lower (w : List ℕ) (p : ℕ) (hord : w.Pairwise (· < ·))
    (hmin : ∀ x ∈ w, p ≤ x) :
    (w.length : ℤ) * (2 * (p : ℤ) + (w.length : ℤ) - 1) ≤ 2 * (w.sum : ℤ) := by
  induction w generalizing p with
  | nil => simp
  | cons x w ih =>
    have hpx : p ≤ x := hmin x (by simp)
    have ht := List.pairwise_cons.mp hord
    have hm : ∀ y ∈ w, p + 1 ≤ y := by
      intro y hy
      have := ht.1 y hy
      omega
    have ih' := ih (p + 1) ht.2 hm
    simp only [Nat.cast_add, Nat.cast_one] at ih'
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have hpx' : (p : ℤ) ≤ (x : ℤ) := by exact_mod_cast hpx
    nlinarith

private theorem distinct_positive_sum (w : List ℕ) (hn : w.Nodup)
    (hp : ∀ x ∈ w, 1 ≤ x) :
    (w.length : ℤ) * (w.length + 1) ≤ 2 * (w.sum : ℤ) := by
  let s := w.mergeSort (· ≤ ·)
  have hperm : s.Perm w := List.mergeSort_perm _ _
  have hs : s.Pairwise (· < ·) :=
    ((List.sortedLE_mergeSort (l := w)).sortedLT_of_nodup (hperm.nodup_iff.mpr hn)).pairwise
  have h := sorted_sum_lower s 1 hs (fun x hx => hp x (hperm.mem_iff.mp hx))
  rw [hperm.length_eq, hperm.sum_eq] at h
  norm_num only [Nat.cast_one] at h
  convert h using 1
  ring

private theorem odd_margin_lower (n : ℕ) (hn : 1 ≤ n) (w : List ℕ)
    (hw : w.Perm (coins (2*n-1))) :
    2 * (n : ℤ) - (n : ℤ)^2 ≤ margin w := by
  have hwlen : w.length = 2*n-1 := by simpa [coins] using hw.length_eq
  obtain ⟨u, v, huv, hu, _, hm⟩ := split_winning_path (2*n-1) w hwlen
  have hulen : u.length = n := by omega
  have hperm := huv.trans hw
  have hunod := (List.nodup_append.mp (hperm.nodup_iff.mpr (coins_nodup _))).1
  have huPos : ∀ x ∈ u, 1 ≤ x := by
    intro x hx
    exact (mem_coins.mp (hperm.mem_iff.mp (List.mem_append_left _ hx))).1
  have hsum := distinct_positive_sum u hunod huPos
  rw [hulen] at hsum
  have htotal := hperm.sum_eq
  rw [List.sum_append] at htotal
  have htot := coins_sum (2*n-1)
  have hnat : 1 ≤ 2*n := by omega
  simp only [Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at htot
  have hcast : ((u.sum : ℕ) : ℤ) + (v.sum : ℤ) = ((coins (2*n-1)).sum : ℤ) := by
    exact_mod_cast htotal
  unfold margin
  rw [hwlen, hm]
  nlinarith

private def Alternating (b : ℕ) (w : List ℕ) : Prop :=
  ∀ i, ∀ h : i < w.length, w[i] ≤ b ↔ i % 2 = 0

private def signedScore (b : ℕ) (w : List ℕ) : ℤ :=
  (w.map fun (x : ℕ) => if x ≤ b then (x : ℤ) else -(x : ℤ)).sum

private theorem signed_reverse (b : ℕ) (w : List ℕ) :
    signedScore b w.reverse = signedScore b w := by simp [signedScore]

private theorem reverse_alternating {b : ℕ} {w : List ℕ} (hw : Odd w.length)
    (ha : Alternating b w) : Alternating b w.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse]
  have hval : (w.length - 1 - i) % 2 = i % 2 := by
    obtain ⟨k, hk⟩ := hw
    omega
  rw [ha (w.length - 1 - i) (by omega), hval]

private theorem alternating_tail2 {b c d : ℕ} {w : List ℕ}
    (h : Alternating b (c :: d :: w)) :
    c ≤ b ∧ b < d ∧ Alternating b w := by
  refine ⟨(h 0 (by simp)).mpr rfl, ?_, ?_⟩
  · apply Nat.lt_of_not_ge
    intro hd
    have he := (h 1 (by simp)).mp hd
    omega
  · intro i hi
    have hh := h (i + 2) (by simpa using hi)
    have hmod : (i + 2) % 2 = i % 2 := by omega
    simpa only [List.getElem_cons_succ, hmod] using hh

private theorem alternating_upper (b : ℕ) (w : List ℕ) (ho : Odd w.length)
    (ha : Alternating b w) : margin w ≤ signedScore b w := by
  have hLeft (z : List ℕ) (hz : z.length = w.length) (hza : Alternating b z) :
      (z.headD 0 : ℤ) - play (w.length - 1) z.tail ≤ signedScore b z := by
    cases z with
    | nil =>
      simp at hz
      rw [← hz] at ho
      simp at ho
    | cons c xs =>
      cases xs with
      | nil =>
        have hc : c ≤ b := (hza 0 (by simp)).mpr rfl
        simp [signedScore, hc, ← hz, play]
      | cons d ys =>
        obtain ⟨hc, hd, halt⟩ := alternating_tail2 hza
        have hlt : ys.length < w.length := by simp at hz; omega
        have hodd : Odd ys.length := by
          obtain ⟨k, hk⟩ := ho
          refine ⟨k-1, ?_⟩
          simp at hz
          omega
        have ih := alternating_upper b ys hodd halt
        have hsecond := margin_cons_lower d ys
        have hf : w.length - 1 = (d :: ys).length := by simp at hz ⊢; omega
        rw [hf]
        change (c : ℤ) - margin (d :: ys) ≤ signedScore b (c :: d :: ys)
        have hs : signedScore b (c :: d :: ys) = (c : ℤ) - (d : ℤ) + signedScore b ys := by
          simp [signedScore, hc, Nat.not_le_of_gt hd]
          omega
        rw [hs]
        omega
  have hpos : 0 < w.length := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hrev := hLeft w.reverse (by simp) (reverse_alternating ho ha)
  rw [signed_reverse] at hrev
  have hfront := hLeft w rfl ha
  have he : w.length = (w.length - 1) + 1 := by omega
  unfold margin
  conv_lhs => rw [he]
  rw [play]
  exact max_le hfront hrev
termination_by w.length

private def alternateValue (n i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 + 1 else n + (i / 2 + 1)

private def alternateBoard (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (2*n-1) => alternateValue n i.val

private theorem alternate_board_alt (n : ℕ) : Alternating n (alternateBoard n) := by
  intro i hi
  rw [show (alternateBoard n)[i] = alternateValue n i by simp [alternateBoard]]
  have hib : i < 2*n-1 := by simpa [alternateBoard] using hi
  unfold alternateValue
  split <;> omega

private theorem alternate_board_perm (n : ℕ) : (alternateBoard n).Perm (coins (2*n-1)) := by
  have hn : (alternateBoard n).Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi₀ : i.val % 2 = 0 <;> by_cases hj₀ : j.val % 2 = 0 <;>
      simp [alternateValue, hi₀, hj₀] at h <;> omega
  apply (List.perm_ext_iff_of_nodup hn (coins_nodup _)).mpr
  intro x
  simp only [alternateBoard, List.mem_ofFn, mem_coins]
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    unfold alternateValue
    split <;> omega
  · rintro ⟨hx, hx'⟩
    by_cases h : x ≤ n
    · refine ⟨⟨2 * (x - 1), by omega⟩, ?_⟩
      change alternateValue n (2 * (x - 1)) = x
      unfold alternateValue
      split <;> omega
    · refine ⟨⟨2 * (x - n - 1) + 1, by omega⟩, ?_⟩
      change alternateValue n (2 * (x - n - 1) + 1) = x
      unfold alternateValue
      split <;> omega

private theorem coins_filter (n m : ℕ) (h : n ≤ m) :
    (coins m).filter (fun x => decide (x ≤ n)) = coins n := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases he : n = m + 1
    · subst n
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true ((mem_coins.mp hx).2)
    · have hnm : n ≤ m := by omega
      rw [coins_append, List.filter_append, ih hnm]
      have hh : ¬ m + 1 ≤ n := by omega
      simp [hh]

private theorem signed_score_formula (b : ℕ) (w : List ℕ) :
    signedScore b w = 2 * ((w.filter (fun x => decide (x ≤ b))).sum : ℤ) - (w.sum : ℤ) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ≤ b
    · simp [signedScore, h] at ih ⊢
      omega
    · simp [signedScore, h] at ih ⊢
      omega

private theorem signed_board (n : ℕ) (hn : 1 ≤ n) :
    signedScore n (alternateBoard n) = 2 * (n : ℤ) - (n : ℤ)^2 := by
  rw [signed_score_formula]
  have hp := alternate_board_perm n
  have h₁ := (hp.filter (fun x => decide (x ≤ n))).sum_eq
  rw [coins_filter n (2*n-1) (by omega)] at h₁
  have h₂ := hp.sum_eq
  rw [h₁, h₂]
  have hs := coins_sum n
  have ht := coins_sum (2*n-1)
  have hmul : 1 ≤ 2*n := by omega
  simp only [Nat.cast_sub hmul, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at ht
  nlinarith

private theorem worst_odd (n : ℕ) (hn : 1 ≤ n) :
    worst (2*n-1) = 2 * (n : ℤ) - (n : ℤ)^2 := by
  apply le_antisymm
  · have hOdd : Odd (alternateBoard n).length := by
      refine ⟨n-1, ?_⟩
      simp only [alternateBoard, List.length_ofFn]
      omega
    have hc := alternating_upper n (alternateBoard n) hOdd (alternate_board_alt n)
    rw [signed_board n hn] at hc
    have hm : margin (alternateBoard n) ∈ scores (2*n-1) :=
      mem_scores.mpr ⟨_, alternate_board_perm n, rfl⟩
    exact (Finset.min'_le _ _ hm).trans hc
  · obtain ⟨w, hw, hv⟩ := mem_scores.mp (worst_mem_scores (2*n-1))
    rw [← hv]
    exact odd_margin_lower n hn w hw

private def compress (c x : ℕ) : ℕ := if c < x then x - 1 else x

private theorem compressed_perm (n c : ℕ) (w : List ℕ)
    (hp : (c :: w).Perm (coins (n + 1))) :
    (w.map (compress c)).Perm (coins n) := by
  have hd := List.nodup_cons.mp (hp.nodup_iff.mpr (coins_nodup _))
  have hc : 1 ≤ c ∧ c ≤ n + 1 := mem_coins.mp (hp.mem_iff.mp (by simp))
  have hw (x : ℕ) : x ∈ w ↔ 1 ≤ x ∧ x ≤ n + 1 ∧ x ≠ c := by
    constructor
    · intro hx
      have h := mem_coins.mp (hp.mem_iff.mp (List.mem_cons_of_mem _ hx))
      exact ⟨h.1, h.2, fun he => hd.1 (he ▸ hx)⟩
    · rintro ⟨hx, hy, hne⟩
      have hh := hp.mem_iff.mpr (mem_coins.mpr ⟨hx, hy⟩)
      exact (List.mem_cons.mp hh).resolve_left hne
  have hNodup : (w.map (compress c)).Nodup := by
    apply List.Nodup.map_on _ hd.2
    intro x hx y hy he
    obtain ⟨_, _, hxc⟩ := (hw x).mp hx
    obtain ⟨_, _, hyc⟩ := (hw y).mp hy
    by_cases hx' : c < x <;> by_cases hy' : c < y <;>
      simp [compress, hx', hy'] at he <;> omega
  apply (List.perm_ext_iff_of_nodup hNodup (coins_nodup _)).mpr
  intro y
  rw [List.mem_map, mem_coins]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := (hw x).mp hx
    unfold compress
    split <;> omega
  · rintro ⟨hy, hyn⟩
    by_cases h : y < c
    · refine ⟨y, (hw y).mpr (by omega), ?_⟩
      simp [compress, show ¬ c < y by omega]
    · refine ⟨y+1, (hw (y+1)).mpr (by omega), ?_⟩
      simp [compress, show c < y + 1 by omega]

private theorem compress_adjustment (c : ℕ) (w : List ℕ) :
    adjustment (compress c) w = ((w.filter (fun x => decide (c < x))).length : ℤ) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hsum : adjustment (compress c) (x :: xs) =
        |(x : ℤ) - (compress c x : ℤ)| + adjustment (compress c) xs := rfl
    rw [hsum, ih]
    by_cases hx : c < x
    · have hone : |(x : ℤ) - ((x - 1 : ℕ) : ℤ)| = 1 := by
        rw [Nat.cast_sub (show 1 ≤ x by omega)]
        simp
      simp [List.filter, compress, hx, hone, Nat.cast_succ, add_comm]
    · simp [List.filter, compress, hx]

private theorem high_count (n c : ℕ) (w : List ℕ)
    (hp : (c :: w).Perm (coins (n + 1))) :
    (w.filter (fun x => decide (c < x))).length = n + 1 - c := by
  have hc : c ≤ n + 1 := (mem_coins.mp (hp.mem_iff.mp (by simp))).2
  have hperm := (hp.filter (fun x => decide (c < x))).length_eq
  have hsplit := List.length_eq_length_filter_add (l := coins (n+1)) (fun x => decide (x ≤ c))
  rw [coins_filter c (n+1) hc] at hsplit
  have hpred : (fun (x : ℕ) => !(decide (x ≤ c))) = (fun x => decide (c < x)) := by
    funext x
    by_cases hx : x ≤ c <;> simp [hx, show c < x ↔ ¬ x ≤ c by omega]
  rw [hpred] at hsplit
  have hlength (k : ℕ) : (coins k).length = k := by simp [coins]
  rw [hlength, hlength] at hsplit
  simp at hperm
  omega

private theorem take_endpoint_upper (n c : ℕ) (w : List ℕ)
    (hp : (c :: w).Perm (coins (n + 1))) :
    (c : ℤ) - margin w ≤ (n : ℤ) + 1 - worst n := by
  have hmem : margin (w.map (compress c)) ∈ scores n :=
    mem_scores.mpr ⟨_, compressed_perm n c w hp, rfl⟩
  have hlow : worst n ≤ margin (w.map (compress c)) := Finset.min'_le _ _ hmem
  have hLip := (abs_le.mp (margin_lipschitz (compress c) w)).1
  rw [compress_adjustment, high_count n c w hp] at hLip
  have hc : c ≤ n + 1 := (mem_coins.mp (hp.mem_iff.mp (by simp))).2
  rw [Nat.cast_sub hc, Nat.cast_add, Nat.cast_one] at hLip
  omega

private theorem best_upper (n : ℕ) : best (n + 1) ≤ (n : ℤ) + 1 - worst n := by
  obtain ⟨w, hp, hm⟩ := mem_scores.mp (best_mem_scores (n+1))
  have hlen : w.length = n + 1 := by simpa [coins] using hp.length_eq
  have turn (z : List ℕ) (hz : z.Perm (coins (n+1))) :
      (z.headD 0 : ℤ) - play n z.tail ≤ (n : ℤ) + 1 - worst n := by
    have hl : z.length = n + 1 := by simpa [coins] using hz.length_eq
    cases z with
    | nil => simp at hl
    | cons c xs =>
      have h' : xs.length = n := by simpa using hl
      simpa [margin, h'] using take_endpoint_upper n c xs hz
  rw [← hm]
  unfold margin
  rw [hlen, play]
  exact max_le (turn w hp) (turn w.reverse (w.reverse_perm.trans hp))

private theorem best_lower (n : ℕ) : (n : ℤ) + 1 - worst n ≤ best (n + 1) := by
  obtain ⟨w, hp, hm⟩ := mem_scores.mp (worst_mem_scores n)
  have hperm : ((n + 1) :: w).Perm (coins (n + 1)) := by
    rw [coins_append]
    exact (hp.cons (n+1)).trans (List.perm_append_comm (l₁ := [n+1]) (l₂ := coins n))
  have hmem : margin ((n+1) :: w) ∈ scores (n+1) := mem_scores.mpr ⟨_, hperm, rfl⟩
  have hmax : margin ((n+1) :: w) ≤ best (n+1) := Finset.le_max' _ _ hmem
  have h := (margin_cons_lower (n+1) w).trans hmax
  rw [← hm]
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a276168.main := by
  refine ⟨worst_odd, ?_⟩
  intro n _
  have h := le_antisymm (best_upper n) (best_lower n)
  omega
