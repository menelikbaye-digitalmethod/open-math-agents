import OMAStatements.S_mo_506584
import Mathlib

/-! The Kostka dominance inequality from Greene shape and the RSK count.

The proof uses a one-bit coupling obtained by matching parentheses cyclically.
Lifting it to disjoint increasing-subsequence covers handles a unit transfer
between the first two letters. The Bender–Knuth involution on the catalogue
tableaux and the fixed-content RSK count allow any pair of letters to be moved
to those positions. A chain of unit transfers handles dominance.
-/

/-!
Deterministic use of the two smallest symbols in O'Donnell and Wright, Section 7.
A cover uses `some color` for selected positions and `none` for omitted positions.
-/

namespace CoverTransport

private def isCover {n r : ℕ} (word : Fin n → ℕ) (mark : Fin n → Option (Fin r)) : Prop :=
  ∀ i j color, i < j → mark i = some color → mark j = some color → word i ≤ word j

private def selected {n r : ℕ} (mark : Fin n → Option (Fin r)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (mark i).isSome = true

private def intervalLISLE {n : ℕ} (old new : Fin n → ℕ) : Prop :=
  ∀ lower upper : ℕ, ∀ S : Finset (Fin n),
    (∀ i ∈ S, lower ≤ i.val ∧ i.val < upper ∧ old i < 2) → MonotoneOn old ↑S →
      ∃ T : Finset (Fin n),
        (∀ i ∈ T, lower ≤ i.val ∧ i.val < upper ∧ new i < 2) ∧
        MonotoneOn new ↑T ∧ S.card ≤ T.card

set_option maxHeartbeats 1000000 in
theorem replace_at_cuts {n r : ℕ} (old new : Fin n → ℕ)
    (hsame : ∀ i, 2 ≤ old i → new i = old i) (hlow : ∀ i, old i < 2 ↔ new i < 2)
    (hlis : intervalLISLE old new) (mark : Fin n → Option (Fin r)) (hmark : isCover old mark)
    (first second : Fin r) (cut upper : ℕ) (hcut : cut ≤ upper)
    (hdistinct : cut = 0 ∨ first ≠ second)
    (hchosen : ∀ i ∈ selected mark, old i < 2 → cut ≤ i.val →
      mark i = some first ∧ i.val < upper)
    (hfirst : ∀ i, 2 ≤ old i → mark i = some first → upper ≤ i.val)
    (hsecond : ∀ i, 2 ≤ old i → mark i = some second → cut ≤ i.val) :
    ∃ mark' : Fin n → Option (Fin r),
      isCover new mark' ∧ (selected mark).card ≤ (selected mark').card := by
  classical
  let High := (selected mark).filter fun i => 2 ≤ old i
  let Prefix := Finset.univ.filter fun i : Fin n => i.val < cut ∧ old i < 2
  let Slice := (selected mark).filter fun i => cut ≤ i.val ∧ old i < 2
  have slice_mem {i : Fin n} (hi : i ∈ Slice) := Finset.mem_filter.mp hi
  have slice_lim : ∀ i ∈ Slice, cut ≤ i.val ∧ i.val < upper ∧ old i < 2 := by
    intro i hi
    obtain ⟨hm, hc, hl⟩ := slice_mem hi
    exact ⟨hc, (hchosen i hm hl hc).2, hl⟩
  have slice_inc : MonotoneOn old ↑Slice := by
    intro i hi j hj hij
    obtain ⟨him, hic, hil⟩ := slice_mem (Finset.mem_coe.mp hi)
    obtain ⟨hjm, hjc, hjl⟩ := slice_mem (Finset.mem_coe.mp hj)
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact hmark i j first hij (hchosen i him hil hic).1 (hchosen j hjm hjl hjc).1
  obtain ⟨T, hT, hTinc, hTcard⟩ := hlis cut upper Slice slice_lim slice_inc
  let mark' : Fin n → Option (Fin r) := fun i =>
    if old i < 2 then
      if i.val < cut then some (if new i = 0 then first else second)
      else if i ∈ T then some first else none
    else mark i
  have mkHigh {i : Fin n} (hi : 2 ≤ old i) : mark' i = mark i := by
    dsimp only [mark']
    rw [if_neg (not_lt_of_ge hi)]
  have mkPrefix {i : Fin n} (hi : old i < 2) (hc : i.val < cut) :
      mark' i = some (if new i = 0 then first else second) := by
    dsimp only [mark']
    rw [if_pos hi, if_pos hc]
  have mkT {i : Fin n} (hi : i ∈ T) : mark' i = some first := by
    obtain ⟨hc, _, hl⟩ := hT i hi
    dsimp only [mark']
    rw [if_pos ((hlow i).mpr hl), if_neg (not_lt_of_ge hc), if_pos hi]
  have lowCase {i : Fin n} {color : Fin r} (hi : old i < 2) (hm : mark' i = some color) :
      (i.val < cut ∧ (new i = 0 ∧ color = first ∨ new i = 1 ∧ color = second)) ∨
        (i ∈ T ∧ color = first) := by
    by_cases hc : i.val < cut
    · left
      refine ⟨hc, ?_⟩
      rw [mkPrefix hi hc] at hm
      by_cases hzero : new i = 0
      · exact Or.inl ⟨hzero, (by simpa [hzero] using hm.symm)⟩
      · have hl := (hlow i).mp hi
        exact Or.inr ⟨by omega, (by simpa [hzero] using hm.symm)⟩
    · right
      by_cases ht : i ∈ T
      · exact ⟨ht, Option.some.inj (hm.symm.trans (mkT ht))⟩
      · dsimp only [mark'] at hm
        rw [if_pos hi, if_neg hc, if_neg ht] at hm
        contradiction
  refine ⟨mark', ?_, ?_⟩
  · intro i j color hij hi hj
    by_cases hil : old i < 2 <;> by_cases hjl : old j < 2
    · rcases lowCase hil hi with ⟨ic, ⟨iz, _⟩ | ⟨io, icol⟩⟩ | ⟨iT, icol⟩
      · omega
      · rcases lowCase hjl hj with ⟨jc, ⟨jz, jcol⟩ | ⟨jo, _⟩⟩ | ⟨_, jcol⟩
        · exact False.elim (hdistinct.elim (by omega) (fun hn => hn (jcol.symm.trans icol)))
        · omega
        · exact False.elim (hdistinct.elim (by omega) (fun hn => hn (jcol.symm.trans icol)))
      · rcases lowCase hjl hj with ⟨jc, _⟩ | ⟨jT, _⟩
        · have ic := (hT i iT).1
          have hij' : i.val < j.val := hij
          omega
        · exact hTinc (Finset.mem_coe.mpr iT) (Finset.mem_coe.mpr jT) hij.le
    · have ha := (hlow i).mp hil
      have hb := hsame j (Nat.le_of_not_lt hjl)
      omega
    · have hiHigh := Nat.le_of_not_lt hil
      have hiOld : mark i = some color := (mkHigh hiHigh).symm.trans hi
      have hij' : i.val < j.val := hij
      rcases lowCase hjl hj with ⟨jc, ⟨_, jcol⟩ | ⟨_, jcol⟩⟩ | ⟨jT, jcol⟩
      · have hb := hfirst i hiHigh (hiOld.trans (congrArg some jcol))
        omega
      · have hb := hsecond i hiHigh (hiOld.trans (congrArg some jcol))
        omega
      · have hb := hfirst i hiHigh (hiOld.trans (congrArg some jcol))
        have hl := (hT j jT).2.1
        omega
    · have hiHigh := Nat.le_of_not_lt hil
      have hjHigh := Nat.le_of_not_lt hjl
      rw [hsame i hiHigh, hsame j hjHigh]
      exact hmark i j color hij ((mkHigh hiHigh).symm.trans hi) ((mkHigh hjHigh).symm.trans hj)
  · have selectedOld : selected mark ⊆ High ∪ (Prefix ∪ Slice) := by
      intro i hi
      by_cases hl : old i < 2
      · apply Finset.mem_union.mpr
        right
        by_cases hc : i.val < cut
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_lt hc, hl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_lt hl⟩)
    have selectedNew : High ∪ (Prefix ∪ T) ⊆ selected mark' := by
      intro i hi
      rcases Finset.mem_union.mp hi with high | other
      · obtain ⟨hm, hh⟩ := Finset.mem_filter.mp high
        simpa [selected, mkHigh hh] using hm
      · rcases Finset.mem_union.mp other with before | middle
        · obtain ⟨_, hc, hl⟩ := Finset.mem_filter.mp before
          simp [selected, mkPrefix hl hc]
        · simp [selected, mkT middle]
    have hd₁ : Disjoint Prefix Slice := Finset.disjoint_left.mpr fun i hp hs =>
      (not_lt_of_ge (slice_mem hs).2.1) (Finset.mem_filter.mp hp).2.1
    have hd₂ : Disjoint Prefix T := Finset.disjoint_left.mpr fun i hp ht =>
      (not_lt_of_ge (hT i ht).1) (Finset.mem_filter.mp hp).2.1
    have high_disjoint (S : Finset (Fin n)) (hS : ∀ i ∈ S, old i < 2) : Disjoint High S :=
      Finset.disjoint_left.mpr fun i hh hs => (not_lt_of_ge (Finset.mem_filter.mp hh).2) (hS i hs)
    have hd₃ : Disjoint High (Prefix ∪ Slice) := high_disjoint _ fun i hi =>
      (Finset.mem_union.mp hi).elim (fun hp => (Finset.mem_filter.mp hp).2.2) (fun hs => (slice_mem hs).2.2)
    have hd₄ : Disjoint High (Prefix ∪ T) := high_disjoint _ fun i hi =>
      (Finset.mem_union.mp hi).elim (fun hp => (Finset.mem_filter.mp hp).2.2) (fun ht => (hlow i).mpr (hT i ht).2.2)
    calc
      (selected mark).card ≤ (High ∪ (Prefix ∪ Slice)).card := Finset.card_le_card selectedOld
      _ = High.card + (Prefix.card + Slice.card) := by rw [Finset.card_union_of_disjoint hd₃, Finset.card_union_of_disjoint hd₁]
      _ ≤ High.card + (Prefix.card + T.card) := by omega
      _ = (High ∪ (Prefix ∪ T)).card := by rw [Finset.card_union_of_disjoint hd₄, Finset.card_union_of_disjoint hd₂]
      _ ≤ (selected mark').card := Finset.card_le_card selectedNew

set_option maxHeartbeats 1200000 in
/-- Keeping the larger letters fixed, binary substring dominance lifts to all cover sizes. -/
theorem lift {n r : ℕ} (old new : Fin n → ℕ)
    (hsame : ∀ i, 2 ≤ old i → new i = old i) (hlow : ∀ i, old i < 2 ↔ new i < 2)
    (hlis : intervalLISLE old new) (mark : Fin n → Option (Fin r)) (hmark : isCover old mark) :
    ∃ mark' : Fin n → Option (Fin r),
      isCover new mark' ∧ (selected mark).card ≤ (selected mark').card := by
  classical
  let L := (selected mark).filter fun i => old i < 2
  have mark_selected {i : Fin n} (hi : i ∈ selected mark) : ∃ c, mark i = some c := by
    unfold selected at hi
    cases h : mark i with
    | none => simp [h] at hi
    | some c => exact ⟨c, rfl⟩
  have selected_of_mark {i : Fin n} {c : Fin r} (hi : mark i = some c) : i ∈ selected mark := by
    simp [selected, hi]
  by_cases hL : L.Nonempty
  · let j := L.max' hL
    obtain ⟨hjmark, hjlow⟩ := Finset.mem_filter.mp (L.max'_mem hL)
    obtain ⟨first, hjfirst⟩ := mark_selected hjmark
    have upper_bound (i : Fin n) (hi : i ∈ L) : i.val < j.val + 1 := by
      have h : i.val ≤ j.val := L.le_max' i hi
      omega
    have high_after (k : Fin n) {c : Fin r} (hk : old k < 2) (hkc : mark k = some c) :
        ∀ i, 2 ≤ old i → mark i = some c → k.val + 1 ≤ i.val := by
      intro i hi hic
      by_contra! hno
      rcases eq_or_lt_of_le (show i ≤ k from by change i.val ≤ k.val; omega) with rfl | hil
      · omega
      · have h := hmark i k c hil hic hkc
        omega
    let M := L.filter fun i => mark i ≠ some first
    by_cases hM : M.Nonempty
    · let k := M.max' hM
      obtain ⟨hkL, hknot⟩ := Finset.mem_filter.mp (M.max'_mem hM)
      obtain ⟨hkmark, hklow⟩ := Finset.mem_filter.mp hkL
      obtain ⟨second, hksecond⟩ := mark_selected hkmark
      have distinct : first ≠ second := fun e => hknot (hksecond.trans (congrArg some e.symm))
      have cut_le : k.val + 1 ≤ j.val + 1 := by
        have h := upper_bound k hkL
        omega
      refine replace_at_cuts old new hsame hlow hlis mark hmark first second
        (k.val + 1) (j.val + 1) cut_le (Or.inr distinct) ?_
        (high_after j hjlow hjfirst) (high_after k hklow hksecond)
      intro i hi hilow hcut
      have hmem : i ∈ L := Finset.mem_filter.mpr ⟨hi, hilow⟩
      refine ⟨?_, upper_bound i hmem⟩
      by_contra hc
      have hm : i ∈ M := Finset.mem_filter.mpr ⟨hmem, hc⟩
      have hle : i.val ≤ k.val := M.le_max' i hm
      omega
    · refine replace_at_cuts old new hsame hlow hlis mark hmark first first 0 (j.val + 1)
        (Nat.zero_le _) (Or.inl rfl) ?_ (high_after j hjlow hjfirst) (fun i _ _ => Nat.zero_le _)
      intro i hi hilow _
      have hmem : i ∈ L := Finset.mem_filter.mpr ⟨hi, hilow⟩
      refine ⟨?_, upper_bound i hmem⟩
      by_contra hc
      exact hM ⟨i, Finset.mem_filter.mpr ⟨hmem, hc⟩⟩
  · refine ⟨mark, ?_, le_rfl⟩
    intro i j c hij hi hj
    have hasHigh {k : Fin n} (hk : mark k = some c) : 2 ≤ old k := by
      by_contra! hklow
      exact hL ⟨k, Finset.mem_filter.mpr ⟨selected_of_mark hk, hklow⟩⟩
    rw [hsame i (hasHigh hi), hsame j (hasHigh hj)]
    exact hmark i j c hij hi hj

end CoverTransport

/-! A downwards bit flip at zero parenthesis height preserves every interval's LIS. -/

namespace SafeBinaryFlip

private def symbols {n : ℕ} (word : Fin n → ℕ) (start stop : ℕ) (symbol : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => start ≤ i.val ∧ i.val < stop ∧ word i = symbol

set_option maxHeartbeats 1000000 in
theorem preserves {n : ℕ} (old : Fin n → ℕ) (j : Fin n)
    (hbinary : ∀ i, old i < 2) (hj : old j = 1)
    (hbalance : ∀ start ≤ j.val,
      (symbols old start j.val 1).card ≤ (symbols old start j.val 0).card) :
    CoverTransport.intervalLISLE old (Function.update old j 0) := by
  classical
  let new := Function.update old j 0
  have hnew (i : Fin n) : new i < 2 := by
    by_cases h : i = j
    · subst i
      simp [new]
    · simpa [new, Function.update_of_ne h] using hbinary i
  intro lower upper S hS hmono
  by_cases hjS : j ∈ S
  · let ones := S.filter (fun i => i ≤ j ∧ old i = 1)
    have hones : ones.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hjS, le_rfl, hj⟩⟩
    let first := ones.min' hones
    have hfmem : first ∈ ones := ones.min'_mem hones
    obtain ⟨hfS, hfj, hfone⟩ := Finset.mem_filter.mp hfmem
    let kept := S.filter fun i => i < first ∨ j ≤ i
    let removed := S.filter fun i => first ≤ i ∧ i < j
    let zeros := symbols old first.val j.val 0
    have hrsub : removed ⊆ symbols old first.val j.val 1 := by
      intro i hi
      obtain ⟨hiS, hfi, hij⟩ := Finset.mem_filter.mp hi
      have hge := hmono (Finset.mem_coe.mpr hfS) (Finset.mem_coe.mpr hiS) hfi
      have hOne : old i = 1 := by have := hbinary i; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi, hij, hOne⟩
    have hpart : S = kept ∪ removed := by
      ext i
      simp only [kept, removed, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        by_cases hif : i < first
        · exact Or.inl ⟨hi, Or.inl hif⟩
        · by_cases hij : i < j
          · exact Or.inr ⟨hi, le_of_not_gt hif, hij⟩
          · exact Or.inl ⟨hi, Or.inr (le_of_not_gt hij)⟩
      · exact fun h => h.elim And.left And.left
    have disjoint (middle : Finset (Fin n)) (lim : ∀ i ∈ middle, first ≤ i ∧ i < j) :
        Disjoint kept middle := Finset.disjoint_left.mpr fun i hk hm => by
      obtain ⟨hfi, hij⟩ := lim i hm
      exact ((Finset.mem_filter.mp hk).2).elim (not_lt_of_ge hfi) (not_le_of_gt hij)
    have rz : removed.card ≤ zeros.card :=
      (Finset.card_le_card hrsub).trans (hbalance first.val hfj)
    have hranges {i : Fin n} (hz : i ∈ zeros) : first ≤ i ∧ i < j ∧ old i = 0 :=
      (Finset.mem_filter.mp hz).2
    refine ⟨kept ∪ zeros, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hk | hz
      · exact ⟨(hS _ (Finset.mem_filter.mp hk).1).1, (hS _ (Finset.mem_filter.mp hk).1).2.1, hnew i⟩
      · obtain ⟨hfi, hij, _⟩ := hranges hz
        have hfi' : first.val ≤ i.val := hfi
        have hij' : i.val < j.val := hij
        exact ⟨(hS _ hfS).1.trans hfi', hij'.trans (hS _ hjS).2.1, hnew i⟩
    · have zeroOnLeft {i : Fin n} (hi : i ∈ kept ∪ zeros) (hij : i ≤ j) : new i = 0 := by
        by_cases e : i = j
        · subst i
          simp [new]
        have hlt := lt_of_le_of_ne hij e
        rw [show new i = old i from Function.update_of_ne e _ _]
        rcases Finset.mem_union.mp hi with hk | hz
        · obtain ⟨hiS, hbefore | hafter⟩ := Finset.mem_filter.mp hk
          · by_contra hn
            have hone : old i = 1 := by have := hbinary i; omega
            have hiO : i ∈ ones := Finset.mem_filter.mpr ⟨hiS, hij, hone⟩
            exact (not_le_of_gt hbefore) (ones.min'_le i hiO)
          · exact False.elim ((not_le_of_gt hlt) hafter)
        · exact (hranges hz).2.2
      have oneOnRight {i : Fin n} (hi : i ∈ kept ∪ zeros) (hji : j < i) : new i = 1 := by
        rw [show new i = old i from Function.update_of_ne hji.ne.symm _ _]
        rcases Finset.mem_union.mp hi with hk | hz
        · have hiS := (Finset.mem_filter.mp hk).1
          have hge := hmono (Finset.mem_coe.mpr hjS) (Finset.mem_coe.mpr hiS) hji.le
          have hlt := hbinary i
          omega
        · exact False.elim ((not_lt_of_ge hji.le) (hranges hz).2.1)
      intro i hi k hk hik
      change new i ≤ new k
      by_cases h : i ≤ j
      · rw [zeroOnLeft (Finset.mem_coe.mp hi) h]
        exact Nat.zero_le _
      · have hji := lt_of_not_ge h
        rw [oneOnRight (Finset.mem_coe.mp hi) hji, oneOnRight (Finset.mem_coe.mp hk) (hji.trans_le hik)]
    · rw [hpart, Finset.card_union_of_disjoint (disjoint removed fun _ h => (Finset.mem_filter.mp h).2),
        Finset.card_union_of_disjoint (disjoint zeros fun _ h => ⟨(hranges h).1, (hranges h).2.1⟩)]
      exact Nat.add_le_add_left rz _
  · have unchanged {i : Fin n} (hi : i ∈ S) : new i = old i := by
      have hne : i ≠ j := fun h => hjS (h ▸ hi)
      exact Function.update_of_ne hne _ _
    refine ⟨S, ?_, ?_, le_rfl⟩
    · intro i hi
      change lower ≤ i.val ∧ i.val < upper ∧ new i < 2
      rw [unchanged hi]
      exact hS _ hi
    · intro i hi k hk hik
      change new i ≤ new k
      rw [unchanged (Finset.mem_coe.mp hi), unchanged (Finset.mem_coe.mp hk)]
      exact hmono hi hk hik

end SafeBinaryFlip

/-! The canonical nonnegative circular scan of a binary word. -/

namespace CyclicStack

private def step (h : ℕ) (bit : Bool) : ℕ := if bit then h + 1 else h - 1

private def drift (bit : Bool) : ℤ := if bit then 1 else -1

private def run (w : List Bool) (h : ℕ) : ℕ := w.foldl step h

private def total (w : List Bool) : ℤ := (w.map drift).sum

theorem run_append (u v : List Bool) (h : ℕ) : run (u ++ v) h = run v (run u h) := by
  simp [run]

theorem total_append (u v : List Bool) : total (u ++ v) = total u + total v := by
  simp [total]

private theorem step_max (h : ℕ) (bit : Bool) : (step h bit : ℤ) = max 0 ((h : ℤ) + drift bit) := by
  cases bit <;> simp [step, drift] <;> omega

theorem finish (w : List Bool) (h : ℕ) :
    (run w h : ℤ) = max (run w 0 : ℤ) ((h : ℤ) + total w) := by
  induction w using List.reverseRecOn with
  | nil => simp [run, total]
  | append_singleton w bit ih =>
    rw [run_append, run_append, total_append]
    have hs : total [bit] = drift bit := by simp [total]
    rw [hs]
    change (step (run w h) bit : ℤ) = max (step (run w 0) bit : ℤ)
      ((h : ℤ) + (total w + drift bit))
    rw [step_max, step_max, ih]
    omega

theorem monotone_start (w : List Bool) : Monotone (run w) := by
  intro a b hab
  have eq₁ := finish w a
  have eq₂ := finish w b
  omega

theorem from_zero_fixed (w : List Bool) (htotal : total w ≤ 0) :
    run w (run w 0) = run w 0 := by
  have h := finish w (run w 0)
  omega

theorem shift_down (w : List Bool) (h : ℕ)
    (hpos : ∀ k ≤ w.length, 0 < run (w.take k) h) : run w (h - 1) = run w h - 1 := by
  induction w generalizing h with
  | nil => rfl
  | cons bit w ih =>
    have hh : 0 < h := by simpa [run] using hpos 0 (Nat.zero_le _)
    have hs : 0 < step h bit := by simpa [run] using hpos 1 (by simp)
    have hf : step (h - 1) bit = step h bit - 1 := by
      cases bit <;> simp [step] at *
      all_goals omega
    change run w (step (h - 1) bit) = run w (step h bit) - 1
    rw [hf]
    apply ih
    intro k hk
    have hpre := hpos (k + 1) (by simpa using Nat.succ_le_succ hk)
    simpa [List.take_succ_cons, run] using hpre

theorem touches_zero (w : List Bool) (htotal : total w ≤ 0) :
    ∃ k ≤ w.length, run (w.take k) (run w 0) = 0 := by
  by_contra! h
  let a := run w 0
  have shift := shift_down w a (fun k hk => Nat.pos_of_ne_zero (h k hk))
  have hx : 0 < a := Nat.pos_of_ne_zero (by simpa [a, run] using h 0 (Nat.zero_le _))
  have fixed : run w a = a := from_zero_fixed w htotal
  rw [fixed] at shift
  have lower : a ≤ run w (a - 1) := monotone_start w (Nat.zero_le _)
  omega

theorem unique_cycle (w : List Bool) {a b : ℕ}
    (ha : run w a = a) (hb : run w b = b)
    (hza : ∃ k ≤ w.length, run (w.take k) a = 0)
    (hzb : ∃ k ≤ w.length, run (w.take k) b = 0) : a = b := by
  have of_order {x y : ℕ} (hxy : x ≤ y) (hx : run w x = x) (hy : run w y = y)
      (hz : ∃ k ≤ w.length, run (w.take k) y = 0) : x = y := by
    obtain ⟨k, _, hzero⟩ := hz
    have hxzero : run (w.take k) x = 0 := Nat.eq_zero_of_le_zero
      (hzero ▸ monotone_start (w.take k) hxy)
    rw [← hx, ← hy, ← List.take_append_drop k w, run_append, run_append, hxzero, hzero]
  rcases le_total a b with hab | hba
  · exact of_order hab ha hb hzb
  · exact (of_order hba hb ha hza).symm

theorem zero_implies_suffix (w : List Bool) (h : ℕ) (hz : run w h = 0) (k : ℕ) :
    total (w.drop k) ≤ 0 := by
  have hsplit : run (w.drop k) (run (w.take k) h) = 0 := by
    rw [← run_append, List.take_append_drop]
    exact hz
  have hformula := finish (w.drop k) (run (w.take k) h)
  rw [hsplit] at hformula
  omega

theorem at_cut (u v : List Bool) (hnet : total (u ++ v) ≤ 0) :
    run (v ++ u) 0 = run u (run (u ++ v) 0) := by
  simp only [run_append, total_append] at *
  have h₁ := finish u (run v 0)
  have h₂ := finish u (run v (run u 0))
  have h₃ := finish v (run u 0)
  omega

theorem safe_cut (u v : List Bool) (hnet : total (u ++ v) ≤ 0)
    (hz : run (v ++ u) 0 = 0) : run u 0 = 0 := by
  have h := monotone_start u (Nat.zero_le (run (u ++ v) 0))
  rw [← at_cut u v hnet, hz] at h
  exact Nat.eq_zero_of_le_zero h

private def freeCount (w : List Bool) (h : ℕ) : ℕ :=
  match w with
  | [] => 0
  | b :: v => (if !b && h == 0 then 1 else 0) + freeCount v (step h b)

theorem conservation (w : List Bool) (h : ℕ) :
    (run w h : ℤ) = (h : ℤ) + total w + (freeCount w h : ℤ) := by
  induction w generalizing h with
  | nil => simp [run, total, freeCount]
  | cons b w ih =>
    change (run w (step h b) : ℤ) = (h : ℤ) + total (b :: w) + (freeCount (b :: w) h : ℤ)
    rw [ih]
    cases b <;> by_cases hz : h = 0 <;> simp [total, freeCount, step, drift, hz] <;> omega

theorem total_counts (w : List Bool) : total w = (w.count true : ℤ) - (w.count false : ℤ) := by
  induction w with
  | nil => simp [total]
  | cons b w ih =>
    have he : total (b :: w) = drift b + total w := by simp [total]
    rw [he, ih]
    cases b <;> simp [drift] <;> omega

theorem cyclic_free_count (w : List Bool) (h : ℕ) (hfixed : run w h = h) :
    freeCount w h = w.count false - w.count true := by
  have he := conservation w h
  rw [hfixed, total_counts] at he
  omega

theorem free_append (u v : List Bool) (h : ℕ) :
    freeCount (u ++ v) h = freeCount u h + freeCount v (run u h) := by
  have h₁ := conservation u h
  have h₂ := conservation v (run u h)
  have h₃ := conservation (u ++ v) h
  rw [run_append, total_append] at h₃
  omega

end CyclicStack

/-! Cutting a stack scan at its first return or its first free zero. -/

namespace PrimitiveExcursions

open CyclicStack

private def dyck (w : List Bool) : Prop := run w 0 = 0 ∧ total w = 0

private theorem no_free_before_zero {w : List Bool} {h : ℕ}
    (hpos : ∀ k ≤ w.length, 0 < run (w.take k) h) : freeCount w h = 0 := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    have hh : h ≠ 0 := (show 0 < h by simpa [run] using hpos 0 (Nat.zero_le _)).ne'
    have ht : ∀ k ≤ w.length, 0 < run (w.take k) (step h b) := by
      intro k hk
      simpa [List.take_succ_cons, run] using hpos (k + 1) (by simpa using Nat.succ_le_succ hk)
    simp [freeCount, hh, ih ht]

theorem first_return (w : List Bool) (h : ℕ) (hpos : 0 < h) (hend : run w h = 0) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ run D h = 1 ∧
      (∀ k ≤ D.length, 0 < run (D.take k) h) ∧ run tail 0 = 0 := by
  induction w generalizing h with
  | nil => simp [run] at hend; omega
  | cons b w ih =>
    have htail : run w (step h b) = 0 := hend
    by_cases hs : step h b = 0
    · have hb : b = false := by cases b <;> simp [step] at hs ⊢
      subst b
      have hone : h = 1 := by simp [step] at hs; omega
      exact ⟨[], w, rfl, hone, fun k _ => by simpa [run] using hpos, hs ▸ htail⟩
    · obtain ⟨D, tail, hshape, hD, hp, ht⟩ := ih (step h b) (Nat.pos_of_ne_zero hs) htail
      refine ⟨b :: D, tail, by simp [hshape], hD, ?_, ht⟩
      intro k hk
      cases k with
      | zero => exact hpos
      | succ k => exact hp k (by simpa using hk)

theorem opened_excursion {w : List Bool} (h : run (true :: w) 0 = 0) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ dyck D ∧ run tail 0 = 0 := by
  have hclosed : run w 1 = 0 := h
  obtain ⟨D, tail, he, hend, hpos, htail⟩ := first_return w 1 (by decide) hclosed
  have h0 : run D 0 = 0 := by simpa [hend] using shift_down D 1 hpos
  have hfree := no_free_before_zero hpos
  have hc := conservation D 1
  rw [hend, hfree] at hc
  exact ⟨D, tail, he, ⟨h0, by omega⟩, htail⟩

theorem first_free (w : List Bool) (h : ℕ) (hfree : 0 < freeCount w h) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ run D h = 0 ∧ freeCount D h = 0 := by
  induction w generalizing h with
  | nil => simp [freeCount] at hfree
  | cons b w ih =>
    by_cases hb : b = false ∧ h = 0
    · obtain ⟨rfl, rfl⟩ := hb
      exact ⟨[], w, rfl, rfl, rfl⟩
    · have hfree' : 0 < freeCount w (step h b) := by
        cases b
        · have hne : h ≠ 0 := fun he => hb ⟨rfl, he⟩
          simpa [freeCount, hne] using hfree
        · simpa [freeCount] using hfree
      obtain ⟨D, tail, hshape, hD, ht⟩ := ih _ hfree'
      refine ⟨b :: D, tail, by simp [hshape], hD, ?_⟩
      cases b
      · have hne : h ≠ 0 := fun he => hb ⟨rfl, he⟩
        simp [freeCount, hne, ht]
      · simp [freeCount, ht]

theorem free_prefix_dyck {w : List Bool} (h : 0 < freeCount w 0) :
    ∃ D tail : List Bool, w = D ++ false :: tail ∧ dyck D := by
  obtain ⟨D, tail, he, hz, hf⟩ := first_free w 0 h
  have hc := conservation D 0
  rw [hz, hf] at hc
  exact ⟨D, tail, he, ⟨hz, by omega⟩⟩

theorem primitive_surgery (D : List Bool) (hy : dyck D) :
    run (true :: (D ++ [false])) 0 = 0 ∧ freeCount (true :: (D ++ [false])) 0 = 0 ∧
    run (false :: (D ++ [false])) 0 = 0 ∧ freeCount (false :: (D ++ [false])) 0 = 2 := by
  obtain ⟨hz, ht⟩ := hy
  have h1 : run D 1 = 1 := by have h := finish D 1; rw [hz, ht] at h; omega
  have hf0 : freeCount D 0 = 0 := by have h := conservation D 0; rw [hz, ht] at h; omega
  have hf1 : freeCount D 1 = 0 := by have h := conservation D 1; rw [h1, ht] at h; omega
  have hr (a : ℕ) : run (D ++ [false]) a = run D a - 1 := by
    rw [run_append]
    rfl
  change run (D ++ [false]) 1 = 0 ∧ 0 + freeCount (D ++ [false]) 1 = 0 ∧
      run (D ++ [false]) 0 = 0 ∧ 1 + freeCount (D ++ [false]) 0 = 2
  rw [hr, hr, free_append, free_append, hz, h1, hf0, hf1]
  decide

end PrimitiveExcursions

/-! Count marked positions using the two decompositions at zero stack height. -/

namespace ExcursionPartitions

open CyclicStack PrimitiveExcursions

private def closedBlock (w : List Bool) : Prop :=
  w = [false] ∨ ∃ D, dyck D ∧ w = true :: (D ++ [false])

theorem closed_decomposition (w : List Bool) (h : run w 0 = 0) :
    ∃ blocks : List (List Bool), w = blocks.flatten ∧ ∀ b ∈ blocks, closedBlock b := by
  generalize hv : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons b w =>
      cases b
      · have hr : run w 0 = 0 := h
        obtain ⟨blocks, he, hblocks⟩ := ih w.length (by simp at hv; omega) w hr rfl
        refine ⟨[false] :: blocks, by simp [he], ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hm
        · exact Or.inl rfl
        · exact hblocks _ hm
      · obtain ⟨D, tail, he, hD, ht⟩ := opened_excursion h
        have hlength := congrArg List.length he
        simp at hv hlength
        obtain ⟨blocks, htail, hblocks⟩ := ih tail.length (by omega) tail ht rfl
        refine ⟨(true :: (D ++ [false])) :: blocks, ?_, ?_⟩
        · rw [he, htail]
          simp
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hm
          · exact Or.inr ⟨D, hD, rfl⟩
          · exact hblocks _ hm

theorem gap_decomposition (w : List Bool) (h : run w 0 = 0) :
    ∃ gaps : List (List Bool),
      false :: w = (gaps.map (fun D => false :: D)).flatten ∧ ∀ D ∈ gaps, dyck D := by
  generalize hv : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hfree : freeCount w 0 = 0
    · have hc := conservation w 0
      rw [h, hfree] at hc
      refine ⟨[w], by simp, ?_⟩
      intro D hd
      obtain rfl : D = w := by simpa using hd
      exact ⟨h, by omega⟩
    · obtain ⟨D, tail, he, hD⟩ := free_prefix_dyck (Nat.pos_of_ne_zero hfree)
      have htail : run tail 0 = 0 := by
        rw [he, run_append, hD.1] at h
        exact h
      have hlength := congrArg List.length he
      simp at hlength
      obtain ⟨gaps, hshape, hs⟩ := ih tail.length (by omega) tail htail rfl
      refine ⟨D :: gaps, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons]
        rw [he, ← hshape]
        rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hD
        · exact hs _ hm

theorem source_marks (blocks : List (List Bool)) :
    (blocks.map (List.count true)).sum = blocks.flatten.count true := by
  induction blocks with
  | nil => decide
  | cons b blocks ih => simp [ih, List.count_append]

theorem target_marks (gaps : List (List Bool)) (hy : ∀ D ∈ gaps, dyck D) :
    (gaps.map (fun D => 1 + D.count true)).sum =
      ((gaps.map (fun D => false :: D)).flatten).count false := by
  induction gaps with
  | nil => decide
  | cons D tail ih =>
    have hD := (hy D (List.mem_cons_self ..)).2
    have hcnt := total_counts D
    have hEq : D.count true = D.count false := by omega
    have ht := ih (fun E hE => hy E (List.mem_cons_of_mem _ hE))
    simp [List.count_append, hEq, ht]
    omega

end ExcursionPartitions

/-! Local weights for a marked-word coupling, viewed from every possible cyclic cut. -/

namespace BinaryRotationWeights

open CyclicStack PrimitiveExcursions
open scoped BigOperators

private def beforeReturn (w : List Bool) (h : ℕ) : List Bool :=
  match w with
  | [] => []
  | b :: v => if step h b = 0 then [] else b :: beforeReturn v (step h b)

private def beforeFree (w : List Bool) (h : ℕ) : List Bool :=
  match w with
  | [] => []
  | b :: v => if b = false ∧ h = 0 then [] else b :: beforeFree v (step h b)

theorem beforeReturn_stops (D tail : List Bool) (h : ℕ)
    (hend : run D h = 1) (hpos : ∀ k ≤ D.length, 0 < run (D.take k) h) :
    beforeReturn (D ++ false :: tail) h = D := by
  induction D generalizing h with
  | nil =>
    have he : h = 1 := hend
    simp [beforeReturn, step, he]
  | cons b D ih =>
    have hs : 0 < step h b := by simpa [run] using hpos 1 (by simp)
    have htail : ∀ k ≤ D.length, 0 < run (D.take k) (step h b) := by
      intro k hk
      simpa [run, List.take_succ_cons] using hpos (k+1) (by simpa using Nat.succ_le_succ hk)
    simp [beforeReturn, hs.ne', ih (step h b) hend htail]

theorem beforeFree_stops (D tail : List Bool) (h : ℕ)
    (hend : run D h = 0) (hno : freeCount D h = 0) :
    beforeFree (D ++ false :: tail) h = D := by
  induction D generalizing h with
  | nil =>
    have he : h = 0 := hend
    simp [beforeFree, he]
  | cons b D ih =>
    have hnext : ¬ (b = false ∧ h = 0) := by
      rintro ⟨rfl, rfl⟩
      simp [freeCount] at hno
    have hrest : freeCount D (step h b) = 0 := by
      change (if !b && h == 0 then 1 else 0) + freeCount D (step h b) = 0 at hno
      omega
    simp [beforeFree, hnext, ih (step h b) hend hrest]

theorem dyck_pos {D : List Bool} (hd : dyck D) :
    run D 1 = 1 ∧ (∀ k ≤ D.length, 0 < run (D.take k) 1) ∧ freeCount D 0 = 0 := by
  have h0 : freeCount D 0 = 0 := by
    have h := conservation D 0
    rw [hd.1, hd.2] at h
    omega
  have h1 : run D 1 = 1 := by
    have h := finish D 1
    rw [hd.1, hd.2] at h
    omega
  refine ⟨h1, ?_, h0⟩
  intro k _
  have happ : freeCount (D.take k) 0 + freeCount (D.drop k) (run (D.take k) 0) = 0 := by
    rw [← free_append, List.take_append_drop, h0]
  have hprefix := conservation (D.take k) 0
  have hzero : freeCount (D.take k) 0 = 0 := by omega
  rw [hzero] at hprefix
  have h := finish (D.take k) 1
  omega

private def openerWeight (w : List Bool) : ℕ :=
  match w with
  | true :: v => if run w 0 = 0 then 1 + (beforeReturn v 1).count true else 0
  | _ => 0

private def gapWeight (w : List Bool) : ℕ :=
  match w with
  | false :: v => if run w 0 = 0 then 1 + (beforeFree v 0).count true else 0
  | _ => 0

theorem opener_mark_count (D tail : List Bool) (hd : dyck D) (ht : run tail 0 = 0) :
    openerWeight (true :: (D ++ false :: tail)) = 1 + D.count true := by
  obtain ⟨h1, hp, _⟩ := dyck_pos hd
  have h : run (true :: (D ++ false :: tail)) 0 = 0 := by
    change run (D ++ false :: tail) 1 = 0
    rw [run_append, h1]
    exact ht
  simp [openerWeight, h, beforeReturn_stops D tail 1 h1 hp]

theorem gap_mark_count (D tail : List Bool) (hd : dyck D) (ht : run tail 0 = 0) :
    gapWeight (false :: (D ++ false :: tail)) = 1 + D.count true := by
  have h : run (false :: (D ++ false :: tail)) 0 = 0 := by
    change run (D ++ false :: tail) 0 = 0
    rw [run_append, hd.1]
    exact ht
  simp [gapWeight, h, beforeFree_stops D tail 0 hd.1 (dyck_pos hd).2.2]

theorem same_cut_weight (w : List Bool) (hnet : total (true :: w) ≤ 0) :
    openerWeight (true :: w) = gapWeight (false :: w) := by
  by_cases hold : run (true :: w) 0 = 0
  · obtain ⟨D, tail, he, hD, ht⟩ := opened_excursion hold
    rw [he, opener_mark_count D tail hD ht, gap_mark_count D tail hD ht]
  · have hnew : run (false :: w) 0 ≠ 0 := by
      intro hc
      have htotal : total (false :: w) = total (true :: w) - 2 := by
        simp [total, drift]
        omega
      have hf := conservation (false :: w) 0
      rw [hc, htotal] at hf
      have hfree : 2 ≤ freeCount (false :: w) 0 := by omega
      change 2 ≤ 1 + freeCount w 0 at hfree
      have hrest : run w 0 = 0 := hc
      obtain ⟨D, tail, he, hD⟩ := free_prefix_dyck (show 0 < freeCount w 0 by omega)
      have ht : run tail 0 = 0 := by
        rw [he, run_append, hD.1] at hrest
        exact hrest
      apply hold
      rw [he]
      change run (D ++ false :: tail) 1 = 0
      rw [run_append, (dyck_pos hD).1]
      exact ht
    simp [openerWeight, gapWeight, hold, hnew]

private def totalCuts (w : List Bool) (weight : List Bool → ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, weight (w.rotate i)

theorem totalCuts_rotate (w : List Bool) (weight : List Bool → ℕ) (k : ℕ) :
    totalCuts (w.rotate k) weight = totalCuts w weight := by
  have once (v : List Bool) : totalCuts (v.rotate 1) weight = totalCuts v weight := by
    have lhs := Finset.sum_range_succ' (fun i => weight (v.rotate i)) v.length
    have rhs := Finset.sum_range_succ (fun i => weight (v.rotate i)) v.length
    rw [lhs] at rhs
    unfold totalCuts
    simp only [List.length_rotate, List.rotate_rotate, Nat.add_comm 1]
    simpa using rhs
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate w k 1, once, ih]

end BinaryRotationWeights

/-! The cyclic cut weights count all possible source and target marks. -/

namespace CyclicWeightSums

open CyclicStack PrimitiveExcursions BinaryRotationWeights ExcursionPartitions
open scoped BigOperators

private theorem word_drift_of_closed {w : List Bool} (h : run w 0 = 0) : total w ≤ 0 := by
  have hbal := conservation w 0
  rw [h] at hbal
  omega

private theorem run_at_split (left right : List Bool) (h : run (left ++ right) 0 = 0) :
    run (right ++ left) 0 = run left 0 := by
  rw [at_cut left right (word_drift_of_closed h), h]

private theorem rotate_inside (pre block tail : List Bool) (i : ℕ) (hi : i ≤ block.length) :
    ((pre ++ block) ++ tail).rotate (pre.length + i) = (block.drop i ++ tail) ++ (pre ++ block.take i) := by
  have hcut : (pre ++ block.take i).length = pre.length + i := by
    rw [List.length_append, List.length_take_of_le hi]
  have hsplit : ((pre ++ block) ++ tail) = (pre ++ block.take i) ++ (block.drop i ++ tail) := by
    simpa only [List.append_assoc] using
      congrArg (fun xs => (pre ++ xs) ++ tail) (List.take_append_drop i block).symm
  rw [hsplit, ← hcut, List.rotate_append_length_eq]

private theorem source_zero {w : List Bool} (h : 0 < run w 0) : openerWeight w = 0 := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> simp [openerWeight, h.ne']

private theorem closed_run {w : List Bool} (h : closedBlock w) : run w 0 = 0 := by
  rcases h with rfl | ⟨D, hD, rfl⟩
  · rfl
  · exact (primitive_surgery D hD).1

private theorem closed_flatten (blocks : List (List Bool)) (h : ∀ b ∈ blocks, closedBlock b) :
    run blocks.flatten 0 = 0 := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    change run (b ++ rest.flatten) 0 = 0
    rw [run_append, closed_run (h b (List.mem_cons_self ..))]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

private theorem source_block (pre block tail : List Bool)
    (hp : run pre 0 = 0) (hb : closedBlock block) (ht : run tail 0 = 0) :
    ∑ i ∈ Finset.range block.length, openerWeight (((pre ++ block) ++ tail).rotate (pre.length + i)) =
      block.count true := by
  have hfull : run ((pre ++ block) ++ tail) 0 = 0 := by rw [run_append, run_append, hp, closed_run hb, ht]
  rcases hb with rfl | ⟨D, hD, rfl⟩
  · rw [show ((pre ++ [false]) ++ tail) = pre ++ (false :: tail) by simp [List.append_assoc]]
    simp [List.rotate_append_length_eq, openerWeight]
  · let B := true :: (D ++ [false])
    have h0 : 0 ∈ Finset.range B.length := by simp [B]
    have headValue : openerWeight (((pre ++ B) ++ tail).rotate (pre.length + 0)) = B.count true := by
      rw [Nat.add_zero, List.append_assoc, List.rotate_append_length_eq]
      have ht' : run (tail ++ pre) 0 = 0 := by rw [run_append, ht, hp]
      simpa [B, List.append_assoc, Nat.add_comm] using opener_mark_count D (tail ++ pre) hD ht'
    change ∑ i ∈ Finset.range B.length, openerWeight (((pre ++ B) ++ tail).rotate (pre.length + i)) = _
    rw [Finset.sum_eq_single 0, headValue]
    · intro i himem hinz
      have hi := Finset.mem_range.mp himem
      rw [rotate_inside pre B tail i hi.le]
      apply source_zero
      have hsplit : ((pre ++ B.take i) ++ (B.drop i ++ tail)) = ((pre ++ B) ++ tail) := by
        simpa only [List.append_assoc] using
          congrArg (fun xs => (pre ++ xs) ++ tail) (List.take_append_drop i B)
      have hrun := run_at_split (pre ++ B.take i) (B.drop i ++ tail)
        (show run ((pre ++ B.take i) ++ (B.drop i ++ tail)) 0 = 0 by rw [hsplit]; exact hfull)
      rw [hrun, run_append, hp]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hinz
      have hk : k ≤ D.length := by simp [B] at hi; omega
      change 0 < run ((true :: (D ++ [false])).take (k + 1)) 0
      rw [List.take_succ_cons, List.take_append_of_le_length hk]
      exact (dyck_pos hD).2.1 k hk
    · intro hn
      exact False.elim (hn h0)

private theorem source_blocks (pre : List Bool) (blocks : List (List Bool))
    (hp : run pre 0 = 0) (hclosed : ∀ b ∈ blocks, closedBlock b) :
    ∑ i ∈ Finset.range blocks.flatten.length,
      openerWeight ((pre ++ blocks.flatten).rotate (pre.length + i)) = blocks.flatten.count true := by
  induction blocks generalizing pre with
  | nil => simp
  | cons b tail ih =>
    have hb := hclosed b (List.mem_cons_self ..)
    have ht : ∀ c ∈ tail, closedBlock c := fun c hc => hclosed c (List.mem_cons_of_mem _ hc)
    have hpb : run (pre ++ b) 0 = 0 := by rw [run_append, hp, closed_run hb]
    change ∑ i ∈ Finset.range (b ++ tail.flatten).length,
      openerWeight ((pre ++ (b ++ tail.flatten)).rotate (pre.length + i)) =
        (b ++ tail.flatten).count true
    rw [List.length_append, Finset.sum_range_add, List.count_append]
    congr 1
    · simpa only [List.append_assoc] using source_block pre b tail.flatten hp hb (closed_flatten tail ht)
    · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (pre ++ b) hpb ht

theorem source_total (w : List Bool) (hnet : total w ≤ 0) : totalCuts w openerWeight = w.count true := by
  obtain ⟨k, hk, hzero⟩ := touches_zero w hnet
  let v := w.rotate k
  have hrotate : v = w.drop k ++ w.take k := List.rotate_eq_drop_append_take hk
  have ht : total (w.take k ++ w.drop k) ≤ 0 := by rwa [List.take_append_drop]
  have hcut := at_cut (w.take k) (w.drop k) ht
  rw [List.take_append_drop] at hcut
  have hv : run v 0 = 0 := by rw [hrotate, hcut, hzero]
  obtain ⟨blocks, he, hclosed⟩ := closed_decomposition v hv
  calc
    totalCuts w openerWeight = totalCuts v openerWeight := (totalCuts_rotate w _ k).symm
    _ = v.count true := by
      rw [he]
      simpa [totalCuts] using source_blocks [] blocks rfl hclosed
    _ = w.count true := (w.rotate_perm k).count_eq true

private def freeAtStart (w : List Bool) : Prop := w = [] ∨ ∃ v, w = false :: v

private theorem free_append_start {u v : List Bool} (hu : freeAtStart u) (hv : freeAtStart v) :
    freeAtStart (u ++ v) := by
  rcases hu with rfl | ⟨u, rfl⟩
  · exact hv
  · exact Or.inr ⟨u ++ v, rfl⟩

private theorem beforeFree_exhausts (D : List Bool) (h : ℕ) (hno : freeCount D h = 0) :
    beforeFree D h = D := by
  induction D generalizing h with
  | nil => rfl
  | cons b D ih =>
    have hnext : ¬ (b = false ∧ h = 0) := by
      rintro ⟨rfl, rfl⟩
      simp [freeCount] at hno
    have hrest : freeCount D (step h b) = 0 := by
      change (if !b && h == 0 then 1 else 0) + freeCount D (step h b) = 0 at hno
      omega
    simp [beforeFree, hnext, ih _ hrest]

private theorem gap_head (D ctx : List Bool) (hD : dyck D) (hctx : freeAtStart ctx)
    (hrun : run ctx 0 = 0) : gapWeight (false :: (D ++ ctx)) = (false :: D).count false := by
  have hcounts := total_counts D
  have he : 1 + D.count true = (false :: D).count false := by
    simp
    have h := hD.2
    omega
  rw [← he]
  rcases hctx with rfl | ⟨tail, rfl⟩
  · have hz : run (false :: D) 0 = 0 := hD.1
    simp [gapWeight, hz, beforeFree_exhausts D 0 (dyck_pos hD).2.2]
  · exact gap_mark_count D tail hD hrun

private theorem gap_block (pre D tail : List Bool)
    (hp : run pre 0 = 0) (ht : run tail 0 = 0) (hD : dyck D)
    (hpfree : freeAtStart pre) (htfree : freeAtStart tail) :
    ∑ i ∈ Finset.range (false :: D).length,
      gapWeight (((pre ++ (false :: D)) ++ tail).rotate (pre.length + i)) = (false :: D).count false := by
  let B := false :: D
  have hfull : run ((pre ++ B) ++ tail) 0 = 0 := by
    rw [run_append, run_append, hp, show run B 0 = run D 0 by rfl, hD.1, ht]
  have h0 : 0 ∈ Finset.range B.length := by simp [B]
  have headValue : gapWeight (((pre ++ B) ++ tail).rotate (pre.length + 0)) = B.count false := by
    rw [Nat.add_zero, List.append_assoc, List.rotate_append_length_eq]
    have hctx : run (tail ++ pre) 0 = 0 := by rw [run_append, ht, hp]
    simpa [B, List.append_assoc] using gap_head D (tail ++ pre) hD (free_append_start htfree hpfree) hctx
  change ∑ i ∈ Finset.range B.length, gapWeight (((pre ++ B) ++ tail).rotate (pre.length + i)) = _
  rw [Finset.sum_eq_single 0, headValue]
  · intro i himem hinz
    have hi := Finset.mem_range.mp himem
    rw [rotate_inside pre B tail i hi.le]
    have hsplit : ((pre ++ B.take i) ++ (B.drop i ++ tail)) = ((pre ++ B) ++ tail) := by
      simpa only [List.append_assoc] using
        congrArg (fun xs => (pre ++ xs) ++ tail) (List.take_append_drop i B)
    have hrun := run_at_split (pre ++ B.take i) (B.drop i ++ tail)
      (show run ((pre ++ B.take i) ++ (B.drop i ++ tail)) 0 = 0 by rw [hsplit]; exact hfull)
    rw [run_append pre (B.take i) 0, hp] at hrun
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hinz
    have hk : k < D.length := by simpa [B] using hi
    have hfree : freeCount (D.drop k) (run (D.take k) 0) = 0 := by
      have hsum : freeCount (D.take k) 0 + freeCount (D.drop k) (run (D.take k) 0) = 0 := by
        rw [← free_append, List.take_append_drop]
        exact (dyck_pos hD).2.2
      omega
    simp only [B, List.drop_succ_cons, List.take_succ_cons] at hrun ⊢
    rw [show run (false :: D.take k) 0 = run (D.take k) 0 by rfl] at hrun
    have hnonempty : D.drop k ≠ [] := by
      intro he
      have lh := congrArg List.length he
      simp at lh
      omega
    cases hdrop : D.drop k with
    | nil => exact False.elim (hnonempty hdrop)
    | cons b rest =>
      rw [hdrop] at hfree hrun
      cases b
      · have hn : run (D.take k) 0 ≠ 0 := by
          intro h
          simp [freeCount, h] at hfree
        have hnw : run (((false :: rest) ++ tail) ++ (pre ++ false :: D.take k)) 0 ≠ 0 :=
          fun h => hn (hrun.symm.trans h)
        have hnr : run (false :: (rest ++ (tail ++ (pre ++ false :: D.take k)))) 0 ≠ 0 := by
          simpa only [List.append_assoc, List.cons_append] using hnw
        simp only [List.append_assoc, List.cons_append, gapWeight, if_neg hnr]
      · rfl
  · intro hn
    exact False.elim (hn h0)

private def gapWord (gaps : List (List Bool)) : List Bool := (gaps.map (fun D => false :: D)).flatten

private theorem gapWord_closed (gaps : List (List Bool)) (hy : ∀ D ∈ gaps, dyck D) :
    run (gapWord gaps) 0 = 0 := by
  induction gaps with
  | nil => rfl
  | cons b tail ih =>
    change run ((false :: b) ++ gapWord tail) 0 = 0
    rw [run_append, show run (false :: b) 0 = run b 0 by rfl, (hy b (List.mem_cons_self ..)).1]
    exact ih fun D hd => hy D (List.mem_cons_of_mem _ hd)

private theorem gapWord_starts (gaps : List (List Bool)) : freeAtStart (gapWord gaps) := by
  cases gaps with
  | nil => exact Or.inl rfl
  | cons _ _ => exact Or.inr ⟨_, rfl⟩

private theorem target_blocks (pre : List Bool) (gaps : List (List Bool))
    (hp : run pre 0 = 0) (hpstart : freeAtStart pre) (hy : ∀ D ∈ gaps, dyck D) :
    ∑ i ∈ Finset.range (gapWord gaps).length,
      gapWeight ((pre ++ gapWord gaps).rotate (pre.length + i)) = (gapWord gaps).count false := by
  induction gaps generalizing pre with
  | nil => simp [gapWord]
  | cons D tail ih =>
    let B := false :: D
    have hD := hy D (List.mem_cons_self ..)
    have hy' : ∀ E ∈ tail, dyck E := fun E he => hy E (List.mem_cons_of_mem _ he)
    have hpb : run (pre ++ B) 0 = 0 := by
      rw [run_append, hp, show run B 0 = run D 0 by rfl, hD.1]
    have hpB : freeAtStart (pre ++ B) := free_append_start hpstart (Or.inr ⟨D, rfl⟩)
    change ∑ i ∈ Finset.range (B ++ gapWord tail).length,
      gapWeight ((pre ++ (B ++ gapWord tail)).rotate (pre.length + i)) = (B ++ gapWord tail).count false
    rw [List.length_append, Finset.sum_range_add, List.count_append]
    congr 1
    · simpa only [List.append_assoc] using
        gap_block pre D (gapWord tail) hp (gapWord_closed tail hy') hD hpstart (gapWord_starts tail)
    · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (pre ++ B) hpb hpB hy'

theorem target_total (w : List Bool) (hnet : total w < 0) : totalCuts w gapWeight = w.count false := by
  let h := run w 0
  have hf : run w h = h := from_zero_fixed w hnet.le
  have hc := conservation w h
  rw [hf] at hc
  have hfree : 0 < freeCount w h := by omega
  obtain ⟨pre, tail, he, hz, _⟩ := first_free w h hfree
  let v := w.rotate pre.length
  have hvfirst : v = false :: tail ++ pre := by
    change w.rotate pre.length = (false :: tail) ++ pre
    rw [he, List.rotate_append_length_eq]
  have hv : run v 0 = 0 := by
    have ht : total (pre ++ false :: tail) ≤ 0 := he ▸ hnet.le
    rw [hvfirst, at_cut pre (false :: tail) ht, ← he]
    exact hz
  obtain ⟨gaps, gshape, hy⟩ := gap_decomposition (tail ++ pre) (show run (tail ++ pre) 0 = 0 by rw [hvfirst] at hv; exact hv)
  have hvshape : v = gapWord gaps := hvfirst.trans gshape
  calc
    totalCuts w gapWeight = totalCuts v gapWeight := (totalCuts_rotate w _ pre.length).symm
    _ = v.count false := by
      rw [hvshape]
      simpa [totalCuts] using target_blocks [] gaps rfl (Or.inl rfl) hy
    _ = w.count false := (w.rotate_perm pre.length).count_eq false

end CyclicWeightSums

/-! The rotated-list weights as integer edge weights on fixed-length binary words. -/

namespace CyclicBinaryWords

open CyclicStack BinaryRotationWeights CyclicWeightSums
open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → Bool

private def size {n : ℕ} (w : Word n) : ℕ := (List.ofFn w).count true

private def cut {n : ℕ} (w : Word n) (i : Fin n) : List Bool := (List.ofFn w).rotate i.val

theorem count_complement (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp <;> omega

theorem total_nonpositive {n k : ℕ} {w : Word n} (hk : 2*k ≤ n) (hw : size w = k) :
    total (List.ofFn w) ≤ 0 := by
  have hc := count_complement (List.ofFn w)
  rw [List.length_ofFn] at hc
  unfold size at hw
  rw [total_counts]
  omega

theorem list_update {n : ℕ} (w : Word n) (j : Fin n) (b : Bool) :
    List.ofFn (Function.update w j b) = (List.ofFn w).set j.val b := by
  apply List.ext_getElem (by simp)
  intro i hi hI
  rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn]
  by_cases he : i = j.val
  · subst i
    simp
  · have hn : (⟨i, by simpa using hi⟩ : Fin n) ≠ j := fun h => he (congrArg Fin.val h)
    have hn' : j.val ≠ i := Ne.symm he
    rw [if_neg hn', Function.update_of_ne hn]

theorem cut_update {n : ℕ} (w : Word n) (j : Fin n) (b : Bool) :
    ∃ tail, cut w j = w j :: tail ∧ cut (Function.update w j b) j = b :: tail := by
  let l := List.ofFn w
  let suffix := l.drop (j.val + 1)
  let tail := suffix ++ l.take j.val
  have hj : j.val < l.length := by simp [l]
  have hlen : (l.take j.val).length = j.val := List.length_take_of_le hj.le
  have hdrop : l.drop j.val = w j :: suffix := by
    rw [List.drop_eq_getElem_cons hj]
    simp [l, suffix]
  have hsplit : l = l.take j.val ++ w j :: suffix := by
    rw [← hdrop, List.take_append_drop]
  refine ⟨tail, ?_, ?_⟩
  · change l.rotate j.val = w j :: tail
    conv_lhs => rw [hsplit]
    simpa only [hlen, tail, List.cons_append] using List.rotate_append_length_eq (l.take j.val) (w j :: suffix)
  · unfold cut
    rw [list_update]
    change (l.set j.val b).rotate j.val = b :: tail
    rw [List.set_eq_take_cons_drop b hj]
    simpa only [hlen, tail, suffix, List.cons_append] using
      List.rotate_append_length_eq (l.take j.val) (b :: suffix)

theorem update_true_to_false {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = true) :
    size (Function.update w j false) = size w - 1 := by
  have hi : j.val < (List.ofFn w).length := by simp
  simp [size, list_update, List.count_set hi, List.getElem_ofFn, hj]

theorem update_false_to_true {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = false) :
    size (Function.update w j true) = size w + 1 := by
  have hi : j.val < (List.ofFn w).length := by simp
  simp [size, list_update, List.count_set hi, List.getElem_ofFn, hj]

theorem cut_total {n : ℕ} (w : Word n) (j : Fin n) : total (cut w j) = total (List.ofFn w) := by
  simp only [total_counts, cut]
  have hp := (List.ofFn w).rotate_perm j.val
  rw [hp.count_eq true, hp.count_eq false]

theorem opener_zero_of_false {n : ℕ} (w : Word n) (j : Fin n) (hj : w j = false) :
    openerWeight (cut w j) = 0 := by
  obtain ⟨tail, he, _⟩ := cut_update w j false
  simp [he, hj, openerWeight]

theorem gap_zero_of_true {n : ℕ} (w : Word n) (j : Fin n) (hj : w j = true) :
    gapWeight (cut w j) = 0 := by
  obtain ⟨tail, he, _⟩ := cut_update w j true
  simp [he, hj, gapWeight]

theorem change_weight {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = true)
    (hnet : total (List.ofFn w) ≤ 0) :
    openerWeight (cut w j) = gapWeight (cut (Function.update w j false) j) := by
  obtain ⟨tail, he, hf⟩ := cut_update w j false
  rw [hj] at he
  have ht : total (true :: tail) ≤ 0 := by rwa [← he, cut_total]
  rw [he, hf, same_cut_weight tail ht]

theorem sum_openers {n : ℕ} {w : Word n} (hnet : total (List.ofFn w) ≤ 0) :
    ∑ j, openerWeight (cut w j) = size w := by
  have he := source_total (List.ofFn w) hnet
  simpa only [cut, Fin.sum_univ_eq_sum_range (fun j => openerWeight ((List.ofFn w).rotate j)),
    size, totalCuts, List.length_ofFn] using he

theorem sum_gaps {n : ℕ} {w : Word n} (hnet : total (List.ofFn w) < 0) :
    ∑ j, gapWeight (cut w j) = n - size w := by
  have he := target_total (List.ofFn w) hnet
  have hz : (List.ofFn w).count false = n - size w := by
    have h := count_complement (List.ofFn w)
    rw [List.length_ofFn] at h
    unfold size
    omega
  simpa only [cut, Fin.sum_univ_eq_sum_range (fun j => gapWeight ((List.ofFn w).rotate j)),
    totalCuts, List.length_ofFn, hz] using he

theorem safe_opening {n : ℕ} {w : Word n} {j : Fin n} (hnet : total (List.ofFn w) ≤ 0)
    (hweight : 0 < openerWeight (cut w j)) : run ((List.ofFn w).take j.val) 0 = 0 := by
  have hz : run (cut w j) 0 = 0 := by
    obtain ⟨tail, he, _⟩ := cut_update w j false
    rw [he] at hweight ⊢
    cases hw : w j
    · simp [hw, openerWeight] at hweight
    · by_contra h
      simp [openerWeight, hw, h] at hweight
  have hj : j.val ≤ (List.ofFn w).length := by simp [j.isLt.le]
  rw [cut, List.rotate_eq_drop_append_take hj] at hz
  apply safe_cut _ _ _ hz
  rwa [List.take_append_drop]

end CyclicBinaryWords

/-! Uniform fixed-weight binary words coupled by one safe downward flip. -/

namespace CircularBinaryCoupling

open CyclicStack CyclicBinaryWords BinaryRotationWeights
open scoped BigOperators

private def legal {n : ℕ} (k : ℕ) (j : Fin n) (u v : Word n) : Prop :=
  size u = k ∧ u j = true ∧ v = Function.update u j false

theorem legal_iff {n k : ℕ} (hk : 1 ≤ k) (j : Fin n) (u v : Word n) :
    legal k j u v ↔ size v = k - 1 ∧ v j = false ∧ u = Function.update v j true := by
  constructor
  · rintro ⟨hcount, hj, rfl⟩
    refine ⟨by rw [update_true_to_false hj, hcount], by simp, ?_⟩
    funext i
    by_cases h : i = j <;> simp [Function.update_of_ne, h, hj]
  · rintro ⟨hcount, hj, rfl⟩
    refine ⟨by rw [update_false_to_true hj, hcount]; omega, by simp, ?_⟩
    funext i
    by_cases h : i = j <;> simp [Function.update_of_ne, h, hj]

private noncomputable def tickets {n : ℕ} (k : ℕ) (u v : Word n) : ℕ := by
  classical
  exact ∑ j, if legal k j u v then openerWeight (cut u j) else 0

theorem row_tickets {n k : ℕ} (hk : 2*k ≤ n) (u : Word n) :
    ∑ v : Word n, tickets k u v = if size u = k then k else 0 := by
  classical
  unfold tickets
  rw [Finset.sum_comm]
  by_cases hu : size u = k
  · rw [if_pos hu]
    calc
      _ = ∑ j, openerWeight (cut u j) := by
        apply Finset.sum_congr rfl
        intro j _
        cases hj : u j
        · simp [legal, hj, opener_zero_of_false u j hj]
        · simp [legal, hu, hj, Finset.sum_ite_eq']
      _ = k := (sum_openers (total_nonpositive hk hu)).trans hu
  · simp [legal, hu]

theorem column_tickets {n k : ℕ} (hk : 1 ≤ k) (hkn : 2*k ≤ n) (v : Word n) :
    ∑ u : Word n, tickets k u v = if size v = k-1 then n-k+1 else 0 := by
  classical
  unfold tickets
  rw [Finset.sum_comm]
  by_cases hv : size v = k-1
  · rw [if_pos hv]
    have hnegative : total (List.ofFn v) < 0 := by
      have hc := count_complement (List.ofFn v)
      rw [List.length_ofFn] at hc
      unfold size at hv
      rw [total_counts]
      omega
    calc
      _ = ∑ j, gapWeight (cut v j) := by
        apply Finset.sum_congr rfl
        intro j _
        cases hj : v j
        · let u := Function.update v j true
          have he : legal k j u v := (legal_iff hk j u v).mpr ⟨hv, hj, rfl⟩
          calc
            _ = openerWeight (cut u j) := by simp [legal_iff hk, hv, hj, u, Finset.sum_ite_eq']
            _ = gapWeight (cut v j) := by
              rw [he.2.2]
              exact change_weight he.2.1 (total_nonpositive hkn he.1)
        · simp [legal_iff hk, hj, gap_zero_of_true v j hj]
      _ = n - size v := sum_gaps hnegative
      _ = n - k + 1 := by omega
  · simp [legal_iff hk, hv]

private def layerCard (n k : ℕ) : ℕ := (Finset.univ.filter fun w : Word n => size w = k).card

private def uniform {n : ℕ} (k : ℕ) (w : Word n) : ℚ :=
  if size w = k then (1 : ℚ) / layerCard n k else 0

private theorem layer_pos {n k : ℕ} {w : Word n} (hw : size w = k) : 0 < layerCard n k :=
  Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩

private theorem count_times (n k m : ℕ) :
    (∑ w : Word n, if size w = k then m else 0) = layerCard n k * m := by
  rw [← Finset.sum_filter]
  simp [layerCard]

theorem count_balance {n k : ℕ} (hk : 1 ≤ k) (hkn : 2*k ≤ n) :
    layerCard n k * k = layerCard n (k-1) * (n-k+1) := by
  calc
    _ = ∑ u : Word n, if size u = k then k else 0 := (count_times n k k).symm
    _ = ∑ u : Word n, ∑ v : Word n, tickets k u v := by simp_rw [row_tickets hkn]
    _ = ∑ v : Word n, ∑ u : Word n, tickets k u v := Finset.sum_comm
    _ = ∑ v : Word n, if size v = k-1 then n-k+1 else 0 := by simp_rw [column_tickets hk hkn]
    _ = _ := count_times n (k-1) (n-k+1)

theorem positive_edge {n k : ℕ} {u v : Word n} (hkn : 2*k ≤ n) (h : 0 < tickets k u v) :
    ∃ j : Fin n, u j = true ∧ v = Function.update u j false ∧
      run ((List.ofFn u).take j.val) 0 = 0 := by
  classical
  have hsome : ∃ j : Fin n, 0 < if legal k j u v then openerWeight (cut u j) else 0 := by
    by_contra! hn
    have hz : tickets k u v = 0 := Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hn j))
    omega
  obtain ⟨j, hj⟩ := hsome
  by_cases he : legal k j u v
  · rw [if_pos he] at hj
    exact ⟨j, he.2.1, he.2.2, safe_opening (total_nonpositive hkn he.1) hj⟩
  · simp [he] at hj

theorem exists_coupling {n k : ℕ} (hk : 1 ≤ k) (hkn : 2*k ≤ n) :
    ∃ C : Word n → Word n → ℚ,
      (∀ u v, 0 ≤ C u v) ∧ (∀ u, ∑ v, C u v = uniform k u) ∧
      (∀ v, ∑ u, C u v = uniform (k-1) v) ∧
      (∀ u v, 0 < C u v → ∃ j : Fin n, u j = true ∧ v = Function.update u j false ∧
        run ((List.ofFn u).take j.val) 0 = 0) := by
  classical
  let denom : ℚ := (layerCard n k : ℚ) * k
  let C (u v : Word n) : ℚ := (tickets k u v : ℚ) / denom
  have hdenom : denom = (layerCard n (k-1) : ℚ) * ((n-k+1 : ℕ) : ℚ) := by
    dsimp [denom]
    exact_mod_cast count_balance hk hkn
  refine ⟨C, fun u v => div_nonneg (by positivity) (by dsimp [denom]; positivity), ?_, ?_, ?_⟩
  · intro u
    dsimp only [C]
    rw [← Finset.sum_div, ← Nat.cast_sum, row_tickets hkn]
    by_cases hu : size u = k
    · simp only [uniform, hu, if_true, denom]
      have hcard : (layerCard n k : ℚ) ≠ 0 := by exact_mod_cast (layer_pos hu).ne'
      have hknz : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    · simp [uniform, hu]
  · intro v
    dsimp only [C]
    rw [← Finset.sum_div, ← Nat.cast_sum, column_tickets hk hkn, hdenom]
    by_cases hv : size v = k-1
    · simp only [uniform, hv, if_true]
      have hcard : (layerCard n (k-1) : ℚ) ≠ 0 := by exact_mod_cast (layer_pos hv).ne'
      have hnz : ((n-k+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n-k+1 ≠ 0 by omega)
      field_simp
    · simp [uniform, hv]
  · intro u v h
    apply positive_edge hkn
    by_contra! he
    have hz : tickets k u v = 0 := by omega
    simp [C, hz] at h

end CircularBinaryCoupling

/-! Uniform fixed-weight binary words coupled to improve every substring's LIS. -/

namespace BinaryIntervalCoupling

open CyclicStack CyclicBinaryWords CircularBinaryCoupling
open scoped BigOperators

theorem count_word {n : ℕ} (w : Word n) (b : Bool) :
    (List.ofFn w).count b = (Finset.univ.filter fun i => w i = b).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
    have ht := ih (fun i => w i.succ)
    rw [Finset.card_filter] at ht
    rw [ht]
    by_cases he : w 0 = b <;> simp [he, Nat.add_comm]

private theorem interval_count {n : ℕ} (w : Word n) (start stop : ℕ) (b : Bool)
    (hstart : start ≤ stop) (hstop : stop ≤ n) :
    (((List.ofFn w).take stop).drop start).count b =
      (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < stop ∧ w i = b).card := by
  let embed (i : Fin (stop-start)) : Fin n := ⟨start+i.val, by have := i.isLt; omega⟩
  let restricted : Word (stop-start) := fun i => w (embed i)
  have htake : ((List.ofFn w).take stop).length = stop := by simp [Nat.min_eq_left hstop]
  have he : ((List.ofFn w).take stop).drop start = List.ofFn restricted := by
    apply List.ext_getElem (by simp [htake])
    intro i hi hi'
    rw [List.getElem_drop, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  rw [he, count_word]
  apply Finset.card_bij (fun i _ => embed i)
  · intro i hi
    have hc := (Finset.mem_filter.mp hi).2
    have hib := i.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [embed]; omega,
      by dsimp [embed]; omega, hc⟩
  · intro i _ j _ h
    apply Fin.ext
    have hembed := congrArg Fin.val h
    dsimp [embed] at hembed
    omega
  · intro i hi
    obtain ⟨_, hlo, hhi, hb⟩ := Finset.mem_filter.mp hi
    let j : Fin (stop-start) := ⟨i.val-start, by omega⟩
    have hj : embed j = i := Fin.ext (by dsimp [embed, j]; omega)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change w (embed j) = b; rwa [hj]⟩, hj⟩

private def asNat {n : ℕ} (w : Word n) (i : Fin n) : ℕ := if w i then 1 else 0

private theorem symbols_count {n : ℕ} (w : Word n) (start stop : ℕ) (b : Bool)
    (hstart : start ≤ stop) (hstop : stop ≤ n) :
    (SafeBinaryFlip.symbols (asNat w) start stop (if b then 1 else 0)).card =
      (((List.ofFn w).take stop).drop start).count b := by
  rw [interval_count w start stop b hstart hstop]
  congr 1
  ext i
  simp only [SafeBinaryFlip.symbols, Finset.mem_filter, Finset.mem_univ, true_and]
  cases b <;> cases h : w i <;> simp [asNat, h]

theorem safe_interval {n : ℕ} {w : Word n} {j : Fin n} (hj : w j = true)
    (hz : run ((List.ofFn w).take j.val) 0 = 0) :
    CoverTransport.intervalLISLE (asNat w) (asNat (Function.update w j false)) := by
  have hd : asNat (Function.update w j false) = Function.update (asNat w) j 0 := by
    funext i
    by_cases hi : i = j <;> simp [asNat, hi, Function.update_of_ne]
  rw [hd]
  apply SafeBinaryFlip.preserves (asNat w) j
  · intro i
    cases h : w i <;> simp [asNat, h]
  · simp [asNat, hj]
  · intro start hs
    have ht := zero_implies_suffix ((List.ofFn w).take j.val) 0 hz start
    rw [total_counts] at ht
    have ha := symbols_count w start j.val true hs j.isLt.le
    have hb := symbols_count w start j.val false hs j.isLt.le
    simp only [if_true, if_false, Bool.false_eq_true] at ha hb
    omega

theorem exists_interval_coupling {n k : ℕ} (hk : 1 ≤ k) (hkn : 2*k ≤ n) :
    ∃ C : Word n → Word n → ℚ,
      (∀ u v, 0 ≤ C u v) ∧ (∀ u, ∑ v, C u v = uniform k u) ∧
      (∀ v, ∑ u, C u v = uniform (k-1) v) ∧
      (∀ u v, 0 < C u v → CoverTransport.intervalLISLE (asNat u) (asNat v)) := by
  obtain ⟨C, hc, hr, hs, ho⟩ := exists_coupling hk hkn
  refine ⟨C, hc, hr, hs, ?_⟩
  intro u v h
  obtain ⟨j, hj, rfl, hz⟩ := ho u v h
  exact safe_interval hj hz

end BinaryIntervalCoupling

/-! Transfer the binary substring comparison through fixed ordered low-letter slots. -/

namespace PackedCoverTransport

private theorem cutoff {m : ℕ} (position : Fin m → ℕ) (hmono : Monotone position) (threshold : ℕ) :
    ∃ k : ℕ, ∀ j : Fin m, position j < threshold ↔ j.val < k := by
  let beyond := Finset.univ.filter fun j : Fin m => threshold ≤ position j
  by_cases h : beyond.Nonempty
  · let first := beyond.min' h
    have hf : threshold ≤ position first := (Finset.mem_filter.mp (beyond.min'_mem h)).2
    refine ⟨first.val, fun j => ⟨?_, ?_⟩⟩
    · intro hj
      by_contra! hle
      exact (not_lt_of_ge (hf.trans (hmono (show first ≤ j from hle)))) hj
    · intro hj
      by_contra! hle
      have hm : j ∈ beyond := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      exact (not_le_of_gt (show j < first from hj)) (beyond.min'_le j hm)
  · refine ⟨m, fun j => ⟨fun _ => j.isLt, fun _ => ?_⟩⟩
    by_contra! hle
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩

set_option maxHeartbeats 1000000 in
theorem ambient {n m : ℕ} {old new : Fin n → ℕ} (low : Finset (Fin n))
    (slots : Fin m ≃o ↥low) (hold : ∀ i, old i < 2 ↔ i ∈ low)
    (hcompare : CoverTransport.intervalLISLE (fun j => old (slots j).val) (fun j => new (slots j).val)) :
    CoverTransport.intervalLISLE old new := by
  let embed : Fin m ↪ Fin n := ⟨fun j => (slots j).val, fun _ _ h => slots.injective (Subtype.ext h)⟩
  have order (j k : Fin m) : embed j ≤ embed k ↔ j ≤ k := slots.le_iff_le
  have hpos : Monotone (fun j => (embed j).val) := fun j k hjk => (order j k).mpr hjk
  intro lower upper S hS hmono
  let packed := Finset.univ.filter fun j => embed j ∈ S
  have hmapped : packed.map embed = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      let j : Fin m := slots.symm ⟨i, (hold i).mp (hS i hi).2.2⟩
      have he : embed j = i := congrArg Subtype.val (slots.apply_symm_apply _)
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [he]⟩, he⟩
  obtain ⟨a, ha⟩ := cutoff (fun j => (embed j).val) hpos lower
  obtain ⟨b, hb⟩ := cutoff (fun j => (embed j).val) hpos upper
  have memPacked {j : Fin m} (hj : j ∈ packed) : embed j ∈ S := (Finset.mem_filter.mp hj).2
  have packedBounds : ∀ j ∈ packed, a ≤ j.val ∧ j.val < b ∧ old (slots j).val < 2 := by
    intro j hj
    obtain ⟨hlo, hhi, hbit⟩ := hS (embed j) (memPacked hj)
    exact ⟨Nat.le_of_not_lt (fun h => (not_lt_of_ge hlo) ((ha j).mpr h)), (hb j).mp hhi, hbit⟩
  have packedMono : MonotoneOn (fun j => old (slots j).val) ↑packed := by
    intro j hj k hk hjk
    exact hmono (Finset.mem_coe.mpr (memPacked (Finset.mem_coe.mp hj)))
      (Finset.mem_coe.mpr (memPacked (Finset.mem_coe.mp hk))) ((order j k).mpr hjk)
  obtain ⟨T, hT, hTmono, hcard⟩ := hcompare a b packed packedBounds packedMono
  refine ⟨T.map embed, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨hlo, hhi, hbit⟩ := hT j hj
    exact ⟨Nat.le_of_not_lt (fun h => (not_lt_of_ge hlo) ((ha j).mp h)), (hb j).mpr hhi, hbit⟩
  · intro i hi k hk hik
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hk)
    exact hTmono (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) ((order u v).mp hik)
  · have hlen : S.card = packed.card := by rw [← hmapped, Finset.card_map]
    rw [hlen, Finset.card_map]
    exact hcard

theorem improves {n m r : ℕ} {old new : Fin n → ℕ} (low : Finset (Fin n))
    (slots : Fin m ≃o ↥low) (hold : ∀ i, old i < 2 ↔ i ∈ low) (hnew : ∀ i, new i < 2 ↔ i ∈ low)
    (hsame : ∀ i, 2 ≤ old i → new i = old i)
    (hcompare : CoverTransport.intervalLISLE (fun j => old (slots j).val) (fun j => new (slots j).val))
    (mark : Fin n → Option (Fin r)) (hmark : CoverTransport.isCover old mark) :
    ∃ mark' : Fin n → Option (Fin r), CoverTransport.isCover new mark' ∧
      (CoverTransport.selected mark).card ≤ (CoverTransport.selected mark').card :=
  CoverTransport.lift old new hsame (fun i => (hold i).trans (hnew i).symm)
    (ambient low slots hold hcompare) mark hmark

end PackedCoverTransport

/-! A word with fixed larger letters is equivalent to its binary word of remaining slots. -/

namespace FixedLetterSlots

open CyclicBinaryWords (Word)

private abbrev AlphabetWord (n : ℕ) := Fin n → Fin n
private abbrev Pattern (n : ℕ) := Fin n → Option (Fin n)

private def pattern {n : ℕ} (w : AlphabetWord n) : Pattern n := fun i =>
  if (w i).val < 2 then none else some (w i)

private def valid {n : ℕ} (p : Pattern n) : Prop := ∀ i a, p i = some a → 2 ≤ a.val

private def vacancies {n : ℕ} (p : Pattern n) : Finset (Fin n) := Finset.univ.filter fun i => p i = none

private def slots {n : ℕ} (p : Pattern n) : Fin (vacancies p).card ≃o ↥(vacancies p) :=
  (vacancies p).orderIsoOfFin rfl

private def bitValue {n : ℕ} (hn : 2 ≤ n) (b : Bool) : Fin n :=
  ⟨if b then 1 else 0, by cases b <;> simp <;> omega⟩

private def pack {n : ℕ} (p : Pattern n) (w : AlphabetWord n) : Word (vacancies p).card := fun j =>
  decide ((w (slots p j).val).val = 1)

private def fill {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (w : Word (vacancies p).card) : AlphabetWord n := fun i =>
  if hi : i ∈ vacancies p then bitValue hn (w ((slots p).symm ⟨i, hi⟩))
  else (p i).getD (bitValue hn false)

theorem mem_vacancies {n : ℕ} (p : Pattern n) (i : Fin n) : i ∈ vacancies p ↔ p i = none := by
  simp [vacancies]

theorem slot_value {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (w : Word (vacancies p).card)
    (j : Fin (vacancies p).card) :
    fill hn p w (slots p j).val = bitValue hn (w j) := by
  dsimp only [fill]
  rw [dif_pos (slots p j).prop]
  exact congrArg (fun i => bitValue hn (w i)) ((slots p).symm_apply_apply j)

theorem pattern_fill {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (hp : valid p) (w : Word (vacancies p).card) :
    pattern (fill hn p w) = p := by
  funext i
  by_cases hi : i ∈ vacancies p
  · have hz : p i = none := (mem_vacancies p i).mp hi
    unfold pattern fill
    rw [dif_pos hi, hz]
    cases w ((slots p).symm ⟨i, hi⟩) <;> simp [bitValue]
  · cases he : p i with
    | none => exact False.elim (hi ((mem_vacancies p i).mpr he))
    | some a =>
      have ha := hp i a he
      simp [pattern, fill, hi, he, not_lt_of_ge ha]

theorem pack_fill {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (w : Word (vacancies p).card) :
    pack p (fill hn p w) = w := by
  funext j
  unfold pack
  rw [slot_value]
  cases w j <;> rfl

theorem low_iff {n : ℕ} {p : Pattern n} {w : AlphabetWord n} (hp : pattern w = p) (i : Fin n) :
    (w i).val < 2 ↔ i ∈ vacancies p := by
  have hi := congrFun hp i
  rw [mem_vacancies, ← hi]
  unfold pattern
  split <;> simp_all

theorem same_high {n : ℕ} {p : Pattern n} {u v : AlphabetWord n}
    (hu : pattern u = p) (hv : pattern v = p) (i : Fin n) (hhigh : 2 ≤ (u i).val) : v i = u i := by
  have hvhi : 2 ≤ (v i).val := by
    by_contra! hl
    exact (not_lt_of_ge hhigh) ((low_iff hu i).mpr ((low_iff hv i).mp hl))
  have he := congrFun (hv.trans hu.symm) i
  simpa [pattern, not_lt_of_ge hhigh, not_lt_of_ge hvhi] using he

theorem fill_pack {n : ℕ} (hn : 2 ≤ n) {p : Pattern n} {w : AlphabetWord n} (hp : pattern w = p) :
    fill hn p (pack p w) = w := by
  funext i
  by_cases hi : i ∈ vacancies p
  · have hh := (low_iff hp i).mpr hi
    dsimp only [fill, pack]
    rw [dif_pos hi]
    have he : (slots p ((slots p).symm ⟨i, hi⟩)).val = i :=
      congrArg Subtype.val ((slots p).apply_symm_apply ⟨i, hi⟩)
    rw [he]
    apply Fin.ext
    by_cases hi : (w i).val = 1
    · simp [bitValue, hi]
    · have hz : (w i).val = 0 := by omega
      simp [bitValue, hz]
  · have he : 2 ≤ (w i).val := Nat.le_of_not_lt (fun h => hi ((low_iff hp i).mp h))
    have hpat : p i = some (w i) := by simpa [pattern, not_lt_of_ge he] using (congrFun hp i).symm
    simp [fill, hi, hpat]

private def fiberEquiv {n : ℕ} (hn : 2 ≤ n) (p : Pattern n) (hp : valid p) :
    {w : AlphabetWord n // pattern w = p} ≃ Word (vacancies p).card where
  toFun w := pack p w.val
  invFun w := ⟨fill hn p w, pattern_fill hn p hp w⟩
  left_inv w := Subtype.ext (fill_pack hn w.prop)
  right_inv w := pack_fill hn p w

theorem improves_filled {n r : ℕ} (hn : 2 ≤ n) {p : Pattern n} (hp : valid p)
    {u v : Word (vacancies p).card}
    (hcompare : CoverTransport.intervalLISLE (BinaryIntervalCoupling.asNat u) (BinaryIntervalCoupling.asNat v))
    (mark : Fin n → Option (Fin r))
    (hm : CoverTransport.isCover (fun i => (fill hn p u i).val) mark) :
    ∃ mark' : Fin n → Option (Fin r),
      CoverTransport.isCover (fun i => (fill hn p v i).val) mark' ∧
        (CoverTransport.selected mark).card ≤ (CoverTransport.selected mark').card := by
  have hu := pattern_fill hn p hp u
  have hv := pattern_fill hn p hp v
  apply PackedCoverTransport.improves (vacancies p) (slots p) (low_iff hu) (low_iff hv)
    (fun i hi => congrArg Fin.val (same_high hu hv i hi)) _ mark hm
  have packed_value (w : Word (vacancies p).card) :
      (fun j => (fill hn p w (slots p j).val).val) = BinaryIntervalCoupling.asNat w := by
    funext j
    rw [slot_value]
    rfl
  rwa [packed_value u, packed_value v]

end FixedLetterSlots

/-! Count occurrences in a word by its high-letter pattern and packed binary word. -/

namespace SlotOccurrences

open FixedLetterSlots
open CyclicBinaryWords (Word size count_complement)

private def occurrences {n : ℕ} (w : AlphabetWord n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun i => w i = a).card

private def assigned {n : ℕ} (p : Pattern n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun i => p i = some a).card

theorem low_val {n : ℕ} (hn : 2 ≤ n) (b : Bool) : (bitValue hn b).val < 2 := by
  cases b <;> simp [bitValue]

theorem bit_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (bitValue hn) := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp [bitValue] at *

theorem count_low {n : ℕ} (hn : 2 ≤ n) {p : Pattern n} (hp : valid p)
    (w : Word (vacancies p).card) (b : Bool) :
    (List.ofFn w).count b = occurrences (fill hn p w) (bitValue hn b) := by
  rw [BinaryIntervalCoupling.count_word, occurrences]
  apply Finset.card_bij (fun j _ => (slots p j).val)
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [slot_value, he]⟩
  · intro j _ k _ h
    exact (slots p).injective (Subtype.ext h)
  · intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hl : (fill hn p w i).val < 2 := he ▸ low_val hn b
    have hi' := (low_iff (pattern_fill hn p hp w) i).mp hl
    let j := (slots p).symm ⟨i, hi'⟩
    have hj : (slots p j).val = i := congrArg Subtype.val ((slots p).apply_symm_apply _)
    have hbit : w j = b := bit_injective hn (by rw [← slot_value, hj, he])
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, hj⟩

theorem count_high {n : ℕ} {w : AlphabetWord n} {p : Pattern n}
    (h : pattern w = p) {a : Fin n} (ha : 2 ≤ a.val) : occurrences w a = assigned p a := by
  unfold occurrences assigned
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he := congrFun h i
  rw [← he]
  change w i = a ↔ (if (w i).val < 2 then none else some (w i)) = some a
  by_cases hi : (w i).val < 2
  · have hne : w i ≠ a := fun hn => (not_lt_of_ge ha) (hn ▸ hi)
    simp [hi, hne]
  · simp [hi]

theorem count_vacancies {n : ℕ} (hn : 2 ≤ n) {p : Pattern n} (hp : valid p)
    (w : Word (vacancies p).card) :
    occurrences (fill hn p w) (bitValue hn false) + occurrences (fill hn p w) (bitValue hn true) =
      (vacancies p).card := by
  rw [← count_low hn hp w false, ← count_low hn hp w true, Nat.add_comm, count_complement, List.length_ofFn]

theorem valid_pattern {n : ℕ} (w : AlphabetWord n) : valid (pattern w) := by
  intro i a h
  unfold pattern at h
  split at h
  · contradiction
  · rename_i hhigh
    injection h with he
    exact Nat.le_of_not_lt (he ▸ hhigh)

end SlotOccurrences

/-! Separate a fixed-content word into its larger-letter pattern and its binary filling. -/

namespace PatternStrata

open FixedLetterSlots SlotOccurrences
open CyclicBinaryWords (Word size)

private abbrev Contents {n : ℕ} (q : Fin n → ℕ) :=
  {w : AlphabetWord n // ∀ a, occurrences w a = q a}

private abbrev PatternLayer {n : ℕ} (m : ℕ) (x : Fin n → ℕ) :=
  {p : Pattern n // valid p ∧ (vacancies p).card = m ∧ ∀ a, 2 ≤ a.val → assigned p a = x a}

private abbrev Bits (m k : ℕ) := {w : Word m // size w = k}

private def contentPattern {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (w : Contents q) : PatternLayer m x := by
  let p := pattern w.val
  have hp : valid p := valid_pattern w.val
  have hf : fill hn p (pack p w.val) = w.val := fill_pack hn rfl
  refine ⟨p, hp, ?_, ?_⟩
  · have hc := count_vacancies hn hp (pack p w.val)
    rw [hf, w.prop (bitValue hn false), w.prop (bitValue hn true), hsize] at hc
    exact hc.symm
  · intro a ha
    rw [← count_high (show pattern w.val = p from rfl) ha, w.prop a, hhigh a ha]

private theorem filled_content {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (p : PatternLayer m x)
    (w : Bits (vacancies p.val).card (q (bitValue hn true))) :
    ∀ a, occurrences (fill hn p.val w.val) a = q a := by
  obtain ⟨hp, hcard, hassigned⟩ := p.prop
  intro a
  by_cases ha : 2 ≤ a.val
  · rw [count_high (pattern_fill hn p.val hp w.val) ha, hassigned a ha, hhigh a ha]
  · have he : a = bitValue hn false ∨ a = bitValue hn true := by
      have h : a.val = 0 ∨ a.val = 1 := by omega
      exact h.imp Fin.ext Fin.ext
    have hone := (count_low hn hp w.val true).symm.trans w.prop
    rcases he with rfl | rfl
    · have hsum := count_vacancies hn hp w.val
      rw [hone] at hsum
      omega
    · exact hone

private def fiberBits {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (p : PatternLayer m x) :
    {w : Contents q // contentPattern hn hsize hhigh w = p} ≃
      Bits (vacancies p.val).card (q (bitValue hn true)) where
  toFun w := by
    have he : pattern w.val.val = p.val := congrArg Subtype.val w.prop
    refine ⟨pack p.val w.val.val, ?_⟩
    change (List.ofFn (pack p.val w.val.val)).count true = _
    rw [count_low hn p.prop.1, fill_pack hn he, w.val.prop]
  invFun w := by
    refine ⟨⟨fill hn p.val w.val, filled_content hn hsize hhigh p w⟩, ?_⟩
    exact Subtype.ext (pattern_fill hn p.val p.prop.1 w.val)
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact fill_pack hn (congrArg Subtype.val w.prop)
  right_inv w := Subtype.ext (pack_fill hn p.val w.val)

private def equiv {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) : Contents q ≃
    Σ p : PatternLayer m x, Bits (vacancies p.val).card (q (bitValue hn true)) :=
  (Equiv.sigmaFiberEquiv (contentPattern hn hsize hhigh)).symm.trans
    (Equiv.sigmaCongrRight (fiberBits hn hsize hhigh))

theorem equiv_symm_apply {n m : ℕ} {x q : Fin n → ℕ} (hn : 2 ≤ n)
    (hsize : q (bitValue hn false) + q (bitValue hn true) = m)
    (hhigh : ∀ a, 2 ≤ a.val → q a = x a) (p : PatternLayer m x)
    (w : Bits (vacancies p.val).card (q (bitValue hn true))) :
    ((equiv hn hsize hhigh).symm ⟨p, w⟩).val = fill hn p.val w.val := rfl

end PatternStrata

/-! Assemble binary edge weights across the disjoint larger-letter patterns. -/

namespace PatternBlockWeights

open scoped BigOperators

private noncomputable def block {P : Type} {A B : P → Type} (M : ∀ p, A p → B p → ℕ)
    (u : Sigma A) (v : Sigma B) : ℕ := by
  classical
  exact if h : v.1 = u.1 then M u.1 u.2 (cast (congrArg B h) v.2) else 0

theorem row {P : Type} {A B : P → Type} [Fintype P] [∀ p, Fintype (B p)]
    (M : ∀ p, A p → B p → ℕ) (m : ℕ) (hrow : ∀ p a, ∑ b, M p a b = m)
    (u : Sigma A) : ∑ v : Sigma B, block M u v = m := by
  classical
  obtain ⟨p, a⟩ := u
  rw [Fintype.sum_sigma, Finset.sum_eq_single p]
  · simpa [block] using hrow p a
  · intro q _ hq
    simp [block, hq]
  · simp

theorem col {P : Type} {A B : P → Type} [Fintype P] [∀ p, Fintype (A p)]
    (M : ∀ p, A p → B p → ℕ) (m : ℕ) (hcol : ∀ p b, ∑ a, M p a b = m)
    (v : Sigma B) : ∑ u : Sigma A, block M u v = m := by
  classical
  obtain ⟨p, b⟩ := v
  rw [Fintype.sum_sigma, Finset.sum_eq_single p]
  · simpa [block] using hcol p b
  · intro q _ hq
    have hpq : p ≠ q := Ne.symm hq
    simp [block, hpq]
  · simp

theorem positive {P : Type} {A B : P → Type} (M : ∀ p, A p → B p → ℕ)
    (u : Sigma A) (v : Sigma B) (h : 0 < block M u v) :
    ∃ p a b, u = ⟨p, a⟩ ∧ v = ⟨p, b⟩ ∧ 0 < M p a b := by
  classical
  obtain ⟨p, a⟩ := u
  obtain ⟨q, b⟩ := v
  by_cases hq : q = p
  · subst q
    exact ⟨p, a, b, rfl, rfl, by simpa [block] using h⟩
  · simp [block, hq] at h

open CyclicBinaryWords (Word size)
open CircularBinaryCoupling (tickets legal legal_iff row_tickets column_tickets)
open PatternStrata (Bits)

theorem binary_rows {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k ≤ m) (a : Bits m k) :
    ∑ b : Bits m (k-1), tickets k a.val b.val = k := by
  classical
  rw [← Finset.subtype_univ (fun b : Word m => size b = k-1), Finset.sum_subtype_eq_sum_filter]
  calc
    _ = ∑ b : Word m, tickets k a.val b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hne : size b ≠ k-1 := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [tickets, legal_iff hk, hne]
    _ = k := by simp [row_tickets hm, a.prop]

theorem binary_cols {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k ≤ m) (b : Bits m (k-1)) :
    ∑ a : Bits m k, tickets k a.val b.val = m-k+1 := by
  classical
  rw [← Finset.subtype_univ (fun a : Word m => size a = k),
    Finset.sum_subtype_eq_sum_filter (fun a : Word m => tickets k a b.val)]
  calc
    _ = ∑ a : Word m, tickets k a b.val := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      have hne : size a ≠ k := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [tickets, legal, hne]
    _ = _ := by simp [column_tickets hk hm, b.prop]

end PatternBlockWeights

open scoped BigOperators

namespace CouplingComposition

/-- Glue two finite rational couplings, keeping track of positive support through a shared state. -/
theorem glue {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → ℚ) (q : β → ℚ) (r : γ → ℚ)
    (A : α → β → ℚ) (B : β → γ → ℚ)
    (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ y z, 0 ≤ B y z)
    (hAr : ∀ x, ∑ y, A x y = p x) (hAc : ∀ y, ∑ x, A x y = q y)
    (hBr : ∀ y, ∑ z, B y z = q y) (hBc : ∀ z, ∑ y, B y z = r z) :
    ∃ C : α → γ → ℚ,
      (∀ x z, 0 ≤ C x z) ∧ (∀ x, ∑ z, C x z = p x) ∧ (∀ z, ∑ x, C x z = r z) ∧
        (∀ x z, 0 < C x z → ∃ y, 0 < A x y ∧ 0 < B y z) := by
  let C (x : α) (z : γ) := ∑ y, A x y * B y z / q y
  have hq (y : β) : 0 ≤ q y := hAc y ▸ Finset.sum_nonneg fun x _ => hA x y
  have hterm (x : α) (y : β) (z : γ) : 0 ≤ A x y * B y z / q y :=
    div_nonneg (mul_nonneg (hA x y) (hB y z)) (hq y)
  refine ⟨C, fun x z => Finset.sum_nonneg fun y _ => hterm x y z, ?_, ?_, ?_⟩
  · intro x
    calc
      (∑ z, C x z) = ∑ y, ∑ z, A x y * B y z / q y := Finset.sum_comm
      _ = ∑ y, A x y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_div, ← Finset.mul_sum, hBr y]
        by_cases hzero : q y = 0
        · have hsum := (hAc y).trans hzero
          have hAx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hA x y)).mp hsum x (by simp)
          simp [hzero, hAx]
        · exact mul_div_cancel_right₀ _ hzero
      _ = p x := hAr x
  · intro z
    calc
      (∑ x, C x z) = ∑ y, ∑ x, A x y * B y z / q y := Finset.sum_comm
      _ = ∑ y, B y z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_div, ← Finset.sum_mul, hAc y]
        by_cases hzero : q y = 0
        · have hsum := (hBr y).trans hzero
          have hBz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hB y z)).mp hsum z (by simp)
          simp [hzero, hBz]
        · rw [mul_comm, mul_div_cancel_right₀ _ hzero]
      _ = r z := hBc z
  · intro x z hpos
    have hfunction := (Fintype.sum_pos_iff_of_nonneg fun y => hterm x y z).mp hpos
    obtain ⟨y, hy⟩ := (Pi.lt_def.1 hfunction).2
    have hprod : 0 < A x y * B y z := (div_pos_iff.mp hy).elim And.left fun h =>
      False.elim ((not_lt_of_ge (hq y)) h.2)
    rcases mul_pos_iff.mp hprod with h | h
    · exact ⟨y, h⟩
    · exact ((not_lt_of_ge (hA x y)) h.1).elim

end CouplingComposition

/-! Unit equalizing transfers between decreasing nonnegative integer vectors. -/

namespace IntegerTransfers

open scoped BigOperators

private def initialSegment (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < k

private def prefixSum {n : ℕ} (x : Fin n → ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ initialSegment n k, (x i : ℤ)

private def transfer {n : ℕ} (y : Fin n → ℕ) (i j : Fin n) (k : Fin n) : ℕ :=
  if k = i then y k - 1 else if k = j then y k + 1 else y k

private def equalize {n : ℕ} (y z : Fin n → ℕ) : Prop :=
  ∃ i j : Fin n, i < j ∧ y j + 2 ≤ y i ∧ z = transfer y i j

private def surplus {n : ℕ} (x y : Fin n → ℕ) : ℕ :=
  ∑ i, (y i - x i)

private theorem prefix_transfer {n : ℕ} (y : Fin n → ℕ) {i j : Fin n}
    (hij : i ≠ j) (hi : 1 ≤ y i) (k : ℕ) :
    prefixSum (transfer y i j) k = prefixSum y k + (if j.val < k then 1 else 0) -
        (if i.val < k then 1 else 0) := by
  have coord (t : Fin n) : (transfer y i j t : ℤ) =
      (y t : ℤ) + (if t = j then 1 else 0) - (if t = i then 1 else 0) := by
    by_cases ht : t = i
    · subst t
      simp [transfer, hij, Nat.cast_sub hi]
    · by_cases h : t = j
      · subst t
        simp [transfer, hij.symm]
      · simp [transfer, ht, h]
  unfold prefixSum
  simp_rw [coord]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [initialSegment]

private theorem surplus_decreases {n : ℕ} (x y : Fin n → ℕ) {i j : Fin n}
    (hij : i ≠ j) (hi : x i < y i) (hj : y j < x j) :
    surplus x (transfer y i j) < surplus x y := by
  have coord (t : Fin n) : ((transfer y i j t - x t : ℕ) : ℤ) =
      ((y t - x t : ℕ) : ℤ) - (if t = i then 1 else 0) := by
    by_cases ht : t = i
    · subst t
      simp [transfer]
      omega
    · by_cases h : t = j
      · subst t
        simp [transfer, hij.symm]
        omega
      · simp [transfer, ht, h]
  have heq : (surplus x (transfer y i j) : ℤ) = (surplus x y : ℤ) - 1 := by
    unfold surplus
    push_cast
    simp_rw [coord]
    rw [Finset.sum_sub_distrib]
    simp
  omega

private theorem balanced_step {n : ℕ} {x y : Fin n → ℕ}
    (hx : Antitone x) (hy : Antitone y) (htot : prefixSum x n = prefixSum y n)
    (hdom : ∀ k, prefixSum x k ≤ prefixSum y k) (hne : y ≠ x) :
    ∃ z, equalize y z ∧ Antitone z ∧ prefixSum x n = prefixSum z n ∧
      (∀ k, prefixSum x k ≤ prefixSum z k) ∧ surplus x z < surplus x y := by
  classical
  let D := Finset.univ.filter fun k : Fin n => y k < x k
  have hasDeficit : D.Nonempty := by
    by_contra h
    have hle (k : Fin n) : x k ≤ y k := by
      by_contra! hk
      exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have heq : ∀ k : Fin n, x k = y k := by
      intro k
      apply le_antisymm (hle k)
      by_contra! hlt
      have hk : k ∈ initialSegment n n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
      have hsum : prefixSum x n < prefixSum y n := Finset.sum_lt_sum
        (fun t _ => by exact_mod_cast hle t) ⟨k, hk, by exact_mod_cast hlt⟩
      omega
    exact hne (funext fun k => (heq k).symm)
  let j := D.min' hasDeficit
  have hj : y j < x j := (Finset.mem_filter.mp (D.min'_mem hasDeficit)).2
  have noDeficit (k : Fin n) (hk : k < j) : x k ≤ y k := by
    by_contra! hd
    exact (not_le_of_gt hk) (D.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))
  let S := Finset.univ.filter fun k : Fin n => k < j ∧ x k < y k
  have hasSurplus : S.Nonempty := by
    by_contra h
    have hle (k : Fin n) (hk : k ∈ initialSegment n (j.val+1)) : y k ≤ x k := by
      have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_filter.mp hk).2
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact hj.le
      · by_contra! hk'
        exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hk'⟩⟩
    have hjmem : j ∈ initialSegment n (j.val+1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
    have hsum : prefixSum y (j.val+1) < prefixSum x (j.val+1) := Finset.sum_lt_sum
      (fun t ht => by exact_mod_cast hle t ht) ⟨j, hjmem, by exact_mod_cast hj⟩
    exact (not_lt_of_ge (hdom _)) hsum
  let i := S.max' hasSurplus
  have himem : i ∈ S := S.max'_mem hasSurplus
  have hij : i < j := (Finset.mem_filter.mp himem).2.1
  have hi : x i < y i := (Finset.mem_filter.mp himem).2.2
  have noSurplus (k : Fin n) (hik : i < k) (hkj : k < j) : y k ≤ x k := by
    by_contra! hs
    exact (not_le_of_gt hik) (S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hs⟩))
  have hgap : y j + 2 ≤ y i := by
    have h := hx hij.le
    omega
  have after_i (k : Fin n) (hik : i < k) : y k < y i := by
    by_cases hkj : k < j
    · have h₁ := noSurplus k hik hkj
      have h₂ := hx hik.le
      omega
    · have h := hy (le_of_not_gt hkj)
      omega
  have before_j (k : Fin n) (hkj : k < j) : y j < y k := by
    have h₁ := noDeficit k hkj
    have h₂ := hx hkj.le
    omega
  let z := transfer y i j
  refine ⟨z, ⟨i, j, hij, hgap, rfl⟩, ?_, ?_, ?_, surplus_decreases x y hij.ne hi hj⟩
  · intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    have h := hy hab.le
    by_cases hai : a = i
    · subst a
      by_cases hbj : b = j
      · subst b
        simp [z, transfer, hij.ne.symm]
        omega
      · have hb := after_i b hab
        simp [z, transfer, hab.ne.symm, hbj]
        omega
    · by_cases hbj : b = j
      · subst b
        have ha := before_j a hab
        simp [z, transfer, hai, hab.ne, hij.ne.symm]
        omega
      · by_cases haj : a = j
        · subst a
          have hbi : b ≠ i := by
            intro hbi
            rw [hbi] at hab
            exact (not_lt_of_ge hij.le) hab
          simp [z, transfer, hij.ne.symm, hbi, hbj]
          omega
        · by_cases hbi : b = i
          · subst b
            simpa [z, transfer, hai, haj] using (Nat.sub_le (y i) 1).trans h
          · simpa [z, transfer, hai, hbj, haj, hbi] using h
  · have h := prefix_transfer y hij.ne (by omega) n
    rw [if_pos i.isLt, if_pos j.isLt, add_sub_cancel_right] at h
    exact htot.trans h.symm
  · intro k
    have hformula := prefix_transfer y hij.ne (by omega) k
    change prefixSum x k ≤ prefixSum (transfer y i j) k
    rw [hformula]
    by_cases hik : i.val < k
    · by_cases hjk : j.val < k
      · simpa [hik, hjk] using hdom k
      · have strict : prefixSum x k < prefixSum y k := by
          have himem : i ∈ initialSegment n k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
          apply Finset.sum_lt_sum _ ⟨i, himem, by exact_mod_cast hi⟩
          intro t ht
          have htk := (Finset.mem_filter.mp ht).2
          have htj : t < j := show t.val < j.val by omega
          exact_mod_cast noDeficit t htj
        simp [hik, hjk]
        omega
    · have hji : i.val < j.val := hij
      have hjk : ¬ j.val < k := by omega
      simpa [hik, hjk] using hdom k

set_option maxHeartbeats 1000000 in
/-- Integer majorization has a finite sequence of unit equalizing transfers. -/
theorem reaches {n : ℕ} {x y : Fin n → ℕ} (hx : Antitone x) (hy : Antitone y)
    (htot : prefixSum x n = prefixSum y n) (hdom : ∀ k, prefixSum x k ≤ prefixSum y k) :
    Relation.ReflTransGen equalize y x := by
  generalize ht : surplus x y = amount
  induction amount using Nat.strong_induction_on generalizing y with
  | h amount ih =>
    by_cases h : y = x
    · subst y
      exact .refl
    · obtain ⟨z, hz, hzs, hzt, hzd, hlt⟩ := balanced_step hx hy htot hdom h
      exact Relation.ReflTransGen.head hz (ih (surplus x z) (ht ▸ hlt) hzs hzt hzd rfl)

end IntegerTransfers

/-! Apply unit equalizing transfers to the exact Kostka catalogue row lengths. -/

namespace PartitionTransfers

open scoped BigOperators
open OMA.S_mo_506584 (row Dom)
open IntegerTransfers (prefixSum initialSegment)

private theorem card_le_sum_of_positive (parts : Multiset ℕ)
    (positive : ∀ j ∈ parts, 0 < j) : parts.card ≤ parts.sum := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons a parts ih =>
    have ha := positive a (Multiset.mem_cons_self _ _)
    have hp := ih fun j hj => positive j (Multiset.mem_cons_of_mem hj)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem columns_sum (n : ℕ) (parts : Multiset ℕ)
    (hbound : ∀ j ∈ parts, j ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (parts.filter (fun a => j ≤ a)).card = parts.sum := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons a parts ih =>
    have ha := hbound a (Multiset.mem_cons_self _ _)
    have hp := ih fun j hj => hbound j (Multiset.mem_cons_of_mem hj)
    have hcard (j : ℕ) : ((a ::ₘ parts).filter (fun x => j ≤ x)).card =
        (parts.filter (fun x => j ≤ x)).card + (if j ≤ a then 1 else 0) := by
      by_cases h : j ≤ a <;> simp [h]
    have hfilter : ((Finset.Icc 1 n).filter (fun j => j ≤ a)) = Finset.Icc 1 a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    simp_rw [hcard]
    rw [Finset.sum_add_distrib, hp, ← Finset.card_filter, hfilter]
    simp [Nat.card_Icc, Nat.add_comm]

theorem row_antitone {n : ℕ} (m : Nat.Partition n) : Antitone (fun i : Fin n => row m i) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hmem, lt_of_le_of_lt hij hgt⟩

theorem row_total {n : ℕ} (m : Nat.Partition n) : ∑ i ∈ Finset.range n, row m i = n := by
  have hcnt (j : ℕ) : (m.parts.filter (fun a => j ≤ a)).card ≤ n := by
    calc
      _ ≤ m.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ m.parts.sum := card_le_sum_of_positive m.parts fun _ h => m.parts_pos h
      _ = n := m.parts_sum
  unfold row
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.Icc 1 n, (m.parts.filter fun a => j ≤ a).card := by
      apply Finset.sum_congr rfl
      intro j _
      let c := (m.parts.filter fun a => j ≤ a).card
      change ∑ i ∈ Finset.range n, ite (i < c) 1 0 = c
      have hc : c ≤ n := hcnt j
      have hfilter : (Finset.range n).filter (fun i => i < c) = Finset.range c := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.card_filter, hfilter, Finset.card_range]
    _ = n := (columns_sum n m.parts (fun _ h => m.le_of_mem_parts h)).trans m.parts_sum

theorem row_zero {n : ℕ} (m : Nat.Partition n) {i : ℕ} (hi : n ≤ i) : row m i = 0 := by
  unfold row
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro c _ hc
  have hcard : (m.parts.filter (fun x => c ≤ x)).card ≤ m.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hsum := card_le_sum_of_positive m.parts (fun _ hm => m.parts_pos hm)
  rw [m.parts_sum] at hsum
  omega

theorem row_prefix {n : ℕ} (m : Nat.Partition n) (k : ℕ) :
    prefixSum (fun i : Fin n => row m i) k = ∑ i ∈ Finset.range (min n k), (row m i : ℤ) := by
  unfold prefixSum initialSegment
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if i < k then (row m i : ℤ) else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem reaches {n : ℕ} {m m' : Nat.Partition n} (h : Dom m m') :
    Relation.ReflTransGen IntegerTransfers.equalize (fun i : Fin n => row m i) (fun i => row m' i) := by
  apply IntegerTransfers.reaches (row_antitone m') (row_antitone m)
  · rw [row_prefix m' n, row_prefix m n, min_self]
    push_cast [← Nat.cast_sum]
    rw [row_total, row_total]
  · intro k
    rw [row_prefix, row_prefix]
    exact_mod_cast h (min n k)

end PartitionTransfers

/-! Reduce the exact word coupling target to one-unit transfers of fixed content. -/

namespace KostkaCouplingChain

open scoped BigOperators
open OMA.S_mo_506584 (row Dom multinom)

private abbrev Word (n : ℕ) := Fin n → Fin n

private def contentMultinomial {n : ℕ} (content : Fin n → ℕ) : ℚ :=
  (n.factorial : ℚ) / ∏ i, ((content i).factorial : ℚ)

private def mass {n : ℕ} (content : Fin n → ℕ) (w : Word n) : ℚ :=
  if ∀ k, (Finset.univ.filter fun i => w i = k).card = content k then
    (1 : ℚ) / contentMultinomial content else 0

private def improves {n : ℕ} (u v : Word n) : Prop :=
  ∀ r ≤ n, ∀ mark : Fin n → Option (Fin r),
    CoverTransport.isCover (fun i => (u i).val) mark →
    ∃ mark' : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (v i).val) mark' ∧
      (CoverTransport.selected mark).card ≤ (CoverTransport.selected mark').card

private def coupled {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∃ C : Word n → Word n → ℚ,
    (∀ u v, 0 ≤ C u v) ∧ (∀ u, ∑ v, C u v = mass x u) ∧ (∀ v, ∑ u, C u v = mass y v) ∧
    (∀ u v, 0 < C u v → improves u v)

private theorem mass_nonneg {n : ℕ} (x : Fin n → ℕ) (u : Word n) : 0 ≤ mass x u := by
  unfold mass
  split
  · unfold contentMultinomial
    positivity
  · exact le_rfl

theorem diagonal {n : ℕ} (x : Fin n → ℕ) : coupled x x := by
  classical
  let C (u v : Word n) := if u = v then mass x u else 0
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro u v
    by_cases huv : u = v <;> simp [C, huv, mass_nonneg]
  · intro u
    simp [C]
  · intro v
    simp [C]
  · intro u v h r _ mark hcover
    have huv : u = v := by
      by_contra hn
      simp [C, hn] at h
    subst v
    exact ⟨mark, hcover, le_rfl⟩

theorem compose {n : ℕ} {x y z : Fin n → ℕ} (hxy : coupled x y) (hyz : coupled y z) :
    coupled x z := by
  obtain ⟨A, hA, hAr, hAc, hoA⟩ := hxy
  obtain ⟨B, hB, hBr, hBc, hoB⟩ := hyz
  obtain ⟨C, hC, hCr, hCc, hsupport⟩ :=
    CouplingComposition.glue (mass x) (mass y) (mass z) A B hA hB hAr hAc hBr hBc
  refine ⟨C, hC, hCr, hCc, ?_⟩
  intro u w hw r hr mark hu
  obtain ⟨v, huv, hvw⟩ := hsupport u w hw
  obtain ⟨mark', hv, hsize⟩ := hoA _ _ huv r hr mark hu
  obtain ⟨mark'', hw, hsize'⟩ := hoB _ _ hvw r hr mark' hv
  exact ⟨mark'', hw, hsize.trans hsize'⟩

theorem from_transfers {n : ℕ} {x y : Fin n → ℕ}
    (localCoupling : ∀ u v : Fin n → ℕ, IntegerTransfers.equalize u v → coupled v u)
    (h : Relation.ReflTransGen IntegerTransfers.equalize y x) : coupled x y := by
  induction h with
  | refl => exact diagonal _
  | tail _ hstep ih => exact compose (localCoupling _ _ hstep) ih

theorem partitions {n : ℕ} {m m' : Nat.Partition n} (hdom : Dom m m')
    (localCoupling : ∀ u v : Fin n → ℕ, IntegerTransfers.equalize u v → coupled v u) :
    coupled (fun i : Fin n => row m' i) (fun i : Fin n => row m i) :=
  from_transfers localCoupling (PartitionTransfers.reaches hdom)

theorem exact_mass {n : ℕ} (m : Nat.Partition n) (w : Word n) :
    mass (fun i => row m i) w =
      if ∀ k : Fin n, (Finset.univ.filter fun i => w i = k).card = row m k then
        (1 : ℚ) / multinom m else 0 := by
  unfold mass contentMultinomial multinom
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ((row m i).factorial : ℚ))]

end KostkaCouplingChain

/-! Normalize the two-layer word weights to the catalogue multinomial. -/

namespace ContentNormalization

open scoped BigOperators
open FixedLetterSlots (AlphabetWord bitValue)
open SlotOccurrences (occurrences)
open PatternStrata (Contents)
open KostkaCouplingChain (contentMultinomial mass coupled improves)

theorem multinomial_pos {n : ℕ} (q : Fin n → ℕ) : 0 < contentMultinomial q := by
  unfold contentMultinomial
  have hfac : ∀ i : Fin n, (0 : ℚ) < (q i).factorial := fun i => by exact_mod_cast Nat.factorial_pos (q i)
  exact div_pos (by exact_mod_cast Nat.factorial_pos n) (Finset.prod_pos fun i _ => hfac i)

theorem scales {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℕ)
    (h0 : y (bitValue hn false) = x (bitValue hn false) + 1)
    (h1 : x (bitValue hn true) = y (bitValue hn true) + 1)
    (hhigh : ∀ a, 2 ≤ a.val → y a = x a) :
    (x (bitValue hn true) : ℚ) * contentMultinomial x =
      (y (bitValue hn false) : ℚ) * contentMultinomial y := by
  classical
  let a := bitValue hn false
  let b := bitValue hn true
  have hab : b ≠ a := by intro e; have t := congrArg Fin.val e; change 1 = 0 at t; omega
  let rest := (Finset.univ.erase a).erase b
  let fact (q : Fin n → ℕ) (i : Fin n) : ℚ := (q i).factorial
  have split (q : Fin n → ℕ) : (∏ i, fact q i) = fact q a * fact q b * ∏ i ∈ rest, fact q i := by
    have ha : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ (fact q) ha, ← Finset.mul_prod_erase _ (fact q) hb]
    simp [rest, mul_assoc]
  have rest_eq : (∏ i ∈ rest, fact x i) = ∏ i ∈ rest, fact y i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne₁ := (Finset.mem_erase.mp hi).1
    have hne₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi' : 2 ≤ i.val := by
      by_contra! h
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
      · exact hne₀ (Fin.ext h)
      · exact hne₁ (Fin.ext h)
    simp [fact, hhigh i hi']
  have hXa : (0 : ℚ) < ∏ i, fact x i := Finset.prod_pos fun i _ => by
    change (0 : ℚ) < ((x i).factorial : ℚ)
    exact_mod_cast Nat.factorial_pos (x i)
  have hYa : (0 : ℚ) < ∏ i, fact y i := Finset.prod_pos fun i _ => by
    change (0 : ℚ) < ((y i).factorial : ℚ)
    exact_mod_cast Nat.factorial_pos (y i)
  have hx : fact x b = (x b : ℚ) * fact y b := by
    change ((x b).factorial : ℚ) = (x b : ℚ) * ((y b).factorial : ℚ)
    have hb : x b = y b + 1 := h1
    rw [hb, Nat.factorial_succ, Nat.cast_mul]
  have hy : fact y a = (y a : ℚ) * fact x a := by
    change ((y a).factorial : ℚ) = (y a : ℚ) * ((x a).factorial : ℚ)
    have ha : y a = x a + 1 := h0
    rw [ha, Nat.factorial_succ, Nat.cast_mul]
  have hproducts : (x b : ℚ) * (∏ i, fact y i) = (y a : ℚ) * (∏ i, fact x i) := by
    rw [split x, split y, hx, hy, rest_eq]
    ring
  change (x b : ℚ) * ((n.factorial : ℚ) / ∏ i, fact x i) =
    (y a : ℚ) * ((n.factorial : ℚ) / ∏ i, fact y i)
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hXa.ne' hYa.ne']
  calc
    _ = (n.factorial : ℚ) * ((x b : ℚ) * ∏ i, fact y i) := by ring
    _ = (n.factorial : ℚ) * ((y a : ℚ) * ∏ i, fact x i) := by rw [hproducts]
    _ = _ := by ring

private theorem sum_dite_subtype {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p]
    (f : Subtype p → ℚ) :
    (∑ a, if ha : p a then f ⟨a, ha⟩ else 0) = ∑ a : Subtype p, f a := by
  classical
  let F (a : T) := if ha : p a then f ⟨a, ha⟩ else 0
  change (∑ a, F a) = _
  calc
    _ = ∑ a ∈ Finset.univ.filter p, F a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ h
      have hn : ¬ p a := fun ha => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      simp [F, hn]
    _ = ∑ a : Subtype p, F a.val := by
      rw [← Finset.subtype_univ p, Finset.sum_subtype_eq_sum_filter F]
    _ = _ := by apply Finset.sum_congr rfl; intro a _; simp [F, a.prop]

theorem ambient {n : ℕ} {x y : Fin n → ℕ} (C : Contents x → Contents y → ℚ)
    (hnonneg : ∀ u v, 0 ≤ C u v)
    (hrow : ∀ u, ∑ v, C u v = (1 : ℚ) / contentMultinomial x)
    (hcol : ∀ v, ∑ u, C u v = (1 : ℚ) / contentMultinomial y)
    (hpos : ∀ u v, 0 < C u v → improves u.val v.val) : coupled x y := by
  classical
  let D (u v : AlphabetWord n) : ℚ :=
    if hu : ∀ a, occurrences u a = x a then
      if hv : ∀ a, occurrences v a = y a then C ⟨u, hu⟩ ⟨v, hv⟩ else 0
    else 0
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [D]
    split
    · split
      · apply hnonneg
      · exact le_rfl
    · exact le_rfl
  · intro u
    change (∑ v, D u v) = if ∀ a, occurrences u a = x a then (1 : ℚ) / contentMultinomial x else 0
    by_cases hu : ∀ a, occurrences u a = x a
    · simpa [D, hu] using (sum_dite_subtype _ (C ⟨u, hu⟩)).trans (hrow ⟨u, hu⟩)
    · simp [D, hu]
  · intro v
    change (∑ u, D u v) = if ∀ a, occurrences v a = y a then (1 : ℚ) / contentMultinomial y else 0
    by_cases hv : ∀ a, occurrences v a = y a
    · simpa [D, hv] using (sum_dite_subtype _ (fun u => C u ⟨v, hv⟩)).trans (hcol ⟨v, hv⟩)
    · simp [D, hv]
  · intro u v h
    dsimp only [D] at h
    split at h
    · split at h
      · exact hpos _ _ h
      · simp at h
    · simp at h

end ContentNormalization

/-! A unit balance transfer between the two smallest alphabet symbols. -/

namespace FirstTwoTransfer

open scoped BigOperators
open FixedLetterSlots (bitValue vacancies fill improves_filled)
open PatternStrata (Contents PatternLayer Bits)
open KostkaCouplingChain (contentMultinomial coupled improves)

set_option maxHeartbeats 1500000 in
theorem couple {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℕ)
    (h0 : y (bitValue hn false) = x (bitValue hn false) + 1)
    (h1 : x (bitValue hn true) = y (bitValue hn true) + 1)
    (hhigh : ∀ a, 2 ≤ a.val → y a = x a)
    (hbalanced : x (bitValue hn true) ≤ x (bitValue hn false)) : coupled x y := by
  classical
  let k := x (bitValue hn true)
  let m := x (bitValue hn false) + k
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkm : 2*k ≤ m := by dsimp [m, k]; omega
  have hyk : y (bitValue hn true) = k-1 := by dsimp [k]; omega
  have hym : y (bitValue hn false) + y (bitValue hn true) = m := by dsimp [m, k]; omega
  have htarget : m-k+1 = y (bitValue hn false) := by dsimp [m]; omega
  let P := PatternLayer m x
  let slotsIn (p : P) := (vacancies p.val).card
  let A (p : P) := Bits (slotsIn p) k
  let B (p : P) := Bits (slotsIn p) (y (bitValue hn true))
  let ex : Contents x ≃ Sigma A := PatternStrata.equiv hn rfl (fun _ _ => rfl)
  let ey : Contents y ≃ Sigma B := PatternStrata.equiv hn hym hhigh
  let edge (p : P) (u : A p) (v : B p) := CircularBinaryCoupling.tickets k u.val v.val
  let T (u : Contents x) (v : Contents y) := PatternBlockWeights.block edge (ex u) (ey v)
  have hcapacity (p : P) : 2*k ≤ slotsIn p := by
    change 2*k ≤ (vacancies p.val).card
    rwa [p.prop.2.1]
  have row (p : P) (u : A p) : ∑ v : B p, edge p u v = k := by
    change ∑ v : Bits (slotsIn p) (y (bitValue hn true)), CircularBinaryCoupling.tickets k u.val v.val = k
    rw [hyk]
    exact PatternBlockWeights.binary_rows hk (hcapacity p) u
  have col (p : P) (v : B p) : ∑ u : A p, edge p u v = y (bitValue hn false) := by
    let w : Bits (slotsIn p) (k-1) := ⟨v.val, v.prop.trans hyk⟩
    have h := PatternBlockWeights.binary_cols hk (hcapacity p) w
    have hc : slotsIn p = m := p.prop.2.1
    have htot : slotsIn p - k + 1 = y (bitValue hn false) := by omega
    exact h.trans htot
  have hrows (u : Contents x) : ∑ v : Contents y, T u v = k :=
    (Equiv.sum_comp ey (fun v => PatternBlockWeights.block edge (ex u) v)).trans
      (PatternBlockWeights.row edge k row (ex u))
  have hcols (v : Contents y) : ∑ u : Contents x, T u v = y (bitValue hn false) :=
    (Equiv.sum_comp ex (fun u => PatternBlockWeights.block edge u (ey v))).trans
      (PatternBlockWeights.col edge _ col (ey v))
  let denom : ℚ := (k : ℚ) * contentMultinomial x
  let C (u : Contents x) (v : Contents y) : ℚ := (T u v : ℚ) / denom
  have hdenom : denom = (y (bitValue hn false) : ℚ) * contentMultinomial y :=
    ContentNormalization.scales hn x y h0 h1 hhigh
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hy0Q : (0 : ℚ) < y (bitValue hn false) := by exact_mod_cast (show 0 < y (bitValue hn false) by omega)
  have mx := ContentNormalization.multinomial_pos x
  have my := ContentNormalization.multinomial_pos y
  apply ContentNormalization.ambient C
  · exact fun u v => div_nonneg (by positivity) (mul_nonneg hkQ.le mx.le)
  · intro u
    dsimp only [C]
    rw [← Finset.sum_div, ← Nat.cast_sum, hrows]
    dsimp [denom]
    field_simp [hkQ.ne', mx.ne']
  · intro v
    dsimp only [C]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcols, hdenom]
    field_simp [hy0Q.ne', my.ne']
  · intro u v h
    have hT : 0 < T u v := by
      by_contra! he
      have hz := Nat.eq_zero_of_le_zero he
      simp [C, hz] at h
    obtain ⟨p, a, b, hu, hv, he⟩ := PatternBlockWeights.positive edge (ex u) (ey v) hT
    have h_u : u.val = fill hn p.val a.val := by
      calc
        u.val = (ex.symm (ex u)).val := by simp
        _ = (ex.symm ⟨p, a⟩).val := by rw [hu]
        _ = _ := PatternStrata.equiv_symm_apply hn rfl (fun _ _ => rfl) p a
    have h_v : v.val = fill hn p.val b.val := by
      calc
        v.val = (ey.symm (ey v)).val := by simp
        _ = (ey.symm ⟨p, b⟩).val := by rw [hv]
        _ = _ := PatternStrata.equiv_symm_apply hn hym hhigh p b
    obtain ⟨j, hj, hflip, hzero⟩ := CircularBinaryCoupling.positive_edge (hcapacity p) he
    have hs : CoverTransport.intervalLISLE (BinaryIntervalCoupling.asNat a.val) (BinaryIntervalCoupling.asNat b.val) := by
      rw [hflip]
      exact BinaryIntervalCoupling.safe_interval hj hzero
    rw [h_u, h_v]
    intro _ _ mark hcover
    exact improves_filled hn p.prop.1 hs mark hcover

end FirstTwoTransfer

/-! Move a balance transfer to the first two symbols using shape-preserving content symmetry. -/

namespace KostkaSymmetryBridge

open FixedLetterSlots (bitValue)
open KostkaCouplingChain (coupled compose)
open OMA.S_mo_506584 (Dom row)

private def contentSymmetry : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℕ) (s : Equiv.Perm (Fin n)), coupled q (fun a => q (s a))

private theorem send_two {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ s : Equiv.Perm (Fin n), s (bitValue hn false) = i ∧ s (bitValue hn true) = j := by
  let a := bitValue hn false
  let b := bitValue hn true
  have hab : b ≠ a := by
    intro e
    have h := congrArg Fin.val e
    change 1 = 0 at h
    omega
  let first := Equiv.swap a i
  have hfirst : first a = i := Equiv.swap_apply_left _ _
  have hnext : first b ≠ i := by
    intro e
    exact hab (first.injective (e.trans hfirst.symm))
  let second := Equiv.swap (first b) j
  refine ⟨first.trans second, ?_, ?_⟩
  · change second (first a) = i
    rw [hfirst, show second i = i from Equiv.swap_apply_of_ne_of_ne hnext.symm hij]
  · exact Equiv.swap_apply_left _ _

theorem all_transfers (sym : contentSymmetry) {n : ℕ} {y x : Fin n → ℕ}
    (h : IntegerTransfers.equalize y x) : coupled x y := by
  obtain ⟨i, j, hij, hgap, rfl⟩ := h
  let x := IntegerTransfers.transfer y i j
  have hi : i.val < j.val := hij
  have hn : 2 ≤ n := by have := j.isLt; omega
  obtain ⟨s, hs₀, hs₁⟩ := send_two hn hij.ne
  let u (a : Fin n) := x (s a)
  let v (a : Fin n) := y (s a)
  have h0 : v (bitValue hn false) = u (bitValue hn false) + 1 := by
    simp [u, v, x, hs₀, IntegerTransfers.transfer]
    omega
  have h1 : u (bitValue hn true) = v (bitValue hn true) + 1 := by
    simp [u, v, x, hs₁, IntegerTransfers.transfer, hij.ne.symm]
  have hhigh (a : Fin n) (ha : 2 ≤ a.val) : v a = u a := by
    have hin : s a ≠ i := by
      intro he
      have hc := congrArg Fin.val (s.injective (he.trans hs₀.symm))
      change a.val = 0 at hc
      omega
    have hjn : s a ≠ j := by
      intro he
      have hc := congrArg Fin.val (s.injective (he.trans hs₁.symm))
      change a.val = 1 at hc
      omega
    simp [u, v, x, IntegerTransfers.transfer, hin, hjn]
  have hbal : u (bitValue hn true) ≤ u (bitValue hn false) := by
    simp [u, x, hs₀, hs₁, IntegerTransfers.transfer, hij.ne.symm]
    omega
  have hxu : coupled x u := sym n x s
  have huv : coupled u v := FirstTwoTransfer.couple hn u v h0 h1 hhigh hbal
  have hvy : coupled v y := by simpa [v] using sym n v s.symm
  exact compose (compose hxu huv) hvy

theorem partitions (sym : contentSymmetry) {n : ℕ} {m m' : Nat.Partition n} (h : Dom m m') :
    coupled (fun i : Fin n => row m' i) (fun i : Fin n => row m i) :=
  KostkaCouplingChain.partitions h (fun _ _ he => all_transfers sym he)

end KostkaSymmetryBridge

/-!
# Reduction to the fixed-content RSK coupling

H1 identifies the normalized Kostka sum with a word probability, by the
RSK bijection and Greene's theorem. H2 asks for a monotone coupling of
uniform words of the two fixed contents. O'Donnell and Wright, Efficient
Quantum Tomography (arXiv:1508.01907), Corollary 7.27 gives the binary
fixed-count coupling for substring LIS. RSK and the Bender–Knuth involution
let one move the two changed letters to the first two alphabet positions
while preserving the shape distribution. Condition on the locations and
values of all other letters and apply the binary coupling to the remaining
slots. The argument in Section 7 uses those substring bounds to replace the
two-letter parts of a disjoint increasing-subsequence cover. Compose the
couplings along unit majorization transfers.
-/

namespace OMA.R_mo_506584_R2

open scoped BigOperators
open OMA.S_mo_506584 (Dom g row multinom)

open Classical in
private theorem coupling_event_le {α β : Type} [Fintype α] [Fintype β]
    (A : α → Prop) (B : β → Prop) (s : α → ℚ) (t : β → ℚ) (C : α → β → ℚ)
    (hnonneg : ∀ u v, 0 ≤ C u v)
    (hrow : ∀ u, ∑ v, C u v = s u) (hcol : ∀ v, ∑ u, C u v = t v)
    (hmonotone : ∀ u v, 0 < C u v → A u → B v) :
    (∑ u, if A u then s u else 0) ≤ ∑ v, if B v then t v else 0 := by
  calc
    (∑ u, if A u then s u else 0) = ∑ u, ∑ v, if A u then C u v else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : A u
      · simpa [hu] using (hrow u).symm
      · simp [hu]
    _ ≤ ∑ u, ∑ v, if B v then C u v else 0 := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases hu : A u <;> by_cases hv : B v
      · simp [hu, hv]
      · have hzero := le_of_not_gt fun hpos => hv (hmonotone u v hpos hu)
        simpa [hu, hv] using hzero
      · simpa [hu, hv] using hnonneg u v
      · simp [hu, hv]
    _ = ∑ v, ∑ u, if B v then C u v else 0 := Finset.sum_comm
    _ = ∑ v, if B v then t v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : B v
      · simpa [hv] using hcol v
      · simp [hv]

open Classical in
private def H1 : Prop :=
  ∀ (n : ℕ) (ν m : Nat.Partition n),
    let weight := fun (m : Nat.Partition n) (w : Fin n → Fin n) =>
      if ∀ k : Fin n, (Finset.univ.filter fun i => w i = k).card = row m k then
        (1 : ℚ) / multinom m else 0
    let enough := fun (w : Fin n → Fin n) =>
      ∀ r ≤ n, ∃ mark : Fin n → Option (Fin r),
        (∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j) ∧
          (∑ i ∈ Finset.range r, row ν i) ≤ (Finset.univ.filter fun i => (mark i).isSome = true).card
    g ν m = ∑ w : Fin n → Fin n,
      @ite ℚ (enough w) (Classical.propDecidable (enough w)) (weight m w) 0

open Classical in
private def H2 : Prop :=
  ∀ (n : ℕ) (m m' : Nat.Partition n), Dom m m' →
    let weight := fun (m : Nat.Partition n) (w : Fin n → Fin n) =>
      if ∀ k : Fin n, (Finset.univ.filter fun i => w i = k).card = row m k then
        (1 : ℚ) / multinom m else 0
    let isCover := fun (r : ℕ) (w : Fin n → Fin n) (mark : Fin n → Option (Fin r)) =>
      ∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j
    let covered := fun (r : ℕ) (mark : Fin n → Option (Fin r)) =>
      (Finset.univ.filter fun i => (mark i).isSome = true).card
    ∃ C : (Fin n → Fin n) → (Fin n → Fin n) → ℚ,
      (∀ u v, 0 ≤ C u v) ∧
      (∀ u, ∑ v, C u v = weight m' u) ∧
      (∀ v, ∑ u, C u v = weight m v) ∧
      (∀ u v, 0 < C u v → ∀ r ≤ n, ∀ mark, isCover r u mark →
        ∃ mark', isCover r v mark' ∧ covered r mark ≤ covered r mark')

open Classical in
set_option maxHeartbeats 1000000 in
private theorem originalGlue : H1 → H2 → type_of% @OMA.S_mo_506584.main := by
  intro counts coupling n ν m m' hdom
  let weight := fun (m : Nat.Partition n) (w : Fin n → Fin n) =>
      if ∀ k : Fin n, (Finset.univ.filter fun i => w i = k).card = row m k then
        (1 : ℚ) / multinom m else 0
  let enough := fun (w : Fin n → Fin n) =>
      ∀ r ≤ n, ∃ mark : Fin n → Option (Fin r),
        (∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j) ∧
          (∑ i ∈ Finset.range r, row ν i) ≤ (Finset.univ.filter fun i => (mark i).isSome = true).card
  have count (k : Nat.Partition n) : g ν k = ∑ w,
      @ite ℚ (enough w) (Classical.propDecidable (enough w)) (weight k w) 0 := by
    simpa only [weight, enough] using counts n ν k
  rw [count m', count m]
  obtain ⟨C, hnonneg, hrow, hcol, hmonotone⟩ := coupling n m m' hdom
  refine coupling_event_le enough enough (weight m') (weight m) C hnonneg hrow hcol ?_
  intro u v hpos hu r hr
  obtain ⟨mark, hc, hn⟩ := hu r hr
  obtain ⟨mark', hc', hcc⟩ := hmonotone u v hpos r hr mark hc
  exact ⟨mark', hc', hn.trans hcc⟩

end OMA.R_mo_506584_R2

/-! The exact submitted coupling hypothesis follows from content-permutation symmetry. -/

namespace KostkaExactH2

theorem from_content_symmetry (h : KostkaSymmetryBridge.contentSymmetry) : OMA.R_mo_506584_R2.H2 := by
  intro n m m' hdom
  obtain ⟨C, hnonneg, hrow, hcol, hpositive⟩ := KostkaSymmetryBridge.partitions h hdom
  refine ⟨C, hnonneg, ?_, ?_, ?_⟩
  · exact fun u => (hrow u).trans (KostkaCouplingChain.exact_mass m' u)
  · exact fun v => (hcol v).trans (KostkaCouplingChain.exact_mass m v)
  · exact fun u v hc => hpositive u v hc

end KostkaExactH2

/-! Vertical pairs lie at the ends of the two adjacent-letter bands in each row. -/

namespace BenderKnuthRows

open OMA.S_mo_506584 (row cells)

private abbrev Filling {n : ℕ} (p : Nat.Partition n) := (cells p) → Fin n

private def Rows {n : ℕ} {p : Nat.Partition n} (T : Filling p) : Prop :=
  ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 → T c ≤ T d

private def Columns {n : ℕ} {p : Nat.Partition n} (T : Filling p) : Prop :=
  ∀ c d : cells p, c.val.2 = d.val.2 → c.val.1 < d.val.1 → T c < T d

private def pairedLow {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (c : cells p) : Prop :=
  T c = lo ∧ ∃ d : cells p, c.val.2 = d.val.2 ∧ c.val.1 < d.val.1 ∧ T d = hi

private def pairedHigh {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (d : cells p) : Prop :=
  T d = hi ∧ ∃ c : cells p, c.val.2 = d.val.2 ∧ c.val.1 < d.val.1 ∧ T c = lo

theorem cells_downward {n : ℕ} {p : Nat.Partition n} {c d : ℕ × ℕ} (hd : d ∈ cells p)
    (hr : c.1 ≤ d.1) (hc : c.2 ≤ d.2) : c ∈ cells p := by
  have hrow : row p d.1 ≤ row p c.1 := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm, hr.trans_lt hlt⟩
  obtain ⟨hm, hlim⟩ := Finset.mem_filter.mp hd
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hc.trans_lt (hlim.trans_le hrow)⟩
  · exact Finset.mem_range.mpr (hr.trans_lt (Finset.mem_range.mp hi))
  · exact Finset.mem_range.mpr (hc.trans_lt (Finset.mem_range.mp hj))

theorem low_to_left {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hrow : Rows T) (hcol : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) {c d : cells p}
    (hr : c.val.1 = d.val.1) (hc : c.val.2 ≤ d.val.2) (hlo : T c = lo)
    (hd : pairedLow T lo hi d) : pairedLow T lo hi c := by
  obtain ⟨_, e, hce, hre, hhi⟩ := hd
  have hcols : c.val.2 ≤ e.val.2 := hc.trans_eq hce
  let f : cells p := ⟨(e.val.1, c.val.2), cells_downward e.prop le_rfl hcols⟩
  have hlt : c.val.1 < f.val.1 := hr.trans_lt hre
  have ht : T c < T f := hcol c f rfl hlt
  have hb : T f ≤ T e := hrow f e rfl hcols
  have ht' : lo.val < (T f).val := by rwa [hlo] at ht
  have hb' : (T f).val ≤ hi.val := by rwa [hhi] at hb
  exact ⟨hlo, f, rfl, hlt, Fin.ext (by omega)⟩

theorem high_to_right {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hrow : Rows T) (hcol : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) {c d : cells p}
    (hr : c.val.1 = d.val.1) (hc : c.val.2 ≤ d.val.2) (hhi : T d = hi)
    (hd : pairedHigh T lo hi c) : pairedHigh T lo hi d := by
  obtain ⟨_, e, hce, hre, hlo⟩ := hd
  have hrows : e.val.1 < d.val.1 := hre.trans_eq hr
  let f : cells p := ⟨(e.val.1, d.val.2), cells_downward d.prop hrows.le le_rfl⟩
  have ht : T e ≤ T f := hrow e f rfl (hce.trans_le hc)
  have hb : T f < T d := hcol f d rfl hrows
  have ht' : lo.val ≤ (T f).val := by rwa [hlo] at ht
  have hb' : (T f).val < hi.val := by rwa [hhi] at hb
  exact ⟨hhi, f, rfl, hrows, Fin.ext (by omega)⟩

end BenderKnuthRows

/-! Reordering unpaired neighboring letters within rows preserves semistandardness. -/

namespace BenderKnuthPreservation

open OMA.S_mo_506584 (cells)
open BenderKnuthRows

private def band {n : ℕ} (lo hi a : Fin n) : Prop := a = lo ∨ a = hi

private def free {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (c : cells p) : Prop :=
  band lo hi (T c) ∧ ¬ pairedLow T lo hi c ∧ ¬ pairedHigh T lo hi c

private theorem band_bounds {n : ℕ} {lo hi a : Fin n} (h : lo.val ≤ hi.val) (ha : band lo hi a) :
    lo.val ≤ a.val ∧ a.val ≤ hi.val := by
  rcases ha with rfl | rfl <;> omega

private theorem band_column {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hn : lo.val < hi.val) {c d : cells p}
    (he : c.val.2 = d.val.2) (hr : c.val.1 < d.val.1)
    (ha : band lo hi (T c)) (hb : band lo hi (T d)) :
    pairedLow T lo hi c ∧ pairedHigh T lo hi d := by
  have ht : (T c).val < (T d).val := hc c d he hr
  obtain ⟨h₁, h₂⟩ : T c = lo ∧ T d = hi := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb] at ht
      omega
    · exact ⟨ha, hb⟩
    · rw [ha, hb] at ht
      omega
    · rw [ha, hb] at ht
      omega
  exact ⟨⟨h₁, d, he, hr, h₂⟩, ⟨h₂, c, he, hr, h₁⟩⟩

theorem rows_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (ht : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (hfreeRows : ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 →
      free T lo hi c → free T lo hi d → U c ≤ U d) : Rows U := by
  intro c d he hp
  have horig : (T c).val ≤ (T d).val := ht c d he hp
  by_cases hf : free T lo hi c <;> by_cases hg : free T lo hi d
  · exact hfreeRows c d he hp hf hg
  · rw [hfix d hg]
    have hval : hi.val ≤ (T d).val := by
      by_contra! hd
      have hmin := (band_bounds (by omega) hf.1).1
      have hdl : T d = lo := Fin.ext (by omega)
      have hcl : T c = lo := Fin.ext (by omega)
      have hpair : pairedLow T lo hi d := by
        by_contra hpD
        have hn : ¬ pairedHigh T lo hi d := by
          intro h
          have hEq := congrArg Fin.val (hdl.symm.trans h.1)
          omega
        exact hg ⟨Or.inl hdl, hpD, hn⟩
      exact hf.2.1 (low_to_left ht hc hstep he hp hcl hpair)
    exact ((band_bounds (by omega) (hband c hf)).2).trans hval
  · rw [hfix c hf]
    have hval : (T c).val ≤ lo.val := by
      by_contra! hd
      have hmax := (band_bounds (by omega) hg.1).2
      have hch : T c = hi := Fin.ext (by omega)
      have hdh : T d = hi := Fin.ext (by omega)
      have hpair : pairedHigh T lo hi c := by
        by_contra hpC
        have hn : ¬ pairedLow T lo hi c := by
          intro h
          have hEq := congrArg Fin.val (hch.symm.trans h.1)
          omega
        exact hf ⟨Or.inr hch, hn, hpC⟩
      exact hg.2.2 (high_to_right ht hc hstep he hp hdh hpair)
    exact hval.trans (band_bounds (by omega) (hband d hg)).1
  · rw [hfix c hf, hfix d hg]
    exact horig

theorem columns_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c)) :
    Columns U := by
  intro c d he hr
  have horig : (T c).val < (T d).val := hc c d he hr
  by_cases hcfree : free T lo hi c
  · have hnd : ¬ band lo hi (T d) := fun hb =>
      hcfree.2.1 (band_column hc (by omega) he hr hcfree.1 hb).1
    have hgt : hi.val < (T d).val := by
      by_contra! hn
      have hmin := (band_bounds (by omega) hcfree.1).1
      exact hnd (Or.inr (Fin.ext (by omega)))
    rw [hfix d (fun h => hnd h.1)]
    exact (band_bounds (by omega) (hband c hcfree)).2.trans_lt hgt
  · by_cases hdfree : free T lo hi d
    · have hnc : ¬ band lo hi (T c) := fun hb =>
        hdfree.2.2 (band_column hc (by omega) he hr hb hdfree.1).2
      have hlt : (T c).val < lo.val := by
        by_contra! hn
        have hmax := (band_bounds (by omega) hdfree.1).2
        exact hnc (Or.inl (Fin.ext (by omega)))
      rw [hfix c hcfree]
      exact hlt.trans_le (band_bounds (by omega) (hband d hdfree)).1
    · rw [hfix c hcfree, hfix d hdfree]
      exact horig

private theorem band_iff {n : ℕ} {p : Nat.Partition n} {T U : Filling p} {lo hi : Fin n}
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (c : cells p) : band lo hi (U c) ↔ band lo hi (T c) := by
  by_cases hf : free T lo hi c
  · exact iff_of_true (hband c hf) hf.1
  · rw [hfix c hf]

theorem pairs_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (i : cells p) : (pairedLow U lo hi i ↔ pairedLow T lo hi i) ∧
      (pairedHigh U lo hi i ↔ pairedHigh T lo hi i) := by
  have holds {c d : cells p} (he : c.val.2 = d.val.2) (hr : c.val.1 < d.val.1)
      (hlo : U c = lo) (hhi : U d = hi) : pairedLow T lo hi c ∧ pairedHigh T lo hi d :=
    band_column hc (by omega) he hr ((band_iff hfix hband c).mp (Or.inl hlo))
      ((band_iff hfix hband d).mp (Or.inr hhi))
  have keepLow {c : cells p} (h : pairedLow T lo hi c) : U c = lo :=
    (hfix c (fun hf => hf.2.1 h)).trans h.1
  have keepHigh {c : cells p} (h : pairedHigh T lo hi c) : U c = hi :=
    (hfix c (fun hf => hf.2.2 h)).trans h.1
  constructor
  · constructor
    · rintro ⟨hlo, d, hd, hr, hhi⟩
      exact (holds hd hr hlo hhi).1
    · rintro ⟨hlo, d, hd, hr, hhi⟩
      exact ⟨keepLow ⟨hlo, d, hd, hr, hhi⟩, d, hd, hr, keepHigh ⟨hhi, i, hd, hr, hlo⟩⟩
  · constructor
    · rintro ⟨hhi, c, hc, hr, hlo⟩
      exact (holds hc hr hlo hhi).2
    · rintro ⟨hhi, c, hc, hr, hlo⟩
      exact ⟨keepHigh ⟨hhi, c, hc, hr, hlo⟩, c, hc, hr, keepLow ⟨hlo, i, hc, hr, hhi⟩⟩

theorem free_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (i : cells p) : free U lo hi i ↔ free T lo hi i := by
  unfold free
  rw [band_iff hfix hband i, (pairs_preserved hc hstep hfix hband i).1,
    (pairs_preserved hc hstep hfix hband i).2]

end BenderKnuthPreservation

/-! The sorted binary row involution exchanges the two letter counts. -/

namespace MonotoneBitRows

private def zeros {m : ℕ} (w : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => w i = false).card

private def ones {m : ℕ} (w : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => w i = true).card

private def threshold {m : ℕ} (cut : ℕ) (i : Fin m) : Bool := decide (cut ≤ i.val)

private def exchange {m : ℕ} (w : Fin m → Bool) : Fin m → Bool := threshold (ones w)

private theorem prefix_card {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
  by_cases hk' : k = m
  · subst k
    simp
  · have hlt := lt_of_le_of_ne hk hk'
    let b : Fin m := ⟨k, hlt⟩
    have he : (Finset.univ.filter (fun i : Fin m => i.val < k)) = Finset.Iio b := by
      ext i
      simp [b, Fin.lt_def]
    rw [he, Fin.card_Iio]

theorem counts {m : ℕ} (w : Fin m → Bool) : zeros w + ones w = m := by
  classical
  let Z : Finset (Fin m) := Finset.univ.filter fun i => w i = false
  let O : Finset (Fin m) := Finset.univ.filter fun i => w i = true
  have he : Z ∪ O = Finset.univ := by
    ext i
    cases h : w i <;> simp [Z, O, h]
  have hd : Disjoint Z O := Finset.disjoint_left.mpr fun i hi hj => by
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    rw [h₁] at h₂
    contradiction
  change Z.card + O.card = m
  rw [← Finset.card_union_of_disjoint hd, he, Finset.card_univ, Fintype.card_fin]

theorem zeros_threshold {m k : ℕ} (hk : k ≤ m) : zeros (threshold (m := m) k) = k := by
  unfold zeros threshold
  have he : (Finset.univ.filter fun i : Fin m => decide (k ≤ i.val) = false) =
      Finset.univ.filter fun i : Fin m => i.val < k := by
    ext i
    simp
  rw [he, prefix_card hk]

theorem threshold_mono {m : ℕ} (k : ℕ) : Monotone (threshold (m := m) k) := by
  intro i j hij
  change i.val ≤ j.val at hij
  by_cases hi : k ≤ i.val
  · have hj := hi.trans hij
    simp [threshold, hi, hj]
  · simp [threshold, hi]

theorem exchange_counts {m : ℕ} (w : Fin m → Bool) :
    zeros (exchange w) = ones w ∧ ones (exchange w) = zeros w := by
  have hcard := counts w
  have hNew := counts (exchange w)
  have hZero : zeros (exchange w) = ones w := zeros_threshold (by omega)
  exact ⟨hZero, by omega⟩

theorem from_counts {m : ℕ} {w : Fin m → Bool} (hw : Monotone w) : w = threshold (zeros w) := by
  let positive := Finset.univ.filter fun i : Fin m => w i = true
  obtain ⟨k, hk, hkiff⟩ : ∃ k ≤ m, ∀ i : Fin m, w i = false ↔ i.val < k := by
    by_cases hb : positive.Nonempty
    · let j := positive.min' hb
      have hj : w j = true := (Finset.mem_filter.mp (positive.min'_mem hb)).2
      refine ⟨j.val, j.isLt.le, fun i => ⟨?_, ?_⟩⟩
      · intro hfalse
        by_contra! hge
        have hx := hw (show j ≤ i from hge)
        rw [hj, hfalse] at hx
        exact (by decide : ¬ true ≤ false) hx
      · intro hlt
        cases hi : w i
        · rfl
        · exfalso
          exact (not_le_of_gt (show i < j from hlt))
            (positive.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    · refine ⟨m, le_rfl, fun i => ⟨fun _ => i.isLt, ?_⟩⟩
      intro _
      cases hi : w i
      · rfl
      · exact False.elim (hb ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hzero : zeros w = k := by
    unfold zeros
    have he : (Finset.univ.filter fun i : Fin m => w i = false) =
        Finset.univ.filter fun i : Fin m => i.val < k := by ext i; simp [hkiff]
    rw [he, prefix_card hk]
  rw [hzero]
  funext i
  have hi := hkiff i
  cases h : w i
  · have hlt := hi.mp h
    simp [threshold, Nat.not_le_of_gt hlt]
  · have hge : k ≤ i.val := Nat.le_of_not_lt (fun hlt => by have := hi.mpr hlt; simp [h] at this)
    simp [threshold, hge]

theorem exchange_twice {m : ℕ} {w : Fin m → Bool} (hw : Monotone w) : exchange (exchange w) = w := by
  change threshold (ones (exchange w)) = w
  rw [(exchange_counts w).2, ← from_counts hw]

end MonotoneBitRows

/-! Swap the unpaired neighboring letters in each tableau row. -/

namespace BenderKnuthSwap

open OMA.S_mo_506584 (cells)
open BenderKnuthRows BenderKnuthPreservation

private abbrev Mask {n : ℕ} (p : Nat.Partition n) := (cells p) → Prop

private noncomputable def rowColumns {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => ∃ h : (r, j) ∈ cells p, F ⟨(r, j), h⟩

private noncomputable def rowSlots {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) :
    Fin (rowColumns F r).card ≃o ↥(rowColumns F r) := (rowColumns F r).orderIsoOfFin rfl

theorem column_mem {n : ℕ} {p : Nat.Partition n} (F : Mask p) {r : ℕ} (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : c.val.2 ∈ rowColumns F r := by
  classical
  obtain ⟨⟨i,j⟩, hc⟩ := c
  change i = r at hr
  subst r
  unfold rowColumns
  have hj : j ∈ Finset.range n := (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).2
  exact Finset.mem_filter.mpr ⟨hj, hc, hf⟩

private noncomputable def cellAt {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ)
    (j : ↥(rowColumns F r)) : cells p := ⟨(r, j.val), by
  have hj := j.prop
  classical
  unfold rowColumns at hj
  obtain ⟨h, _⟩ := (Finset.mem_filter.mp hj).2
  exact h⟩

theorem cellAt_free {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (j : ↥(rowColumns F r)) :
    F (cellAt F r j) := by
  have hj := j.prop
  classical
  unfold rowColumns at hj
  obtain ⟨h, hp⟩ := (Finset.mem_filter.mp hj).2
  exact hp

private noncomputable def rank {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : Fin (rowColumns F r).card :=
  (rowSlots F r).symm ⟨c.val.2, column_mem F c hr hf⟩

theorem cellAt_rank {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : cellAt F r (rowSlots F r (rank F r c hr hf)) = c := by
  unfold rank
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  exact Prod.ext hr.symm rfl

private def decode {n : ℕ} (lo hi : Fin n) (b : Bool) : Fin n := if b then hi else lo

private noncomputable def bits {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (hi : Fin n)
    (r : ℕ) (j : Fin (rowColumns F r).card) : Bool := decide (T (cellAt F r (rowSlots F r j)) = hi)

theorem bits_mono {n : ℕ} {p : Nat.Partition n} (F : Mask p) {T : Filling p} (hr : Rows T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hf : ∀ c, F c → band lo hi (T c)) (r : ℕ) :
    Monotone (bits F T hi r) := by
  intro j k hjk
  let c := cellAt F r (rowSlots F r j)
  let d := cellAt F r (rowSlots F r k)
  have hd : band lo hi (T d) := hf _ (cellAt_free F r _)
  have hcd : (T c).val ≤ (T d).val := hr c d rfl ((rowSlots F r).monotone hjk)
  change decide (T c = hi) ≤ decide (T d = hi)
  by_cases hc : T c = hi
  · have he : T d = hi := by
      rcases hd with hd | hd
      · rw [hc, hd] at hcd
        omega
      · exact hd
    simp [hc, he]
  · simp [hc]

private noncomputable def swapWith {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    (lo hi : Fin n) : Filling p := by
  classical
  exact fun c => if hf : F c then
    decode lo hi (MonotoneBitRows.exchange (bits F T hi c.val.1) (rank F c.val.1 c rfl hf))
    else T c

theorem swapWith_fixed {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (c : cells p) (hf : ¬ F c) : swapWith F T lo hi c = T c := by simp [swapWith, hf]

theorem swapWith_active {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (r : ℕ) (c : cells p) (hr : c.val.1 = r) (hf : F c) :
    swapWith F T lo hi c = decode lo hi (MonotoneBitRows.exchange (bits F T hi r) (rank F r c hr hf)) := by
  subst r
  simp [swapWith, hf]

theorem active_band {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (c : cells p) (hf : F c) : band lo hi (swapWith F T lo hi c) := by
  rw [swapWith_active F T lo hi c.val.1 c rfl hf]
  generalize MonotoneBitRows.exchange (bits F T hi c.val.1) (rank F c.val.1 c rfl hf) = b
  cases b <;> simp [band, decode]

theorem swapWith_row {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) {lo hi : Fin n}
    (hstep : hi.val = lo.val + 1) (c d : cells p) (he : c.val.1 = d.val.1) (hp : c.val.2 ≤ d.val.2)
    (hc : F c) (hd : F d) : swapWith F T lo hi c ≤ swapWith F T lo hi d := by
  let r := c.val.1
  rw [swapWith_active F T lo hi r c rfl hc, swapWith_active F T lo hi r d he.symm hd]
  have hrank : rank F r c rfl hc ≤ rank F r d he.symm hd := (rowSlots F r).symm.monotone hp
  have h := MonotoneBitRows.threshold_mono (MonotoneBitRows.ones (bits F T hi r)) hrank
  change MonotoneBitRows.exchange (bits F T hi r) (rank F r c rfl hc) ≤
    MonotoneBitRows.exchange (bits F T hi r) (rank F r d he.symm hd) at h
  generalize MonotoneBitRows.exchange (bits F T hi r) (rank F r c rfl hc) = b at h ⊢
  generalize MonotoneBitRows.exchange (bits F T hi r) (rank F r d he.symm hd) = b' at h ⊢
  cases b <;> cases b' <;> simp [decode] at *
  · exact show lo.val ≤ hi.val from by omega
  · exact False.elim ((by decide : ¬ true ≤ false) h)

private noncomputable def swap {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Filling p :=
  swapWith (free T lo hi) T lo hi

theorem swap_semistandard {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hr : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : Rows (swap T lo hi) ∧ Columns (swap T lo hi) := by
  refine ⟨rows_preserved hr hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _) ?_,
    columns_preserved hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _)⟩
  exact swapWith_row _ _ hstep

theorem swap_free {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : free (swap T lo hi) lo hi = free T lo hi := by
  funext c
  exact propext (free_preserved hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _) c)

theorem bits_swapWith {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (r : ℕ) :
    bits F (swapWith F T lo hi) hi r = MonotoneBitRows.exchange (bits F T hi r) := by
  have hne : lo ≠ hi := by
    intro e
    have he := congrArg Fin.val e
    omega
  funext j
  let c := cellAt F r (rowSlots F r j)
  have hf : F c := cellAt_free F r _
  change decide (swapWith F T lo hi c = hi) = MonotoneBitRows.exchange (bits F T hi r) j
  rw [swapWith_active F T lo hi r c rfl hf]
  have he : rank F r c rfl hf = j := (rowSlots F r).symm_apply_apply j
  rw [he]
  cases MonotoneBitRows.exchange (bits F T hi r) j <;> simp [decode, hne]

theorem swapWith_twice {n : ℕ} {p : Nat.Partition n} (F : Mask p) {T : Filling p} (hr : Rows T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hf : ∀ c, F c → band lo hi (T c)) :
    swapWith F (swapWith F T lo hi) lo hi = T := by
  have hne : lo ≠ hi := by
    intro e
    have he := congrArg Fin.val e
    omega
  funext c
  by_cases hc : F c
  · let r := c.val.1
    rw [swapWith_active F _ lo hi r c rfl hc, bits_swapWith F T hstep r,
      MonotoneBitRows.exchange_twice (bits_mono F hr hstep hf r)]
    unfold bits
    rw [cellAt_rank F r c rfl hc]
    rcases hf c hc with hb | hb <;> simp [decode, hb, hne]
  · rw [swapWith_fixed _ _ _ _ _ hc, swapWith_fixed _ _ _ _ _ hc]

theorem swap_twice {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hr : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : swap (swap T lo hi) lo hi = T := by
  change swapWith (free (swap T lo hi) lo hi) (swap T lo hi) lo hi = T
  rw [swap_free hc hstep]
  exact swapWith_twice _ hr hstep (fun _ h => h.1)

end BenderKnuthSwap

/-! Count the free letters exchanged by the tableau involution. -/

namespace BenderKnuthCounts

open OMA.S_mo_506584 (cells)
open BenderKnuthRows BenderKnuthPreservation BenderKnuthSwap
open scoped BigOperators

private noncomputable def rowCount {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    (r : ℕ) (a : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : cells p => F c ∧ c.val.1 = r ∧ T c = a).card

private noncomputable def freeCount {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (a : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : cells p => F c ∧ T c = a).card

private theorem bit_spec {n : ℕ} {lo hi a : Fin n} (hne : lo ≠ hi) (ha : band lo hi a) (b : Bool) :
    decide (a = hi) = b ↔ a = decode lo hi b := by
  rcases ha with rfl | rfl <;> cases b <;> simp [decode, hne, Ne.symm hne]

theorem row_bit_count {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hne : lo ≠ hi) (hF : ∀ c, F c → band lo hi (T c)) (r : ℕ) (b : Bool) :
    (Finset.univ.filter fun j => bits F T hi r j = b).card = rowCount F T r (decode lo hi b) := by
  classical
  unfold rowCount
  apply Finset.card_bij (fun j _ => cellAt F r (rowSlots F r j))
  · intro j hj
    have hf := cellAt_free F r (rowSlots F r j)
    have hb := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, rfl, (bit_spec hne (hF _ hf) b).mp hb⟩
  · intro i _ j _ he
    apply (rowSlots F r).injective
    apply Subtype.ext
    exact congrArg (fun c : cells p => c.val.2) he
  · intro c hc
    obtain ⟨_, hF', hr, hval⟩ := Finset.mem_filter.mp hc
    let j := rank F r c hr hF'
    have hj : cellAt F r (rowSlots F r j) = c := cellAt_rank F r c hr hF'
    have hb : bits F T hi r j = b := by
      unfold bits
      rw [hj]
      exact (bit_spec hne (hF _ hF') b).mpr hval
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hj⟩

theorem row_swap_counts {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hF : ∀ c, F c → band lo hi (T c)) (r : ℕ) :
    rowCount F (swapWith F T lo hi) r lo = rowCount F T r hi ∧
    rowCount F (swapWith F T lo hi) r hi = rowCount F T r lo := by
  have hne : lo ≠ hi := by intro h; have t := congrArg Fin.val h; omega
  have beforeLow := row_bit_count F T hne hF r false
  have beforeHigh := row_bit_count F T hne hF r true
  have afterLow := row_bit_count F (swapWith F T lo hi) hne (active_band F T lo hi) r false
  have afterHigh := row_bit_count F (swapWith F T lo hi) hne (active_band F T lo hi) r true
  change MonotoneBitRows.zeros (bits F T hi r) = rowCount F T r lo at beforeLow
  change MonotoneBitRows.ones (bits F T hi r) = rowCount F T r hi at beforeHigh
  change MonotoneBitRows.zeros (bits F (swapWith F T lo hi) hi r) = rowCount F (swapWith F T lo hi) r lo at afterLow
  change MonotoneBitRows.ones (bits F (swapWith F T lo hi) hi r) = rowCount F (swapWith F T lo hi) r hi at afterHigh
  rw [bits_swapWith F T hstep r] at afterLow afterHigh
  exact ⟨afterLow.symm.trans ((MonotoneBitRows.exchange_counts _).1.trans beforeHigh),
    afterHigh.symm.trans ((MonotoneBitRows.exchange_counts _).2.trans beforeLow)⟩

theorem total_rows {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (a : Fin n) :
    freeCount F T a = ∑ r ∈ Finset.range n, rowCount F T r a := by
  classical
  unfold freeCount rowCount
  let S := Finset.univ.filter fun c : cells p => F c ∧ T c = a
  have into : (S : Set (cells p)).MapsTo (fun c => c.val.1) (Finset.range n : Set ℕ) := by
    intro c _
    exact (Finset.mem_product.mp (Finset.mem_filter.mp c.prop).1).1
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise into]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ext c
  simp [S, and_left_comm, and_comm]

theorem free_swap_counts {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hF : ∀ c, F c → band lo hi (T c)) :
    freeCount F (swapWith F T lo hi) lo = freeCount F T hi ∧
    freeCount F (swapWith F T lo hi) hi = freeCount F T lo := by
  simp_rw [total_rows]
  exact ⟨Finset.sum_congr rfl (fun r _ => (row_swap_counts F T hstep hF r).1),
    Finset.sum_congr rfl (fun r _ => (row_swap_counts F T hstep hF r).2)⟩

end BenderKnuthCounts

/-! The adjacent Bender–Knuth involution preserves the exact Kostka counts. -/

namespace BenderKnuthKostka

open OMA.S_mo_506584 (cells kostka)
open BenderKnuthRows BenderKnuthPreservation BenderKnuthSwap BenderKnuthCounts

private def entryCount {n : ℕ} {p : Nat.Partition n} (T : Filling p) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun c => T c = a).card

private noncomputable def lowPairs {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Finset (cells p) := by
  classical
  exact Finset.univ.filter (pairedLow T lo hi)

private noncomputable def highPairs {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Finset (cells p) := by
  classical
  exact Finset.univ.filter (pairedHigh T lo hi)

private theorem column_injective_at_value {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {c d : cells p} (he : c.val.2 = d.val.2) (ht : T c = T d) : c = d := by
  apply Subtype.ext
  refine Prod.ext ?_ he
  by_contra hr
  rcases lt_or_gt_of_ne hr with h | h
  · exact lt_irrefl _ (ht ▸ hc c d he h)
  · exact lt_irrefl _ (ht ▸ hc d c he.symm h)

theorem pair_counts {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T) (lo hi : Fin n) :
    (lowPairs T lo hi).card = (highPairs T lo hi).card := by
  classical
  let col (c : cells p) := c.val.2
  have hl : Set.InjOn col (lowPairs T lo hi) := by
    intro c hc' d hd he
    have h₁ := (Finset.mem_filter.mp (show c ∈ lowPairs T lo hi from hc')).2.1
    have h₂ := (Finset.mem_filter.mp (show d ∈ lowPairs T lo hi from hd)).2.1
    exact column_injective_at_value hc he (h₁.trans h₂.symm)
  have hh : Set.InjOn col (highPairs T lo hi) := by
    intro c hc' d hd he
    have h₁ := (Finset.mem_filter.mp (show c ∈ highPairs T lo hi from hc')).2.1
    have h₂ := (Finset.mem_filter.mp (show d ∈ highPairs T lo hi from hd)).2.1
    exact column_injective_at_value hc he (h₁.trans h₂.symm)
  have himage : (lowPairs T lo hi).image col = (highPairs T lo hi).image col := by
    ext a
    constructor
    · intro h
      obtain ⟨c, hmem, he⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, d, hcol, hr, hhi⟩ := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi, c, hcol, hr, hlo⟩,
        hcol.symm.trans he⟩
    · intro h
      obtain ⟨d, hmem, he⟩ := Finset.mem_image.mp h
      obtain ⟨hhi, c, hcol, hr, hlo⟩ := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, d, hcol, hr, hhi⟩,
        hcol.trans he⟩
  exact (Finset.card_image_of_injOn hl).symm.trans
    ((congrArg Finset.card himage).trans (Finset.card_image_of_injOn hh))

private theorem low_partition {n : ℕ} {p : Nat.Partition n} (T : Filling p) {lo hi : Fin n} (hne : lo ≠ hi) :
    entryCount T lo = (lowPairs T lo hi).card + freeCount (free T lo hi) T lo := by
  classical
  let A := lowPairs T lo hi
  let B := Finset.univ.filter fun c : cells p => free T lo hi c ∧ T c = lo
  have he : Finset.univ.filter (fun c : cells p => T c = lo) = A ∪ B := by
    ext c
    constructor
    · intro hc
      have hlo := (Finset.mem_filter.mp hc).2
      by_cases hp : pairedLow T lo hi c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      · have hn : ¬ pairedHigh T lo hi c := fun h => hne (hlo.symm.trans h.1)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Or.inl hlo, hp, hn⟩, hlo⟩)
    · intro hc
      rcases Finset.mem_union.mp hc with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_filter.mp hb).2.1.2.1 (Finset.mem_filter.mp ha).2)
  unfold entryCount freeCount
  rw [he, Finset.card_union_of_disjoint hd]

private theorem high_partition {n : ℕ} {p : Nat.Partition n} (T : Filling p) {lo hi : Fin n} (hne : lo ≠ hi) :
    entryCount T hi = (highPairs T lo hi).card + freeCount (free T lo hi) T hi := by
  classical
  let A := highPairs T lo hi
  let B := Finset.univ.filter fun c : cells p => free T lo hi c ∧ T c = hi
  have he : Finset.univ.filter (fun c : cells p => T c = hi) = A ∪ B := by
    ext c
    constructor
    · intro hc
      have hhi := (Finset.mem_filter.mp hc).2
      by_cases hp : pairedHigh T lo hi c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      · have hn : ¬ pairedLow T lo hi c := fun h => hne (h.1.symm.trans hhi)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Or.inr hhi, hn, hp⟩, hhi⟩)
    · intro hc
      rcases Finset.mem_union.mp hc with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_filter.mp hb).2.1.2.2 (Finset.mem_filter.mp ha).2)
  unfold entryCount freeCount
  rw [he, Finset.card_union_of_disjoint hd]

theorem entry_swap {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (a : Fin n) :
    entryCount (swap T lo hi) a = entryCount T (Equiv.swap lo hi a) := by
  classical
  let U := swap T lo hi
  let F := free T lo hi
  have hne : lo ≠ hi := by intro h; have t := congrArg Fin.val h; omega
  have hfix : ∀ c, ¬ F c → U c = T c := swapWith_fixed F T lo hi
  have hband : ∀ c, F c → band lo hi (U c) := active_band F T lo hi
  have hcounts : freeCount F U lo = freeCount F T hi ∧ freeCount F U hi = freeCount F T lo :=
    free_swap_counts F T hstep (fun _ h => h.1)
  have hfl : free U lo hi = F := swap_free hc hstep
  have hpl : lowPairs U lo hi = lowPairs T lo hi := by
    ext c
    simpa only [lowPairs, Finset.mem_filter, Finset.mem_univ, true_and] using
      (pairs_preserved (U := U) hc hstep hfix hband c).1
  have hph : highPairs U lo hi = highPairs T lo hi := by
    ext c
    simpa only [highPairs, Finset.mem_filter, Finset.mem_univ, true_and] using
      (pairs_preserved (U := U) hc hstep hfix hband c).2
  have hp := pair_counts hc lo hi
  change entryCount U a = _
  by_cases ha : a = lo
  · subst a
    rw [Equiv.swap_apply_left, low_partition U hne, high_partition T hne, hpl, hfl, hcounts.1, hp]
  · by_cases hb : a = hi
    · subst a
      rw [Equiv.swap_apply_right, high_partition U hne, low_partition T hne, hph, hfl, hcounts.2, hp]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold entryCount
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hf : F c
      · have hn₁ : T c ≠ a := fun h => hf.1.elim (fun q => ha (h.symm.trans q)) (fun q => hb (h.symm.trans q))
        have hn₂ : U c ≠ a := fun h => (hband c hf).elim
          (fun q => ha (h.symm.trans q)) (fun q => hb (h.symm.trans q))
        simp [hn₁, hn₂]
      · rw [show U c = T c from hfix c hf]

private noncomputable def counted {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) : Finset (Filling p) := by
  classical
  exact Finset.univ.filter fun T => Rows T ∧ Columns T ∧ ∀ a, entryCount T a = w a.val

theorem counted_card {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) : (counted p w).card = kostka p w := by
  classical
  unfold counted kostka
  apply congrArg Finset.card
  ext T
  simp [Rows, Columns, entryCount]

private theorem maps_counted {n : ℕ} {p : Nat.Partition n} {w w' : ℕ → ℕ}
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hw : ∀ a : Fin n, w' a.val = w (Equiv.swap lo hi a).val)
    {T : Filling p} (hT : T ∈ counted p w) : swap T lo hi ∈ counted p w' := by
  classical
  unfold counted at hT ⊢
  obtain ⟨_, hr, hc, hm⟩ := Finset.mem_filter.mp hT
  obtain ⟨hr', hc'⟩ := swap_semistandard hr hc hstep
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr', hc', ?_⟩
  intro a
  rw [entry_swap hc hstep a, hm, hw]

set_option maxHeartbeats 2500000 in
theorem kostka_adjacent {n : ℕ} (p : Nat.Partition n) {w w' : ℕ → ℕ}
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hw : ∀ a : Fin n, w' a.val = w (Equiv.swap lo hi a).val) : kostka p w = kostka p w' := by
  classical
  rw [← counted_card p w, ← counted_card p w']
  apply Finset.card_bij (fun T _ => swap T lo hi)
  · exact fun _ h => maps_counted hstep hw h
  · intro T hT U hU he
    unfold counted at hT hU
    obtain ⟨_, hrT, hcT, _⟩ := Finset.mem_filter.mp hT
    obtain ⟨_, hrU, hcU, _⟩ := Finset.mem_filter.mp hU
    have hs := congrArg (fun S => swap S lo hi) he
    simpa only [swap_twice hrT hcT hstep, swap_twice hrU hcU hstep] using hs
  · intro U hU
    have hw' (a : Fin n) : w a.val = w' (Equiv.swap lo hi a).val := by
      rw [hw, Equiv.swap_apply_self]
    have ht : swap U lo hi ∈ counted p w := maps_counted hstep hw' hU
    unfold counted at hU
    obtain ⟨_, hr, hc, _⟩ := Finset.mem_filter.mp hU
    exact ⟨swap U lo hi, ht, swap_twice hr hc hstep⟩

set_option maxHeartbeats 2500000 in
theorem weights_congr {n : ℕ} (p : Nat.Partition n) {w w' : ℕ → ℕ}
    (h : ∀ a : Fin n, w a.val = w' a.val) : kostka p w = kostka p w' := by
  classical
  rw [← counted_card p w, ← counted_card p w']
  apply congrArg Finset.card
  ext T
  simp only [counted, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [h]

set_option maxHeartbeats 2500000 in
theorem kostka_perm {n : ℕ} (p : Nat.Partition n) (s : Equiv.Perm (Fin n))
    {w w' : ℕ → ℕ} (h : ∀ a : Fin n, w' a.val = w (s a).val) : kostka p w = kostka p w' := by
  cases n with
  | zero => exact weights_congr p (fun a => Fin.elim0 a)
  | succ k =>
    let stable : Submonoid (Equiv.Perm (Fin (k+1))) := {
      carrier := fun t => ∀ q q' : ℕ → ℕ, (∀ a : Fin (k+1), q' a.val = q (t a).val) → kostka p q = kostka p q'
      one_mem' := by
        intro q q' hq
        exact weights_congr p (fun a => (hq a).symm)
      mul_mem' := by
        intro u v hu hv q q' he
        let mid (a : ℕ) := if ha : a < k+1 then q (u ⟨a, ha⟩).val else 0
        have hm (a : Fin (k+1)) : mid a.val = q (u a).val := by
          dsimp only [mid]
          rw [dif_pos a.isLt]
        have hq (a : Fin (k+1)) : q' a.val = mid (v a).val := (he a).trans (hm (v a)).symm
        exact (hu q mid hm).trans (hv mid q' hq)
    }
    have hgens : Set.range (fun i : Fin k => Equiv.swap i.castSucc i.succ) ⊆ stable := by
      rintro _ ⟨i, rfl⟩
      exact fun q q' hq => kostka_adjacent p (lo := i.castSucc) (hi := i.succ) rfl hq
    have hclosure := Submonoid.closure_le.mpr hgens
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hclosure
    have hs : s ∈ stable := hclosure (by simp)
    exact hs w w' h

end BenderKnuthKostka

/-! Derive word content symmetry from the RSK shape counts and Greene bounds. -/

namespace KostkaShapeSymmetry

open scoped BigOperators
open OMA.S_mo_506584 (row kostka numSYT)
open KostkaCouplingChain (Word contentMultinomial mass coupled improves)
open SlotOccurrences (occurrences)

private def extendContent {n : ℕ} (q : Fin n → ℕ) (i : ℕ) : ℕ := if hi : i < n then q ⟨i, hi⟩ else 0

theorem extend_at {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : extendContent q i.val = q i := by
  simp [extendContent, i.isLt]

private def hasContent {n : ℕ} (q : Fin n → ℕ) (w : Word n) : Prop := ∀ i, occurrences w i = q i

private noncomputable def shapeClass {n : ℕ} (shape : Word n → Nat.Partition n)
    (q : Fin n → ℕ) (μ : Nat.Partition n) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w => hasContent q w ∧ shape w = μ

theorem mem_class {n : ℕ} (shape : Word n → Nat.Partition n) (q : Fin n → ℕ)
    (μ : Nat.Partition n) (w : Word n) : w ∈ shapeClass shape q μ ↔ hasContent q w ∧ shape w = μ := by
  classical
  simp [shapeClass]

private def rowSum {n : ℕ} (μ : Nat.Partition n) (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, row μ i

private def ShapeCovers {n : ℕ} (shape : Word n → Nat.Partition n) : Prop :=
  ∀ w r, r ≤ n →
    (∀ mark : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (w i).val) mark →
      (CoverTransport.selected mark).card ≤ rowSum (shape w) r) ∧
    ∃ mark : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (w i).val) mark ∧
      (CoverTransport.selected mark).card = rowSum (shape w) r

private def ShapeCounts {n : ℕ} (shape : Word n → Nat.Partition n) : Prop :=
  ∀ q μ, (shapeClass shape q μ).card = numSYT μ * kostka μ (extendContent q)

open Classical in
theorem mass_as_content {n : ℕ} (q : Fin n → ℕ) (w : Word n) :
    mass q w = if hasContent q w then (1 : ℚ) / contentMultinomial q else 0 := by
  by_cases h : hasContent q w <;> simp [mass, hasContent, occurrences] at h ⊢

private theorem sum_on_finset {T : Type} [Fintype T] [DecidableEq T] (s : Finset T) (a : ℚ) :
    (∑ x, if x ∈ s then a else 0) = (s.card : ℚ) * a := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem reciprocal_cancel {r : ℚ} {a : ℕ} (ha : 0 < a) : (a : ℚ) * (r / a) = r := by
  have hq : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

theorem perm_coupling {n : ℕ} (shape : Word n → Nat.Partition n) (cover : ShapeCovers shape)
    (counts : ShapeCounts shape) (q : Fin n → ℕ) (s : Equiv.Perm (Fin n)) : coupled q (fun i => q (s i)) := by
  classical
  let t (i : Fin n) := q (s i)
  have hcounts (μ : Nat.Partition n) : (shapeClass shape q μ).card = (shapeClass shape t μ).card := by
    have hweights : kostka μ (extendContent q) = kostka μ (extendContent t) :=
      BenderKnuthKostka.kostka_perm μ s (by intro i; rw [extend_at, extend_at])
    rw [counts q μ, counts t μ, hweights]
  have hmasses : contentMultinomial q = contentMultinomial t := by
    unfold contentMultinomial
    rw [show (∏ i, ((t i).factorial : ℚ)) = ∏ i, ((q i).factorial : ℚ) from
      Equiv.prod_comp s (fun i => ((q i).factorial : ℚ))]
  let amount (μ : Nat.Partition n) : ℚ := ((1 : ℚ) / contentMultinomial q) / (shapeClass shape q μ).card
  let C (u v : Word n) : ℚ :=
    if hasContent q u then if v ∈ shapeClass shape t (shape u) then amount (shape u) else 0 else 0
  have hnonneg (μ : Nat.Partition n) : 0 ≤ amount μ :=
    div_nonneg (div_nonneg zero_le_one (ContentNormalization.multinomial_pos q).le) (by positivity)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [C]
    split
    · split
      · exact hnonneg _
      · exact le_rfl
    · exact le_rfl
  · intro u
    rw [mass_as_content]
    by_cases hu : hasContent q u
    · rw [if_pos hu]
      have hpos : 0 < (shapeClass shape q (shape u)).card := Finset.card_pos.mpr
        ⟨u, (mem_class shape q _ _).mpr ⟨hu, rfl⟩⟩
      simp only [C, if_pos hu]
      rw [sum_on_finset, ← hcounts]
      exact reciprocal_cancel hpos
    · simp [C, hu]
  · intro v
    rw [mass_as_content]
    by_cases hv : hasContent t v
    · have he (u : Word n) : C u v =
          if u ∈ shapeClass shape q (shape v) then amount (shape v) else 0 := by
        by_cases hu : hasContent q u
        · by_cases hs : shape u = shape v
          · simp [C, hu, mem_class, hv, hs]
          · simp [C, hu, mem_class, hv, hs, Ne.symm hs]
        · simp [C, hu, mem_class]
      simp_rw [he]
      rw [if_pos hv, sum_on_finset, ← hmasses]
      have hpos : 0 < (shapeClass shape q (shape v)).card := by
        rw [hcounts]
        exact Finset.card_pos.mpr ⟨v, (mem_class shape t _ _).mpr ⟨hv, rfl⟩⟩
      exact reciprocal_cancel hpos
    · have ht : ¬ hasContent (fun i => q (s i)) v := hv
      simp [C, mem_class, hv, ht]
  · intro u v hp r hr mark hm
    have hs : shape u = shape v := by
      by_contra hne
      simp [C, mem_class, Ne.symm hne] at hp
    obtain ⟨mark', hv, hsize⟩ := (cover v r hr).2
    refine ⟨mark', hv, ?_⟩
    rw [hsize, ← hs]
    exact (cover u r hr).1 mark hm

end KostkaShapeSymmetry

/-! The catalogue Kostka inequality follows from the RSK shape identification. -/

namespace KostkaShapeMain

open scoped BigOperators
open OMA.S_mo_506584 (row Dom g multinom kostka numSYT)
open KostkaCouplingChain (Word mass contentMultinomial)
open KostkaShapeSymmetry

private def sufficient {n : ℕ} (ν : Nat.Partition n) (w : Word n) : Prop :=
  ∀ r ≤ n, ∃ mark : Fin n → Option (Fin r), CoverTransport.isCover (fun i => (w i).val) mark ∧
    rowSum ν r ≤ (CoverTransport.selected mark).card

private theorem row_large {n : ℕ} (ν : Nat.Partition n) {r : ℕ} (hr : n ≤ r) : rowSum ν r = n := by
  unfold rowSum
  have he : (∑ i ∈ Finset.range n, row ν i) = ∑ i ∈ Finset.range r, row ν i := by
    apply Finset.sum_subset (Finset.range_mono hr)
    intro i _ hi
    exact PartitionTransfers.row_zero ν (Nat.le_of_not_lt (fun hn => hi (Finset.mem_range.mpr hn)))
  rw [← he, PartitionTransfers.row_total]

theorem sufficient_iff {n : ℕ} (shape : Word n → Nat.Partition n) (covers : ShapeCovers shape)
    (ν : Nat.Partition n) (w : Word n) : sufficient ν w ↔ Dom (shape w) ν := by
  constructor
  · intro hs r
    by_cases hr : r ≤ n
    · obtain ⟨mark, hmark, hsize⟩ := hs r hr
      exact hsize.trans ((covers w r hr).1 mark hmark)
    · change rowSum ν r ≤ rowSum (shape w) r
      rw [row_large ν (Nat.le_of_lt (lt_of_not_ge hr)), row_large (shape w) (Nat.le_of_lt (lt_of_not_ge hr))]
  · intro hd r hr
    obtain ⟨mark, hmark, hsize⟩ := (covers w r hr).2
    exact ⟨mark, hmark, hsize ▸ hd r⟩

open Classical in
theorem mass_identity {n : ℕ} (shape : Word n → Nat.Partition n) (covers : ShapeCovers shape)
    (counts : ShapeCounts shape) (ν m : Nat.Partition n) :
    g ν m = ∑ w : Word n, if sufficient ν w then mass (fun i : Fin n => row m i) w else 0 := by
  let q (i : Fin n) := row m i
  let L := Finset.univ.filter (fun μ : Nat.Partition n => Dom μ ν)
  let S := Finset.univ.filter (fun w : Word n => hasContent q w ∧ Dom (shape w) ν)
  have hm : contentMultinomial q = multinom m := by
    unfold contentMultinomial multinom
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ((row m i).factorial : ℚ))]
  have hweights (μ : Nat.Partition n) : kostka μ (extendContent q) = kostka μ (row m) :=
    BenderKnuthKostka.weights_congr μ (fun i => extend_at q i)
  have hmap : (S : Set (Word n)).MapsTo shape L := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩
  have hfiber (μ : Nat.Partition n) (hl : μ ∈ L) :
      S.filter (fun w => shape w = μ) = shapeClass shape q μ := by
    ext w
    have hd := (Finset.mem_filter.mp hl).2
    rw [mem_class]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.symm ▸ hd⟩, h.2⟩
  symm
  change (∑ w : Word n, if sufficient ν w then mass q w else 0) = g ν m
  calc
    _ = ∑ w ∈ S, (1 : ℚ) / contentMultinomial q := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      rw [sufficient_iff shape covers, mass_as_content]
      by_cases h₁ : hasContent q w <;> by_cases h₂ : Dom (shape w) ν <;> simp [h₁, h₂]
    _ = ∑ μ ∈ L, ∑ w ∈ S.filter (fun w => shape w = μ), (1 : ℚ) / contentMultinomial q := by
      rw [Finset.sum_fiberwise_of_maps_to hmap]
    _ = ∑ μ ∈ L, ((numSYT μ * kostka μ (row m) : ℕ) : ℚ) / multinom m := by
      apply Finset.sum_congr rfl
      intro μ hμ
      rw [hfiber μ hμ]
      simp only [Finset.sum_const, nsmul_eq_mul, counts q μ, hweights μ, hm, mul_one_div]
    _ = g ν m := by unfold g; rw [Finset.sum_div]

open Classical in
theorem from_shapes (h : ∀ n, ∃ shape : Word n → Nat.Partition n, ShapeCovers shape ∧ ShapeCounts shape) :
    type_of% @OMA.S_mo_506584.main := by
  let shape (n : ℕ) := Classical.choose (h n)
  have covers (n : ℕ) : ShapeCovers (shape n) := (Classical.choose_spec (h n)).1
  have counts (n : ℕ) : ShapeCounts (shape n) := (Classical.choose_spec (h n)).2
  have h₁ : OMA.R_mo_506584_R2.H1 := by
    intro n ν m
    have hq := mass_identity (shape n) (covers n) (counts n) ν m
    simp_rw [KostkaCouplingChain.exact_mass m] at hq
    exact hq
  have hs : KostkaSymmetryBridge.contentSymmetry := fun n q s => perm_coupling (shape n) (covers n) (counts n) q s
  exact OMA.R_mo_506584_R2.originalGlue h₁ (KostkaExactH2.from_content_symmetry hs)

end KostkaShapeMain

namespace OMA.R_mo_506584_R3

open scoped BigOperators
open OMA.S_mo_506584 (row numSYT kostka)

/-- Greene's theorem assigns each word a partition whose row sums are its cover maxima. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin n), ∃ μ : Nat.Partition n, ∀ r ≤ n,
    let isCover := fun (mark : Fin n → Option (Fin r)) =>
      ∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j
    let covered := fun (mark : Fin n → Option (Fin r)) =>
      (Finset.univ.filter fun i => (mark i).isSome = true).card
    (∀ mark, isCover mark → covered mark ≤ ∑ i ∈ Finset.range r, row μ i) ∧
      ∃ mark, isCover mark ∧ covered mark = ∑ i ∈ Finset.range r, row μ i

open Classical in
/-- The RSK correspondence counts words of each content and Greene shape. -/
def H2 : Prop :=
  ∀ (n : ℕ) (shape : (Fin n → Fin n) → Nat.Partition n),
    (∀ w r, r ≤ n →
      let isCover := fun (mark : Fin n → Option (Fin r)) =>
        ∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j
      let covered := fun (mark : Fin n → Option (Fin r)) =>
        (Finset.univ.filter fun i => (mark i).isSome = true).card
      (∀ mark, isCover mark → covered mark ≤ ∑ i ∈ Finset.range r, row (shape w) i) ∧
        ∃ mark, isCover mark ∧ covered mark = ∑ i ∈ Finset.range r, row (shape w) i) →
    ∀ (q : Fin n → ℕ) (μ : Nat.Partition n),
      (Finset.univ.filter fun w : Fin n → Fin n =>
        (∀ k, (Finset.univ.filter fun i => w i = k).card = q k) ∧ shape w = μ).card =
        numSYT μ * kostka μ (fun i => if hi : i < n then q ⟨i, hi⟩ else 0)

open Classical in
theorem main : H1 → H2 → type_of% @OMA.S_mo_506584.main := by
  intro greene rsk
  apply KostkaShapeMain.from_shapes
  intro n
  let shape (w : Fin n → Fin n) := Classical.choose (greene n w)
  have covers : KostkaShapeSymmetry.ShapeCovers shape := fun w => Classical.choose_spec (greene n w)
  refine ⟨shape, covers, ?_⟩
  intro q μ
  have extend : KostkaShapeSymmetry.extendContent q =
      (fun i : ℕ => if hi : i < n then q ⟨i, hi⟩ else 0) := by
    funext i
    rfl
  have fiber : KostkaShapeSymmetry.shapeClass shape q μ =
      Finset.univ.filter (fun w : Fin n → Fin n =>
        (∀ k, (Finset.univ.filter fun i => w i = k).card = q k) ∧ shape w = μ) := by
    ext w
    rw [KostkaShapeSymmetry.mem_class]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, KostkaShapeSymmetry.hasContent,
      SlotOccurrences.occurrences]
  rw [extend, fiber]
  exact rsk n shape covers q μ

end OMA.R_mo_506584_R3
