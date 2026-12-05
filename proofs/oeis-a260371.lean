import OMAStatements.S_oeis_a260371
import Mathlib

namespace OMA.P_oeis_a260371

open OMA.S_oeis_a260371

/-!
## Part 1: Orbit reachability, monotonicity, and no fixed point below `0x123456789900000`
-/

private def Reachable (x y : ℕ) : Prop :=
  ∃ t : ℕ, (orbitStep 16)^[t] x = y

private lemma Reachable.refl (x : ℕ) : Reachable x x := ⟨0, rfl⟩

private lemma Reachable.trans {x y z : ℕ} (h1 : Reachable x y) (h2 : Reachable y z) :
    Reachable x z := by
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨t2 + t1, Function.iterate_add_apply _ t2 t1 x⟩

private lemma Reachable.step (x : ℕ) : Reachable x (orbitStep 16 x) := ⟨1, rfl⟩

private lemma Reachable.step_eq {x y : ℕ} (h : orbitStep 16 x = y) : Reachable x y :=
  ⟨1, h⟩

private lemma lmd_le_15 (x : ℕ) : largestMissingDigit 16 x ≤ 15 := by
  unfold largestMissingDigit
  rw [Finset.sup_le_iff]
  intro d hd
  rw [Finset.mem_filter, Finset.mem_range] at hd
  dsimp only [id]
  omega

private lemma orbitStep_mono_step (x : ℕ) : x ≤ orbitStep 16 x := by
  unfold orbitStep; omega

private lemma orbitStep_le_add_15 (x : ℕ) : orbitStep 16 x ≤ x + 15 := by
  unfold orbitStep
  have := lmd_le_15 x
  omega

private lemma lmd_ge_of_not_mem {x d : ℕ} (hd : d < 16) (hnm : d ∉ baseDigits 16 x) :
    d ≤ largestMissingDigit 16 x := by
  unfold largestMissingDigit
  have hmem : d ∈ (Finset.range 16).filter (fun d => d ∉ baseDigits 16 x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hnm⟩
  exact Finset.le_sup (f := id) hmem

private lemma lmd_eq_zero_iff (x : ℕ) :
    largestMissingDigit 16 x = 0 ↔ ∀ d : ℕ, 1 ≤ d → d < 16 → d ∈ baseDigits 16 x := by
  constructor
  · intro h0 d hd1 hd16
    by_contra hnm
    have hge := lmd_ge_of_not_mem hd16 hnm
    omega
  · intro hall
    unfold largestMissingDigit
    apply Nat.le_zero.mp
    rw [Finset.sup_le_iff]
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    dsimp only [id]
    by_contra hpos
    exact hd.2 (hall d (by omega) hd.1)

private lemma ofDigits_ge_of_len (l : List ℕ) (hlen : 16 ≤ l.length)
    (hlast : l.getLast (by intro h; simp [h] at hlen) ≠ 0) :
    16 ^ 15 ≤ Nat.ofDigits 16 l := by
  have hpow : ∀ (m : List ℕ) (hnn : m ≠ []), m.getLast hnn ≠ 0 → 16 ^ (m.length - 1) ≤ Nat.ofDigits 16 m := by
    intro m
    induction m with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro hnn hlt
      cases t with
      | nil =>
        simp only [List.length_singleton, Nat.sub_self, pow_zero, Nat.ofDigits_singleton]
        simp only [List.getLast_singleton] at hlt
        omega
      | cons b t' =>
        have hlast' : (b :: t').getLast (List.cons_ne_nil b t') ≠ 0 := by
          simpa using hlt
        have ht := ih (List.cons_ne_nil b t') hlast'
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.ofDigits_cons] at ht ⊢
        calc 16 ^ (t'.length + 1) = 16 * 16 ^ t'.length := by ring
          _ ≤ 16 * Nat.ofDigits 16 (b :: t') := Nat.mul_le_mul_left 16 ht
          _ ≤ a + 16 * Nat.ofDigits 16 (b :: t') := Nat.le_add_left _ _
  have h1 := hpow l (by intro h; simp [h] at hlen) hlast
  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h1

private lemma no_fixed_below (x : ℕ) (hx : x < 0x123456789900000) :
    1 ≤ largestMissingDigit 16 x := by
  by_contra h0
  have hzero : largestMissingDigit 16 x = 0 := by omega
  have hall := (lmd_eq_zero_iff x).mp hzero
  have hxpos : x ≠ 0 := by
    rintro rfl
    have h1 := hall 1 (by omega) (by omega)
    simp [baseDigits] at h1
  have hall_dig : ∀ d : ℕ, 1 ≤ d → d < 16 → d ∈ Nat.digits 16 x := by
    intro d hd1 hd16
    have := hall d hd1 hd16
    simpa [baseDigits, hxpos] using this
  let L := Nat.digits 16 x
  have hsub : Finset.Ico 1 16 ⊆ L.toFinset := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    exact List.mem_toFinset.mpr (hall_dig d hd.1 hd.2)
  have hcard : 15 ≤ L.toFinset.card := by
    have := Finset.card_le_card hsub
    simpa using this
  have hlen_ge : 15 ≤ L.length := le_trans hcard (List.toFinset_card_le L)
  have hlen_lt : L.length < 16 := by
    by_contra hge
    have hlast : L.getLast (by intro h; simp [h] at hge) ≠ 0 :=
      Nat.getLast_digit_ne_zero 16 hxpos
    have hbig := ofDigits_ge_of_len L (by omega) hlast
    rw [Nat.ofDigits_digits] at hbig
    omega
  have hlen : L.length = 15 := by omega
  have hcard_eq : L.toFinset.card = 15 := by
    have hle : L.toFinset.card ≤ 15 := hlen ▸ List.toFinset_card_le L
    omega
  have hset_eq : L.toFinset = Finset.Ico 1 16 :=
    (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard_eq.le)).symm
  have hnodup : L.Nodup := by
    have hded : L.dedup = L :=
      (List.dedup_sublist L).eq_of_length (by rw [← List.card_toFinset]; omega)
    rw [← hded]
    exact List.nodup_dedup L
  have hmem_pos : ∀ d ∈ L, 1 ≤ d ∧ d < 16 := by
    intro d hd
    have h1 : d ∈ L.toFinset := List.mem_toFinset.mpr hd
    rw [hset_eq, Finset.mem_Ico] at h1
    exact h1
  have hcons : ∀ {l : List ℕ} {n : ℕ}, l.length = n + 1 → ∃ a t, l = a :: t ∧ t.length = n := by
    intro l n h
    cases l with
    | nil => simp at h
    | cons a t => exact ⟨a, t, rfl, by simpa using h⟩
  rcases hcons hlen with ⟨d0, L1, hL0, hlen1⟩
  rcases hcons hlen1 with ⟨d1, L2, hL1, hlen2⟩
  rcases hcons hlen2 with ⟨d2, L3, hL2, hlen3⟩
  rcases hcons hlen3 with ⟨d3, L4, hL3, hlen4⟩
  rcases hcons hlen4 with ⟨d4, L5, hL4, hlen5⟩
  rcases hcons hlen5 with ⟨d5, L6, hL5, hlen6⟩
  rcases hcons hlen6 with ⟨d6, L7, hL6, hlen7⟩
  rcases hcons hlen7 with ⟨d7, L8, hL7, hlen8⟩
  rcases hcons hlen8 with ⟨d8, L9, hL8, hlen9⟩
  rcases hcons hlen9 with ⟨d9, L10, hL9, hlen10⟩
  rcases hcons hlen10 with ⟨d10, L11, hL10, hlen11⟩
  rcases hcons hlen11 with ⟨d11, L12, hL11, hlen12⟩
  rcases hcons hlen12 with ⟨d12, L13, hL12, hlen13⟩
  rcases hcons hlen13 with ⟨d13, L14, hL13, hlen14⟩
  rcases hcons hlen14 with ⟨d14, L15, hL14, hlen15⟩
  have hL15 : L15 = [] := List.length_eq_zero_iff.mp hlen15
  have hL_eq : L = [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14] := by
    rw [hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11, hL12, hL13, hL14, hL15]
  have hx_eq : x = Nat.ofDigits 16 [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14] := by
    rw [← hL_eq]; exact (Nat.ofDigits_digits 16 x).symm
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero] at hx_eq
  rw [hL_eq] at hnodup hmem_pos
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnodup
  have hp5 := hmem_pos d5 (by simp)
  have hp6 := hmem_pos d6 (by simp)
  have hp7 := hmem_pos d7 (by simp)
  have hp8 := hmem_pos d8 (by simp)
  have hp9 := hmem_pos d9 (by simp)
  have hp10 := hmem_pos d10 (by simp)
  have hp11 := hmem_pos d11 (by simp)
  have hp12 := hmem_pos d12 (by simp)
  have hp13 := hmem_pos d13 (by simp)
  have hp14 := hmem_pos d14 (by simp)
  have h14 : d14 = 1 := by
    have : d14 * 16 ^ 14 ≤ x := by omega
    omega
  have h13 : d13 = 2 := by
    have hne : d13 ≠ d14 := hnodup.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 ≤ x := by omega
    omega
  have h12 : d12 = 3 := by
    have hne1 : d12 ≠ d13 := hnodup.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hne2 : d12 ≠ d14 := hnodup.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 ≤ x := by omega
    omega
  have h11 : d11 = 4 := by
    have hne := hnodup.2.2.2.2.2.2.2.2.2.2.2.1
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 + d11 * 16 ^ 11 ≤ x := by omega
    omega
  have h10 : d10 = 5 := by
    have hne := hnodup.2.2.2.2.2.2.2.2.2.2.1
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 + d11 * 16 ^ 11 + d10 * 16 ^ 10 ≤ x := by omega
    omega
  have h9 : d9 = 6 := by
    have hne := hnodup.2.2.2.2.2.2.2.2.2.1
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 + d11 * 16 ^ 11 + d10 * 16 ^ 10 + d9 * 16 ^ 9 ≤ x := by omega
    omega
  have h8 : d8 = 7 := by
    have hne := hnodup.2.2.2.2.2.2.2.2.1
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 + d11 * 16 ^ 11 + d10 * 16 ^ 10 + d9 * 16 ^ 9 + d8 * 16 ^ 8 ≤ x := by omega
    omega
  have h7 : d7 = 8 := by
    have hne := hnodup.2.2.2.2.2.2.2.1
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 + d11 * 16 ^ 11 + d10 * 16 ^ 10 + d9 * 16 ^ 9 + d8 * 16 ^ 8 + d7 * 16 ^ 7 ≤ x := by omega
    omega
  have h6 : d6 = 9 := by
    have hne := hnodup.2.2.2.2.2.2.1
    have : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 + d11 * 16 ^ 11 + d10 * 16 ^ 10 + d9 * 16 ^ 9 + d8 * 16 ^ 8 + d7 * 16 ^ 7 + d6 * 16 ^ 6 ≤ x := by omega
    omega
  have h5_ne := hnodup.2.2.2.2.2.1
  have h5_bd : d14 * 16 ^ 14 + d13 * 16 ^ 13 + d12 * 16 ^ 12 + d11 * 16 ^ 11 + d10 * 16 ^ 10 + d9 * 16 ^ 9 + d8 * 16 ^ 8 + d7 * 16 ^ 7 + d6 * 16 ^ 6 + d5 * 16 ^ 5 ≤ x := by omega
  omega

private lemma reach_entry_block :
    ∃ r : Fin 16, Reachable 0 (0x123456789900000 + r.val) := by
  have hstep_from : ∀ d x : ℕ, x + d = 0x123456789900000 →
      ∃ r : Fin 16, Reachable x (0x123456789900000 + r.val) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hx
      by_cases hd0 : d = 0
      · subst hd0
        have hxe : x = 0x123456789900000 := by omega
        rw [hxe]
        exact ⟨⟨0, by decide⟩, by simpa using Reachable.refl 0x123456789900000⟩
      · have hlt : x < 0x123456789900000 := by omega
        have hlmd1 : 1 ≤ largestMissingDigit 16 x := no_fixed_below x hlt
        have hlmd15 : largestMissingDigit 16 x ≤ 15 := lmd_le_15 x
        set y := orbitStep 16 x
        have hy_gt : x < y := by unfold y orbitStep; omega
        have hy_le : y ≤ x + 15 := orbitStep_le_add_15 x
        by_cases hge : 0x123456789900000 ≤ y
        · refine ⟨⟨y - 0x123456789900000, by omega⟩, ?_⟩
          have heq : 0x123456789900000 + (y - 0x123456789900000) = y := by omega
          rw [heq]
          exact Reachable.step x
        · obtain ⟨r, hr⟩ := ih (0x123456789900000 - y) (by omega) y (by omega)
          exact ⟨r, (Reachable.step x).trans hr⟩
  exact hstep_from 0x123456789900000 0 (by omega)

/-!
## Part 2: 6-bit mask block-jump tables (`tbl1..tbl4`) and soundness
-/

private def lmd6 (m : Fin 64) : ℕ :=
  if (m.val >>> 5) &&& 1 == 0 then 15
  else if (m.val >>> 4) &&& 1 == 0 then 14
  else if (m.val >>> 3) &&& 1 == 0 then 13
  else if (m.val >>> 2) &&& 1 == 0 then 12
  else if (m.val >>> 1) &&& 1 == 0 then 11
  else if m.val &&& 1 == 0 then 10
  else 0

private lemma or_shift_lt_64 : ∀ (m : Fin 64) (j : Fin 6), m.val ||| (1 <<< j.val) < 64 := by decide

private def addDig6 (m : Fin 64) (d : ℕ) : Fin 64 :=
  if h : 10 ≤ d ∧ d < 16 then
    ⟨m.val ||| (1 <<< (d - 10)), or_shift_lt_64 m ⟨d - 10, by omega⟩⟩
  else m

private def HasTopMask (m : Fin 64) (P : ℕ) : Prop :=
  (∀ d : ℕ, 1 ≤ d → d ≤ 9 → d ∈ Nat.digits 16 P) ∧
  (∀ j : Fin 6, ((m.val >>> j.val) &&& 1 = 1) ↔ (10 + j.val) ∈ Nat.digits 16 P)

private lemma hasTopMask_pos {m : Fin 64} {P : ℕ} (hM : HasTopMask m P) : P ≠ 0 := by
  rintro rfl
  have h1 := hM.1 1 (by omega) (by omega)
  simp at h1

private lemma bit_addDig6 : ∀ (m : Fin 64) (d : Fin 16) (j : Fin 6),
    ((((addDig6 m d.val).val >>> j.val) &&& 1) = 1) ↔
      (((m.val >>> j.val) &&& 1) = 1 ∨ d.val = 10 + j.val) := by
  decide

private lemma hasTopMask_mul_add {m : Fin 64} {P : ℕ} (hM : HasTopMask m P)
    (q : ℕ) (hq : q < 16) :
    HasTopMask (addDig6 m q) (P * 16 + q) := by
  have hP0 : P ≠ 0 := hasTopMask_pos hM
  have hdig : Nat.digits 16 (P * 16 + q) = q :: Nat.digits 16 P := by
    have h := Nat.digits_add 16 (by omega) q P hq (Or.inr hP0)
    simpa [add_comm, mul_comm] using h
  constructor
  · intro d hd1 hd9
    rw [hdig]
    exact List.mem_cons_of_mem q (hM.1 d hd1 hd9)
  · intro j
    rw [hdig, List.mem_cons]
    have hb := bit_addDig6 m ⟨q, hq⟩ j
    rw [hb, hM.2 j]
    tauto

private lemma bit_zero_or_one : ∀ (m : Fin 64) (j : Fin 6),
    (m.val >>> j.val) &&& 1 = 0 ∨ (m.val >>> j.val) &&& 1 = 1 := by decide

private lemma lmd_of_hasTopMask {m : Fin 64} {P : ℕ} (hM : HasTopMask m P) :
    largestMissingDigit 16 P = lmd6 m := by
  have hP0 : P ≠ 0 := hasTopMask_pos hM
  have hbd : baseDigits 16 P = Nat.digits 16 P := by simp [baseDigits, hP0]
  have hmem_iff : ∀ j : Fin 6, ((m.val >>> j.val) &&& 1 = 0) ↔ (10 + j.val) ∉ baseDigits 16 P := by
    intro j
    rw [hbd, ← hM.2 j]
    have h01 := bit_zero_or_one m j
    omega
  have hle_of : ∀ k : ℕ, (∀ d : ℕ, k < d → d < 16 → d ∈ baseDigits 16 P) →
      largestMissingDigit 16 P ≤ k := by
    intro k hk
    unfold largestMissingDigit
    rw [Finset.sup_le_iff]
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    dsimp only [id]
    by_contra hgt
    exact hd.2 (hk d (by omega) hd.1)
  have hsmall : ∀ d : ℕ, 1 ≤ d → d ≤ 9 → d ∈ baseDigits 16 P := by
    intro d h1 h9; rw [hbd]; exact hM.1 d h1 h9
  unfold lmd6
  by_cases h5 : (m.val >>> 5) &&& 1 = 0
  · simp only [h5, beq_self_eq_true, ↓reduceIte]
    have hnm := (hmem_iff ⟨5, by decide⟩).mp h5
    exact le_antisymm (lmd_le_15 P) (lmd_ge_of_not_mem (by omega) hnm)
  · have hm15 : 15 ∈ baseDigits 16 P := by
      by_contra hnm; exact h5 ((hmem_iff ⟨5, by decide⟩).mpr hnm)
    simp only [beq_eq_false_iff_ne.mpr h5, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : (m.val >>> 4) &&& 1 = 0
    · simp only [h4, beq_self_eq_true, ↓reduceIte]
      have hnm := (hmem_iff ⟨4, by decide⟩).mp h4
      exact le_antisymm (hle_of 14 (fun d hd1 hd2 => by
        have hd15 : d = 15 := by omega
        rw [hd15]; exact hm15))
        (lmd_ge_of_not_mem (by omega) hnm)
    · have hm14 : 14 ∈ baseDigits 16 P := by
        by_contra hnm; exact h4 ((hmem_iff ⟨4, by decide⟩).mpr hnm)
      simp only [beq_eq_false_iff_ne.mpr h4, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (m.val >>> 3) &&& 1 = 0
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        have hnm := (hmem_iff ⟨3, by decide⟩).mp h3
        exact le_antisymm (hle_of 13 (fun d hd1 hd2 => by
          have : d = 14 ∨ d = 15 := by omega
          rcases this with rfl | rfl <;> assumption))
          (lmd_ge_of_not_mem (by omega) hnm)
      · have hm13 : 13 ∈ baseDigits 16 P := by
          by_contra hnm; exact h3 ((hmem_iff ⟨3, by decide⟩).mpr hnm)
        simp only [beq_eq_false_iff_ne.mpr h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (m.val >>> 2) &&& 1 = 0
        · simp only [h2, beq_self_eq_true, ↓reduceIte]
          have hnm := (hmem_iff ⟨2, by decide⟩).mp h2
          exact le_antisymm (hle_of 12 (fun d hd1 hd2 => by
            have : d = 13 ∨ d = 14 ∨ d = 15 := by omega
            rcases this with rfl | rfl | rfl <;> assumption))
            (lmd_ge_of_not_mem (by omega) hnm)
        · have hm12 : 12 ∈ baseDigits 16 P := by
            by_contra hnm; exact h2 ((hmem_iff ⟨2, by decide⟩).mpr hnm)
          simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : (m.val >>> 1) &&& 1 = 0
          · simp only [h1, beq_self_eq_true, ↓reduceIte]
            have hnm := (hmem_iff ⟨1, by decide⟩).mp h1
            exact le_antisymm (hle_of 11 (fun d hd1 hd2 => by
              have : d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> assumption))
              (lmd_ge_of_not_mem (by omega) hnm)
          · have hm11 : 11 ∈ baseDigits 16 P := by
              by_contra hnm; exact h1 ((hmem_iff ⟨1, by decide⟩).mpr hnm)
            simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h0 : m.val &&& 1 = 0
            · simp only [h0, beq_self_eq_true, ↓reduceIte]
              have hnm := (hmem_iff ⟨0, by decide⟩).mp (by simpa using h0)
              exact le_antisymm (hle_of 10 (fun d hd1 hd2 => by
                have : d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption))
                (lmd_ge_of_not_mem (by omega) hnm)
            · have hm10 : 10 ∈ baseDigits 16 P := by
                by_contra hnm; exact h0 (by simpa using (hmem_iff ⟨0, by decide⟩).mpr hnm)
              simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
              exact (lmd_eq_zero_iff P).mpr fun d hd1 hd16 => by
                by_cases h9 : d ≤ 9
                · exact hsmall d hd1 h9
                · have : d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def sim1 (m : Fin 64) : ℕ → ℕ → Option (Fin 16)
  | 0, _ => none
  | fuel + 1, x =>
    if x < 16 then
      let d := lmd6 (addDig6 m x)
      if d = 0 then none else sim1 m fuel (x + d)
    else if hlt : x - 16 < 16 then some ⟨x - 16, hlt⟩ else none

private lemma sim1_sound (m : Fin 64) (P : ℕ) (hM : HasTopMask m P) :
    ∀ (fuel x : ℕ) (r' : Fin 16), sim1 m fuel x = some r' →
      Reachable (P * 16 + x) ((P + 1) * 16 + r'.val) := by
  intro fuel
  induction fuel with
  | zero => intro x r' h; simp [sim1] at h
  | succ fuel ih =>
    intro x r' h
    simp only [sim1] at h
    by_cases hx : x < 16
    · simp only [hx, ↓reduceIte] at h
      by_cases hd : lmd6 (addDig6 m x) = 0
      · simp [hd] at h
      · simp only [hd, ↓reduceIte] at h
        have hstep : orbitStep 16 (P * 16 + x) = P * 16 + (x + lmd6 (addDig6 m x)) := by
          unfold orbitStep
          rw [lmd_of_hasTopMask (hasTopMask_mul_add hM x hx)]
          omega
        exact (Reachable.step_eq hstep).trans (ih (x + lmd6 (addDig6 m x)) r' h)
    · simp only [hx, ↓reduceIte] at h
      by_cases hlt : x - 16 < 16
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
        have heq : P * 16 + x = (P + 1) * 16 + r'.val := by
          have := congrArg Fin.val h
          dsimp only at this
          omega
        rw [heq]
        exact Reachable.refl _
      · simp [hlt] at h

private def evalNext (prev : Fin 64 → Fin 16 → Option (Fin 16))
    (m : Fin 64) (r : Fin 16) : Option (Fin 16) :=
  let rec go : ℕ → Fin 16 → Option (Fin 16)
    | 0, rem => some rem
    | k + 1, rem =>
      let q := 15 - k
      match prev (addDig6 m q) rem with
      | none => none
      | some rem' => go k rem'
  go 16 r

private lemma evalNext_sound (k : ℕ) (prev : Fin 64 → Fin 16 → Option (Fin 16))
    (hprev : ∀ m P r r', HasTopMask m P → prev m r = some r' →
      Reachable (P * 16 ^ k + r.val) ((P + 1) * 16 ^ k + r'.val))
    (m : Fin 64) (P : ℕ) (r r' : Fin 16) (hM : HasTopMask m P)
    (heval : evalNext prev m r = some r') :
    Reachable (P * 16 ^ (k + 1) + r.val) ((P + 1) * 16 ^ (k + 1) + r'.val) := by
  have hgo : ∀ (cnt : ℕ) (hcnt : cnt ≤ 16) (rem : Fin 16),
      evalNext.go prev m cnt rem = some r' →
      Reachable ((P * 16 + (16 - cnt)) * 16 ^ k + rem.val) ((P + 1) * 16 ^ (k + 1) + r'.val) := by
    intro cnt
    induction cnt with
    | zero =>
      intro _ rem h
      simp only [evalNext.go, Option.some.injEq] at h
      subst h
      have heq : (P * 16 + (16 - 0)) * 16 ^ k + rem.val = (P + 1) * 16 ^ (k + 1) + rem.val := by ring
      rw [heq]
      exact Reachable.refl _
    | succ cnt ih =>
      intro hcnt rem h
      simp only [evalNext.go] at h
      cases hp : prev (addDig6 m (15 - cnt)) rem with
      | none => rw [hp] at h; simp at h
      | some rem' =>
        rw [hp] at h
        have hq : 15 - cnt < 16 := by omega
        have h1 := hprev (addDig6 m (15 - cnt)) (P * 16 + (15 - cnt)) rem rem'
          (hasTopMask_mul_add hM (15 - cnt) hq) hp
        have h2 := ih (by omega) rem' h
        have heq1 : 16 - (cnt + 1) = 15 - cnt := by omega
        have heq2 : P * 16 + (15 - cnt) + 1 = P * 16 + (16 - cnt) := by omega
        rw [heq1]
        rw [heq2] at h1
        exact h1.trans h2
  have h0 := hgo 16 (le_refl 16) r heval
  have heq : (P * 16 + (16 - 16)) * 16 ^ k + r.val = P * 16 ^ (k + 1) + r.val := by ring
  rw [heq] at h0
  exact h0

-- Each table is stored as one base-17 numeral (digit 16 = none) instead of a nested if-tree.
private def dec (N : ℕ) (m : Fin 64) (r : Fin 16) : Option (Fin 16) :=
  if h : N / 17 ^ (m.val * 16 + r.val) % 17 < 16 then some ⟨_, h⟩ else none
private def tbl1 : Fin 64 → Fin 16 → Option (Fin 16) := dec 0x2f3d8b3550fad99be0f642d95110c05c2e2ae6f797ef8d95ef76c865d58144da656514fa065e2428fbe703e25c1e7f4c0510b444cdb5344c541d55b0eff69820a41eb569d7e113e606fa6f6b0e4b33d08ecfaa317b7ba42142d1512820e75bd4b478b454fb8ebd3211102e6c5ed2d707abc8d45e6ab47b077c6ff8f720a6ae3957029dbe5643f0b9a659aa669263231b83887585045592b8f887017b22b534d2e062c005e6725ea350130e8b2c9d7317c3208f7b5f9a52e1071dc657921d1f1cc3d3b43853f53f381895f37b45d56bf6f54e95860b8d0bb2e404fa5c2a87bfa0720727ece6307ee31622734687d34cd7ac98f99974f999d6f8cd1257f330c998261f8ba6f19f52205270a9cf1fd07ce9813e6419d4080dfd41619ee36c71f7d6b000c2d38fcdea0554231a61ed396dd5b73581bb421b634032c661f851e2ade0eb2ae10e670c7d426b7aea4a0c04987d5a99e043014cef9705ba052c2b71fae5f6aff09e7d9a97138bbad707538e8f33f6cd9c01d870713a69026b25b18d1360f30a3861765b53854ac7b11f4545a58912fde520a5ef21abd90e8c6539874a2495dcea61983e2b3a54f0c6cf6bec321926ce5cc3bc23ecc693bf237bb8ea8253636c68070c5b6cfffe39ca248902aa0e40b5bcd07b69ae413a6727dc8f9d5c96b2ece7315015d0d9fbfb3b8bb608b61cfe6c314588b28c5df62ba220e45161573fda26a897f6654ca0dcac8
private def tbl2 : Fin 64 → Fin 16 → Option (Fin 16) := dec 0x2f3d8b3550fad99be8dde113ba83eaabd3dd26b91503bf0c63f31cf62066f64f47a893a0bfdb27a4a5b2ae2afefcbadc3ba5089618bb71401d3a4f1d1e6ae3bd9c6adc79ec9b6b96260ef371354f4a461bb790cb4d58109c30df47f84b00d63eb5acc698a7013c57f6f7a5238ace4e8625f55bec6073e92817e2eaba9150a88a87c836571b52624ad8e05c75b550c58cf0e4ff7249c62391dc935e2d0daf47eea68d0582eaaac8503788e1fdb65833f3f78395ef813af051050b26ec534db22c471a3dd011875f74017a270b500fa5ab2825ce7892a2d8eab27a6b69134c4e3929ebf60ff37965cba1ce9874dd672f1cffdd5232e4e8c7c7862a5ebd8d810a3ba2fb2312d9a8c684db27fa8887c2f2db99a800b5e81fa208781c6708b06eeac809d8ab7ef63a6d402054550bf5a287def7a6798d48aeae8d4566318a053bf05b2c1a4fd8168730dea58458abd12d5e5153b0a4ed2e39f994cd2f389c8b8ff90d72df8d5e9cce3ee814ac4b0fb3a8887a54df11af3058f97f393ca9b8c191125b1f4e0a4b48e70e9bce606f725f3d55038e3bc41a4ae8d87cb428ae6cdb71cda80bf52191e454b36b6a94a40a6926907edbe33160cbe71f8ea475fd157dfc251a2f0a259c62eafa8af7a454723b2f086e3876aba864ecf42554e974a16b480dea512ece65ab646221db5c169d8047e1139a82eab31962204b0acccb32a189c3a4ebc7f27b596b62d721776ee
private def tbl3 : Fin 64 → Fin 16 → Option (Fin 16) := dec 0x2f3d8b3550fad99be8dde113ba83eaabd3dd26b91503bf0c63f31cf62066f64f47a893a0bfdb27a4a5e84a9ccd86e16b45021ecb1193531791bed0c6bd5bc595a5542bbf2abe7fdfd26b3ac6763e19e25476be1f417228a40a1e3d83544e16ff06819eb1dab2d00fb0ee859acdfa3c9bc90d3f5f7fa905c9c72e8e96bdf089069a04922bcc9279767312c6269472e847e4b8751c8f50ce1aad0eaf8ee201b4866ea9fbaee758a5a88b8843ae9da2ee7fb4808357d17d8a6a299af6c4b1d08f7bcaff0bb5f3677a2f20cc12f95bbfc8ed8d496d2eca1166a9ca7496c600b157a983f2fdb3f44d35795f64e4b9a8456520a6f1cf0a45596ebae9798f3522a733cf28a26e8f3b42dde8efba3556255b6348ccd86c674ad6595ed7c554dceadf86d4ebef6ea7f802d3839ab871eadc2dcc6d0d42a0c5c84da2728db8ce376b4a1c14783d9857e2cd0f3f71f38f56c11c8f22edef8ac9230c512cd107999bcc7865ab8f8ada8b54d9aa3c1f9a4092d4a07837c53c2791b896fd1b9946f107608680eb63a98c6b75f066b80d3cc099f640e1e9141a287ed001793511fa3204b8b54ec139f76120aa42e29ce873dc36b8b93393a1458a85a1ac89a41c7e4a51197eed16b46e009fb4875e0a5eac0c69ba8d4f8033aaf90a560f36ec3c931762f151114cd993e3849d4d7faac5cfc06fbea3e9cdf1a82f4d6ce4f9e201ac87cbc7a17f32f0369da3fd2baec4dd4642b
private def tbl4 : Fin 64 → Fin 16 → Option (Fin 16) := dec 0x2f3d8b3550fad99be8dde113ba83eaabd3dd26b91503bf0c63f31cf62066f64f47a893a0bfdb27a4a5e84a9ccd86e16b45021ecb1193531791bed0c6bd5bc595a5542bbf2abe7fdfd26b3ac6763e19e25476be1f417228a40a1e3d83544e16ff06819eb1dab2d00fb0ee8cb6082956f42798eed69394274b54141c82d93ee84870cb26808a3aeb89f3f23d9c15cdcc06f196209eb113f5c709f092f6f0a6d2110700b55ac4b69025b00594e188c9defcf3ddac8e08b7611818060e2ca7f2e2378e665f4e0347e48b7358fbbbfd264101528a7b6bece02df311e598a8adfb4adc8216fbf468a6ae5970e8c37734ad6681f948b0a5bce97d5a0363cefa0b912d45469750f0a8b721782b8af10002fab8d96caf19954a733ca5d0a4f23e8e10c920ecaf36e417ceccbd614010e59d7e6f768b70e31f4b48b2bc45c70ef99479a48f19df573cc4ab6c25e1a0c6619e0097f5aab1389feabb9c3062e9499066216171c5acbb7df48c8d0d42774f1f3f191dff24d19a3d72880276abc8bc656b666ca6a74027d385accebc162507d7ddfa115bb5ec5ca7ce6d513ffbc6be40c94346e7143731554674979dd0a61927799dcd9c45fc477763585aeed56990295ac0868bf5cb1c51e01d184132cd1ec85fbf211d59b5b8cb926c8790ed2d067b0b10002a0ad9013eecb8e6bca6d7591b5979b98ca0bb8b71d14f4960c47de3517d28ff02525097b67db3da2757c7b8b

private lemma tbl1_eq_sim1 : ∀ (m : Fin 64) (r : Fin 16), tbl1 m r = sim1 m 17 r.val := by decide +kernel
private lemma tbl2_eq_next : ∀ (m : Fin 64) (r : Fin 16), tbl2 m r = evalNext tbl1 m r := by decide +kernel
private lemma tbl3_eq_next : ∀ (m : Fin 64) (r : Fin 16), tbl3 m r = evalNext tbl2 m r := by decide +kernel
private lemma tbl4_eq_next : ∀ (m : Fin 64) (r : Fin 16), tbl4 m r = evalNext tbl3 m r := by decide +kernel
private lemma tbl5_zero_eq : ∀ (r : Fin 16), evalNext tbl4 ⟨0, by decide⟩ r = some ⟨0, by decide⟩ := by decide +kernel

private lemma tbl1_sound (m : Fin 64) (P : ℕ) (r r' : Fin 16) (hM : HasTopMask m P)
    (h : tbl1 m r = some r') :
    Reachable (P * 16 ^ 1 + r.val) ((P + 1) * 16 ^ 1 + r'.val) := by
  rw [tbl1_eq_sim1] at h
  simpa using sim1_sound m P hM 17 r.val r' h

private lemma tbl2_sound (m : Fin 64) (P : ℕ) (r r' : Fin 16) (hM : HasTopMask m P)
    (h : tbl2 m r = some r') :
    Reachable (P * 16 ^ 2 + r.val) ((P + 1) * 16 ^ 2 + r'.val) := by
  rw [tbl2_eq_next] at h
  exact evalNext_sound 1 tbl1 tbl1_sound m P r r' hM h

private lemma tbl3_sound (m : Fin 64) (P : ℕ) (r r' : Fin 16) (hM : HasTopMask m P)
    (h : tbl3 m r = some r') :
    Reachable (P * 16 ^ 3 + r.val) ((P + 1) * 16 ^ 3 + r'.val) := by
  rw [tbl3_eq_next] at h
  exact evalNext_sound 2 tbl2 tbl2_sound m P r r' hM h

private lemma tbl4_sound (m : Fin 64) (P : ℕ) (r r' : Fin 16) (hM : HasTopMask m P)
    (h : tbl4 m r = some r') :
    Reachable (P * 16 ^ 4 + r.val) ((P + 1) * 16 ^ 4 + r'.val) := by
  rw [tbl4_eq_next] at h
  exact evalNext_sound 3 tbl3 tbl3_sound m P r r' hM h

private lemma tbl5_zero_sound (P : ℕ) (r : Fin 16) (hM : HasTopMask ⟨0, by decide⟩ P) :
    Reachable (P * 16 ^ 5 + r.val) ((P + 1) * 16 ^ 5 + 0) :=
  evalNext_sound 4 tbl4 tbl4_sound ⟨0, by decide⟩ P r ⟨0, by decide⟩ hM (tbl5_zero_eq r)

/-!
## Part 3: Reach `0x123456789ABCEFD` from `0` and conclude `a 16 = 270 ≠ 15`
-/

private lemma hasTopMask_base : HasTopMask ⟨0, by decide⟩ 0x1234567899 := by
  constructor
  · intro d hd1 hd9
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro j
    fin_cases j <;> decide

private lemma reach_final : Reachable 0 0x123456789ABCEFD := by
  obtain ⟨r, hr⟩ := reach_entry_block
  have h5 : Reachable (0x1234567899 * 16 ^ 5 + r.val) ((0x1234567899 + 1) * 16 ^ 5 + 0) :=
    tbl5_zero_sound 0x1234567899 r hasTopMask_base
  have htoA : Reachable 0 0x123456789A00000 := hr.trans h5
  have hM_A : HasTopMask ⟨1, by decide⟩ 0x123456789A := by
    constructor
    · intro d hd1 hd9
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro j
      fin_cases j <;> decide
  have hM_AB : HasTopMask ⟨3, by decide⟩ 0x123456789AB :=
    hasTopMask_mul_add hM_A 11 (by decide)
  have hM_ABC : HasTopMask ⟨7, by decide⟩ 0x123456789ABC :=
    hasTopMask_mul_add hM_AB 12 (by decide)
  have hM_ABCE : HasTopMask ⟨23, by decide⟩ 0x123456789ABCE :=
    hasTopMask_mul_add hM_ABC 14 (by decide)
  have h4_0 : Reachable (1250999896480 * 16 ^ 4 + 0) (1250999896481 * 16 ^ 4 + 4) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896480 ⟨0, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_A 0 (by decide)) (by decide)
  have h4_1 : Reachable (1250999896481 * 16 ^ 4 + 4) (1250999896482 * 16 ^ 4 + 0) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896481 ⟨4, by decide⟩ ⟨0, by decide⟩ (hasTopMask_mul_add hM_A 1 (by decide)) (by decide)
  have h4_2 : Reachable (1250999896482 * 16 ^ 4 + 0) (1250999896483 * 16 ^ 4 + 4) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896482 ⟨0, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_A 2 (by decide)) (by decide)
  have h4_3 : Reachable (1250999896483 * 16 ^ 4 + 4) (1250999896484 * 16 ^ 4 + 0) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896483 ⟨4, by decide⟩ ⟨0, by decide⟩ (hasTopMask_mul_add hM_A 3 (by decide)) (by decide)
  have h4_4 : Reachable (1250999896484 * 16 ^ 4 + 0) (1250999896485 * 16 ^ 4 + 4) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896484 ⟨0, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_A 4 (by decide)) (by decide)
  have h4_5 : Reachable (1250999896485 * 16 ^ 4 + 4) (1250999896486 * 16 ^ 4 + 0) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896485 ⟨4, by decide⟩ ⟨0, by decide⟩ (hasTopMask_mul_add hM_A 5 (by decide)) (by decide)
  have h4_6 : Reachable (1250999896486 * 16 ^ 4 + 0) (1250999896487 * 16 ^ 4 + 4) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896486 ⟨0, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_A 6 (by decide)) (by decide)
  have h4_7 : Reachable (1250999896487 * 16 ^ 4 + 4) (1250999896488 * 16 ^ 4 + 0) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896487 ⟨4, by decide⟩ ⟨0, by decide⟩ (hasTopMask_mul_add hM_A 7 (by decide)) (by decide)
  have h4_8 : Reachable (1250999896488 * 16 ^ 4 + 0) (1250999896489 * 16 ^ 4 + 4) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896488 ⟨0, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_A 8 (by decide)) (by decide)
  have h4_9 : Reachable (1250999896489 * 16 ^ 4 + 4) (1250999896490 * 16 ^ 4 + 0) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896489 ⟨4, by decide⟩ ⟨0, by decide⟩ (hasTopMask_mul_add hM_A 9 (by decide)) (by decide)
  have h4_10 : Reachable (1250999896490 * 16 ^ 4 + 0) (1250999896491 * 16 ^ 4 + 4) :=
    tbl4_sound ⟨1, by decide⟩ 1250999896490 ⟨0, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_A 10 (by decide)) (by decide)
  have h3_0 : Reachable (20015998343856 * 16 ^ 3 + 4) (20015998343857 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343856 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 0 (by decide)) (by decide)
  have h3_1 : Reachable (20015998343857 * 16 ^ 3 + 4) (20015998343858 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343857 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 1 (by decide)) (by decide)
  have h3_2 : Reachable (20015998343858 * 16 ^ 3 + 4) (20015998343859 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343858 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 2 (by decide)) (by decide)
  have h3_3 : Reachable (20015998343859 * 16 ^ 3 + 4) (20015998343860 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343859 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 3 (by decide)) (by decide)
  have h3_4 : Reachable (20015998343860 * 16 ^ 3 + 4) (20015998343861 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343860 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 4 (by decide)) (by decide)
  have h3_5 : Reachable (20015998343861 * 16 ^ 3 + 4) (20015998343862 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343861 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 5 (by decide)) (by decide)
  have h3_6 : Reachable (20015998343862 * 16 ^ 3 + 4) (20015998343863 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343862 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 6 (by decide)) (by decide)
  have h3_7 : Reachable (20015998343863 * 16 ^ 3 + 4) (20015998343864 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343863 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 7 (by decide)) (by decide)
  have h3_8 : Reachable (20015998343864 * 16 ^ 3 + 4) (20015998343865 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343864 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 8 (by decide)) (by decide)
  have h3_9 : Reachable (20015998343865 * 16 ^ 3 + 4) (20015998343866 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343865 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 9 (by decide)) (by decide)
  have h3_10 : Reachable (20015998343866 * 16 ^ 3 + 4) (20015998343867 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343866 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 10 (by decide)) (by decide)
  have h3_11 : Reachable (20015998343867 * 16 ^ 3 + 4) (20015998343868 * 16 ^ 3 + 4) :=
    tbl3_sound ⟨3, by decide⟩ 20015998343867 ⟨4, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_AB 11 (by decide)) (by decide)
  have h2_0 : Reachable (320255973501888 * 16 ^ 2 + 4) (320255973501889 * 16 ^ 2 + 1) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501888 ⟨4, by decide⟩ ⟨1, by decide⟩ (hasTopMask_mul_add hM_ABC 0 (by decide)) (by decide)
  have h2_1 : Reachable (320255973501889 * 16 ^ 2 + 1) (320255973501890 * 16 ^ 2 + 11) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501889 ⟨1, by decide⟩ ⟨11, by decide⟩ (hasTopMask_mul_add hM_ABC 1 (by decide)) (by decide)
  have h2_2 : Reachable (320255973501890 * 16 ^ 2 + 11) (320255973501891 * 16 ^ 2 + 8) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501890 ⟨11, by decide⟩ ⟨8, by decide⟩ (hasTopMask_mul_add hM_ABC 2 (by decide)) (by decide)
  have h2_3 : Reachable (320255973501891 * 16 ^ 2 + 8) (320255973501892 * 16 ^ 2 + 5) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501891 ⟨8, by decide⟩ ⟨5, by decide⟩ (hasTopMask_mul_add hM_ABC 3 (by decide)) (by decide)
  have h2_4 : Reachable (320255973501892 * 16 ^ 2 + 5) (320255973501893 * 16 ^ 2 + 2) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501892 ⟨5, by decide⟩ ⟨2, by decide⟩ (hasTopMask_mul_add hM_ABC 4 (by decide)) (by decide)
  have h2_5 : Reachable (320255973501893 * 16 ^ 2 + 2) (320255973501894 * 16 ^ 2 + 13) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501893 ⟨2, by decide⟩ ⟨13, by decide⟩ (hasTopMask_mul_add hM_ABC 5 (by decide)) (by decide)
  have h2_6 : Reachable (320255973501894 * 16 ^ 2 + 13) (320255973501895 * 16 ^ 2 + 10) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501894 ⟨13, by decide⟩ ⟨10, by decide⟩ (hasTopMask_mul_add hM_ABC 6 (by decide)) (by decide)
  have h2_7 : Reachable (320255973501895 * 16 ^ 2 + 10) (320255973501896 * 16 ^ 2 + 7) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501895 ⟨10, by decide⟩ ⟨7, by decide⟩ (hasTopMask_mul_add hM_ABC 7 (by decide)) (by decide)
  have h2_8 : Reachable (320255973501896 * 16 ^ 2 + 7) (320255973501897 * 16 ^ 2 + 4) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501896 ⟨7, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_ABC 8 (by decide)) (by decide)
  have h2_9 : Reachable (320255973501897 * 16 ^ 2 + 4) (320255973501898 * 16 ^ 2 + 1) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501897 ⟨4, by decide⟩ ⟨1, by decide⟩ (hasTopMask_mul_add hM_ABC 9 (by decide)) (by decide)
  have h2_10 : Reachable (320255973501898 * 16 ^ 2 + 1) (320255973501899 * 16 ^ 2 + 11) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501898 ⟨1, by decide⟩ ⟨11, by decide⟩ (hasTopMask_mul_add hM_ABC 10 (by decide)) (by decide)
  have h2_11 : Reachable (320255973501899 * 16 ^ 2 + 11) (320255973501900 * 16 ^ 2 + 8) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501899 ⟨11, by decide⟩ ⟨8, by decide⟩ (hasTopMask_mul_add hM_ABC 11 (by decide)) (by decide)
  have h2_12 : Reachable (320255973501900 * 16 ^ 2 + 8) (320255973501901 * 16 ^ 2 + 5) :=
    tbl2_sound ⟨7, by decide⟩ 320255973501900 ⟨8, by decide⟩ ⟨5, by decide⟩ (hasTopMask_mul_add hM_ABC 12 (by decide)) (by decide)
  have h2_13 : Reachable (320255973501901 * 16 ^ 2 + 5) (320255973501902 * 16 ^ 2 + 2) :=
    tbl2_sound ⟨15, by decide⟩ 320255973501901 ⟨5, by decide⟩ ⟨2, by decide⟩ (hasTopMask_mul_add hM_ABC 13 (by decide)) (by decide)
  have h1_0 : Reachable (5124095576030432 * 16 ^ 1 + 2) (5124095576030433 * 16 ^ 1 + 1) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030432 ⟨2, by decide⟩ ⟨1, by decide⟩ (hasTopMask_mul_add hM_ABCE 0 (by decide)) (by decide)
  have h1_1 : Reachable (5124095576030433 * 16 ^ 1 + 1) (5124095576030434 * 16 ^ 1 + 0) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030433 ⟨1, by decide⟩ ⟨0, by decide⟩ (hasTopMask_mul_add hM_ABCE 1 (by decide)) (by decide)
  have h1_2 : Reachable (5124095576030434 * 16 ^ 1 + 0) (5124095576030435 * 16 ^ 1 + 12) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030434 ⟨0, by decide⟩ ⟨12, by decide⟩ (hasTopMask_mul_add hM_ABCE 2 (by decide)) (by decide)
  have h1_3 : Reachable (5124095576030435 * 16 ^ 1 + 12) (5124095576030436 * 16 ^ 1 + 11) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030435 ⟨12, by decide⟩ ⟨11, by decide⟩ (hasTopMask_mul_add hM_ABCE 3 (by decide)) (by decide)
  have h1_4 : Reachable (5124095576030436 * 16 ^ 1 + 11) (5124095576030437 * 16 ^ 1 + 10) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030436 ⟨11, by decide⟩ ⟨10, by decide⟩ (hasTopMask_mul_add hM_ABCE 4 (by decide)) (by decide)
  have h1_5 : Reachable (5124095576030437 * 16 ^ 1 + 10) (5124095576030438 * 16 ^ 1 + 9) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030437 ⟨10, by decide⟩ ⟨9, by decide⟩ (hasTopMask_mul_add hM_ABCE 5 (by decide)) (by decide)
  have h1_6 : Reachable (5124095576030438 * 16 ^ 1 + 9) (5124095576030439 * 16 ^ 1 + 8) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030438 ⟨9, by decide⟩ ⟨8, by decide⟩ (hasTopMask_mul_add hM_ABCE 6 (by decide)) (by decide)
  have h1_7 : Reachable (5124095576030439 * 16 ^ 1 + 8) (5124095576030440 * 16 ^ 1 + 7) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030439 ⟨8, by decide⟩ ⟨7, by decide⟩ (hasTopMask_mul_add hM_ABCE 7 (by decide)) (by decide)
  have h1_8 : Reachable (5124095576030440 * 16 ^ 1 + 7) (5124095576030441 * 16 ^ 1 + 6) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030440 ⟨7, by decide⟩ ⟨6, by decide⟩ (hasTopMask_mul_add hM_ABCE 8 (by decide)) (by decide)
  have h1_9 : Reachable (5124095576030441 * 16 ^ 1 + 6) (5124095576030442 * 16 ^ 1 + 5) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030441 ⟨6, by decide⟩ ⟨5, by decide⟩ (hasTopMask_mul_add hM_ABCE 9 (by decide)) (by decide)
  have h1_10 : Reachable (5124095576030442 * 16 ^ 1 + 5) (5124095576030443 * 16 ^ 1 + 4) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030442 ⟨5, by decide⟩ ⟨4, by decide⟩ (hasTopMask_mul_add hM_ABCE 10 (by decide)) (by decide)
  have h1_11 : Reachable (5124095576030443 * 16 ^ 1 + 4) (5124095576030444 * 16 ^ 1 + 3) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030443 ⟨4, by decide⟩ ⟨3, by decide⟩ (hasTopMask_mul_add hM_ABCE 11 (by decide)) (by decide)
  have h1_12 : Reachable (5124095576030444 * 16 ^ 1 + 3) (5124095576030445 * 16 ^ 1 + 2) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030444 ⟨3, by decide⟩ ⟨2, by decide⟩ (hasTopMask_mul_add hM_ABCE 12 (by decide)) (by decide)
  have h1_13 : Reachable (5124095576030445 * 16 ^ 1 + 2) (5124095576030446 * 16 ^ 1 + 1) :=
    tbl1_sound ⟨31, by decide⟩ 5124095576030445 ⟨2, by decide⟩ ⟨1, by decide⟩ (hasTopMask_mul_add hM_ABCE 13 (by decide)) (by decide)
  have h1_14 : Reachable (5124095576030446 * 16 ^ 1 + 1) (5124095576030447 * 16 ^ 1 + 0) :=
    tbl1_sound ⟨23, by decide⟩ 5124095576030446 ⟨1, by decide⟩ ⟨0, by decide⟩ (hasTopMask_mul_add hM_ABCE 14 (by decide)) (by decide)
  have hs_0 : Reachable 81985529216487152 81985529216487165 :=
    Reachable.step_eq (by decide)
  have htail : Reachable 0x123456789A00000 0x123456789ABCEFD :=
    h4_0.trans (h4_1.trans (h4_2.trans (h4_3.trans (h4_4.trans (h4_5.trans (h4_6.trans (h4_7.trans (h4_8.trans (h4_9.trans (h4_10.trans (h3_0.trans (h3_1.trans (h3_2.trans (h3_3.trans (h3_4.trans (h3_5.trans (h3_6.trans (h3_7.trans (h3_8.trans (h3_9.trans (h3_10.trans (h3_11.trans (h2_0.trans (h2_1.trans (h2_2.trans (h2_3.trans (h2_4.trans (h2_5.trans (h2_6.trans (h2_7.trans (h2_8.trans (h2_9.trans (h2_10.trans (h2_11.trans (h2_12.trans (h2_13.trans (h1_0.trans (h1_1.trans (h1_2.trans (h1_3.trans (h1_4.trans (h1_5.trans (h1_6.trans (h1_7.trans (h1_8.trans (h1_9.trans (h1_10.trans (h1_11.trans (h1_12.trans (h1_13.trans (h1_14.trans (hs_0))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact htoA.trans htail

private lemma orbit_mono : ∀ t1 t2 : ℕ, t1 ≤ t2 →
    (orbitStep 16)^[t1] 0 ≤ (orbitStep 16)^[t2] 0 := by
  intro t1 t2 hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact le_trans ih (orbitStep_mono_step _)

private lemma final_fixed : orbitStep 16 0x123456789ABCEFD = 0x123456789ABCEFD := by decide

private lemma a260351_16 : a260351 16 = 0x123456789ABCEFD := by
  rcases reach_final with ⟨T, hT⟩
  have hfixed_ge : ∀ t : ℕ, T ≤ t → (orbitStep 16)^[t] 0 = 0x123456789ABCEFD := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction k with
    | zero => simpa using hT
    | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, final_fixed]
  have hle_all : ∀ t : ℕ, (orbitStep 16)^[t] 0 ≤ 0x123456789ABCEFD := by
    intro t
    by_cases ht : t ≤ T
    · rw [← hT]; exact orbit_mono t T ht
    · rw [hfixed_ge t (by omega)]
  unfold a260351
  apply le_antisymm
  · refine csSup_le ⟨0x123456789ABCEFD, T, hT⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact hle_all t
  · refine le_csSup ⟨0x123456789ABCEFD, ?_⟩ ⟨T, hT⟩
    rintro _ ⟨t, rfl⟩
    exact hle_all t

private lemma disproof_main : ¬ (type_of% @OMA.S_oeis_a260371.main) := by
  intro h
  have h5 := h 5 (by omega)
  have h16 : 3 * 5 + 1 = 16 := by omega
  rw [h16] at h5
  unfold a at h5
  rw [a260351_16] at h5
  have ha023 : a023811 16 = 0x123456789ABCDEF := by decide
  rw [ha023] at h5
  omega

end OMA.P_oeis_a260371

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a260371.main) :=
  OMA.P_oeis_a260371.disproof_main
