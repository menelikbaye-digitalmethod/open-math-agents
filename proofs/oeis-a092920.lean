import OMAStatements.S_oeis_a092920
import Mathlib

/-!
# Proof of OEIS A092920 (Kurkov's recursion for strongly monotone set partitions)

For `n ≥ 1`, assign each strongly monotone set partition `P` of `Fin n` the `(n - 1)`-bit mask
`mask n P < 2 ^ (n - 1)` whose `t`-th bit (`0 ≤ t < n - 1`) is `1` iff element `n - 1 - t` is the
minimum of its block in `P`. Let `S n k` be the set of strongly monotone partitions of `Fin n` with
`mask n P = k`.

We prove by strong induction on `k` that `(S n k).card = b k` whenever `n ≥ 1` and `k < 2 ^ (n - 1)`:
1. For `k = 0`, no positive element is a block minimum, so `P` must be the unique 1-block partition
   `Finpartition.indiscrete`, giving `(S n 0).card = 1 = b 0`.
2. For `k = 2 ^ m * (2 * q + 1) < 2 ^ (n - 1)`, let `x = n - 1 - m`. Then `x` is the largest block
   minimum of `P`, so by strong monotonicity its block `B_last` must contain `n - 1` (the maximum
   element of `Fin n`).
   - If `m = 0`, then `x = n - 1`, `B_last = {n - 1}`, and deleting `B_last` gives a bijection
     `S n (2 * q + 1) ≃ S (n - 1) q`, so `(S n k).card = b q = b k`.
   - If `m ≥ 1`, let `I = {y : Fin n | x < y.val ∧ y.val < n - 1}` (`I.card = m - 1`).
     Classifying `P ∈ S n k` by the subset `U = I \ B_last ⊆ I` (of size `j = U.card < m`) and
     order-isomorphically reindexing `Finset.univ \ B_last = {y | y < x} ∪ U` to `Fin (x + j)`
     gives a bijection between `{P ∈ S n k | I \ B_last = U}` and `S (x + j) (2 ^ j * q)`.
     Summing over all `U ⊆ I` yields `(S n k).card = ∑ j ∈ range m, (m - 1).choose j * b (2 ^ j * q) = b k`.

Summing `(S n k).card = b k` over `k ∈ Finset.range (2 ^ (n - 1))` proves `a n = ∑_{k < 2^(n-1)} b k`.
-/

open OMA.S_oeis_a092920

namespace OMA.Proof_oeis_a092920

noncomputable section
open Classical

/-! ### Part 1: Binary mask utilities -/

private lemma sum_bits_lt (f : ℕ → Bool) (r : ℕ) :
    (∑ t ∈ Finset.range r, if f t then 2 ^ t else 0) < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ']
    split_ifs <;> omega

private lemma testBit_sum_bits (f : ℕ → Bool) (r t : ℕ) :
    (∑ s ∈ Finset.range r, if f s then 2 ^ s else 0).testBit t = (decide (t < r) && f t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ s ∈ Finset.range r, if f s then 2 ^ s else 0
    have hSlt : S < 2 ^ r := sum_bits_lt f r
    by_cases hfr : f r = true
    · simp only [hfr, ↓reduceIte]
      have hadd : (S + 2 ^ r).testBit t = (if t = r then true else S.testBit t) := by
        rcases lt_trichotomy t r with hlt | htr | hgt
        · rw [if_neg (ne_of_lt hlt)]
          rw [Nat.testBit, Nat.testBit]
          have hdiv : (S + 2 ^ r) / 2 ^ t = S / 2 ^ t + 2 ^ (r - t) := by
            have hpow : 2 ^ r = 2 ^ (r - t) * 2 ^ t := by
              rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
            rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
          have heven : 2 ∣ 2 ^ (r - t) := dvd_pow_self 2 (by omega)
          rcases heven with ⟨c, hc⟩
          rw [hc]
          simp [Nat.add_mul_mod_self_left]
        · subst htr; rw [if_pos rfl, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : (S + 2 ^ t) / 2 ^ t = 1 := by
            rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hSlt]
          rw [hdiv]
          decide
        · rw [if_neg (ne_of_gt hgt), Nat.testBit, Nat.testBit,
            Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have h1 : S + 2 ^ r < 2 ^ t := by
            have : 2 ^ (r + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_succ'] at this; omega
          rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt (by omega : S < 2 ^ t)]
      rw [hadd, ih]
      by_cases htr : t = r
      · subst htr; simp [hfr]
      · simp only [htr, ↓reduceIte]
        have : (t < r + 1) ↔ (t < r) := by omega
        simp [this]
    · have hfr' : f r = false := Bool.eq_false_iff.mpr hfr
      simp only [hfr', Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases htr : t = r
      · subst htr; simp [hfr']
      · have : (t < r + 1) ↔ (t < r) := by omega
        simp [this]

private lemma split_pow_two {k : ℕ} (hk : 0 < k) :
    ∃ m q : ℕ, k = 2 ^ m * (2 * q + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h2 : 2 ∣ k
    · rcases h2 with ⟨t, rfl⟩
      have ht : 0 < t := by omega
      obtain ⟨m, q, hmq⟩ := ih t (by omega) ht
      exact ⟨m + 1, q, by rw [hmq, pow_succ']; ring⟩
    · exact ⟨0, k / 2, by omega⟩

private lemma testBit_two_pow_mul_odd (m q t : ℕ) :
    (2 ^ m * (2 * q + 1)).testBit t =
      if t < m then false
      else if t = m then true
      else q.testBit (t - (m + 1)) := by
  rw [Nat.mul_comm, Nat.testBit_mul_two_pow]
  split_ifs with h1 h2
  · simp [show ¬ m ≤ t by omega]
  · subst h2; simp [Nat.testBit_zero]
  · have hge : m ≤ t := by omega
    simp only [hge, decide_true, Bool.true_and]
    have hsub : t - m = (t - (m + 1)) + 1 := by omega
    rw [hsub, Nat.testBit_succ]
    congr 1
    omega

private lemma testBit_two_pow_mul (j q t : ℕ) :
    (2 ^ j * q).testBit t = if t < j then false else q.testBit (t - j) := by
  rw [Nat.mul_comm, Nat.testBit_mul_two_pow]
  split_ifs with h1
  · simp [show ¬ j ≤ t by omega]
  · simp [show j ≤ t by omega]

/-! ### Part 2: Block minima and bitmask of a Finpartition -/

private def isMin {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (x : Fin n) : Prop :=
  ∃ B ∈ P.parts, B.min = (x : WithTop (Fin n))

private def mask (n : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  ∑ t ∈ Finset.range (n - 1),
    if h : t < n - 1 then (if isMin P ⟨n - 1 - t, by omega⟩ then 2 ^ t else 0) else 0

private lemma mask_lt {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    mask n P < 2 ^ (n - 1) := by
  unfold mask
  have := sum_bits_lt (fun t =>
    if h : t < n - 1 then decide (isMin P ⟨n - 1 - t, by omega⟩) else false) (n - 1)
  refine lt_of_eq_of_lt ?_ this
  refine Finset.sum_congr rfl fun t ht => ?_
  have htl : t < n - 1 := Finset.mem_range.mp ht
  simp [htl]

private lemma testBit_mask {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {t : ℕ} (ht : t < n - 1) :
    (mask n P).testBit t = decide (isMin P ⟨n - 1 - t, by omega⟩) := by
  unfold mask
  let f : ℕ → Bool := fun s =>
    if h : s < n - 1 then decide (isMin P ⟨n - 1 - s, by omega⟩) else false
  have heq :
      (∑ s ∈ Finset.range (n - 1),
        if h : s < n - 1 then (if isMin P ⟨n - 1 - s, by omega⟩ then 2 ^ s else 0) else 0) =
        ∑ s ∈ Finset.range (n - 1), if f s then 2 ^ s else 0 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsl : s < n - 1 := Finset.mem_range.mp hs
    simp [f, hsl]
  rw [heq, testBit_sum_bits]
  simp [f, ht]

private def S (n k : ℕ) : Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  Finset.univ.filter fun P => StronglyMonotone P ∧ mask n P = k

private lemma a_eq_sum_S (n : ℕ) :
    a n = ∑ k ∈ Finset.range (2 ^ (n - 1)), (S n k).card := by
  unfold a S
  rw [Finset.card_eq_sum_card_fiberwise
    (f := mask n) (t := Finset.range (2 ^ (n - 1)))
    (fun P _ => Finset.mem_range.mpr (mask_lt P))]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext P
  simp

/-! ### Part 3: Helper lemmas on Finpartitions and order-preserving maps -/

private lemma exists_mem_part {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) : ∃ B ∈ P.parts, x ∈ B := by
  have hx : x ∈ P.parts.biUnion id := by
    have : P.parts.biUnion id = Finset.univ := by
      simpa [Finset.sup_eq_biUnion] using P.sup_parts
    rw [this]; exact Finset.mem_univ x
  simpa using Finset.mem_biUnion.mp hx

private lemma eq_of_mem_parts {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {B C : Finset (Fin n)} (hB : B ∈ P.parts) (hC : C ∈ P.parts) {x : Fin n}
    (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  by_contra hne
  have hdisj := P.supIndep.pairwiseDisjoint hB hC hne
  exact Finset.disjoint_left.mp hdisj hxB hxC

private lemma part_nonempty {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {B : Finset (Fin n)} (hB : B ∈ P.parts) : B.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB)

private lemma min_eq_some_min' {α : Type*} [LinearOrder α] {B : Finset α} (hB : B.Nonempty) :
    B.min = (B.min' hB : WithTop α) :=
  le_antisymm (Finset.min_le (Finset.min'_mem B hB))
    (Finset.le_min fun y hy => WithTop.coe_le_coe.mpr (Finset.min'_le B y hy))

private lemma max_eq_some_max' {α : Type*} [LinearOrder α] {B : Finset α} (hB : B.Nonempty) :
    B.max = (B.max' hB : WithBot α) :=
  le_antisymm (Finset.max_le fun y hy => WithBot.coe_le_coe.mpr (Finset.le_max' B y hy))
    (Finset.le_max (Finset.max'_mem B hB))

private lemma map_min_orderEmb {r n : ℕ} (f : Fin r ↪o Fin n) (B : Finset (Fin r))
    (hB : B.Nonempty) :
    (B.map f.toEmbedding).min' (hB.map) = f (B.min' hB) := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_map.mpr ⟨B.min' hB, Finset.min'_mem B hB, rfl⟩)
  · rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact f.monotone (Finset.min'_le B x hx)

private lemma map_max_orderEmb {r n : ℕ} (f : Fin r ↪o Fin n) (B : Finset (Fin r))
    (hB : B.Nonempty) :
    (B.map f.toEmbedding).max' (hB.map) = f (B.max' hB) := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact f.monotone (Finset.le_max' B x hx)
  · exact Finset.le_max' _ _ (Finset.mem_map.mpr ⟨B.max' hB, Finset.max'_mem B hB, rfl⟩)

private lemma card_S_zero {n : ℕ} (hn : 1 ≤ n) : (S n 0).card = 1 := by
  have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let P0 : Finpartition (Finset.univ : Finset (Fin n)) := Finpartition.indiscrete huniv_ne
  have hP0_mem : P0 ∈ S n 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro B hB C hC hlt
      simp only [P0, Finpartition.indiscrete, Finset.mem_singleton] at hB hC
      subst hB; subst hC
      exact absurd hlt (lt_irrefl _)
    · apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < n - 1
      · rw [testBit_mask P0 ht, Nat.zero_testBit, decide_eq_false_iff_not]
        rintro ⟨B, hB, hmin⟩
        simp only [P0, Finpartition.indiscrete, Finset.mem_singleton] at hB
        subst hB
        have h0 : (Finset.univ : Finset (Fin n)).min = ((⟨0, by omega⟩ : Fin n) : WithTop (Fin n)) := by
          rw [min_eq_some_min' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩]
          congr 1
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_univ _)
          · exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
        rw [h0] at hmin
        have hval := congrArg Fin.val (WithTop.coe_injective hmin)
        dsimp at hval
        omega
      · rw [Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (mask_lt P0)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have huniq : S n 0 = {P0} := by
    ext P
    simp only [Finset.mem_singleton]
    constructor
    · intro hP
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hall_zero : ∀ B ∈ P.parts, B.min = ((⟨0, by omega⟩ : Fin n) : WithTop (Fin n)) := by
        intro B hB
        have hne := part_nonempty P hB
        rw [min_eq_some_min' hne]
        congr 1
        by_contra hne0
        have hpos : 0 < (B.min' hne).val := by
          by_contra hle; apply hne0; ext; dsimp; omega
        have ht : n - 1 - (B.min' hne).val < n - 1 := by omega
        have htb := testBit_mask P ht
        rw [hP.2, Nat.zero_testBit] at htb
        have hmin_p : isMin P ⟨n - 1 - (n - 1 - (B.min' hne).val), by omega⟩ := by
          refine ⟨B, hB, ?_⟩
          rw [min_eq_some_min' hne]
          congr 1; ext; dsimp; omega
        simp [hmin_p] at htb
      obtain ⟨B0, hB0, h0B0⟩ := exists_mem_part P ⟨0, by omega⟩
      have hparts_eq : P.parts = {B0} := by
        ext B
        simp only [Finset.mem_singleton]
        constructor
        · intro hB
          have h0B : (⟨0, by omega⟩ : Fin n) ∈ B :=
            Finset.mem_of_min (hall_zero B hB)
          exact eq_of_mem_parts P hB hB0 h0B h0B0
        · rintro rfl; exact hB0
      have hB0_univ : B0 = Finset.univ := by
        have hsup : P.parts.biUnion id = Finset.univ := by
          simpa [Finset.sup_eq_biUnion] using P.sup_parts
        rw [hparts_eq, Finset.singleton_biUnion, id_eq] at hsup
        exact hsup
      ext B
      simp [P0, hparts_eq, hB0_univ]
    · rintro rfl; exact hP0_mem
  rw [huniq, Finset.card_singleton]

/-! ### Part 4: Decomposition of `S n (2 ^ m * (2 * q + 1))` -/

private lemma last_block_spec {n m q : ℕ} (hn : 1 ≤ n)
    (hklt : 2 ^ m * (2 * q + 1) < 2 ^ (n - 1))
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ S n (2 ^ m * (2 * q + 1))) :
    ∃ B_last ∈ P.parts,
      B_last.min = ((⟨n - 1 - m, by
        have _hm_lt : m < n - 1 := by
          by_contra hge
          have h1 : 2 ^ (n - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ m ≤ 2 ^ m * (2 * q + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        omega⟩ : Fin n) : WithTop (Fin n)) ∧
      (⟨n - 1, by omega⟩ : Fin n) ∈ B_last := by
  have hm_lt : m < n - 1 := by
    by_contra hge
    have h1 : 2 ^ (n - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ m ≤ 2 ^ m * (2 * q + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
  have hbit_m := testBit_mask P hm_lt
  rw [hP.2, testBit_two_pow_mul_odd] at hbit_m
  simp only [lt_self_iff_false, ↓reduceIte, true_eq_decide_iff] at hbit_m
  rcases hbit_m with ⟨B_last, hBL_mem, hBL_min⟩
  refine ⟨B_last, hBL_mem, hBL_min, ?_⟩
  obtain ⟨B_max, hBM_mem, hmax_in⟩ := exists_mem_part P ⟨n - 1, by omega⟩
  suffices hEq : B_max = B_last by rwa [← hEq]
  by_contra hne
  have hBM_ne := part_nonempty P hBM_mem
  have hBL_ne := part_nonempty P hBL_mem
  have hBM_min_lt : B_max.min < B_last.min := by
    rw [min_eq_some_min' hBM_ne, hBL_min]
    have hne_min : B_max.min' hBM_ne ≠ ⟨n - 1 - m, by omega⟩ := by
      intro heq
      have h1 : B_max.min = B_last.min := by rw [min_eq_some_min' hBM_ne, heq, hBL_min]
      have hxBM : (⟨n - 1 - m, by omega⟩ : Fin n) ∈ B_max := Finset.mem_of_min (h1.trans hBL_min)
      have hxBL : (⟨n - 1 - m, by omega⟩ : Fin n) ∈ B_last := Finset.mem_of_min hBL_min
      exact hne (eq_of_mem_parts P hBM_mem hBL_mem hxBM hxBL)
    have hle_min : (B_max.min' hBM_ne).val ≤ n - 1 - m := by
      by_contra hgt
      push Not at hgt
      set t := n - 1 - (B_max.min' hBM_ne).val
      have ht_lt_m : t < m := by omega
      have ht_lt : t < n - 1 := by omega
      have hbt := testBit_mask P ht_lt
      rw [hP.2, testBit_two_pow_mul_odd, if_pos ht_lt_m] at hbt
      have hism : isMin P ⟨n - 1 - t, by omega⟩ := by
        refine ⟨B_max, hBM_mem, ?_⟩
        rw [min_eq_some_min' hBM_ne]; congr 1; ext; dsimp [t]; omega
      simp [hism] at hbt
    have hlt_val : (B_max.min' hBM_ne).val < n - 1 - m := by
      have : (B_max.min' hBM_ne).val ≠ n - 1 - m := fun h => hne_min (Fin.ext h)
      omega
    exact WithTop.coe_lt_coe.mpr (Fin.lt_def.mpr hlt_val)
  have hmax_lt := hP.1 B_max hBM_mem B_last hBL_mem hBM_min_lt
  rw [max_eq_some_max' hBM_ne, max_eq_some_max' hBL_ne] at hmax_lt
  have hlt_fin : B_max.max' hBM_ne < B_last.max' hBL_ne := WithBot.coe_lt_coe.mp hmax_lt
  have hBM_ge : (⟨n - 1, by omega⟩ : Fin n) ≤ B_max.max' hBM_ne := Finset.le_max' B_max _ hmax_in
  have h1 : n - 1 ≤ (B_max.max' hBM_ne).val := Fin.le_iff_val_le_val.mp hBM_ge
  have h2 := Fin.lt_def.mp hlt_fin
  have h3 := (B_last.max' hBL_ne).isLt
  omega

/-- Order embedding `Fin (x + U.card) ↪o Fin n` onto `{y | y.val < x} ∪ U` where all elements of `U`
have `x < y.val`. -/
private def buildEmb {n x : ℕ} (hx : x < n) (U : Finset (Fin n))
    (hU : ∀ y ∈ U, x < y.val) :
    Fin (x + U.card) ↪o Fin n :=
  let V : Finset (Fin n) := (Finset.univ.filter fun y : Fin n => y.val < x) ∪ U
  have hdisj : Disjoint (Finset.univ.filter fun y : Fin n => y.val < x) U := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 : y.val < x := (Finset.mem_filter.mp hy1).2
    have h2 : x < y.val := hU y hy2
    omega
  have hcard_lt : (Finset.univ.filter fun y : Fin n => y.val < x).card = x := by
    let e : { y : Fin n // y ∈ Finset.univ.filter fun y : Fin n => y.val < x } ≃ Fin x :=
      { toFun := fun ⟨y, hy⟩ => ⟨y.val, (Finset.mem_filter.mp hy).2⟩
        invFun := fun i => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        left_inv := fun ⟨y, _⟩ => by apply Subtype.ext; ext; rfl
        right_inv := fun i => by ext; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hVcard : V.card = x + U.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_lt]
  (V.orderIsoOfFin hVcard).toOrderEmbedding.trans (OrderEmbedding.subtype _)

private lemma buildEmb_card {n x : ℕ} (hx : x < n) (U : Finset (Fin n))
    (hU : ∀ y ∈ U, x < y.val) :
    ((Finset.univ.filter fun y : Fin n => y.val < x) ∪ U).card = x + U.card := by
  have hdisj : Disjoint (Finset.univ.filter fun y : Fin n => y.val < x) U := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 : y.val < x := (Finset.mem_filter.mp hy1).2
    have h2 : x < y.val := hU y hy2
    omega
  have hcard_lt : (Finset.univ.filter fun y : Fin n => y.val < x).card = x := by
    let e : { y : Fin n // y ∈ Finset.univ.filter fun y : Fin n => y.val < x } ≃ Fin x :=
      { toFun := fun ⟨y, hy⟩ => ⟨y.val, (Finset.mem_filter.mp hy).2⟩
        invFun := fun i => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        left_inv := fun ⟨y, _⟩ => by apply Subtype.ext; ext; rfl
        right_inv := fun i => by ext; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj, hcard_lt]

private lemma buildEmb_range {n x : ℕ} (hx : x < n) (U : Finset (Fin n))
    (hU : ∀ y ∈ U, x < y.val) :
    Finset.univ.map (buildEmb hx U hU).toEmbedding =
      (Finset.univ.filter fun y : Fin n => y.val < x) ∪ U := by
  have hVcard := buildEmb_card hx U hU
  ext y
  simp only [Finset.mem_map, Finset.mem_univ, true_and, buildEmb, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Finset.univ.filter (fun y : Fin n => y.val < x) ∪ U).orderIsoOfFin hVcard i).2
  · intro hy
    refine ⟨((Finset.univ.filter (fun y : Fin n => y.val < x) ∪ U).orderIsoOfFin hVcard).symm ⟨y, hy⟩, ?_⟩
    simp

private lemma buildEmb_lt_x {n x : ℕ} (hx : x < n) (U : Finset (Fin n))
    (hU : ∀ y ∈ U, x < y.val) (i : Fin (x + U.card)) (hi : i.val < x) :
    (buildEmb hx U hU i).val = i.val := by
  set f := buildEmb hx U hU
  have hmem : ∀ j : Fin (x + U.card), f j ∈ (Finset.univ.filter fun y : Fin n => y.val < x) ∪ U := by
    intro j
    have := buildEmb_range hx U hU
    rw [← this]
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  -- Every y < x is in the image of f, and since f is strictly monotone, f j = j for j < x!
  have hge : ∀ j : Fin (x + U.card), j.val ≤ (f j).val := by
    intro j
    induction' jval : j.val with k ih generalizing j
    · omega
    · have hk_lt : k < x + U.card := by omega
      have hlt : f ⟨k, hk_lt⟩ < f j := f.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      have ihk := ih ⟨k, hk_lt⟩ rfl
      have := Fin.lt_def.mp hlt
      omega
  have hle : ∀ j : Fin (x + U.card), j.val < x → (f j).val ≤ j.val := by
    intro j hj
    by_contra hgt
    push Not at hgt
    -- Then for all t ≥ j, f t > j; so at most j.val elements of image(f) are ≤ j.val,
    -- contradicting that {0, ..., j.val} (size j.val + 1) are all in image(f)!
    have himg : ∀ v : Fin n, v.val ≤ j.val → ∃ t : Fin (x + U.card), f t = v := by
      intro v hv
      have hv_in : v ∈ Finset.univ.map f.toEmbedding := by
        rw [buildEmb_range hx U hU]
        exact Finset.mem_union_left U (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      rcases Finset.mem_map.mp hv_in with ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    have hsub :
        (Finset.univ.filter fun v : Fin n => v.val ≤ j.val) ⊆
          (Finset.univ.filter fun t : Fin (x + U.card) => t.val < j.val).image f := by
      intro v hv
      have hvle : v.val ≤ j.val := (Finset.mem_filter.mp hv).2
      obtain ⟨t, rfl⟩ := himg v hvle
      refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩, rfl⟩
      by_contra hge_t
      have hle_ft : f j ≤ f t := f.monotone (Fin.le_iff_val_le_val.mpr (by omega))
      have := Fin.le_iff_val_le_val.mp hle_ft
      omega
    have hcard_lhs : (Finset.univ.filter fun v : Fin n => v.val ≤ j.val).card = j.val + 1 := by
      let e1 : { v : Fin n // v ∈ Finset.univ.filter fun v : Fin n => v.val ≤ j.val } ≃
          Fin (j.val + 1) :=
        { toFun := fun ⟨v, hv⟩ => ⟨v.val, by have := (Finset.mem_filter.mp hv).2; omega⟩
          invFun := fun r => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
          left_inv := fun ⟨v, _⟩ => by apply Subtype.ext; ext; rfl
          right_inv := fun r => by ext; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e1, Fintype.card_fin]
    have hcard_rhs : (Finset.univ.filter fun t : Fin (x + U.card) => t.val < j.val).card = j.val := by
      let e2 : { t : Fin (x + U.card) //
          t ∈ Finset.univ.filter fun t : Fin (x + U.card) => t.val < j.val } ≃ Fin j.val :=
        { toFun := fun ⟨t, ht⟩ => ⟨t.val, (Finset.mem_filter.mp ht).2⟩
          invFun := fun r => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩⟩
          left_inv := fun ⟨t, _⟩ => by apply Subtype.ext; ext; rfl
          right_inv := fun r => by ext; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e2, Fintype.card_fin]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := f) (s := Finset.univ.filter fun t : Fin (x + U.card) => t.val < j.val)
    omega
  exact le_antisymm (hle i hi) (hge i)

private lemma buildEmb_ge_x {n x : ℕ} (hx : x < n) (U : Finset (Fin n))
    (hU : ∀ y ∈ U, x < y.val) (i : Fin (x + U.card)) (hi : x ≤ i.val) :
    x < (buildEmb hx U hU i).val := by
  have hmem : buildEmb hx U hU i ∈ (Finset.univ.filter fun y : Fin n => y.val < x) ∪ U := by
    rw [← buildEmb_range hx U hU]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases Finset.mem_union.mp hmem with hlt | hUmem
  · exfalso
    have hv : (buildEmb hx U hU i).val < x := (Finset.mem_filter.mp hlt).2
    let j : Fin (x + U.card) := ⟨(buildEmb hx U hU i).val, by omega⟩
    have hj : (buildEmb hx U hU j).val = j.val := buildEmb_lt_x hx U hU j hv
    have heq : buildEmb hx U hU j = buildEmb hx U hU i := Fin.ext hj
    have hji := (buildEmb hx U hU).injective heq
    have := congrArg Fin.val hji
    dsimp [j] at this
    omega
  · exact hU _ hUmem

private lemma fiber_card_eq {n m q : ℕ} (hn : 1 ≤ n)
    (hklt : 2 ^ m * (2 * q + 1) < 2 ^ (n - 1))
    (U : Finset (Fin n))
    (hU_sub : U ⊆ Finset.univ.filter fun y : Fin n => n - 1 - m < y.val ∧ y.val < n - 1) :
    let x := n - 1 - m
    let I := Finset.univ.filter fun y : Fin n => x < y.val ∧ y.val < n - 1
    let Blast : Finset (Fin n) :=
      ({⟨x, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ∪ (I \ U)
    ((S n (2 ^ m * (2 * q + 1))).filter fun P => Blast ∈ P.parts).card =
      (S (x + U.card) (2 ^ U.card * q)).card := by
  have hm_lt : m < n - 1 := by
    by_contra hge
    have h1 : 2 ^ (n - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ m ≤ 2 ^ m * (2 * q + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set x := n - 1 - m
  have hx_pos : 1 ≤ x := by omega
  have hx_lt : x < n := by omega
  set I : Finset (Fin n) := Finset.univ.filter fun y : Fin n => x < y.val ∧ y.val < n - 1
  set Blast : Finset (Fin n) := ({⟨x, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ∪ (I \ U)
  have hU_gt : ∀ y ∈ U, x < y.val := fun y hy => (Finset.mem_filter.mp (hU_sub hy)).2.1
  have hU_lt : ∀ y ∈ U, y.val < n - 1 := fun y hy => (Finset.mem_filter.mp (hU_sub hy)).2.2
  have hU_card_lt : U.card ≤ m := by
    have hIcard : I.card ≤ m := by
      have hsub : I ⊆ Finset.univ.filter fun y : Fin n => x < y.val :=
        fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
      have hc : (Finset.univ.filter fun y : Fin n => x < y.val).card = m := by
        let eI : { y : Fin n // y ∈ Finset.univ.filter fun y : Fin n => x < y.val } ≃ Fin m :=
          { toFun := fun ⟨y, hy⟩ => ⟨y.val - (x + 1), by have := (Finset.mem_filter.mp hy).2; omega⟩
            invFun := fun i => ⟨⟨x + 1 + i.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            left_inv := fun ⟨y, hy⟩ => by
              apply Subtype.ext; apply Fin.ext; dsimp
              have := (Finset.mem_filter.mp hy).2; omega
            right_inv := fun i => by ext; dsimp; omega }
        rw [← Fintype.card_coe, Fintype.card_congr eI, Fintype.card_fin]
      exact (Finset.card_le_card hsub).trans (le_of_eq hc)
    exact (Finset.card_le_card hU_sub).trans hIcard
  have hq_lt : q < 2 ^ (x - 1) := by
    have h1 : 2 ^ m * (2 * q + 1) < 2 ^ m * 2 ^ x := by
      rwa [← pow_add, show m + x = n - 1 by omega]
    have h2 : 2 * q + 1 < 2 ^ x := lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
    have h3 : 2 ^ x = 2 * 2 ^ (x - 1) := by
      have : x = (x - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  let f : Fin (x + U.card) ↪o Fin n := buildEmb hx_lt U hU_gt
  have hV_comp : ∀ y : Fin n, y ∈ Finset.univ.map f.toEmbedding ↔ y ∉ Blast := by
    intro y
    rw [buildEmb_range hx_lt U hU_gt]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Blast,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, I, Fin.ext_iff]
    constructor
    · rintro (hylt | hyU)
      · rintro ((hyx | hyn) | ⟨⟨h1, _⟩, _⟩) <;> omega
      · have h1 := hU_gt y hyU
        have h2 := hU_lt y hyU
        rintro ((hyx | hyn) | ⟨_, hnotU⟩)
        · omega
        · omega
        · exact hnotU hyU
    · intro hnot
      by_cases h1 : y.val < x
      · exact Or.inl h1
      · right
        by_contra hyU
        apply hnot
        by_cases h2 : y.val = x
        · exact Or.inl (Or.inl h2)
        · by_cases h3 : y.val = n - 1
          · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨⟨by omega, by omega⟩, hyU⟩
  have hBlast_ne : Blast.Nonempty := ⟨⟨x, by omega⟩, by simp [Blast]⟩
  have hBlast_min : Blast.min' hBlast_ne = ⟨x, by omega⟩ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp [Blast])
    · rw [Finset.le_min'_iff]
      intro y hy
      simp only [Blast, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff, I, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with (rfl | rfl) | ⟨⟨hgt, _⟩, _⟩
      · exact le_rfl
      · exact Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      · exact Fin.le_iff_val_le_val.mpr (by dsimp; omega)
  have hBlast_max : Blast.max' hBlast_ne = ⟨n - 1, by omega⟩ := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro y _; exact Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    · exact Finset.le_max' _ _ (by simp [Blast])
  -- Bijection from S (x + U.card) (2^U.card * q) to {P ∈ S n k | Blast ∈ P.parts}
  let pushPart (Q : Finpartition (Finset.univ : Finset (Fin (x + U.card)))) :
      Finpartition (Finset.univ : Finset (Fin n)) :=
    { parts := insert Blast (Q.parts.image fun B => B.map f.toEmbedding)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA hB
        rcases hA with rfl | ⟨A', hA', rfl⟩ <;> rcases hB with rfl | ⟨B', hB', rfl⟩
        · exact absurd rfl hne
        · change Disjoint Blast (B'.map f.toEmbedding)
          rw [Finset.disjoint_left]
          intro y hyA hyB
          rcases Finset.mem_map.mp hyB with ⟨i, _, rfl⟩
          exact (hV_comp (f i)).mp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) hyA
        · change Disjoint (A'.map f.toEmbedding) Blast
          rw [Finset.disjoint_right]
          intro y hyB hyA
          rcases Finset.mem_map.mp hyA with ⟨i, _, rfl⟩
          exact (hV_comp (f i)).mp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) hyB
        · have hne' : A' ≠ B' := fun h => hne (by subst h; rfl)
          have hdisj : Disjoint A' B' := Q.supIndep.pairwiseDisjoint hA' hB' hne'
          change Disjoint (A'.map f.toEmbedding) (B'.map f.toEmbedding)
          rw [Finset.disjoint_left] at hdisj ⊢
          intro y hyA hyB
          rcases Finset.mem_map.mp hyA with ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hyB with ⟨j, hj, hij⟩
          have hEq : i = j := f.injective hij.symm
          subst hEq
          exact hdisj hi hj
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, id_eq,
          Finset.mem_univ, iff_true]
        by_cases hyB : y ∈ Blast
        · exact ⟨Blast, Or.inl rfl, hyB⟩
        · have hyV := (hV_comp y).mpr hyB
          rcases Finset.mem_map.mp hyV with ⟨i, _, rfl⟩
          obtain ⟨B', hB', hiB'⟩ := exists_mem_part Q i
          exact ⟨B'.map f.toEmbedding, Or.inr ⟨B', hB', rfl⟩, Finset.mem_map.mpr ⟨i, hiB', rfl⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
          not_and]
        refine ⟨(Finset.nonempty_iff_ne_empty.mp hBlast_ne).symm, fun B' hB' hmap => ?_⟩
        have hne' := part_nonempty Q hB'
        exact (Finset.nonempty_iff_ne_empty.mp (hne'.map)) hmap }
  refine Finset.card_bij (fun Q _ => pushPart Q) ?_ ?_ ?_ |>.symm
  · -- Maps into target
    intro Q hQ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self Blast _⟩
    · -- StronglyMonotone (pushPart Q)
      intro A hA B hB hmin_lt
      simp only [pushPart, Finset.mem_insert, Finset.mem_image] at hA hB
      rcases hA with rfl | ⟨A', hA', rfl⟩ <;> rcases hB with rfl | ⟨B', hB', rfl⟩
      · exact absurd hmin_lt (lt_irrefl _)
      · -- Blast.min < (B'.map f).min is IMPOSSIBLE because every min of Q is < x!
        exfalso
        have hB'_ne := part_nonempty Q hB'
        rw [min_eq_some_min' hBlast_ne, hBlast_min,
          min_eq_some_min' (hB'_ne.map), map_min_orderEmb f B' hB'_ne] at hmin_lt
        have hlt_x : (⟨x, by omega⟩ : Fin n) < f (B'.min' hB'_ne) := WithTop.coe_lt_coe.mp hmin_lt
        have hmin_ge_x : x ≤ (B'.min' hB'_ne).val := by
          by_contra hlt_i
          have heq : (f (B'.min' hB'_ne)).val = (B'.min' hB'_ne).val :=
            buildEmb_lt_x hx_lt U hU_gt (B'.min' hB'_ne) (by omega)
          have := Fin.lt_def.mp hlt_x
          dsimp at this; omega
        set t := x + U.card - 1 - (B'.min' hB'_ne).val
        have ht_lt_U : t < U.card := by omega
        have ht_lt : t < x + U.card - 1 := by omega
        have htb := testBit_mask Q ht_lt
        rw [hQ.2, testBit_two_pow_mul, if_pos ht_lt_U] at htb
        have hism : isMin Q ⟨x + U.card - 1 - t, by omega⟩ := by
          refine ⟨B', hB', ?_⟩
          rw [min_eq_some_min' hB'_ne]; congr 1; ext; dsimp [t]; omega
        simp [hism] at htb
      · -- (A'.map f).max < Blast.max = n - 1 (true because n - 1 ∈ Blast so n - 1 ∉ A'.map f!)
        have hA'_ne := part_nonempty Q hA'
        rw [max_eq_some_max' (hA'_ne.map), map_max_orderEmb f A' hA'_ne,
          max_eq_some_max' hBlast_ne, hBlast_max]
        apply WithBot.coe_lt_coe.mpr
        have hnotB : f (A'.max' hA'_ne) ∉ Blast :=
          (hV_comp _).mp (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        have hne_last : f (A'.max' hA'_ne) ≠ ⟨n - 1, by omega⟩ := fun heq =>
          hnotB (heq ▸ (by simp [Blast]))
        have hlt_n := (f (A'.max' hA'_ne)).isLt
        have hne_val : (f (A'.max' hA'_ne)).val ≠ n - 1 := fun h => hne_last (Fin.ext h)
        exact Fin.lt_def.mpr (by dsimp; omega)
      · -- Both from Q: f is strictly monotone so preserves min and max order
        have hA'_ne := part_nonempty Q hA'
        have hB'_ne := part_nonempty Q hB'
        rw [min_eq_some_min' (hA'_ne.map), min_eq_some_min' (hB'_ne.map),
          map_min_orderEmb f A' hA'_ne, map_min_orderEmb f B' hB'_ne] at hmin_lt
        have hlt' : A'.min < B'.min := by
          rw [min_eq_some_min' hA'_ne, min_eq_some_min' hB'_ne]
          exact WithTop.coe_lt_coe.mpr (f.lt_iff_lt.mp (WithTop.coe_lt_coe.mp hmin_lt))
        have hmax' := hQ.1 A' hA' B' hB' hlt'
        rw [max_eq_some_max' hA'_ne, max_eq_some_max' hB'_ne] at hmax'
        rw [max_eq_some_max' (hA'_ne.map), max_eq_some_max' (hB'_ne.map),
          map_max_orderEmb f A' hA'_ne, map_max_orderEmb f B' hB'_ne]
        exact WithBot.coe_lt_coe.mpr (f.strictMono (WithBot.coe_lt_coe.mp hmax'))
    · -- mask n (pushPart Q) = 2 ^ m * (2 * q + 1)
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < n - 1
      · rw [testBit_mask (pushPart Q) ht, testBit_two_pow_mul_odd]
        split_ifs with h1 h2
        · -- t < m: element y = n - 1 - t > x is NOT a min of pushPart Q
          rw [decide_eq_false_iff_not]
          rintro ⟨B, hB, hBmin⟩
          simp only [pushPart, Finset.mem_insert, Finset.mem_image] at hB
          rcases hB with rfl | ⟨B', hB', rfl⟩
          · rw [min_eq_some_min' hBlast_ne, hBlast_min] at hBmin
            have hval := congrArg Fin.val (WithTop.coe_injective hBmin)
            dsimp at hval; omega
          · have hB'_ne := part_nonempty Q hB'
            rw [min_eq_some_min' (hB'_ne.map), map_min_orderEmb f B' hB'_ne] at hBmin
            have hval := congrArg Fin.val (WithTop.coe_injective hBmin)
            dsimp at hval
            have hge_x : x ≤ (B'.min' hB'_ne).val := by
              by_contra hlt_i
              have : (f (B'.min' hB'_ne)).val = (B'.min' hB'_ne).val :=
                buildEmb_lt_x hx_lt U hU_gt (B'.min' hB'_ne) (by omega)
              omega
            set s := x + U.card - 1 - (B'.min' hB'_ne).val
            have hs_lt_U : s < U.card := by omega
            have hs_lt : s < x + U.card - 1 := by omega
            have htb := testBit_mask Q hs_lt
            rw [hQ.2, testBit_two_pow_mul, if_pos hs_lt_U] at htb
            have hism : isMin Q ⟨x + U.card - 1 - s, by omega⟩ := by
              refine ⟨B', hB', ?_⟩
              rw [min_eq_some_min' hB'_ne]; congr 1; ext; dsimp [s]; omega
            simp [hism] at htb
        · -- t = m: element n - 1 - m = x IS a min (of Blast)
          subst h2
          rw [decide_eq_true_eq]
          refine ⟨Blast, Finset.mem_insert_self Blast _, ?_⟩
          rw [min_eq_some_min' hBlast_ne, hBlast_min]
        · -- t > m: element y = n - 1 - t < x matches bit (t - (m + 1)) of q
          set s := t - (m + 1)
          have hs_lt : s < x - 1 := by omega
          have hjs_lt : U.card + s < x + U.card - 1 := by omega
          have htb := testBit_mask Q hjs_lt
          rw [hQ.2, testBit_two_pow_mul, if_neg (by omega : ¬ U.card + s < U.card),
            show U.card + s - U.card = s by omega] at htb
          rw [htb]
          congr 1
          refine propext ⟨?_, ?_⟩
          · rintro ⟨B, hB, hBmin⟩
            simp only [pushPart, Finset.mem_insert, Finset.mem_image] at hB
            rcases hB with rfl | ⟨B', hB', rfl⟩
            · rw [min_eq_some_min' hBlast_ne, hBlast_min] at hBmin
              have hval := congrArg Fin.val (WithTop.coe_injective hBmin)
              dsimp at hval; omega
            · refine ⟨B', hB', ?_⟩
              have hB'_ne := part_nonempty Q hB'
              rw [min_eq_some_min' (hB'_ne.map), map_min_orderEmb f B' hB'_ne] at hBmin
              have hfeq : f (B'.min' hB'_ne) = ⟨n - 1 - t, by omega⟩ := WithTop.coe_injective hBmin
              have hval_lt : (B'.min' hB'_ne).val < x := by
                by_contra hge
                have := buildEmb_ge_x hx_lt U hU_gt (B'.min' hB'_ne) (by omega)
                rw [hfeq] at this; dsimp at this; omega
              have hfeq_val := buildEmb_lt_x hx_lt U hU_gt (B'.min' hB'_ne) hval_lt
              rw [hfeq] at hfeq_val
              rw [min_eq_some_min' hB'_ne]
              congr 1; ext; dsimp [s]; dsimp at hfeq_val; omega
          · rintro ⟨B', hB', hB'min⟩
            refine ⟨B'.map f.toEmbedding, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB'), ?_⟩
            have hB'_ne := part_nonempty Q hB'
            rw [min_eq_some_min' hB'_ne] at hB'min
            have hmin_eq : B'.min' hB'_ne = ⟨x + U.card - 1 - (U.card + s), by omega⟩ :=
              WithTop.coe_injective hB'min
            rw [min_eq_some_min' (hB'_ne.map), map_min_orderEmb f B' hB'_ne, hmin_eq]
            congr 1; apply Fin.ext
            rw [buildEmb_lt_x hx_lt U hU_gt _ (by dsimp [s]; omega)]
            dsimp [s]; omega
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (mask_lt (pushPart Q))
              (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hklt
              (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · -- Injective
    intro Q1 _ Q2 _ heq
    have hparts := congrArg Finpartition.parts heq
    ext B'
    constructor <;> intro hB'
    · have hmem : B'.map f.toEmbedding ∈ (pushPart Q1).parts :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB')
      rw [hparts] at hmem
      simp only [pushPart, Finset.mem_insert, Finset.mem_image] at hmem
      rcases hmem with hBl | ⟨C', hC', hCeq⟩
      · exfalso
        have hne' := part_nonempty Q1 hB'
        obtain ⟨i, hi⟩ := hne'
        have h1 : f i ∈ Blast := hBl ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
        exact (hV_comp (f i)).mp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) h1
      · have hEq : C' = B' := Finset.map_injective f.toEmbedding hCeq
        rwa [← hEq]
    · have hmem : B'.map f.toEmbedding ∈ (pushPart Q2).parts :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB')
      rw [← hparts] at hmem
      simp only [pushPart, Finset.mem_insert, Finset.mem_image] at hmem
      rcases hmem with hBl | ⟨C', hC', hCeq⟩
      · exfalso
        have hne' := part_nonempty Q2 hB'
        obtain ⟨i, hi⟩ := hne'
        have h1 : f i ∈ Blast := hBl ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
        exact (hV_comp (f i)).mp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) h1
      · have hEq : C' = B' := Finset.map_injective f.toEmbedding hCeq
        rwa [← hEq]
  · -- Surjective
    intro P hP
    simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hP
    rcases hP with ⟨⟨hP_mono, hP_mask⟩, hBlast_in⟩
    let pull (B : Finset (Fin n)) : Finset (Fin (x + U.card)) :=
      Finset.univ.filter fun i => f i ∈ B
    have hmap_pull : ∀ B ∈ P.parts.erase Blast, (pull B).map f.toEmbedding = B := by
      intro B hB
      have hB_mem : B ∈ P.parts := (Finset.mem_erase.mp hB).2
      have hB_ne : B ≠ Blast := (Finset.mem_erase.mp hB).1
      have hdisj := P.supIndep.pairwiseDisjoint hB_mem hBlast_in hB_ne
      ext y
      simp only [Finset.mem_map, pull, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        have hy_not : y ∉ Blast := Finset.disjoint_left.mp hdisj hy
        rcases Finset.mem_map.mp ((hV_comp y).mpr hy_not) with ⟨i, _, rfl⟩
        exact ⟨i, hy, rfl⟩
    let Q : Finpartition (Finset.univ : Finset (Fin (x + U.card))) :=
      { parts := (P.parts.erase Blast).image pull
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A' hA' B' hB' hne'
          simp only [Finset.mem_coe] at hA' hB'
          rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
          rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
          have hAB : A ≠ B := fun h => hne' (by subst h; rfl)
          have hdisj : Disjoint A B := P.supIndep.pairwiseDisjoint
            (Finset.mem_erase.mp hA).2 (Finset.mem_erase.mp hB).2 hAB
          change Disjoint (pull A) (pull B)
          rw [Finset.disjoint_left] at hdisj ⊢
          intro i hiA hiB
          exact hdisj (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2
        sup_parts := by
          rw [Finset.sup_eq_biUnion]
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
          obtain ⟨B, hB, hfiB⟩ := exists_mem_part P (f i)
          have hB_ne : B ≠ Blast := fun h =>
            (hV_comp (f i)).mp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) (h ▸ hfiB)
          exact ⟨pull B, ⟨B, Finset.mem_erase.mpr ⟨hB_ne, hB⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfiB⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro B hB hpull
          have hne := part_nonempty P (Finset.mem_erase.mp hB).2
          have hmp := hmap_pull B hB
          rw [hpull, Finset.map_empty] at hmp
          exact (Finset.nonempty_iff_ne_empty.mp hne) hmp.symm }
    have hpushQ : pushPart Q = P := by
      ext B
      simp only [pushPart, Q, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨B', ⟨A, hA, rfl⟩, rfl⟩)
        · exact hBlast_in
        · rw [hmap_pull A hA]; exact (Finset.mem_erase.mp hA).2
      · intro hB
        by_cases hBl : B = Blast
        · exact Or.inl hBl
        · right
          refine ⟨pull B, ⟨B, Finset.mem_erase.mpr ⟨hBl, hB⟩, rfl⟩,
            hmap_pull B (Finset.mem_erase.mpr ⟨hBl, hB⟩)⟩
    refine ⟨Q, ?_, hpushQ⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · -- StronglyMonotone Q
      intro A' hA' B' hB' hmin'
      have hA'_ne := part_nonempty Q hA'
      have hB'_ne := part_nonempty Q hB'
      have hA_in : A'.map f.toEmbedding ∈ P.parts := by
        rw [← hpushQ]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA')
      have hB_in : B'.map f.toEmbedding ∈ P.parts := by
        rw [← hpushQ]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB')
      rw [min_eq_some_min' hA'_ne, min_eq_some_min' hB'_ne] at hmin'
      have hmin_map : (A'.map f.toEmbedding).min < (B'.map f.toEmbedding).min := by
        rw [min_eq_some_min' (hA'_ne.map), min_eq_some_min' (hB'_ne.map),
          map_min_orderEmb f A' hA'_ne, map_min_orderEmb f B' hB'_ne]
        exact WithTop.coe_lt_coe.mpr (f.strictMono (WithTop.coe_lt_coe.mp hmin'))
      have hmax_map := hP_mono _ hA_in _ hB_in hmin_map
      rw [max_eq_some_max' (hA'_ne.map), max_eq_some_max' (hB'_ne.map),
        map_max_orderEmb f A' hA'_ne, map_max_orderEmb f B' hB'_ne] at hmax_map
      rw [max_eq_some_max' hA'_ne, max_eq_some_max' hB'_ne]
      exact WithBot.coe_lt_coe.mpr (f.lt_iff_lt.mp (WithBot.coe_lt_coe.mp hmax_map))
    · -- mask (x + U.card) Q = 2 ^ U.card * q
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < x + U.card - 1
      · rw [testBit_mask Q ht, testBit_two_pow_mul]
        split_ifs with h1
        · -- t < U.card -> element i = x + U.card - 1 - t ≥ x -> f i > x -> not min in P
          rw [decide_eq_false_iff_not]
          rintro ⟨B', hB', hB'min⟩
          have hB'_ne := part_nonempty Q hB'
          rw [min_eq_some_min' hB'_ne] at hB'min
          have hi_eq : B'.min' hB'_ne = ⟨x + U.card - 1 - t, by omega⟩ :=
            WithTop.coe_injective hB'min
          have hfi_gt : x < (f (B'.min' hB'_ne)).val :=
            buildEmb_ge_x hx_lt U hU_gt _ (by rw [hi_eq]; dsimp; omega)
          have hB_in : B'.map f.toEmbedding ∈ P.parts := by
            rw [← hpushQ]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB')
          set s := n - 1 - (f (B'.min' hB'_ne)).val
          have hs_lt_m : s < m := by omega
          have hs_lt : s < n - 1 := by omega
          have htb := testBit_mask P hs_lt
          rw [hP_mask, testBit_two_pow_mul_odd, if_pos hs_lt_m] at htb
          have hism : isMin P ⟨n - 1 - s, by omega⟩ := by
            refine ⟨B'.map f.toEmbedding, hB_in, ?_⟩
            rw [min_eq_some_min' (hB'_ne.map), map_min_orderEmb f B' hB'_ne]
            congr 1; ext; dsimp [s]; omega
          simp [hism] at htb
        · -- t ≥ U.card: element i = x + U.card - 1 - t < x -> f i = i -> matches bit (m + 1 + (t - U.card)) of P!
          set s := t - U.card
          have hms_lt : m + 1 + s < n - 1 := by omega
          have htb := testBit_mask P hms_lt
          rw [hP_mask, testBit_two_pow_mul_odd,
            if_neg (by omega : ¬ m + 1 + s < m),
            if_neg (by omega : m + 1 + s ≠ m),
            show m + 1 + s - (m + 1) = s by omega] at htb
          rw [htb]
          congr 1
          refine propext ⟨?_, ?_⟩
          · rintro ⟨B', hB', hB'min⟩
            have hB'_ne := part_nonempty Q hB'
            rw [min_eq_some_min' hB'_ne] at hB'min
            have hi_eq : B'.min' hB'_ne = ⟨x + U.card - 1 - t, by omega⟩ :=
              WithTop.coe_injective hB'min
            have hB_in : B'.map f.toEmbedding ∈ P.parts := by
              rw [← hpushQ]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB')
            refine ⟨B'.map f.toEmbedding, hB_in, ?_⟩
            rw [min_eq_some_min' (hB'_ne.map), map_min_orderEmb f B' hB'_ne, hi_eq]
            congr 1; apply Fin.ext
            rw [buildEmb_lt_x hx_lt U hU_gt _ (by dsimp; omega)]
            dsimp [s]; omega
          · rintro ⟨B, hB, hBmin⟩
            have hB_ne : B ≠ Blast := by
              rintro rfl
              rw [min_eq_some_min' hBlast_ne, hBlast_min] at hBmin
              have hval := congrArg Fin.val (WithTop.coe_injective hBmin)
              dsimp at hval; omega
            have hBer : B ∈ P.parts.erase Blast := Finset.mem_erase.mpr ⟨hB_ne, hB⟩
            have hQmem : pull B ∈ Q.parts := Finset.mem_image_of_mem _ hBer
            refine ⟨pull B, hQmem, ?_⟩
            have hp_ne := part_nonempty Q hQmem
            have hmp := hmap_pull B hBer
            have hfmin : (B.min) = (f ((pull B).min' hp_ne) : WithTop (Fin n)) := by
              conv_lhs => rw [← hmp]
              rw [min_eq_some_min' (hp_ne.map), map_min_orderEmb f (pull B) hp_ne]
            rw [hfmin] at hBmin
            have hfeq : f ((pull B).min' hp_ne) = ⟨n - 1 - (m + 1 + s), by omega⟩ :=
              WithTop.coe_injective hBmin
            have hlt_x : ((pull B).min' hp_ne).val < x := by
              by_contra hge
              have := buildEmb_ge_x hx_lt U hU_gt ((pull B).min' hp_ne) (by omega)
              rw [hfeq] at this; dsimp at this; omega
            have hval_eq := buildEmb_lt_x hx_lt U hU_gt ((pull B).min' hp_ne) hlt_x
            rw [hfeq] at hval_eq
            rw [min_eq_some_min' hp_ne]
            congr 1; ext; dsimp at hval_eq; dsimp [s]; omega
      · have h2q : 2 ^ U.card * q < 2 ^ (x + U.card - 1) := by
          have : 2 ^ (x + U.card - 1) = 2 ^ U.card * 2 ^ (x - 1) := by
            rw [← pow_add, show U.card + (x - 1) = x + U.card - 1 by omega]
          rw [this]
          exact Nat.mul_lt_mul_of_pos_left hq_lt (by positivity)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (mask_lt Q)
              (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h2q
              (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private lemma card_S_eq_b (b : ℕ → ℕ) (hb0 : b 0 = 1)
    (hbrec : ∀ m n : ℕ, b (2 ^ m * (2 * n + 1)) =
      ∑ k ∈ Finset.range (if 0 < m then m else 1), (m - 1).choose k * b (2 ^ k * n)) :
    ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n → k < 2 ^ (n - 1) → (S n k).card = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hn hklt
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · rw [card_S_zero hn, hb0]
    · obtain ⟨m, q, rfl⟩ := split_pow_two hkpos
      have hm_lt : m < n - 1 := by
        by_contra hge
        have h1 : 2 ^ (n - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ m ≤ 2 ^ m * (2 * q + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      set x := n - 1 - m
      have hx_pos : 1 ≤ x := by omega
      have hq_lt : q < 2 ^ (x - 1) := by
        have h1 : 2 ^ m * (2 * q + 1) < 2 ^ m * 2 ^ x := by
          rwa [← pow_add, show m + x = n - 1 by omega]
        have h2 : 2 * q + 1 < 2 ^ x := lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
        have h3 : 2 ^ x = 2 * 2 ^ (x - 1) := by
          have : x = (x - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        omega
      set I : Finset (Fin n) := Finset.univ.filter fun y : Fin n => x < y.val ∧ y.val < n - 1
      have hIcard : I.card = m - 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · have hIempty : I = ∅ := by
            ext y; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and, not_lt]; intro h; omega
          simp [hIempty]
        · let eI : { y : Fin n // y ∈ I } ≃ Fin (m - 1) :=
            { toFun := fun ⟨y, hy⟩ =>
                ⟨y.val - (x + 1), by have := (Finset.mem_filter.mp hy).2; omega⟩
              invFun := fun i =>
                ⟨⟨x + 1 + i.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
              left_inv := fun ⟨y, hy⟩ => by
                apply Subtype.ext; apply Fin.ext; dsimp
                have := (Finset.mem_filter.mp hy).2; omega
              right_inv := fun i => by ext; dsimp; omega }
          rw [← Fintype.card_coe, Fintype.card_congr eI, Fintype.card_fin]
      -- Partition S n (2^m*(2*q+1)) by U = I \ B_last ∈ I.powerset
      let BlastOf (U : Finset (Fin n)) : Finset (Fin n) :=
        ({⟨x, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ∪ (I \ U)
      let getU (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
        I \ (if h : ∃ B ∈ P.parts, (⟨x, by omega⟩ : Fin n) ∈ B then Classical.choose h else ∅)
      have hgetU_mem : ∀ P ∈ S n (2 ^ m * (2 * q + 1)), getU P ∈ I.powerset := fun P _ =>
        Finset.mem_powerset.mpr Finset.sdiff_subset
      have hfiber_eq : ∀ U ∈ I.powerset,
          ((S n (2 ^ m * (2 * q + 1))).filter fun P => getU P = U) =
            ((S n (2 ^ m * (2 * q + 1))).filter fun P => BlastOf U ∈ P.parts) := by
        intro U hU
        have hUsub : U ⊆ I := Finset.mem_powerset.mp hU
        ext P
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hP, rfl⟩
          refine ⟨hP, ?_⟩
          obtain ⟨BL, hBL_mem, hBL_min, hBL_last⟩ := last_block_spec hn hklt hP
          have hxBL : (⟨x, by omega⟩ : Fin n) ∈ BL := Finset.mem_of_min hBL_min
          have hex : ∃ B ∈ P.parts, (⟨x, by omega⟩ : Fin n) ∈ B := ⟨BL, hBL_mem, hxBL⟩
          have hch : Classical.choose hex = BL :=
            eq_of_mem_parts P (Classical.choose_spec hex).1 hBL_mem (Classical.choose_spec hex).2 hxBL
          have hBL_eq : BlastOf (getU P) = BL := by
            ext y
            simp only [BlastOf, getU, hex, ↓reduceDIte, hch, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_sdiff, I, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ((rfl | rfl) | ⟨_, hnot⟩)
              · exact hxBL
              · exact hBL_last
              · by_contra hyBL
                exact hnot ⟨by assumption, hyBL⟩
            · intro hyBL
              have hge_x : x ≤ y.val := by
                have hne := part_nonempty P hBL_mem
                have hle := Finset.min'_le BL y hyBL
                rw [min_eq_some_min' hne] at hBL_min
                have heq : BL.min' hne = ⟨x, by omega⟩ := WithTop.coe_injective hBL_min
                rw [heq] at hle
                exact Fin.le_iff_val_le_val.mp hle
              by_cases h1 : y.val = x
              · exact Or.inl (Or.inl (Fin.ext h1))
              · by_cases h2 : y.val = n - 1
                · exact Or.inl (Or.inr (Fin.ext h2))
                · exact Or.inr ⟨⟨by omega, by omega⟩, fun h => h.2 hyBL⟩
          rwa [hBL_eq]
        · rintro ⟨hP, hBU_mem⟩
          refine ⟨hP, ?_⟩
          have hxBU : (⟨x, by omega⟩ : Fin n) ∈ BlastOf U := by simp [BlastOf]
          have hex : ∃ B ∈ P.parts, (⟨x, by omega⟩ : Fin n) ∈ B := ⟨BlastOf U, hBU_mem, hxBU⟩
          have hch : Classical.choose hex = BlastOf U :=
            eq_of_mem_parts P (Classical.choose_spec hex).1 hBU_mem (Classical.choose_spec hex).2 hxBU
          ext y
          simp only [getU, hex, ↓reduceDIte, hch, BlastOf, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hyI, hnot⟩
            by_contra hyU
            exact hnot (Or.inr ⟨hyI, hyU⟩)
          · intro hyU
            have hyI := hUsub hyU
            have hy_prop := (Finset.mem_filter.mp hyI).2
            refine ⟨hyI, ?_⟩
            rintro ((rfl | rfl) | ⟨_, hnotU⟩)
            · dsimp at hy_prop; omega
            · dsimp at hy_prop; omega
            · exact hnotU hyU
      have hpart_sum :
          (S n (2 ^ m * (2 * q + 1))).card =
            ∑ U ∈ I.powerset, b (2 ^ U.card * q) := by
        rw [Finset.card_eq_sum_card_fiberwise hgetU_mem]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [hfiber_eq U hU]
        have hUsub : U ⊆ I := Finset.mem_powerset.mp hU
        rw [fiber_card_eq hn hklt U hUsub]
        have hUcard : U.card ≤ m - 1 := by
          rw [← hIcard]; exact Finset.card_le_card hUsub
        have hlt_k : 2 ^ U.card * q < 2 ^ m * (2 * q + 1) := by
          have hpow : 2 ^ U.card ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hq2 : q < 2 * q + 1 := by omega
          calc 2 ^ U.card * q ≤ 2 ^ m * q := Nat.mul_le_mul_right q hpow
            _ < 2 ^ m * (2 * q + 1) := Nat.mul_lt_mul_of_pos_left hq2 (by positivity)
        have h2q : 2 ^ U.card * q < 2 ^ (x + U.card - 1) := by
          have : 2 ^ (x + U.card - 1) = 2 ^ U.card * 2 ^ (x - 1) := by
            rw [← pow_add, show U.card + (x - 1) = x + U.card - 1 by omega]
          rw [this]
          exact Nat.mul_lt_mul_of_pos_left hq_lt (by positivity)
        exact ih (2 ^ U.card * q) hlt_k (x + U.card) (by omega) h2q
      rw [hpart_sum, hbrec m q]
      -- Group sum over U ∈ I.powerset by j = U.card ∈ range (I.card + 1)
      have hgroup :
          ∑ U ∈ I.powerset, b (2 ^ U.card * q) =
            ∑ j ∈ Finset.range (I.card + 1), I.card.choose j * b (2 ^ j * q) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (I.card + 1))
          (fun U hU => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hU))))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconst :
            ∑ U ∈ I.powerset.filter (fun U => U.card = j), b (2 ^ U.card * q) =
              ∑ _U ∈ I.powerset.filter (fun U => U.card = j), b (2 ^ j * q) :=
          Finset.sum_congr rfl fun U hU => by rw [(Finset.mem_filter.mp hU).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, ← Finset.powersetCard_eq_filter,
          Finset.card_powersetCard]
      rw [hgroup, hIcard]
      have hrange_eq : m - 1 + 1 = if 0 < m then m else 1 := by
        split_ifs <;> omega
      rw [hrange_eq]

end

end OMA.Proof_oeis_a092920

theorem OMA.solution : type_of% @OMA.S_oeis_a092920.main := by
  intro b hb0 hbrec n hn
  rw [OMA.Proof_oeis_a092920.a_eq_sum_S n]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact OMA.Proof_oeis_a092920.card_S_eq_b b hb0 hbrec k n hn (Finset.mem_range.mp hk)
