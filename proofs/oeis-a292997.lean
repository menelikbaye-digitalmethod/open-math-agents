import OMAStatements.S_oeis_a292997

/-!
# A counterexample to the OEIS A292997 row-length conjecture

At row 2224, the conjectured length is at least 62, while three arithmetic
progressions with a total of 61 marks already cover the entire interval.
The marks are obtained by centering and folding the TreskillingYellow[18,50]
distinct-sum postage-stamp construction described by Ed Pegg Jr. in
https://oeis.org/A004129. Coverage is certified directly below.

Credit: @samyycX
-/

namespace OMA.FigurePair
open Finset OMA.S_oeis_a292997

private theorem missing (U : Finset ℕ) : ∃ x, x ∉ U := by
  refine ⟨U.sup id+1, fun hx => ?_⟩
  have h := Finset.le_sup (f := id) hx
  change U.sup id + 1 ≤ U.sup id at h
  omega

private noncomputable def mex (U : Finset ℕ) := Nat.find (missing U)
private theorem mex_fresh (U : Finset ℕ) : mex U ∉ U := Nat.find_spec (missing U)
private theorem below_mex {U : Finset ℕ} {x : ℕ} (h : x < mex U) : x ∈ U :=
  not_not.mp (Nat.find_min (missing U) h)

private noncomputable def stage : ℕ → ℕ × Finset ℕ
  | 0 => (1,{0,1})
  | i+1 => let v := stage i; let s := mex v.2; let r := v.1+s; (r, insert r (insert s v.2))

noncomputable def R (i : ℕ) := (stage i).1
private noncomputable def used (i : ℕ) := (stage i).2
noncomputable def S (i : ℕ) := mex (used i)

theorem r_zero : R 0 = 1 := rfl
theorem r_succ (i : ℕ) : R (i+1) = R i + S i := rfl
private theorem used_zero : used 0 = {0,1} := rfl
private theorem used_succ (i : ℕ) : used (i+1) = insert (R (i+1)) (insert (S i) (used i)) := rfl

private theorem zero_mem (i : ℕ) : 0 ∈ used i := by
  induction i with
  | zero => simp [used_zero]
  | succ i ih => simp [used_succ, ih]

private theorem s_pos (i : ℕ) : 0 < S i := by
  by_contra! h
  have he : S i = 0 := by omega
  exact mex_fresh (used i) (he ▸ zero_mem i : S i ∈ used i)

theorem r_strict : StrictMono R := strictMono_nat_of_lt_succ fun i => by rw [r_succ]; exact Nat.lt_add_of_pos_right (s_pos i)

theorem s_strict : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_contra! h
  apply mex_fresh (used (i+1))
  change S (i+1) ∈ used (i+1)
  rw [used_succ]
  rcases lt_or_eq_of_le h with hh | he
  · exact mem_insert_of_mem (mem_insert_of_mem (below_mex (U:=used i) hh))
  · simp [he]

private theorem r_pos (i : ℕ) : 0 < R i := lt_of_lt_of_le (show 0 < R 0 by rw [r_zero]; decide) (r_strict.monotone i.zero_le)

private theorem mem_used {i m : ℕ} : m ∈ used i ↔
    m = 0 ∨ (∃ j ≤ i, R j = m) ∨ ∃ j < i, S j = m := by
  induction i with
  | zero => simp [used_zero, r_zero, eq_comm]
  | succ i ih =>
    rw [used_succ, mem_insert, mem_insert, ih]
    constructor
    · rintro (hr|hs|hz|⟨j,hj,he⟩|⟨j,hj,he⟩)
      · exact Or.inr (Or.inl ⟨i+1, le_rfl, hr.symm⟩)
      · exact Or.inr (Or.inr ⟨i, by omega, hs.symm⟩)
      · exact Or.inl hz
      · exact Or.inr (Or.inl ⟨j, by omega, he⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, he⟩)
    · rintro (hz|⟨j,hj,he⟩|⟨j,hj,he⟩)
      · exact Or.inr (Or.inr (Or.inl hz))
      · rcases Nat.lt_or_eq_of_le hj with h|rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, he⟩)))
        · exact Or.inl he.symm
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h, he⟩)))
        · exact Or.inr (Or.inl he.symm)

theorem r_ne_s (i j : ℕ) : R i ≠ S j := by
  by_cases h : i ≤ j
  · intro he
    exact mex_fresh (used j) (mem_used.mpr (Or.inr (Or.inl ⟨i,h,he⟩)) : S j ∈ used j)
  · have h1 : S j < R (j+1) := by rw [r_succ]; exact Nat.lt_add_of_pos_left (r_pos j)
    exact (h1.trans_le (r_strict.monotone (by omega : j+1 ≤ i))).ne'

theorem isFigure : IsFigureFigure R S := by
  refine ⟨r_zero, r_succ, r_strict, s_strict, fun i => (s_pos i).ne', ?_⟩
  intro m hm
  constructor
  · rintro ⟨i,rfl⟩ ⟨j,he⟩
    exact r_ne_s i j he.symm
  · intro h
    have hm' : m < S (m+1) := (Nat.lt_succ_self m).trans_le (s_strict.id_le (m+1))
    rcases mem_used.mp (below_mex (U := used (m+1)) hm') with hz|⟨j,_,he⟩|⟨j,_,he⟩
    · omega
    · exact ⟨j,he⟩
    · exact (h ⟨j,he⟩).elim

theorem s_zero : S 0 = 2 := by
  have hn := mex_fresh (used 0)
  have hp : 0 < S 0 := s_pos 0
  have h1 : S 0 ≠ 1 := (r_ne_s 0 0).symm
  by_contra! he
  have h2 : 2 < S 0 := by omega
  have hbad := below_mex (U:=used 0) h2
  simp [used_zero] at hbad

private theorem r_gap {a b : ℕ} (hab : a < b) : R a + 2 ≤ R b := by
  calc
    R a + 2 ≤ R a + S a := Nat.add_le_add_left (s_zero ▸ s_strict.monotone a.zero_le) _
    _ = R (a+1) := (r_succ a).symm
    _ ≤ R b := r_strict.monotone hab

private theorem above_s_mem {i y : ℕ} (hy : S i < y) :
    y ∈ used (i+1) ↔ ∃ j ≤ i+1, R j = y := by
  rw [mem_used]
  refine ⟨?_, fun h => Or.inr (Or.inl h)⟩
  rintro (h|h|⟨j,hj,rfl⟩)
  · omega
  · exact h
  · have := s_strict.monotone (Nat.le_of_lt_succ hj)
    omega

theorem s_step (i : ℕ) : S (i+1) = if ∃ j ≤ i+1, R j = S i+1 then S i+2 else S i+1 := by
  have hgt : S i < S (i+1) := s_strict (Nat.lt_succ_self i)
  have bound (a : ℕ) (ha : S i < a) (h : ¬∃ j ≤ i+1, R j = a) : S (i+1) ≤ a := by
    by_contra! hbad
    exact h ((above_s_mem ha).mp (below_mex (U:=used (i+1)) hbad))
  split_ifs with h
  · obtain ⟨j,hj,he⟩ := h
    have hmiss : ¬ ∃ z ≤ i+1, R z = S i+2 := by
      rintro ⟨z,hz,he'⟩
      rcases lt_or_ge j z with jl | jl
      · have := r_gap jl
        omega
      · have := r_strict.monotone jl
        omega
    have hhi := bound _ (by omega : S i < S i+2) hmiss
    have hne : S (i+1) ≠ S i+1 := by simpa [he] using (r_ne_s j (i+1)).symm
    omega
  · have := bound _ (by omega : S i < S i+1) h
    omega

theorem s_le (i : ℕ) : S i ≤ 2*i+2 := by
  induction i with
  | zero => simp [s_zero]
  | succ i ih => rw [s_step]; split <;> omega

end OMA.FigurePair


namespace OMA.FigurePair
open Finset OMA.S_oeis_a292997

theorem threshold {k n : ℕ} (hn : 0<n) (hk : R k ≤ n+k) : k < S (n-1)-n := by
  by_contra! hc
  have hs : S (n-1) ≤ n+k := by omega
  let a := (range (k+1)).image R
  let b := (range n).image S
  have hu : a ∪ b ⊆ Icc 1 (n+k) := by
    intro y hy
    rcases mem_union.mp hy with ha|hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      refine mem_Icc.mpr ⟨?_, (r_strict.monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk⟩
      simpa only [r_zero] using (r_strict.monotone i.zero_le)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have hp := isFigure.2.2.2.2.1 i
      have hi' := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega, (s_strict.monotone (by omega : i ≤ n-1)).trans hs⟩
  have hd : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro y ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    exact r_ne_s i j he.symm
  have bound := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ r_strict.injective,
    Finset.card_image_of_injective _ s_strict.injective, card_range, card_range, Nat.card_Icc] at bound
  omega

end OMA.FigurePair


namespace OMA.FigurePair

structure Prefix where
  r : ℕ
  s : ℕ
  mask : ℕ

def advance (cap : ℕ) (v : Prefix) : Prefix :=
  let r := v.r + v.s
  let mask := if r ≤ cap then v.mask ||| (1 <<< r) else v.mask
  ⟨r, if mask.testBit (v.s+1) then v.s+2 else v.s+1, mask⟩

def runPrefix (cap : ℕ) : ℕ → Prefix
  | 0 => ⟨1,2,2⟩
  | i+1 => advance cap (runPrefix cap i)

theorem prefix_correct {i cap : ℕ} (hcap : 2*i+2 ≤ cap) :
    (runPrefix cap i).r = R i ∧ (runPrefix cap i).s = S i ∧
      ∀ x ≤ cap, (runPrefix cap i).mask.testBit x = true ↔ ∃ j ≤ i, R j = x := by
  induction i with
  | zero =>
    refine ⟨rfl,s_zero.symm,?_⟩
    intro x hx
    change (2^1 : ℕ).testBit x = true ↔ _
    rw [Nat.testBit_two_pow]
    simp [r_zero]
  | succ i ih =>
    obtain ⟨hr,hs,hm⟩ := ih (by omega)
    let r := (runPrefix cap i).r + (runPrefix cap i).s
    let mask := if r ≤ cap then (runPrefix cap i).mask ||| (1 <<< r) else (runPrefix cap i).mask
    have he : r = R (i+1) := by dsimp [r]; rw [hr, hs, r_succ]
    have hmask (x : ℕ) (hx : x ≤ cap) : mask.testBit x = true ↔ ∃ j ≤ i+1, R j = x := by
      have hex : (∃ j ≤ i+1, R j = x) ↔ (∃ j ≤ i, R j = x) ∨ R (i+1) = x := by
        constructor
        · rintro ⟨j,hj,h⟩
          rcases Nat.lt_or_eq_of_le hj with hh|rfl
          · exact Or.inl ⟨j, by omega,h⟩
          · exact Or.inr h
        · rintro (⟨j,hj,he'⟩|he')
          · exact ⟨j,by omega,he'⟩
          · exact ⟨i+1,le_rfl,he'⟩
      dsimp only [mask]
      split_ifs with h
      · simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow, hm x hx, he, hex]
      · have hn : R (i+1) ≠ x := by rw [← he]; omega
        simp [hm x hx, hex, hn]
    refine ⟨he,?_,hmask⟩
    change (if mask.testBit ((runPrefix cap i).s+1) then (runPrefix cap i).s+2 else (runPrefix cap i).s+1) = S (i+1)
    rw [hs, s_step i]
    simp only [hmask (S i+1) (by have := s_le i; omega)]

theorem r61 : R 61 = 2285 := by
  rw [← (prefix_correct (i:=61) (cap:=124) (by decide)).1]
  decide +kernel

end OMA.FigurePair


namespace OMA.CoverCertificate
open OMA.S_oeis_a292997

private def bits : List ℕ → ℕ
  | [] => 0
  | a :: l => 2^a ||| bits l

private theorem bits_spec (l : List ℕ) (m : ℕ) : (bits l).testBit m = true ↔ m ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    tauto

private def row (b x : ℕ) : ℕ :=
  ((b ^^^ 2^x) <<< x) ||| (b >>> x)

private def rows (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => row b a ||| rows b l

private theorem rows_spec (b m : ℕ) (l : List ℕ) :
    (rows b l).testBit m = true → ∃ x ∈ l, (row b x).testBit m = true := by
  induction l with
  | nil => simp [rows]
  | cons x xs ih =>
    simp only [rows, Nat.testBit_or, Bool.or_eq_true]
    rintro (h | h)
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hm⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hm⟩

private def checkRange (l : List ℕ) (n : ℕ) : Bool :=
  let b := bits l
  let mask := 2^(n+1)-1
  ((1 ||| b ||| rows b l) &&& mask) == mask

private theorem certified {l : List ℕ} {n : ℕ} (hp : ∀ x ∈ l, 0 < x)
    (hc : checkRange l n = true) : Covers n l.toFinset := by
  refine ⟨by simpa using hp, ?_⟩
  intro m hm
  obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hm
  simp only [checkRange, beq_iff_eq] at hc
  have hh := congrArg (fun v : ℕ => v.testBit m) hc
  have hbit : (2^(n+1)-1 : ℕ).testBit m = true := by
    simp [Nat.testBit_two_pow_sub_one, show m < n+1 by omega]
  have hone : (1 : ℕ).testBit m = false := by
    simpa [Nat.testBit_two_pow, show 0 ≠ m by omega] using (Nat.testBit_two_pow (n := 0) (m := m))
  change ((_ &&& _ : ℕ).testBit m) = _ at hh
  simp only [Nat.testBit_and, Nat.testBit_or, hbit, hone, Bool.false_or, Bool.and_true,
    Bool.or_eq_true] at hh
  simp only [List.mem_toFinset]
  rcases hh with h | h
  · exact Or.inl ((bits_spec l m).mp h)
  obtain ⟨x, hx, hr⟩ := rows_spec _ _ _ h
  simp only [row, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨hle', hval⟩ | hval
  · have hb := (bits_spec l x).mpr hx
    have hd : x ≠ m-x := by
      rintro he
      rw [← he, Nat.testBit_xor, Nat.testBit_two_pow_self, hb] at hval
      contradiction
    rw [Nat.testBit_xor, Nat.testBit_two_pow] at hval
    simp [hd] at hval
    exact Or.inr (Or.inl ⟨x, hx, m-x, (bits_spec l _).mp hval, hd, by omega⟩)
  · exact Or.inr (Or.inr ⟨x+m, (bits_spec l _).mp hval, x, hx, by omega, by omega⟩)

private def progression (start step count : ℕ) : List ℕ :=
  (List.range count).map (fun i => start + step*i)

-- Three short arithmetic progressions suffice for the signed two-term cover.
private def marks : List ℕ :=
  progression 18 18 25 ++ progression 467 1 18 ++ progression 1452 17 18

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem row_bound : rowLength 2224 ≤ 61 := by
  have hcheck : checkRange marks 2224 = true := by decide +kernel
  have hall : marks.all (fun x => decide (0 < x)) = true := by decide +kernel
  have hlen : marks.length = 61 := by decide +kernel
  exact le_trans (Nat.sInf_le ⟨marks.toFinset, rfl, certified (by simpa using hall) hcheck⟩)
    (marks.toFinset_card_le.trans hlen.le)

end OMA.CoverCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a292997.main) := by
  intro h
  have hp := h OMA.FigurePair.R OMA.FigurePair.S OMA.FigurePair.isFigure 2224 (by decide)
  have ht := OMA.FigurePair.threshold (k := 61) (n := 2224) (by decide)
    (by rw [OMA.FigurePair.r61])
  have hb := OMA.CoverCertificate.row_bound
  omega
