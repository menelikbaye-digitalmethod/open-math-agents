import OMAStatements.S_oeis_a225538

-- Reduction of OEIS A225538. Credit: @neurofoo
-- Uses: #445239 (@attaboy11), finite orbit classification.

namespace OMA.R_oeis_a225538_R2

open OMA.S_oeis_a225538

/-- An opposing digit pair forces a carry on every step from 8877. -/
def H1 : Prop := ∀ j : Nat,
  let ds := Nat.digits 10 ((step^[j] 8877) + 1)
  ∃ i < ds.length, 10 ≤ ds[i]?.getD 0 + ds.reverse[i]?.getD 0

/-- Every step from 8877 has a pair whose sum is neither zero nor eleven. -/
def H2 : Prop := ∀ j : Nat,
  let ds := Nat.digits 10 ((step^[j] 8877) + 1)
  ∃ i < ds.length,
    ds[i]?.getD 0 + ds.reverse[i]?.getD 0 ≠ 0 ∧ ds[i]?.getD 0 + ds.reverse[i]?.getD 0 ≠ 11

/-- With no final carry, an output palindrome forces every incoming carry to vanish. -/
theorem short_palindrome_iff {s c d : Nat → Nat} {L : Nat}
    (symm : ∀ i < L, s i = s (L-1-i))
    (zero : c 0 = 0) (bounded : ∀ i ≤ L, c i ≤ 1) (digit_lt : ∀ i, d i < 10)
    (column : ∀ i, d i + 10 * c (i+1) = s i + c i)
    (last : c L = 0) :
    (∀ i < L, d i = d (L-1-i)) ↔ ∀ i < L, s i < 10 := by
  constructor
  · intro pal
    have sweep : ∀ i ≤ L, c i = 0 ∧ c (L-i) = 0 := by
      intro i
      induction i with
      | zero => intro _; simp [zero, last]
      | succ i ih =>
        intro hi
        obtain ⟨lo, high⟩ := ih (by omega)
        have h := pal i (by omega)
        have mirror := symm i (by omega)
        have left := column i
        have right := column (L-1-i)
        have small := bounded (L-1-i) (by omega)
        rw [show L-1-i+1 = L-i by omega] at right
        have mid : L-(i+1) = L-1-i := by omega
        rw [mid]
        omega
    intro i hi
    have := (sweep i (by omega)).1
    have := (sweep (i+1) (by omega)).1
    have := column i
    have := digit_lt i
    omega
  · intro small
    have noCarry : ∀ i ≤ L, c i = 0 := by
      intro i
      induction i with
      | zero => intro _; exact zero
      | succ i ih =>
        intro hi
        have := small i (by omega)
        have := ih (by omega)
        have := column i
        omega
    intro i hi
    have hj : L-1-i < L := by omega
    have := column i
    have := column (L-1-i)
    have := noCarry i (by omega)
    have := noCarry (i+1) (by omega)
    have := noCarry (L-1-i) (by omega)
    have := noCarry (L-1-i+1) (by omega)
    have := symm i hi
    omega

/-- A final carry shifts the symmetry by one column and forces all sums to be 0 or 11. -/
private theorem long_palindrome_iff {s c d : Nat → Nat} {L : Nat} (hL : 0 < L) 
    (symm : ∀ i < L, s i = s (L-1-i))
    (zero : c 0 = 0) (bounded : ∀ i ≤ L, c i ≤ 1) (digit_lt : ∀ i, d i < 10)
    (column : ∀ i, d i + 10 * c (i+1) = s i + c i)
    (last : c L = 1) :
    (d 0 = 1 ∧ ∀ i, 0 < i → i < L →
      d i = d (L-i)) ↔ ∀ i < L, s i = 0 ∨ s i = 11 := by
  constructor
  · rintro ⟨units, pal⟩ i
    induction i with
    | zero =>
      intro _
      have l := column 0
      have r := column (L-1)
      have eq := symm 0 hL
      simp only [Nat.sub_zero] at eq
      rw [show L-1+1=L by omega, last] at r
      have := bounded (0+1) (by omega)
      have := bounded (L-1) (by omega)
      have c : c 0 = 0 := zero
      omega
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      let j := L-1-(i+1)
      let k := L-(i+1)
      have kj : j+1 = k := by dsimp [j,k]; omega
      have sk : s k = s i := by
        rw [symm i (by omega)]
        congr 1
        dsimp [k]
        omega
      have sj : s j = s (i+1) := (symm (i+1) hi).symm
      have hp := pal (i+1) (by omega) hi
      change d (i+1) = d k at hp
      have left := column i
      have right := column k
      have next := column (i+1)
      have other := column j
      rw [kj] at other
      have := digit_lt i
      have := digit_lt k
      have := digit_lt j
      have := bounded i (by omega)
      have := bounded k (by dsimp [k]; omega)
      have := bounded j (by dsimp [j]; omega)
      have := bounded ((i+1)+1) (by omega)
      have prevParts (t : Nat) (ht : t < L) (good : s t = 0 ∨ s t = 11) :
          s t = 11 * c (t+1) ∧ d t = c t + c (t+1) := by
        have := column t
        have := digit_lt t
        have := bounded t (by omega)
        rcases good with h | h <;> omega
      have a := prevParts i (by omega) prev
      have b := prevParts k (by dsimp [k]; omega) (sk ▸ prev)
      have decomp : s (i+1) = 10 * c ((i+1)+1) + c k := by omega
      by_cases h : c ((i+1)+1) = 0
      · left; omega
      · right; omega
  · intro good
    have parts (i : Nat) (hi : i < L) :
        s i = 11 * c (i+1) ∧ d i = c i + c (i+1) := by
      have := column i
      have := digit_lt i
      have := bounded i (Nat.le_of_lt hi)
      rcases good i hi with h | h <;> omega
    have reflected (i : Nat) (hi : i < L) :
        c (i+1) = c (L-i) := by
      have := (parts i hi).1
      have h := (parts (L-1-i) (by omega)).1
      rw [show L-1-i+1=L-i by omega] at h
      have := symm i hi
      omega
    constructor
    · have := (parts 0 hL).2
      have h := reflected 0 hL
      simp only [Nat.sub_zero] at h
      have z : c 0 = 0 := zero
      omega
    · intro i pos hi
      have := (parts i hi).2
      have := (parts (L-i) (by omega)).2
      have := reflected i hi
      have h := reflected (i-1) (by omega)
      rw [show i-1+1=i by omega, show L-(i-1)=L-i+1 by omega] at h
      omega

/-- Adding a positive decimal number to its reversal gives a palindrome exactly
when all opposing digit sums are below ten, or all of them are zero or eleven. -/
theorem palindrome_iff {u : Nat} (hu : 0 < u) :
    let ds := Nat.digits 10 u
    let out := Nat.digits 10 (u + Nat.ofDigits 10 ds.reverse)
    let sums := fun i : Nat => ds[i]?.getD 0 + ds.reverse[i]?.getD 0
    out.reverse = out ↔ (∀ i < ds.length, sums i < 10) ∨
      (∀ i < ds.length, sums i = 0 ∨ sums i = 11) := by
  classical
  let carry (s : Nat → Nat) (i : Nat) : Nat :=
    Nat.rec 0 (fun j prev => (s j + prev) / 10) i

  have carry_step (s : Nat → Nat) (i : Nat) :
      carry s (i+1) = (s i + carry s i) / 10 := rfl

  let resultDigit (s : Nat → Nat) (i : Nat) := (s i + carry s i) % 10

  have column (s : Nat → Nat) (i : Nat) :
      resultDigit s i + 10 * carry s (i + 1) = s i + carry s i :=
    Nat.mod_add_div _ _

  have digit_lt (s : Nat → Nat) (i : Nat) : resultDigit s i < 10 :=
    Nat.mod_lt _ (by decide)

  have carry_le {s : Nat → Nat} {L : Nat} (hs : ∀ i < L, s i ≤ 18) :
      ∀ i ≤ L, carry s i ≤ 1 := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le 1
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hs i (by omega)
      rw [carry_step]
      omega

  let cell (ds : List Nat) (i : Nat) := ds[i]?.getD 0

  have cell_in (ds : List Nat) {i : Nat} (hi : i < ds.length) :
      cell ds i = ds[i] := by simp [cell, List.getElem?_eq_getElem hi]

  have mirror_cell (ds : List Nat) {i : Nat} (hi : i < ds.length) :
      cell ds.reverse i = cell ds (ds.length-1-i) := by
    have hr : i < ds.reverse.length := by simpa using hi
    rw [cell_in _ hr, List.getElem_reverse, cell_in ds (by omega)]

  have pal_cells (ds : List Nat) :
      ds.reverse = ds ↔ ∀ i < ds.length, cell ds i = cell ds (ds.length-1-i) := by
    constructor
    · intro pal i hi
      rw [← mirror_cell ds hi, pal]
    · intro pal
      apply List.ext_getElem (by simp)
      intro i hr hi
      rw [← cell_in _ hr, ← cell_in _ hi, mirror_cell _ hi, ← pal i hi]

  let digitWord (f : Nat → Nat) (n : Nat) := (List.range n).map f

  have word_length (f : Nat → Nat) (n : Nat) : (digitWord f n).length = n := by
    simp [digitWord]

  have word_cell (f : Nat → Nat) {i L : Nat} (h : i < L) :
      cell (digitWord f L) i = f i := by
    rw [cell_in _ (by simpa only [word_length] using h)]
    simp [digitWord]

  have rebuild (ds : List Nat) : digitWord (cell ds) ds.length = ds := by
    apply List.ext_getElem (word_length _ _)
    intro i hl hi
    rw [← cell_in _ hl, word_cell _ hi, cell_in _ hi]

  let place (f : Nat → Nat) (n : Nat) : Nat :=
    Nat.rec 0 (fun j value => value + 10 ^ j * f j) n

  have place_step (f : Nat → Nat) (i : Nat) :
      place f (i+1) = place f i + 10 ^ i * f i := rfl

  have word_value (f : Nat → Nat) (n : Nat) :
      Nat.ofDigits 10 (digitWord f n) = place f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have eq : digitWord f (n+1) = digitWord f n ++ [f n] := by
        simp [digitWord, List.range_succ]
      rw [eq, Nat.ofDigits_append, word_length, Nat.ofDigits_singleton, ih, place_step]

  have place_congr {f g : Nat → Nat} (n : Nat) (same : ∀ i < n, f i = g i) :
      place f n = place g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [place_step, ih (fun i hi => same i (by omega)), same n (by omega)]

  have place_add (f g : Nat → Nat) (n : Nat) :
      place (fun i => f i + g i) n = place f n + place g n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [place_step, ih, Nat.mul_add]; omega

  have carry_value (s : Nat → Nat) (L : Nat) :
      place (resultDigit s) L + 10 ^ L * carry s L = place s L := by
    induction L with
    | zero => rfl
    | succ i ih =>
      have eq := congrArg (fun v : Nat => 10 ^ i * v) (column s i)
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ] at eq
      simp only [place_step, Nat.succ_eq_add_one] at eq ih ⊢
      omega

  let output (s : Nat → Nat) (L i : Nat) :=
    if i < L then resultDigit s i else carry s L

  have output_value {s : Nat → Nat} {L : Nat} (hs : ∀ i < L, s i ≤ 18) :
      place (output s L) (L + carry s L) = place s L := by
    have c := carry_le hs L (by omega)
    have e : place (output s L) L = place (resultDigit s) L :=
      place_congr L (fun i hi => by simp [output, hi])
    have v := carry_value s L
    have choices : carry s L = 0 ∨ carry s L = 1 := by omega
    rcases choices with last | one
    · simpa [last, e] using (show place (output s L) L + 10^L * carry s L = place s L from e ▸ v)
    · rw [one, place_step, e]
      simpa [output, one] using v


  let pairSum (ds : List Nat) (i : Nat) : Nat := cell ds i + cell ds.reverse i

  have pair_symm (ds : List Nat) (i : Nat) (hi : i < ds.length) :
      pairSum ds i = pairSum ds (ds.length-1-i) := by
    have hj : ds.length-1-i < ds.length := by omega
    simp only [pairSum, mirror_cell ds hi, mirror_cell ds hj,
      show ds.length-1-(ds.length-1-i) = i by omega, Nat.add_comm]

  have pair_value (ds : List Nat) :
      place (pairSum ds) ds.length = Nat.ofDigits 10 ds + Nat.ofDigits 10 ds.reverse := by
    change place (fun i => cell ds i + cell ds.reverse i) ds.length = _
    rw [place_add]
    have value (l : List Nat) : place (cell l) l.length = Nat.ofDigits 10 l := by
      rw [← word_value, rebuild]
    rw [value ds]
    simpa only [List.length_reverse] using congrArg (fun v => Nat.ofDigits 10 ds + v) (value ds.reverse)

  have digits_word (f : Nat → Nat) {n : Nat} (hn : 0 < n)
      (small : ∀ i < n, f i < 10) (top : 0 < f (n-1)) :
      Nat.digits 10 (Nat.ofDigits 10 (digitWord f n)) = digitWord f n := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hd
      have h : i < n := by simpa only [word_length] using hi
      rw [← eq, ← cell_in _ hi, word_cell _ h]
      exact small i h
    · intro h
      rw [List.getLast_eq_getElem, ← cell_in, word_length, word_cell _ (by omega)]
      omega

  have decimal_width {u : Nat} (hu : 0 < u) : 0 < (Nat.digits 10 u).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))

  have decimal_bound (u : Nat) :
      ∀ i < (Nat.digits 10 u).length, pairSum (Nat.digits 10 u) i ≤ 18 := by
    intro i hi
    let ds := Nat.digits 10 u
    change i < ds.length at hi
    have hj : ds.length-1-i < ds.length := by omega
    have small (k : Nat) (hk : k < ds.length) : cell ds k < 10 := by
      rw [cell_in _ hk]
      exact Nat.digits_lt_base (by decide) (List.getElem_mem hk)
    change cell ds i + cell ds.reverse i ≤ 18
    rw [mirror_cell ds hi]
    have := small i hi
    have := small _ hj
    omega

  have decimal_top {u : Nat} (hu : 0 < u) :
      0 < pairSum (Nat.digits 10 u) ((Nat.digits 10 u).length-1) := by
    let ds := Nat.digits 10 u
    have h : 0 < ds.length := decimal_width hu
    have nz := Nat.getLast_digit_ne_zero 10 (show u ≠ 0 by omega)
    change ds.getLast _ ≠ 0 at nz
    rw [List.getLast_eq_getElem, ← cell_in] at nz
    change 0 < cell ds (ds.length-1) + cell ds.reverse (ds.length-1)
    omega

  have decimal_addition {u : Nat} (hu : 0 < u) :
      let ds := Nat.digits 10 u
      let L := ds.length
      let s := pairSum ds
      Nat.digits 10 (u + Nat.ofDigits 10 ds.reverse) =
        digitWord (output s L) (L + carry s L) := by
    let ds := Nat.digits 10 u
    let L := ds.length
    let s := pairSum ds
    change Nat.digits 10 (u + Nat.ofDigits 10 ds.reverse) = digitWord (output s L) (L + carry s L)
    have hL : 0 < L := decimal_width hu
    have hs : ∀ i < L, s i ≤ 18 := decimal_bound u
    have positive : 0 < s (L-1) := decimal_top hu
    have bounded := carry_le hs L (by omega)
    have value : Nat.ofDigits 10 (digitWord (output s L) (L + carry s L)) =
        u + Nat.ofDigits 10 ds.reverse := by
      rw [word_value, output_value hs, pair_value, Nat.ofDigits_digits]
    rw [← value]
    apply digits_word _ (by omega)
    · intro i hi
      by_cases h : i < L
      · simpa [output, h] using digit_lt s i
      · simp only [output, if_neg h]; omega
    · have choices : carry s L = 0 ∨ carry s L = 1 := by omega
      rcases choices with last | one
      · have col := column s (L-1)
        rw [show L-1+1=L by omega, last] at col
        simp only [last, Nat.add_zero, output, if_pos (show L-1 < L by omega)]
        omega
      · simp [one, output]

  have word_pal (f : Nat → Nat) (n : Nat) :
      (digitWord f n).reverse = digitWord f n ↔ ∀ i < n, f i = f (n-1-i) := by
    rw [pal_cells, word_length]
    constructor <;> intro h i hi
    · simpa only [word_cell f hi, word_cell f (show n-1-i < n by omega)] using h i hi
    · simpa only [word_cell f hi, word_cell f (show n-1-i < n by omega)] using h i hi

  have output_short {s : Nat → Nat} {L : Nat} (last : carry s L = 0) :
      ((digitWord (output s L) (L + carry s L)).reverse = digitWord (output s L) (L + carry s L)) ↔
        ∀ i < L, resultDigit s i = resultDigit s (L-1-i) := by
    rw [word_pal, last, Nat.add_zero]
    constructor <;> intro h i hi <;>
      simpa only [output, if_pos hi, if_pos (show L-1-i < L by omega)] using h i hi

  have output_long {s : Nat → Nat} {L : Nat} (hL : 0 < L) (last : carry s L = 1) :
      ((digitWord (output s L) (L + carry s L)).reverse = digitWord (output s L) (L + carry s L)) ↔
        resultDigit s 0 = 1 ∧ ∀ i, 0 < i → i < L → resultDigit s i = resultDigit s (L-i) := by
    rw [word_pal, last, Nat.add_sub_cancel]
    constructor
    · intro h
      constructor
      · simpa only [Nat.sub_zero, output, if_pos hL, Nat.lt_irrefl, if_false, last] using h 0 (by omega)
      · intro i pos hi
        simpa only [output, if_pos hi, if_pos (show L-i < L by omega)] using h i (by omega)
    · rintro ⟨units, middle⟩ i hi
      rcases Nat.eq_zero_or_pos i with z | pos
      · subst i
        simp only [Nat.sub_zero, output, if_pos hL, Nat.lt_irrefl, if_false, last, units]
      · by_cases equal : i = L
        · subst i
          simp only [Nat.sub_self, output, Nat.lt_irrefl, if_false, if_pos hL, last, units]
        · have inside : i < L := by omega
          simpa only [output, if_pos inside, if_pos (show L-i < L by omega)] using middle i pos inside

  let ds := Nat.digits 10 u
  let L := ds.length
  let s := pairSum ds
  change (Nat.digits 10 (u + Nat.ofDigits 10 ds.reverse)).reverse = _ ↔
    (∀ i < L, s i < 10) ∨ (∀ i < L, s i = 0 ∨ s i = 11)
  have hL : 0 < L := decimal_width hu
  have hs : ∀ i < L, s i ≤ 18 := decimal_bound u
  have symm : ∀ i < L, s i = s (L-1-i) := pair_symm ds
  rw [decimal_addition hu]
  have bound := carry_le hs L (by omega)
  have zero : carry s 0 = 0 := rfl
  have short := short_palindrome_iff symm zero (carry_le hs) (digit_lt s) (column s)
  have long := long_palindrome_iff hL symm zero (carry_le hs) (digit_lt s) (column s)
  constructor
  · intro h
    have choices : carry s L = 0 ∨ carry s L = 1 := by omega
    rcases choices with z | one
    · exact Or.inl ((short z).mp ((output_short z).mp h))
    · exact Or.inr ((long one).mp ((output_long hL one).mp h))
  · rintro (small | good)
    · have zero (i : Nat) (hi : i ≤ L) : carry s i = 0 := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [carry_step, ih (by omega), Nat.add_zero, Nat.div_eq_of_lt (small i (by omega))]
      have z := zero L (by omega)
      exact (output_short z).mpr ((short z).mpr small)
    · have top : 0 < s (L-1) := decimal_top hu
      have top11 : s (L-1) = 11 := by
        rcases good (L-1) (by omega) with h | h <;> omega
      have col := column s (L-1)
      rw [show L-1+1=L by omega, top11] at col
      have := digit_lt s (L-1)
      have one : carry s L = 1 := by omega
      exact (output_long hL one).mpr ((long one).mpr good)


private theorem orbit_step_nonpal (h₁ : H1) (h₂ : H2) (j : Nat) :
    ¬ IsPal (step (step^[j] 8877)) := by
  intro pal
  have alt := (palindrome_iff (u := (step^[j] 8877) + 1) (by omega)).mp pal
  rcases alt with small | good
  · obtain ⟨i,hi,big⟩ := h₁ j
    exact (Nat.not_lt_of_ge big) (small i hi)
  · obtain ⟨i,hi,hn,hm⟩ := h₂ j
    exact (good i hi).elim hn hm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 16000000 in
/-- All 3978 ordinary starts reach a palindrome within 23 steps. Each of the
six exceptional starts instead has the same first value, which is nonpalindromic. -/
private theorem finite_orbits :
    (∀ n : Nat, n ≤ 3983 → ¬ (n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) →
      ∃ m, 1 ≤ m ∧ m ≤ 23 ∧ IsPal (step^[m] n)) ∧
    (∀ n : Nat, (n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) → step n = 8877) ∧ ¬ IsPal 8877 := by
  let exceptional (n : Nat) : Prop :=
    n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983

  letI de : DecidablePred exceptional := fun n => by dsimp [exceptional]; infer_instance


  let decimal (k n : Nat) : List Nat :=
    Nat.rec (motive := fun _ => Nat → List Nat) (Nat.digits 10)
      (fun _ previous n => if n = 0 then [] else n % 10 :: previous (n/10)) k n

  have decimal_step (k n : Nat) :
      decimal (k+1) n = if n = 0 then [] else n % 10 :: decimal k (n/10) := rfl

  have decimal_eq (k n : Nat) : decimal k n = Nat.digits 10 n := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      by_cases h : n = 0
      · subst n; simp only [decimal_step, if_true, Nat.digits_zero]
      · rw [decimal_step, if_neg h, ih, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]

  let jump (n : Nat) : Nat :=
    (n+1) + Nat.ofDigits 10 (decimal 24 (n+1)).reverse

  have jump_eq (n : Nat) : jump n = step n := by
    simp only [jump, step, rev, decimal_eq]

  let palCheck (n : Nat) : Bool :=
    let ds := decimal 24 n
    ds.reverse == ds

  have palCheck_spec (n : Nat) : palCheck n = true ↔ IsPal n := by
    simp only [palCheck, decimal_eq, beq_iff_eq, IsPal]

  -- Each row starts at a possible first value and ends at a palindrome.
  -- Grouping by the first value modulo 64 keeps the lookup small.
  let paths : Array (List (List Nat)) := #[
    [[2112], [4224], [6336], [8448], [10560, 27062, 63135, 126272, 498894], [12672, 50294, 109500, 215402, 519915]],
    [[1089, 1991], [1473, 6215, 12342, 46664], [1857, 10439, 14841]],
    [[2], [66], [322, 646], [706, 1414, 6556], [1090, 2992], [1474, 7216, 14344, 68686], [1858, 11440, 25852], [2882], [4994], [7106, 14124, 66266], [9218, 18348, 112730, 249942], [11330, 24642], [13442, 47874]],
    [[323], [707], [11011]],
    [[4], [132, 464], [1796, 9768, 19448, 113940, 263252, 615615, 1232132, 4544454], [3652, 7216, 14344, 68686], [5764, 11440, 25852], [7876, 15664, 72316, 143644, 689986], [9988, 19888, 118780, 306592, 702196, 1493404, 6537346, 13974703, 54722635, 118345381, 401889193, 893877298, 1886655697, 10852222579, 19374448381, 47758895773, 95518781548, 190037563108, 1091403293200, 2115326335102, 5130662570215, 11251415230531, 34754666645743]],
    [[261, 524, 1050, 2552], [645, 1292, 5214, 10340, 24642], [1029, 1331], [1221], [1413, 5555], [1797, 10769, 18471, 45953, 91908, 182828, 1111110, 2222222], [3333], [5445], [7557], [9669], [11781, 40493, 89898]],
    [[6], [198, 1190, 3102, 6116], [262], [646], [1030, 2332], [1414, 6556]],
    [[1991], [4103, 8118], [6215, 12342, 46664], [8327, 16566, 93128, 185268, 1147850, 2735262, 6360635, 12721272, 49933994], [10439, 14841], [12551, 38073, 85157, 170316, 883388]],
    [[8], [584, 1170, 2882], [968, 1938, 11330, 24642], [1352, 4884], [1736, 9108, 18128, 110310, 223322], [8008], [10120, 22222], [12232, 45454]],
    [[201, 404], [585], [969], [1353, 5885], [1737, 10109, 11211], [2761, 5434, 10780, 29482, 67975, 135952, 495484, 1080079, 1880881], [4873, 9658, 19228, 111520, 236632], [6985, 13882, 52714, 104440, 248842]],
    [[10, 22], [202], [2442], [4554], [6666], [8778], [10890, 30692, 70296, 149504, 655446, 1400003, 5400045], [13002, 43034]],
    [[11], [1291, 4213, 8338], [1675, 8437, 16786, 95548, 190108, 1091200, 2113102, 5126215]],
    [[12, 44], [524, 1050, 2552], [908, 1818, 11000, 21012], [1292, 5214, 10340, 24642], [1676, 9438, 18788, 117570, 293282, 675675, 1352252, 4874784], [3212, 6336], [5324, 10560, 27062, 63135, 126272, 498894], [7436, 14784, 73526, 146064, 706706, 1414314, 6548456], [9548, 19008, 109100, 211002, 511115], [11660, 28272, 65555, 131112, 442244], [13772, 51504, 102020, 222222]],
    [[77], [141], [525], [909], [5005], [7117], [9229], [11341, 35653]],
    [[14, 66], [1998, 11990, 31902, 62816, 134643, 581075, 1251261, 3872783], [3982, 7876, 15664, 72316, 143644, 689986]],
    [[143, 585], [463, 928, 1858, 11440, 25852], [847, 1696, 9658, 19228, 111520, 236632], [1231, 3553], [1551], [1615, 7777], [3663], [5775], [7887], [9999], [12111, 33233]],
    [[16, 88], [464], [848], [1232, 4554], [1616, 8778]],
    [[2321, 4554], [4433, 8778], [6545, 13002, 43034], [8657, 17226, 89498], [10769, 18471, 45953, 91908, 182828, 1111110, 2222222], [12881, 41703, 82418, 173847, 1022219, 1244421]],
    [[18, 110, 222], [786, 1574, 7326, 14564, 71106, 141224, 663366], [1170, 2882], [1554, 7106, 14124, 66266], [1938, 11330, 24642], [2002], [4114], [6226], [8338], [10450, 25852], [12562, 49084, 107179, 188881]],
    [[403, 808], [787], [1171, 3883], [1555, 8107, 16126, 88288]],
    [[404], [2772], [4884], [6996], [9108, 18128, 110310, 223322], [11220, 23432], [13332, 46664]],
    [[1493, 6435, 12782, 51504, 102020, 222222], [1877, 10659, 17261, 43533, 87068, 183147, 1024529, 1378731]],
    [[22], [342, 686], [726, 1454, 6996], [1110, 2222], [1494, 7436, 14784, 73526, 146064, 706706, 1414314, 6548456], [1878, 11660, 28272, 65555, 131112, 442244], [3542, 6996], [5654, 11220, 23432], [7766, 15444, 69896], [9878, 19668, 116360, 279972], [11990, 31902, 62816, 134643, 581075, 1251261, 3872783]],
    [[343], [727], [1111], [3223], [5335], [7447], [9559], [11671, 39283, 87577, 175156, 926728, 1854358, 11388940, 26377252, 61654615, 123300232, 455303554]],
    [[88]],
    [[281, 564, 1130, 2442], [665, 1332, 4664], [1049, 1551], [1433, 5775], [1817, 9999], [1881], [3993], [6105, 12122, 44244], [8217, 16346, 90708, 181418, 1095600, 2161502, 5213115, 11326241, 35588553], [10329, 13631], [12441, 36863]],
    [[154, 706, 1414, 6556], [282], [666], [1050, 2552], [1434, 6776], [1818, 11000, 21012], [10010, 21012], [12122, 44244]],
    [[2651, 5214, 10340, 24642], [4763, 9438, 18788, 117570, 293282, 675675, 1352252, 4874784], [6875, 13662, 50294, 109500, 215402, 519915], [8987, 17886, 96758, 192528, 1117820, 2404932, 5798975]],
    [[988, 1978, 11770, 29482, 67975, 135952, 495484, 1080079, 1880881], [1372, 5104, 10120, 22222], [1756, 9328, 18568, 115150, 266662], [2332], [4444], [6556], [8668], [10780, 29482, 67975, 135952, 495484, 1080079, 1880881], [12892, 52714, 104440, 248842]],
    [[221, 444], [605, 1212, 4334], [989], [1373, 6105, 12122, 44244], [1757, 10329, 13631]],
    [[222], [606], [3102, 6116], [5214, 10340, 24642], [7326, 14564, 71106, 141224, 663366], [9438, 18788, 117570, 293282, 675675, 1352252, 4874784], [11550, 27062, 63135, 126272, 498894], [13662, 50294, 109500, 215402, 519915]],
    [[1695, 8657, 17226, 89498], [7007], [9119], [11231, 34443]],
    [[544, 1090, 2992], [928, 1858, 11440, 25852], [1312, 4444], [1696, 9658, 19228, 111520, 236632], [3872, 7656, 15224, 67476], [5984, 11880, 30692, 70296, 149504, 655446, 1400003, 5400045]],
    [[33], [161], [545], [929], [1313, 5445], [1441], [3553], [5665], [7777], [9889], [12001, 32023]],
    [],
    [[99], [483, 968, 1938, 11330, 24642], [867, 1736, 9108, 18128, 110310, 223322], [1251, 3773], [1635, 7997], [2211, 4334], [4323, 8558], [6435, 12782, 51504, 102020, 222222], [8547, 17006, 87078], [10659, 17261, 43533, 87068, 183147, 1024529, 1378731], [12771, 40493, 89898]],
    [[484], [868], [1252, 4774], [1636, 8998], [4004], [6116], [8228], [10340, 24642], [12452, 47874]],
    [[101], [165, 827, 1656, 9218, 18348, 112730, 249942], [2981, 5874, 11660, 28272, 65555, 131112, 442244]],
    [[1190, 3102, 6116], [1574, 7326, 14564, 71106, 141224, 663366], [1958, 11550, 27062, 63135, 126272, 498894], [2662], [4774], [6886], [8998], [11110, 22222], [13222, 45454]],
    [[423, 848], [807, 1616, 8778], [1191, 4103, 8118], [1575, 8327, 16566, 93128, 185268, 1147850, 2735262, 6360635, 12721272, 49933994]],
    [[424], [808], [3432, 6776], [5544, 11000, 21012], [7656, 15224, 67476], [9768, 19448, 113940, 263252, 615615, 1232132, 4544454], [11880, 30692, 70296, 149504, 655446, 1400003, 5400045]],
    [[1001], [1897, 10879, 19681, 48373, 95758, 191518, 1106710, 2282722, 5555545, 12011101, 32122123], [3113], [5225], [7337], [9449], [11561, 38073, 85157, 170316, 883388]],
    [[362, 726, 1454, 6996], [746, 1494, 7436, 14784, 73526, 146064, 706706, 1414314, 6548456], [1130, 2442], [1514, 6666], [1898, 11880, 30692, 70296, 149504, 655446, 1400003, 5400045]],
    [[363], [747], [1131, 3443], [1515, 7667], [1771], [3883], [5995], [8107, 16126, 88288], [10219, 12421], [12331, 35653]],
    [[44], [12012, 43034]],
    [[685, 1372, 5104, 10120, 22222], [1069, 1771], [1453, 5995], [1837, 10219, 12421], [2541, 4994], [4653, 9218, 18348, 112730, 249942], [6765, 13442, 47874], [10989, 20891, 50694, 110300, 213312]],
    [[110, 222], [302, 606], [686], [1070, 2772], [1454, 6996], [1838, 11220, 23432], [2222], [4334], [6446], [8558], [10670, 28272, 65555, 131112, 442244], [12782, 51504, 102020, 222222]],
    [[303]],
    [[176, 948, 1898, 11880, 30692, 70296, 149504, 655446, 1400003, 5400045], [1392, 5324, 10560, 27062, 63135, 126272, 498894], [1776, 9548, 19008, 109100, 211002, 511115], [2992], [5104, 10120, 22222], [7216, 14344, 68686], [9328, 18568, 115150, 266662], [11440, 25852], [13552, 49084, 107179, 188881]],
    [[241, 484], [625, 1252, 4774], [1009, 1111], [1393, 6325, 12562, 49084, 107179, 188881], [1777, 10549, 16051, 41113, 82228], [9009], [11121, 33233]],
    [[242], [626], [1010, 2112], [3762, 7436, 14784, 73526, 146064, 706706, 1414314, 6548456], [5874, 11660, 28272, 65555, 131112, 442244], [7986, 15884, 74736, 148484, 733326, 1456664, 7123206, 14146424, 66610566, 143112233, 575323575]],
    [[1331], [3443], [5555], [7667], [9779], [11891, 41703, 82418, 173847, 1022219, 1244421]],
    [[564, 1130, 2442], [948, 1898, 11880, 30692, 70296, 149504, 655446, 1400003, 5400045], [1332, 4664], [1716, 8888]],
    [[181], [565], [949], [1333, 5665], [1717, 9889], [2101, 4114], [4213, 8338], [6325, 12562, 49084, 107179, 188881], [8437, 16786, 95548, 190108, 1091200, 2113102, 5126215], [10549, 16051, 41113, 82228], [12661, 39283, 87577, 175156, 926728, 1854358, 11388940, 26377252, 61654615, 123300232, 455303554]],
    [[6006], [8118], [10230, 23432], [12342, 46664]],
    [[55], [887, 1776, 9548, 19008, 109100, 211002, 511115], [1271, 3993], [1655, 8217, 16346, 90708, 181418, 1095600, 2161502, 5213115, 11326241, 35588553], [2871, 5654, 11220, 23432], [4983, 9878, 19668, 116360, 279972]],
    [[504, 1010, 2112], [888], [1272, 4994], [1656, 9218, 18348, 112730, 249942], [2552], [4664], [6776], [8888], [11000, 21012], [13112, 44244]],
    [[121], [505]],
    [[1594, 7546, 15004, 65056], [1978, 11770, 29482, 67975, 135952, 495484, 1080079, 1880881], [3322, 6556], [5434, 10780, 29482, 67975, 135952, 495484, 1080079, 1880881], [7546, 15004, 65056], [9658, 19228, 111520, 236632], [11770, 29482, 67975, 135952, 495484, 1080079, 1880881], [13882, 52714, 104440, 248842]],
    [[187, 1069, 1771], [443, 888], [827, 1656, 9218, 18348, 112730, 249942], [1211, 3333], [1595, 8547, 17006, 87078], [3003], [5115], [7227], [9339], [11451, 36863]],
    [[444], [828], [1212, 4334]],
    [[1661], [3773], [5885], [7997], [10109, 11211], [12221]],
    [[382, 766, 1534, 6886], [766, 1534, 6886], [1150, 2662], [1534, 6886], [1918, 11110, 22222]],
    [[383], [767], [1151, 3663], [1535, 7887], [2431, 4774], [4543, 8998], [6655, 13222, 45454], [8767, 17446, 91918, 183838, 1122220, 2344432], [10879, 19681, 48373, 95758, 191518, 1106710, 2282722, 5555545, 12011101, 32122123], [12991, 42913, 84838, 178687, 1065559, 1721161, 4332433, 8674768]]]

  let chain (xs : List Nat) (x : Nat) : Bool :=
    xs.foldr (fun next rest current => (jump current == next) && rest next) palCheck x

  have chain_sound (xs : List Nat) (x : Nat) (ok : chain xs x = true) :
      IsPal (step^[xs.length] x) := by
    induction xs generalizing x with
    | nil => exact (palCheck_spec x).mp ok
    | cons next rest ih =>
      change ((jump x == next) && chain rest next) = true at ok
      obtain ⟨edge, tail⟩ := Bool.and_eq_true_iff.mp ok
      have hop : step x = next := (jump_eq x).symm.trans (eq_of_beq edge)
      simpa only [List.length_cons, Function.iterate_succ_apply, hop] using ih next tail

  let valid (y : Nat) (p : List Nat) := match p with
    | [] => false
    | v :: vs => (v == y) && (decide (vs.length + 1 ≤ 23) && chain vs v)

  let covered (n : Nat) : Bool :=
    let y := jump n
    (paths[y % 64]?.getD []).any (valid y)

  have covered_sound (n : Nat) (ok : covered n = true) :
      ∃ m, 1 ≤ m ∧ m ≤ 23 ∧ IsPal (step^[m] n) := by
    obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ok
    cases p with
    | nil => exact Bool.noConfusion hp
    | cons v vs =>
      change ((v == jump n) && (decide (vs.length + 1 ≤ 23) && chain vs v)) = true at hp
      obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp hp
      obtain ⟨size, yes⟩ := Bool.and_eq_true_iff.mp tail
      have hv : step n = v := (jump_eq n).symm.trans (eq_of_beq first).symm
      exact ⟨vs.length + 1, by omega, of_decide_eq_true size, by
        simpa only [Function.iterate_succ_apply, hv] using chain_sound vs v yes⟩

  let block (f : Nat → Bool) (h start : Nat) : Bool :=
    Nat.rec (motive := fun _ => Nat → Bool) f
      (fun j child a => child a && child (a + 2^j)) h start

  have block_sound {f : Nat → Bool} {h start i : Nat}
      (ok : block f h start = true) (lo : start ≤ i) (hi : i < start + 2^h) : f i = true := by
    induction h generalizing start with
    | zero =>
      simp only [Nat.pow_zero] at hi
      have eq : i = start := by omega
      subst i
      exact ok
    | succ h ih =>
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Nat.pow_succ] at hi
      by_cases mid : i < start + 2^h
      · exact ih left lo mid
      · exact ih right (by omega) (by omega)

  let trial (n : Nat) := decide (3983 < n ∨ exceptional n) || covered n

  have checked_starts : block trial 12 0 = true := by decide +kernel


  have finite_reaches {n : Nat} (hn : n ≤ 3983) (ordinary : ¬ exceptional n) :
      ∃ m, 1 ≤ m ∧ m ≤ 23 ∧ IsPal (step^[m] n) := by
    have ok := block_sound (f := trial) (h := 12) (start := 0) (i := n) checked_starts (Nat.zero_le n) (by change n < 4096; omega)
    have clear : ¬ (3983 < n ∨ exceptional n) := fun h => h.elim (by omega) ordinary
    change (decide (3983 < n ∨ exceptional n) || covered n) = true at ok
    simp only [clear, decide_false, Bool.false_or] at ok
    exact covered_sound n ok

  have meets {n : Nat} (h : exceptional n) : step n = 8877 := by
    rw [← jump_eq]
    rcases h with h | h | h | h | h | h <;> subst n <;> decide +kernel

  have shared_nonpal : ¬ IsPal 8877 := by
    have h : palCheck 8877 = false := by decide +kernel
    intro pal
    have yes := (palCheck_spec _).mpr pal
    simp [h] at yes
  exact ⟨fun _ => finite_reaches, fun _ => meets, shared_nonpal⟩

private theorem zero_iff (n : Nat) :
    a n = 0 ↔ ¬ ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) := by
  classical
  unfold a
  split
  next h =>
    have pos : 1 ≤ Nat.find h := (Nat.find_spec h).1
    exact ⟨fun eq => by omega, fun hn => (hn h).elim⟩
  next h => exact ⟨fun _ => h, fun _ => rfl⟩

/-- Even the claim about 1895 alone forces both digit conditions on the shared orbit. -/
theorem necessary (h : a 1895 = 0) : H1 ∧ H2 := by
  have misses := (zero_iff 1895).mp h
  have first := finite_orbits.2.1 1895 (Or.inl rfl)
  have noNext (j : Nat) : ¬ IsPal (step (step^[j] 8877)) := by
    intro pal
    apply misses
    refine ⟨(j+1)+1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, first, Function.iterate_succ_apply']
    exact pal
  have obstacles (j : Nat) :
      let ds := Nat.digits 10 ((step^[j] 8877) + 1)
      let s := fun i : Nat => ds[i]?.getD 0 + ds.reverse[i]?.getD 0
      (∃ i < ds.length, 10 ≤ s i) ∧ (∃ i < ds.length, s i ≠ 0 ∧ s i ≠ 11) := by
    let u := (step^[j] 8877) + 1
    let ds := Nat.digits 10 u
    let s := fun i : Nat => ds[i]?.getD 0 + ds.reverse[i]?.getD 0
    have bad : ¬ ((∀ i < ds.length, s i < 10) ∨
        (∀ i < ds.length, s i = 0 ∨ s i = 11)) :=
      fun alt => noNext j ((palindrome_iff (u := u) (by dsimp [u]; omega)).mpr alt)
    change (∃ i < ds.length, 10 ≤ s i) ∧ (∃ i < ds.length, s i ≠ 0 ∧ s i ≠ 11)
    constructor
    · apply Classical.byContradiction
      intro none
      apply bad
      left
      intro i hi
      have small : ¬ 10 ≤ s i := fun big => none ⟨i,hi,big⟩
      omega
    · apply Classical.byContradiction
      intro none
      apply bad
      right
      intro i hi
      by_cases zero : s i = 0
      · exact Or.inl zero
      · right
        exact Classical.byContradiction fun other => none ⟨i,hi,zero,other⟩
  exact ⟨fun j => (obstacles j).1, fun j => (obstacles j).2⟩


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225538.main := by
  intro h₁ h₂ n hn
  obtain ⟨finite_reaches, meets, shared_nonpal⟩ := finite_orbits
  rw [zero_iff]
  constructor
  · intro none
    by_cases h : n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983
    · exact h
    · obtain ⟨m,hm,_,pal⟩ := finite_reaches n hn h
      exact (none ⟨m,hm,pal⟩).elim
  · intro h
    rintro ⟨m,hm,pal⟩
    cases m with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, meets n h] at pal
      cases k with
      | zero => exact shared_nonpal pal
      | succ j =>
        rw [Function.iterate_succ_apply'] at pal
        exact orbit_step_nonpal h₁ h₂ j pal


end OMA.R_oeis_a225538_R2
