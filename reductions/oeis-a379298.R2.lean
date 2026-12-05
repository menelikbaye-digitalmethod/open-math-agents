import OMAStatements.S_oeis_a379298
import Mathlib

/-!
# High digit sums of even-length squares

An explicit family of squares removes all but the small decimal complements
from the comparison in A379298. At each root length we also compare a short
square with the square of its reflection about half a power of ten.

Write `s` for the decimal digit sum. With `T = 10^m`, the two families have
roots `6*T^2 - (5*T+1)/3` and `60*T^2 - (5*T+1)/3`. Extending the runs
in each root by one digit inserts two nines, a seven, and an eight into its
square. Thus the digit sum increases by 33. The small initial cases have
individual witnesses.

If a short square beats the benchmark, its complement in a string of
`2*n-1` nines has small digit sum. The proof also rules out complements of
digit sum below five at every width of at least three. The last three digits
and reduction modulo nine leave only the complement 110. The resulting
equation `x^2 + 111 = 10^l` fails modulo 41 or 271.

The theorem `verified_widths` settles the full comparison through 11 root
digits. To check the additional widths, split a short square's complement
in nines into a prefix and a suffix. If the total digit sum is small, one
part has a small digit sum. A pruned decimal tree covers all candidate
suffix roots. For each sparse prefix, verified square-root brackets leave
at most five consecutive roots to check.

A second construction proves a sharp leading term for all widths. In base
`B = 10^m`, use a root with endpoint coefficients `A = 10^a` and all
interior coefficients equal to minus one. In the decimal complement of
its square, only the bottom and middle base-B coefficients can occupy a
full block. Padding the root fills the gaps between widths. The resulting
theorem `maximum_digit_average` proves that the maximum digit average of
an L-digit square tends to nine. The theorem `consecutive_gap_sublinear`
bounds the difference in the comparison from A379298 to sublinear order.
The quantitative lemma `square_root_error` gives a long square with
`(18*n - s)^2 ≤ 8100*n*a` whenever `a ≥ 1` and `16*a ≤ n < 10^a`.

A root ending in zero reduces to the preceding width. The two
remaining cases distinguish roots coprime to ten from roots with a nonzero
last digit divisible by two or five.
-/

namespace OMA.R_oeis_a379298_R2

open OMA.S_oeis_a379298 Finset

/-- Residual short squares whose roots are units modulo ten. -/
def H1 : Prop := ∀ j k : ℕ, 11 ≤ j → k.Coprime 10 →
    10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * j + 1) →
    5 ≤ digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) →
    digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) < 3 * (j / 2) + (if j % 2 = 0 then 2 else 11) →
    (∀ d a : ℕ, 2 ≤ d → 0 < a → d ≤ 10^a → a+d*(2*a+1) ≤ j+1 →
      digitSum (10^(2*j+1)-1-k^2) + 9 < 18*d*(a+2) + 18*((j+1)/d)) →
    digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2) →
    ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)

/-- Residual short squares whose roots end in 2, 4, 5, 6, or 8. -/
def H2 : Prop := ∀ j k : ℕ, 11 ≤ j → ¬ k.Coprime 10 → ¬ 10 ∣ k →
    10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * j + 1) →
    5 ≤ digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) →
    digitSum (10 ^ (2 * j + 1) - 1 - k ^ 2) < 3 * (j / 2) + (if j % 2 = 0 then 2 else 11) →
    (∀ d a : ℕ, 2 ≤ d → 0 < a → d ≤ 10^a → a+d*(2*a+1) ≤ j+1 →
      digitSum (10^(2*j+1)-1-k^2) + 9 < 18*d*(a+2) + 18*((j+1)/d)) →
    digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2) →
    ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)

lemma repeat_value (t d : ℕ) :
    Nat.ofDigits 10 (List.replicate t d) = d * Nat.ofDigits 10 (List.replicate t 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, ih]
    ring

lemma power_from_ones (t : ℕ) :
    10 ^ t = 9 * Nat.ofDigits 10 (List.replicate t 1) + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, List.replicate_succ, Nat.ofDigits_cons]
    ring

lemma odd_benchmark (m : ℕ) : ∃ y : ℕ,
    (Nat.digits 10 (y ^ 2)).length = 2 * (2 * m + 1) ∧ digitSum (y ^ 2) = 33 * m + 7 := by
  rcases m with _ | m
  · exact ⟨4, by decide, by decide⟩
  rcases m with _ | t
  · exact ⟨583, by decide, by decide⟩
  let root : List ℕ := [3, 3] ++ List.replicate t 3 ++ [8, 9] ++ List.replicate t 9 ++ [5]
  let square : List ℕ :=
    [9, 8] ++ List.replicate t 8 ++ [8, 7] ++ List.replicate t 7 ++
    [8, 9] ++ List.replicate t 9 ++ [9, 7] ++ List.replicate t 9 ++ [5, 3]
  have hsq : Nat.ofDigits 10 root ^ 2 = Nat.ofDigits 10 square := by
    simp only [root, square, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil,
      List.length_append, List.length_cons, List.length_nil, List.length_replicate, pow_add,
      pow_succ, pow_zero,
      repeat_value t 3, repeat_value t 7, repeat_value t 8, repeat_value t 9,
      power_from_ones t]
    ring
  have hd : Nat.digits 10 (Nat.ofDigits 10 square) = square := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      simp [square, List.mem_replicate] at hd
      omega
    · intro h
      simp [square]
  refine ⟨Nat.ofDigits 10 root, ?_, ?_⟩
  · rw [hsq, hd]
    simp [square]
    omega
  · rw [digitSum, hsq, hd]
    simp [square, List.sum_replicate]
    omega

lemma even_benchmark (m : ℕ) : ∃ y : ℕ,
    (Nat.digits 10 (y ^ 2)).length = 2 * (2 * m + 2) ∧ digitSum (y ^ 2) = 33 * m + 16 := by
  rcases m with _ | m
  · exact ⟨41, by decide, by decide⟩
  rcases m with _ | m
  · exact ⟨5983, by decide, by decide⟩
  rcases m with _ | t
  · exact ⟨599833, by decide, by decide⟩
  let root : List ℕ :=
    [3, 3, 3] ++ List.replicate t 3 ++ [8, 9, 9, 9] ++ List.replicate t 9 ++ [5]
  let square : List ℕ :=
    [9, 8, 8] ++ List.replicate t 8 ++ [8, 7, 7] ++ List.replicate t 7 ++
    [2, 6, 9] ++ List.replicate t 9 ++ [9, 9, 7] ++ List.replicate t 9 ++ [9, 9, 5, 3]
  have hsq : Nat.ofDigits 10 root ^ 2 = Nat.ofDigits 10 square := by
    simp only [root, square, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil,
      List.length_append, List.length_cons, List.length_nil, List.length_replicate, pow_add,
      pow_succ, pow_zero,
      repeat_value t 3, repeat_value t 7, repeat_value t 8, repeat_value t 9,
      power_from_ones t]
    ring
  have hd : Nat.digits 10 (Nat.ofDigits 10 square) = square := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      simp [square, List.mem_replicate] at hd
      omega
    · intro h
      simp [square]
  refine ⟨Nat.ofDigits 10 root, ?_, ?_⟩
  · rw [hsq, hd]
    simp [square]
    omega
  · rw [digitSum, hsq, hd]
    simp [square, List.sum_replicate]
    omega

lemma digit_step (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  by_cases h : x = 0
  · simp [h, digitSum]
  · change (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

/-- Subtracting from a full string of nines complements each digit, including leading zeros. -/
lemma complement_sum (l x : ℕ) (hx : x < 10 ^ l) :
    digitSum (10 ^ l - 1 - x) + digitSum x = 9 * l := by
  induction l generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, digitSum]
  | succ l ih =>
    rw [pow_succ] at hx ⊢
    have hq : x / 10 < 10 ^ l := by omega
    have h := ih (x / 10) hq
    have hr := Nat.mod_lt x (by decide : 0 < 10)
    have hsplit : 10 ^ l * 10 - 1 - x = 10 * (10 ^ l - 1 - x / 10) + (9 - x % 10) := by omega
    rw [digit_step (10 ^ l * 10 - 1 - x), digit_step x, hsplit]
    have hm : (10 * (10 ^ l - 1 - x / 10) + (9 - x % 10)) % 10 = 9 - x % 10 := by omega
    have hd : (10 * (10 ^ l - 1 - x / 10) + (9 - x % 10)) / 10 = 10 ^ l - 1 - x / 10 := by omega
    rw [hm, hd]
    omega

lemma digit_sum_zero (w : ℕ) (h : digitSum w = 0) : w = 0 := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_contra hn
    have eq := digit_step w
    have hq : w / 10 = 0 := ih (w / 10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
    omega

set_option maxRecDepth 4096 in
/-- No power of ten is 111 more than a square. The two moduli have period five. -/
lemma not_power_gap (l x : ℕ) : x ^ 2 + 111 ≠ 10 ^ l := by
  intro h
  have period (p : ℕ) (hp : 10 ^ 5 ≡ 1 [MOD p]) : 10 ^ l ≡ 10 ^ (l % 5) [MOD p] := by
    calc
      10 ^ l = 10 ^ (l % 5) * (10 ^ 5) ^ (l / 5) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 10 ^ (l % 5) * 1 ^ (l / 5) [MOD p] := (Nat.ModEq.refl _).mul (hp.pow _)
      _ = _ := by simp
  have residues (p : ℕ) (hp : 10 ^ 5 ≡ 1 [MOD p]) :
      (x % p) ^ 2 + 111 ≡ 10 ^ (l % 5) [MOD p] := by
    calc
      (x % p) ^ 2 + 111 ≡ x ^ 2 + 111 [MOD p] :=
        ((Nat.mod_modEq x p).pow 2).add (Nat.ModEq.refl _)
      _ = 10 ^ l := h
      _ ≡ _ [MOD p] := period p hp
  by_cases four : l % 5 = 4
  · have table : ∀ i : Fin 271, ¬ (i.val ^ 2 + 111 ≡ 10 ^ 4 [MOD 271]) := by decide
    exact table ⟨x % 271, Nat.mod_lt _ (by decide)⟩ (four ▸ residues 271 (by decide))
  · have table : ∀ e : Fin 5, e.val ≠ 4 → ∀ i : Fin 41,
        ¬ (i.val ^ 2 + 111 ≡ 10 ^ e.val [MOD 41]) := by decide
    exact table ⟨l % 5, Nat.mod_lt _ (by decide)⟩ four
      ⟨x % 41, Nat.mod_lt _ (by decide)⟩ (residues 41 (by decide))

/-- A square below a power of ten of exponent at least three misses at least
five from the all-nines digit sum, even if its expansion is padded with zeros. -/
lemma square_deficit (l x : ℕ) (hl : 3 ≤ l) (hx : x ^ 2 < 10 ^ l) :
    5 ≤ digitSum (10 ^ l - 1 - x ^ 2) := by
  let w := 10 ^ l - 1 - x ^ 2
  change 5 ≤ digitSum w
  by_contra! small
  have split : x ^ 2 + w + 1 = 10 ^ l := by dsimp [w]; omega
  have h9 : 10 ^ l ≡ 1 [MOD 9] := by
    simpa using (show 10 ≡ 1 [MOD 9] by decide).pow l
  have reduced : (x % 9) ^ 2 + digitSum w ≡ x ^ 2 + w [MOD 9] :=
    ((Nat.mod_modEq x 9).pow 2).add (Nat.modEq_nine_digits_sum w).symm
  have zero9 : ((x % 9) ^ 2 + digitSum w) % 9 = 0 := by
    change _ % 9 = _ % 9 at reduced h9
    omega
  have table9 : ∀ i : Fin 9, ∀ d : Fin 5,
      (i.val ^ 2 + d.val) % 9 = 0 → d.val ≤ 2 := by decide
  have two := table9 ⟨x % 9, Nat.mod_lt _ (by decide)⟩ ⟨digitSum w, small⟩ zero9
  change digitSum w ≤ 2 at two
  let a := w % 10
  let b := w / 10 % 10
  let c := w / 100 % 10
  have parts : digitSum w = a + b + c + digitSum (w / 1000) := by
    have h0 := digit_step w
    have h1 := digit_step (w / 10)
    have h2 := digit_step (w / 100)
    norm_num [Nat.div_div_eq_div_mul] at h0 h1 h2
    dsimp [a, b, c]
    omega
  have h40 : 40 ∣ 10 ^ l :=
    dvd_trans (by decide : 40 ∣ (10 : ℕ) ^ 3) (pow_dvd_pow 10 hl)
  have factor : (x % 40) ^ 2 + w + 1 ≡ x ^ 2 + w + 1 [MOD 40] :=
    (((Nat.mod_modEq x 40).pow 2).add (Nat.ModEq.refl _)).add (Nat.ModEq.refl _)
  have zero40 : ((x % 40) ^ 2 + a + 10 * b + 100 * c + 1) % 40 = 0 := by
    change _ % 40 = _ % 40 at factor
    have h := Nat.mod_eq_zero_of_dvd h40
    dsimp [a, b, c]
    omega
  have table40 : ∀ i : Fin 40, ∀ A B C : Fin 3,
      A.val + B.val + C.val ≤ 2 →
      (i.val ^ 2 + A.val + 10 * B.val + 100 * C.val + 1) % 40 = 0 →
      A.val = 0 ∧ B.val = 1 ∧ C.val = 1 := by decide
  have budget : a + b + c ≤ 2 := by omega
  have digits := table40 ⟨x % 40, Nat.mod_lt _ (by decide)⟩
    ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ budget zero40
  obtain ⟨ha, hb, hc⟩ := digits
  change a = 0 at ha
  change b = 1 at hb
  change c = 1 at hc
  have hq := digit_sum_zero (w / 1000) (by omega)
  have hw : w = 110 := by dsimp [a, b, c] at ha hb hc; omega
  exact not_power_gap l x (by omega)

lemma length_at (l z : ℕ) :
    (Nat.digits 10 z).length = l + 1 ↔ 10 ^ l ≤ z ∧ z < 10 ^ (l + 1) := by
  have low := Nat.lt_digits_length_iff (k := l) (by decide : 1 < 10) z
  have high := Nat.digits_length_le_iff (k := l + 1) (by decide : 1 < 10) z
  omega

lemma roots_iff_length (l k : ℕ) :
    k ∈ nDigitSquareRoots l ↔ (Nat.digits 10 (k ^ 2)).length = l := by
  simp only [nDigitSquareRoots, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hbound := Nat.lt_base_pow_length_digits (b := 10) (m := k ^ 2) (by decide)
  rw [h] at hbound
  exact lt_of_le_of_lt (by nlinarith [Nat.le_mul_self k]) hbound

lemma long_bounds (j k : ℕ) :
    k ∈ nDigitSquareRoots (2 * (j + 1)) ↔
      10 * (10 ^ j) ^ 2 ≤ k ^ 2 ∧ k ^ 2 < (10 * 10 ^ j) ^ 2 := by
  rw [roots_iff_length, show 2 * (j + 1) = j * 2 + 1 + 1 by omega, length_at]
  rw [pow_succ (10 : ℕ) (j * 2 + 1), pow_succ (10 : ℕ) (j * 2), pow_mul]
  ring_nf

lemma long_subset (j : ℕ) :
    nDigitSquareRoots (2 * (j + 1)) ⊆ nDigitNumbers (j + 1) := by
  intro k hk
  obtain ⟨hl, hu⟩ := (long_bounds j k).1 hk
  change k ∈ Finset.Ico (10 ^ (j + 1 - 1)) (10 ^ (j + 1))
  rw [Finset.mem_Ico, Nat.add_sub_cancel, pow_succ]
  constructor
  · by_contra! ht
    have hs := Nat.pow_le_pow_left ht.le 2
    have hp : 0 < 10 ^ j := by positivity
    nlinarith
  · by_contra! ht
    have hs := Nat.pow_le_pow_left ht 2
    nlinarith

lemma short_bounds (j k : ℕ) (hk : k ∈ nDigitNumbers (j + 1))
    (hs : k ∉ nDigitSquareRoots (2 * (j + 1))) :
    10 ^ j ≤ k ∧ k ^ 2 < 10 * (10 ^ j) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
  simp only [Nat.add_sub_cancel, pow_succ] at hlo hhi
  have hup : k ^ 2 < (10 * 10 ^ j) ^ 2 := by
    apply Nat.pow_lt_pow_left _ (by decide)
    simpa [Nat.mul_comm] using hhi
  exact ⟨hlo, lt_of_not_ge fun h => hs ((long_bounds j k).2 ⟨h, hup⟩)⟩

lemma reflected_long (j k : ℕ) (hk : k ∈ nDigitNumbers (j + 1))
    (hs : k ∉ nDigitSquareRoots (2 * (j + 1))) :
    10 ^ (j + 1) - k ∈ nDigitSquareRoots (2 * (j + 1)) := by
  obtain ⟨hlo, hsq⟩ := short_bounds j k hk hs
  have hp : 0 < 10 ^ j := by positivity
  have h4 : k < 4 * 10 ^ j := by
    by_contra! ht
    have hh := Nat.pow_le_pow_left ht 2
    nlinarith
  rw [long_bounds, pow_succ (10 : ℕ) j]
  have h6 : 6 * 10 ^ j ≤ 10 ^ j * 10 - k := by omega
  have hu : 10 ^ j * 10 - k < 10 * 10 ^ j := by omega
  refine ⟨?_, Nat.pow_lt_pow_left hu (by decide)⟩
  have hh := Nat.pow_le_pow_left h6 2
  nlinarith

/-- Among ties a long-square root is larger than every short-square root. -/
lemma short_lt_long (j k y : ℕ) (hk : k ∈ nDigitNumbers (j + 1))
    (hs : k ∉ nDigitSquareRoots (2 * (j + 1))) (hy : y ∈ nDigitSquareRoots (2 * (j + 1))) :
    k < y := by
  have hshort := (short_bounds j k hk hs).2
  have hlong := ((long_bounds j y).1 hy).1
  by_contra! ht
  have hh := Nat.pow_le_pow_left ht 2
  omega

lemma compare_maximizers (j : ℕ)
    (cover : ∀ k ∈ nDigitNumbers (j + 1), ∃ y ∈ nDigitSquareRoots (2 * (j + 1)),
      digitSum (k ^ 2) ≤ digitSum (y ^ 2)) :
    a (2 * (j + 1)) = b (j + 1) := by
  have hsub := long_subset j
  have heq : maxSqDigitSum (2 * (j + 1)) = maxDigitSumOfSq (j + 1) := by
    apply le_antisymm
    · exact Finset.sup_le fun k hk => Finset.le_sup (f := fun x => digitSum (x ^ 2)) (hsub hk)
    · apply Finset.sup_le
      intro k hk
      obtain ⟨y, hy, hd⟩ := cover k hk
      exact hd.trans (Finset.le_sup (f := fun x => digitSum (x ^ 2)) hy)
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hmem, hscore⟩ := Finset.mem_filter.mp hk
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hsub hmem, hscore.trans heq⟩)
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hmem, hscore⟩ := Finset.mem_filter.mp hk
    by_cases hlong : k ∈ nDigitSquareRoots (2 * (j + 1))
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hlong, hscore.trans heq.symm⟩)
    · obtain ⟨y, hy, hd⟩ := cover k hmem
      have hys : digitSum (y ^ 2) = maxSqDigitSum (2 * (j + 1)) := by
        apply le_antisymm (Finset.le_sup (f := fun x => digitSum (x ^ 2)) hy)
        calc
          maxSqDigitSum _ = maxDigitSumOfSq _ := heq
          _ = digitSum (k ^ 2) := hscore.symm
          _ ≤ digitSum (y ^ 2) := hd
      exact (short_lt_long j k y hmem hlong hy).le.trans
        (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hy, hys⟩))

/-- Up to nine root digits, a single certified long square reaches the universal
upper bound for short squares, or exceeds it. -/
lemma small_width (j : ℕ) (hj : j < 9) : a (2 * (j + 1)) = b (j + 1) := by
  have witness : ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧
      9 * (2 * j + 1) - (if j = 0 then 0 else 5) ≤ digitSum (y ^ 2) := by
    interval_cases j
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨83, by decide, by decide⟩
    · exact ⟨937, by decide, by decide⟩
    · exact ⟨9417, by decide, by decide⟩
    · exact ⟨94863, by decide, by decide⟩
    · exact ⟨987917, by decide, by decide⟩
    · exact ⟨9893887, by decide, by decide⟩
    · exact ⟨99483667, by decide, by decide⟩
    · exact ⟨994927133, by decide, by decide⟩
  obtain ⟨y, hy, bound⟩ := witness
  apply compare_maximizers j
  intro k hk
  by_cases hlong : k ∈ nDigitSquareRoots (2 * (j + 1))
  · exact ⟨k, hlong, le_rfl⟩
  have hshort := (short_bounds j k hk hlong).2
  have cut : (10 : ℕ) ^ (2 * j + 1) = 10 * (10 ^ j) ^ 2 := by
    rw [show 2 * j = j * 2 by omega, pow_succ, pow_mul]
    ring
  rw [← cut] at hshort
  have hd := complement_sum _ _ hshort
  refine ⟨y, (roots_iff_length _ _).2 hy, ?_⟩
  by_cases h0 : j = 0
  · simp only [if_pos h0, Nat.sub_zero] at bound
    omega
  · simp only [if_neg h0] at bound
    have := square_deficit _ _ (by omega : 3 ≤ 2 * j + 1) hshort
    omega

lemma block_score_join (m u v : ℕ) (hu : u < 10 ^ m) :
    digitSum (u + 10 ^ m * v) = digitSum u + digitSum v := by
  induction m generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    simp [this, digitSum]
  | succ m ih =>
    rw [pow_succ] at hu ⊢
    have hq : u / 10 < 10 ^ m := by omega
    have hg : u + 10 ^ m * 10 * v = u % 10 + 10 * (u / 10 + 10 ^ m * v) := by
      have h := Nat.mod_add_div u 10
      nlinarith only [h]
    rw [hg, digit_step (u % 10 + 10 * (u / 10 + 10 ^ m * v))]
    have hr : u % 10 < 10 := Nat.mod_lt _ (by decide)
    rw [show (u % 10 + 10 * (u / 10 + 10 ^ m * v)) % 10 = u % 10 by omega,
      show (u % 10 + 10 * (u / 10 + 10 ^ m * v)) / 10 = u / 10 + 10 ^ m * v by omega,
      ih _ hq]
    have := digit_step u
    omega

lemma block_score_expansion (m k : ℕ) (f : ℕ → ℕ) (hf : ∀ i < k, f i < 10 ^ m) :
    digitSum (∑ i ∈ range k, f i * (10 ^ m) ^ i) = ∑ i ∈ range k, digitSum (f i) := by
  induction k generalizing f with
  | zero => simp [digitSum]
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ]
    have shift : (∑ i ∈ range k, f (i+1) * ((10 ^ m) ^ i * 10 ^ m)) =
        10 ^ m * ∑ i ∈ range k, f (i+1) * (10 ^ m) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [shift, Nat.add_comm _ (f 0), block_score_join _ _ _ (hf 0 (by omega)),
      ih (fun i => f (i+1)) (fun i hi => hf _ (by omega)), Nat.add_comm]

lemma block_pair_count (d B : ℕ) :
    let I := (range d).erase 0
    let c := fun k : ℕ => ((I ×ˢ I).filter (fun z => z.1 + z.2 = k)).card
    (∀ k, c k ≤ d) ∧ (∑ i ∈ I, B ^ i) ^ 2 = ∑ k ∈ range (d+d), c k * B ^ k := by
  classical
  dsimp only
  let I := (range d).erase 0
  let pairs := I ×ˢ I
  have mem {z : ℕ × ℕ} (h : z ∈ pairs) : z.1 < d ∧ z.2 < d := by
    simpa [pairs, I] using (show z.1 ∈ range d ∧ z.2 ∈ range d from
      ⟨Finset.mem_of_mem_erase (mem_product.mp h).1, Finset.mem_of_mem_erase (mem_product.mp h).2⟩)
  constructor
  · intro k
    apply le_trans _ (Finset.card_range d).le
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      exact mem_range.mpr (mem (mem_filter.mp hz).1).1
    · intro a ha b hb he
      have h1 := (mem_filter.mp ha).2
      have h2 := (mem_filter.mp hb).2
      change a.1 = b.1 at he
      change a.1 + a.2 = k at h1
      change b.1 + b.2 = k at h2
      exact Prod.ext he (by omega)
  · change (∑ i ∈ I, B ^ i) ^ 2 = ∑ k ∈ range (d+d), _ * B ^ k
    have hmap : ∀ z ∈ pairs, z.1 + z.2 ∈ range (d+d) := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem hz
      exact mem_range.mpr (by omega)
    calc
      (∑ i ∈ I, B ^ i) ^ 2 = ∑ z ∈ pairs, B ^ (z.1+z.2) := by
        simp [pairs, Finset.sum_product, pow_add, pow_two, Finset.sum_mul, Finset.mul_sum,
          Nat.mul_comm]
      _ = ∑ k ∈ range (d+d), ∑ z ∈ pairs with z.1+z.2 = k, B ^ (z.1+z.2) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        calc
          _ = ∑ z ∈ pairs with z.1+z.2=k, B ^ k := by
            exact Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
          _ = _ := by simp [pairs,I]

lemma block_positive_sum (d A B : ℕ) (hd : 0 < d) :
    let I := (range d).erase 0
    let S := ∑ i ∈ I, B ^ i
    (∑ i ∈ range (d+d), (if i=0 ∨ i=d then B else 2*A) * B ^ i) =
      (B + 2*A*S) + B ^ d * (B + 2*A*S) := by
  dsimp only
  let f := fun i : ℕ => (if i=0 then B else 2*A) * B^i
  have half : ∑ i ∈ range d, f i = B + 2*A * ∑ i ∈ (range d).erase 0, B^i := by
    rw [← Finset.sum_erase_add (range d) f (Finset.mem_range.mpr hd), Finset.mul_sum]
    simp only [f, if_true, pow_zero, mul_one]
    rw [Nat.add_comm _ B]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_range_add, ← half, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [f, show i ≠ d by omega]
  · apply Finset.sum_congr rfl
    intro i hi
    have h0 : d+i ≠ 0 := by omega
    have he : d+i=d ↔ i=0 := by omega
    simp only [h0, false_or, he, pow_add, f]
    ring

/-- Normalize the complement of the square in base B. Only the bottom and
middle coefficients can require a full block after borrowing. -/
lemma block_coefficients (d A B : ℕ) (hd : 2 ≤ d) (hA : d ≤ A)
    (hB : 2*A^2 + 2*d + 4 < B) :
    let I := (range d).erase 0
    let S := ∑ i ∈ I, B ^ i
    let x := A * B^d + A - S
    S ≤ A * B^d + A → ∃ f : ℕ → ℕ,
      (∀ i < d+d, f i < B) ∧ (∀ i, i ≠ 0 → i ≠ d → f i ≤ 2*A) ∧
      x^2 + (∑ i ∈ range (d+d), f i * B^i) + 1 = (A * B^d)^2 := by
  classical
  let I := (range d).erase 0
  let S := ∑ i ∈ I, B ^ i
  let x := A * B^d + A - S
  change S ≤ A*B^d + A → ∃ f : ℕ → ℕ, _ ∧ _ ∧ x^2 + _ + 1 = _
  intro hsub
  have hx : x + S = A*B^d + A := Nat.sub_add_cancel hsub
  let c := fun k : ℕ => ((I ×ˢ I).filter (fun z => z.1+z.2=k)).card
  obtain ⟨count, conv⟩ := block_pair_count d B
  change ∀ k, c k ≤ d at count
  change S^2 = ∑ k ∈ range (d+d), c k * B^k at conv
  let pos := fun i : ℕ => if i=0 ∨ i=d then B else 2*A
  let neg := fun i : ℕ => c i + (if i=0 then A^2+1 else 0) +
    (if i=d then 2*A^2 else 0) + (if i=1 then 1 else 0) + (if i=d+1 then 1 else 0)
  let f := fun i : ℕ => pos i - neg i
  have fit (i : ℕ) : neg i ≤ pos i := by
    have hc := count i
    dsimp only [neg, pos]
    split_ifs <;> omega
  have little (i : ℕ) (h0 : i ≠ 0) (hD : i ≠ d) : f i ≤ 2*A := by
    simp [f,pos,h0,hD]
  refine ⟨f, ?_, little, ?_⟩
  · intro i hi
    by_cases sp : i=0 ∨ i=d
    · have hn : 0 < neg i := by
        have hA2 : 0 < A^2 := pow_pos (by omega) _
        rcases sp with h | h <;> subst i <;> dsimp only [neg] <;> rw [if_pos rfl] <;> omega
      change pos i - neg i < B
      rw [show pos i = B by simp [pos,sp]]
      exact Nat.sub_lt (by omega) hn
    · have hf := little i (fun e => sp (Or.inl e)) (fun e => sp (Or.inr e))
      nlinarith [Nat.le_mul_self A]
  · have hp := block_positive_sum d A B (by omega)
    change (∑ i ∈ range (d+d), pos i * B^i) = (B+2*A*S) + B^d*(B+2*A*S) at hp
    have hn : (∑ i ∈ range (d+d), neg i * B^i) =
        S^2 + (A^2+1) + 2*A^2*B^d + B + B^(d+1) := by
      simp only [neg, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_range]
      rw [← conv]
      simp [show 0 < d+d by omega, show d < d+d by omega, show 1 < d+d by omega,
        show d+1 < d+d by omega]
    have hbal : (∑ i ∈ range (d+d), f i * B^i) + (∑ i ∈ range (d+d), neg i * B^i) =
        ∑ i ∈ range (d+d), pos i * B^i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [← add_mul, show f i + neg i = pos i from Nat.sub_add_cancel (fit i)]
    rw [hn, hp, pow_succ B d] at hbal
    have sq : x^2 + 2*(A*B^d+A)*S = (A*B^d+A)^2 + S^2 := by rw [← hx]; ring
    nlinarith only [hbal, sq]

lemma block_width (n x : ℕ) (hn : 0 < n) (hu : x < 10^n) (hl : 10^n ≤ 2*x) :
    (Nat.digits 10 (x^2)).length = 2*n := by
  have e : 2*n-1+1 = 2*n := by omega
  have hP : (10 : ℕ) ^ (2*n-1) * 10 = (10^n)^2 := by
    rw [← pow_succ, e, Nat.mul_comm 2 n, pow_mul]
  apply (show (Nat.digits 10 (x^2)).length = 2*n-1+1 → _ by omega)
  apply (length_at _ _).2
  constructor
  · have hs := Nat.pow_le_pow_left hl 2
    nlinarith only [hs,hP]
  · rw [e,Nat.mul_comm 2 n,pow_mul]
    exact Nat.pow_lt_pow_left hu (by decide)

lemma block_witness (d a m : ℕ) (hd : 2 ≤ d) (ha : 0 < a) (hA : d ≤ 10^a)
    (hB : 2*(10^a)^2 + 2*d + 4 < 10^m) :
    ∃ x : ℕ, (Nat.digits 10 (x^2)).length = 2*(a+m*d) ∧
      18*(a+m*d) ≤ digitSum (x^2) + 18*d*(a+1) + 18*m := by
  classical
  let B : ℕ := 10^m
  let A : ℕ := 10^a
  let I := (range d).erase 0
  let S := ∑ i ∈ I, B ^ i
  let x := A * B^d + A - S
  change d ≤ A at hA
  change 2*A^2 + 2*d + 4 < B at hB
  have bp : 0 < B := by omega
  have abase : A < B := by nlinarith [Nat.le_mul_self A]
  have sUpper : S < B^d := by
    have bound : S ≤ I.card * B^(d-1) := by
      apply (Finset.sum_le_sum (s:=I) (g:=fun _ => B^(d-1)) ?_).trans
      · simp
      · intro i hi
        have hi' := mem_range.mp (mem_of_mem_erase hi)
        exact Nat.pow_le_pow_right bp (by omega)
    have card : I.card ≤ d := le_trans (Finset.card_le_card (Finset.erase_subset 0 _)) (Finset.card_range d).le
    have bd : I.card < B := by omega
    have := Nat.mul_lt_mul_of_pos_right bd (pow_pos bp (d-1))
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)] at this
    omega
  have sLower : A < S := by
    have h1 : 1 ∈ I := by simp [I, show 1 < d by omega]
    have h := Finset.single_le_sum (f:=fun i : ℕ => B^i) (fun i _ => Nat.zero_le _) h1
    change B^1 ≤ S at h
    simpa using abase.trans_le (by simpa using h)
  have half : 2*B^d ≤ A*B^d := Nat.mul_le_mul_right _ (by omega)
  have sub : S ≤ A * B^d + A := by omega
  obtain ⟨f, hf, hs, he⟩ := block_coefficients d A B hd hA hB sub
  change x^2 + (∑ i ∈ range (d+d), f i * B^i) + 1 = (A * B^d)^2 at he
  have pat : (10:ℕ)^(a+m*d) = A*B^d := by rw [pow_add,pow_mul]
  have hx : x+S = A*B^d + A := Nat.sub_add_cancel sub
  have width := block_width (a+m*d) x (by omega) (by rw [pat]; omega) (by rw [pat]; omega)
  refine ⟨x, width, ?_⟩
  have power2 : (10:ℕ)^(2*(a+m*d)) = (A*B^d)^2 := by rw [Nat.mul_comm 2 _,pow_mul,pat]
  rw [← power2] at he
  have hc := complement_sum (2*(a+m*d)) (x^2) (by omega)
  rw [show 10^(2*(a+m*d)) - 1 - x^2 = ∑ i ∈ range (d+d), f i * B^i by omega] at hc
  rw [show B = 10^m by rfl, block_score_expansion m (d+d) f hf] at hc
  have point (i : ℕ) (hi : i < d+d) : digitSum (f i) ≤
      9*(a+1) + (if i=0 then 9*m else 0) + (if i=d then 9*m else 0) := by
    have hb := complement_sum m (f i) (hf i hi)
    by_cases h0 : i=0
    · rw [if_pos h0]
      omega
    by_cases hD : i=d
    · rw [if_neg h0, if_pos hD]
      omega
    have hsmall := hs i h0 hD
    have hab : f i < 10^(a+1) := by rw [pow_succ]; change f i < A*10; omega
    have h := complement_sum (a+1) (f i) hab
    simp [h0,hD]; omega
  have total := Finset.sum_le_sum (s:=range (d+d)) (fun i hi => point i (mem_range.mp hi))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_range, if_pos (by omega : 0 < d+d),
    if_pos (by omega : d < d+d)] at total
  nlinarith only [hc, total]

/-- A uniform bound at every sufficiently large width. The parameter `d`
controls the number of blocks, and `a` controls the endpoint coefficient. -/
lemma all_widths_block_bound (d a n : ℕ) (hd : 2 ≤ d) (ha : 0 < a) (hA : d ≤ 10^a)
    (large : a+d*(2*a+1) ≤ n) :
    ∃ y : ℕ, (Nat.digits 10 (y^2)).length = 2*n ∧
      18*n ≤ digitSum (y^2) + 18*d*(a+2) + 18*(n/d) := by
  let m := (n-a)/d
  let r := (n-a)%d
  have hd0 : 0 < d := by omega
  have ma : 2*a+1 ≤ m := (Nat.le_div_iff_mul_le hd0).2 (by
    rw [Nat.mul_comm]
    omega)
  have hApos : 0 < (10:ℕ)^a := by positivity
  have hB : 2*((10:ℕ)^a)^2 + 2*d + 4 < 10^m := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) ma
    rw [pow_succ, Nat.mul_comm 2 a, pow_mul] at hpow
    have h10 : 10 ≤ (10:ℕ)^a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ a by omega)
    nlinarith [Nat.le_mul_self ((10:ℕ)^a)]
  obtain ⟨x,hx,hbound⟩ := block_witness d a m hd ha hA hB
  have hdiv := Nat.mod_add_div (n-a) d
  have hr : r < d := Nat.mod_lt _ hd0
  have cover : n = a+m*d+r := by
    change (n-a)%d + d*((n-a)/d) = n-a at hdiv
    dsimp [m,r]
    rw [Nat.mul_comm _ d]
    omega
  have hmle : m ≤ n/d := Nat.div_le_div_right (Nat.sub_le _ _)
  have shift : (10^r*x)^2 = (10:ℕ)^(2*r)*x^2 := by rw [mul_pow, Nat.mul_comm 2 r, pow_mul]
  have xnz : 0 < x^2 := by
    by_contra! h
    have hz : x^2 = 0 := by omega
    rw [hz] at hx
    simp at hx
    omega
  refine ⟨10^r*x, ?_, ?_⟩
  · rw [shift, Nat.digits_base_pow_mul (by decide : 1 < 10) xnz]
    simp only [List.length_append,List.length_replicate,hx]
    omega
  · rw [shift]
    have e := block_score_join (2*r) 0 (x^2) (by positivity)
    simp [digitSum] at e
    change (Nat.digits 10 (10 ^ (2*r) * x^2)).sum = (Nat.digits 10 (x^2)).sum at e
    change 18*n ≤ (Nat.digits 10 (10^(2*r)*x^2)).sum + _ + _
    rw [e]
    change 18*n ≤ digitSum (x^2) + _ + _
    nlinarith only [hbound, cover, hmle, hr]

/-- For every reciprocal tolerance, the deficit from an average digit of nine
is within that tolerance at every sufficiently large root width. -/
lemma even_square_deficit_rate (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ y : ℕ, (Nat.digits 10 (y^2)).length = 2*n ∧
      k * (18*n - digitSum (y^2)) ≤ n := by
  let d := 36*k
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hA : d ≤ (10:ℕ)^d := (Nat.lt_pow_self (by decide : 1 < 10)).le
  refine ⟨max (d+d*(2*d+1)) (36*k*d*(d+2)), ?_⟩
  intro n hn
  obtain ⟨y,hy,ht⟩ := all_widths_block_bound d d n hd (by omega) hA (le_trans (le_max_left _ _) hn)
  refine ⟨y,hy,?_⟩
  have he : 18*n-digitSum (y^2) ≤ 18*d*(d+2)+18*(n/d) := by omega
  have left := le_trans (le_max_right _ _) hn
  have right := Nat.div_mul_le_self n d
  have hright : (n/d)*(36*k) ≤ n := right
  have hleft : 36*k*d*(d+2) ≤ n := left
  apply (Nat.mul_le_mul_left k he).trans
  nlinarith only [hleft,hright]

/-- Taking the block count to be the integer square root of `n/a` gives a
square-root error bound. In particular, `a` may be the decimal length of `n`. -/
lemma square_root_error (n a : ℕ) (ha : 0<a) (hn : 16*a ≤ n) (digits : n < 10^a) :
    ∃ y : ℕ, (Nat.digits 10 (y^2)).length = 2*n ∧
      (18*n - digitSum (y^2))^2 ≤ 8100*n*a := by
  let d := Nat.sqrt (n/a)
  have hq : 16 ≤ n/a := (Nat.le_div_iff_mul_le ha).2 hn
  have hd : 4 ≤ d := Nat.le_sqrt'.2 hq
  have hdpos : 0 < d := by omega
  have hA : d ≤ 10^a := (Nat.sqrt_le_self _).trans ((Nat.div_le_self _ _).trans digits.le)
  have hq2 : d^2 ≤ n/a := Nat.le_sqrt'.1 (le_refl d)
  have low : a*d^2 ≤ n := by
    have e := Nat.mul_le_mul_right a hq2
    have f := Nat.div_mul_le_self n a
    nlinarith only [e,f]
  have high : n < (d+1)^2*a := (Nat.div_lt_iff_lt_mul ha).1 (Nat.sqrt_lt'.1 (by omega : d<d+1))
  have q4 := Nat.mul_le_mul_left d hd
  have grow : 1+3*d ≤ d^2 := by nlinarith only [q4,hd]
  have scale : d ≤ a*d := by simpa using Nat.mul_le_mul_right d (show 1≤a by omega)
  have valid : a+d*(2*a+1) ≤ n := by
    have h := Nat.mul_le_mul_left a grow
    nlinarith only [low,h,scale]
  have ratio : n/d ≤ 2*a*d := by
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hdpos).2
    have hsmall : (d+1)^2 ≤ 2*d^2 := by nlinarith only [q4,hd]
    have h := Nat.mul_le_mul_right a hsmall
    nlinarith only [high,h]
  obtain ⟨y,hy,hyScore⟩ := all_widths_block_bound d a n (by omega) ha hA valid
  refine ⟨y,hy,?_⟩
  have deficit : 18*n-digitSum (y^2) ≤ 18*d*(a+2)+18*(n/d) := by omega
  have simple : 18*n-digitSum (y^2) ≤ 90*a*d := by
    nlinarith only [deficit,ratio,scale]
  have squared := Nat.pow_le_pow_left simple 2
  have h := Nat.mul_le_mul_left (8100*a) low
  nlinarith only [squared,h]

lemma score_le_value (x : ℕ) : digitSum x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x=0
    · simp [hz,digitSum]
    have h := ih (x/10) (Nat.div_lt_self (by omega) (by decide))
    have e := digit_step x
    omega

/-- Carrying in a scalar multiple never increases the raw sum of its digits. -/
lemma scalar_score (t x c : ℕ) : digitSum (t*x+c) ≤ t*digitSum x+c := by
  induction x using Nat.strong_induction_on generalizing c with
  | h x ih =>
    by_cases hx : x=0
    · simpa [hx,digitSum] using score_le_value c
    let w := t*(x%10)+c
    let q := t*(x/10)+w/10
    have eq : t*x+c = w%10+10*q := by
      have d := congrArg (fun z : ℕ => t*z) (Nat.mod_add_div x 10)
      have r := Nat.mod_add_div w 10
      dsimp [q,w] at *
      nlinarith only [d,r]
    have hre : w%10 < 10 := Nat.mod_lt _ (by decide)
    have low : digitSum (w%10+10*q) = w%10+digitSum q := by
      rw [digit_step (w%10+10*q)]
      rw [show (w%10+10*q)%10 = w%10 by omega, show (w%10+10*q)/10=q by omega]
    have bound := ih (x/10) (Nat.div_lt_self (by omega) (by decide)) (w/10)
    change digitSum q ≤ _ at bound
    rw [eq,low, digit_step x, Nat.mul_add]
    have hr : w%10+w/10 ≤ w := by omega
    dsimp [w] at hr
    omega

/-- Multiplying a root by two or four raises its square's width by exactly
one while bounding the increase in the digit sum of its complement. -/
lemma raise_square_width (l x : ℕ) (hl : 0 < l) (hx : (Nat.digits 10 (x^2)).length = l) :
    ∃ y : ℕ, (Nat.digits 10 (y^2)).length = l+1 ∧
      digitSum (10^(l+1)-1-y^2) ≤ 16*digitSum (10^l-1-x^2)+24 := by
  let Z : ℕ := 10^l
  let u := Z-1-x^2
  have hp : 0 < Z := pow_pos (by decide) _
  have hxlt := Nat.lt_base_pow_length_digits (b:=10) (m:=x^2) (by decide)
  rw [hx] at hxlt
  change x^2 < Z at hxlt
  have xu : x^2+u+1=Z := by dsimp [u]; omega
  have lift (t y : ℕ) (ht : 0<t) (hc : t≤16) (he : y^2=t*x^2)
      (low : Z≤y^2) (high : y^2<Z*10) :
      (Nat.digits 10 (y^2)).length=l+1 ∧
      digitSum (10^(l+1)-1-y^2) ≤ 16*digitSum u+24 := by
    refine ⟨(length_at l _).2 ⟨low, by simpa [Z,pow_succ] using high⟩,?_⟩
    let w := 10^(l+1)-1-y^2
    change digitSum w ≤ _
    have decomp : w+y^2+1=Z*10 := by dsimp [w,Z] at *; rw [pow_succ]; omega
    have cm : t*u+(t-1)+y^2+1=t*Z := by
      have e := congrArg (fun z : ℕ => t*z) xu
      rw [he]
      nlinarith only [e, show t-1+1=t by omega]
    have eq : w ≡ t*u+(t-1) [MOD Z] := by
      apply Nat.ModEq.add_right_cancel' (y^2+1)
      have e1 : w+(y^2+1)=Z*10 := by omega
      have e2 : t*u+(t-1)+(y^2+1)=t*Z := by omega
      rw [e1,e2]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Z 10)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left Z t)).symm
    have hm : w/Z < 10 := (Nat.div_lt_iff_lt_mul hp).2 (by rw [Nat.mul_comm]; omega)
    have hsplit := block_score_join l (w%Z) (w/Z) (Nat.mod_lt _ hp)
    change digitSum (w%Z+Z*(w/Z)) = _ at hsplit
    rw [Nat.mod_add_div] at hsplit
    have rs : digitSum (w%Z) ≤ digitSum (t*u+(t-1)) := by
      change w%Z = (t*u+(t-1))%Z at eq
      rw [eq]
      have h := block_score_join l ((t*u+(t-1))%Z) ((t*u+(t-1))/Z)
        (Nat.mod_lt _ hp)
      change digitSum ((t*u+(t-1))%Z + Z*((t*u+(t-1))/Z)) = _ at h
      rw [Nat.mod_add_div] at h
      omega
    have s := scalar_score t u (t-1)
    have hi := score_le_value (w/Z)
    have a := Nat.mul_le_mul_right (digitSum u) hc
    omega
  by_cases h4 : Z ≤ 4*x^2
  · exact ⟨2*x, lift 4 (2*x) (by decide) (by decide) (by ring) (by nlinarith) (by nlinarith)⟩
  · have hbase : 10^(l-1) ≤ x^2 := (Nat.lt_digits_length_iff (by decide : 1<10) _).1 (by omega)
    have zbase : Z = 10^(l-1)*10 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1≤l)]
    exact ⟨4*x, lift 16 (4*x) (by decide) (by decide) (by ring) (by nlinarith) (by nlinarith)⟩

lemma all_square_deficit_rate (k : ℕ) (hk : 0<k) :
    ∃ N : ℕ, ∀ l : ℕ, N≤l → ∃ y : ℕ, (Nat.digits 10 (y^2)).length=l ∧
      k*(9*l-digitSum (y^2)) ≤ l := by
  obtain ⟨N,rate⟩ := even_square_deficit_rate (16*k) (by omega)
  refine ⟨2*(max N (24*k))+2,?_⟩
  intro l hl
  let n := l/2
  have hn : N ≤ n := by dsimp [n]; omega
  have big : 24*k ≤ n := by dsimp [n]; omega
  obtain ⟨x,hx,hdef⟩ := rate n hn
  have hn2 : 0<2*n := by omega
  have hu := Nat.lt_base_pow_length_digits (b:=10) (m:=x^2) (by decide)
  rw [hx] at hu
  have eq := complement_sum _ _ hu
  by_cases he : l=2*n
  · refine ⟨x, hx.trans he.symm,?_⟩
    have mono := Nat.mul_le_mul_right (18*n-digitSum (x^2)) (show k≤16*k by omega)
    rw [he,show 9*(2*n)=18*n by ring]
    omega
  · have ho : l=2*n+1 := by dsimp [n] at *; omega
    obtain ⟨y,hy,hys⟩ := raise_square_width (2*n) x hn2 hx
    refine ⟨y,hy.trans ho.symm,?_⟩
    have hyu := Nat.lt_base_pow_length_digits (b:=10) (m:=y^2) (by decide)
    rw [hy] at hyu
    have ey := complement_sum _ _ hyu
    have heq : 18*n-digitSum (x^2)=digitSum (10^(2*n)-1-x^2) := by omega
    rw [heq] at hdef
    have hyeq : 9*l-digitSum (y^2)=digitSum (10^(2*n+1)-1-y^2) := by omega
    rw [hyeq]
    have prod := Nat.mul_le_mul_left k hys
    nlinarith only [prod,hdef,big,ho]

/-- The extremal digit sum in A371728 has leading coefficient nine, over
all decimal widths. -/
lemma maximum_digit_average :
    Filter.Tendsto (fun l : ℕ => (maxSqDigitSum l : ℝ) / (l:ℝ)) Filter.atTop (nhds 9) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨k,hk⟩ := exists_nat_gt (1/eps)
  have pos := div_pos (by norm_num : (0:ℝ)<1) heps
  have hkR : (0:ℝ)<k := pos.trans hk
  have hk0 : 0<k := by exact_mod_cast hkR
  obtain ⟨N,rate⟩ := all_square_deficit_rate k hk0
  refine ⟨max N 1,?_⟩
  intro l hl
  have lpos : 0<l := le_trans (le_max_right _ _) hl
  have lR : (0:ℝ)<l := by exact_mod_cast lpos
  obtain ⟨y,hy,herr⟩ := rate l (le_trans (le_max_left _ _) hl)
  have hle : digitSum (y^2) ≤ maxSqDigitSum l :=
    Finset.le_sup (f:=fun x => digitSum (x^2)) ((roots_iff_length _ _).2 hy)
  have hmax : maxSqDigitSum l ≤ 9*l := by
    apply Finset.sup_le
    intro x hx
    have h := Nat.lt_base_pow_length_digits (b:=10) (m:=x^2) (by decide)
    rw [(roots_iff_length _ _).1 hx] at h
    have := complement_sum _ _ h
    omega
  have ys := hle.trans hmax
  have er : (k:ℝ)*(9*(l:ℝ)-(digitSum (y^2):ℝ)) ≤ (l:ℝ) := by
    have e : ((k*(9*l-digitSum (y^2)):ℕ):ℝ) ≤ (l:ℝ) := by exact_mod_cast herr
    simpa only [Nat.cast_mul,Nat.cast_sub ys,Nat.cast_ofNat] using e
  have hmaxR : (maxSqDigitSum l:ℝ)≤9*(l:ℝ) := by exact_mod_cast hmax
  have hleR : (digitSum (y^2):ℝ)≤(maxSqDigitSum l:ℝ) := by exact_mod_cast hle
  have hke : (1:ℝ)<(k:ℝ)*eps := (div_lt_iff₀ heps).1 hk
  have de : (k:ℝ)*(9*(l:ℝ)-(maxSqDigitSum l:ℝ)) ≤ (l:ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith) hkR.le).trans er
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ lR).2 hmaxR))]
  have eq : -((maxSqDigitSum l:ℝ) / (l:ℝ) - 9) = (9*(l:ℝ)-(maxSqDigitSum l:ℝ))/(l:ℝ) := by
    field_simp
    ring
  rw [eq,div_lt_iff₀ lR]
  apply (mul_lt_mul_iff_right₀ hkR).mp
  nlinarith only [de,mul_lt_mul_of_pos_right hke lR]

/-- The consecutive maxima in the original conjecture differ by a sublinear
amount. Their order at each individual width is a separate question. -/
lemma consecutive_gap_sublinear :
    Filter.Tendsto (fun n : ℕ =>
      ((maxSqDigitSum (2*n+2):ℝ) - (maxSqDigitSum (2*n+1):ℝ))/(2*(n:ℝ)+2))
      Filter.atTop (nhds 0) := by
  have evenIndex : Filter.Tendsto (fun n : ℕ => 2*n+2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b,fun a ha => by omega⟩
  have oddIndex : Filter.Tendsto (fun n : ℕ => 2*n+1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b,fun a ha => by omega⟩
  have ev : Filter.Tendsto (fun n : ℕ => (maxSqDigitSum (2*n+2):ℝ)/(2*(n:ℝ)+2))
      Filter.atTop (nhds 9) := by
    simpa [Function.comp_def] using maximum_digit_average.comp evenIndex
  have od : Filter.Tendsto (fun n : ℕ => (maxSqDigitSum (2*n+1):ℝ)/(2*(n:ℝ)+1))
      Filter.atTop (nhds 9) := by
    simpa [Function.comp_def] using maximum_digit_average.comp oddIndex
  have inv : Filter.Tendsto (fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+2)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp evenIndex
  have near : Filter.Tendsto (fun n : ℕ => 1-(1:ℝ)/(2*(n:ℝ)+2)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub inv
  have prod := ev.sub (od.mul near)
  suffices e : (fun n : ℕ => ((maxSqDigitSum (2*n+2):ℝ) - (maxSqDigitSum (2*n+1):ℝ))/(2*(n:ℝ)+2)) =
      (fun n : ℕ => (maxSqDigitSum (2*n+2):ℝ)/(2*(n:ℝ)+2) -
        (maxSqDigitSum (2*n+1):ℝ)/(2*(n:ℝ)+1)*(1-1/(2*(n:ℝ)+2))) by
    rw [e]
    simpa using prod
  funext n
  have h1 : (2*(n:ℝ)+1) ≠ 0 := by positivity
  have h2 : (2*(n:ℝ)+2) ≠ 0 := by positivity
  field_simp
  ring

/-- Truncating a decimal expansion cannot increase its digit sum. -/
lemma mod_score_le (t z : ℕ) : digitSum (z % 10^t) ≤ digitSum z := by
  have h := block_score_join t (z % 10^t) (z / 10^t) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div] at h
  omega

lemma bounded_digit_sum (t z : ℕ) (hz : z < 10^t) :
    Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ rec x => x % 10 + rec (x/10)) t z = digitSum z := by
  induction t generalizing z with
  | zero =>
    have : z=0 := by simpa using hz
    simp [this,digitSum]
  | succ t ih =>
    rw [pow_succ] at hz
    dsimp only [Nat.rec]
    rw [ih _ (by omega), ← digit_step]

lemma complement_residue (l t k : ℕ) (ht : t ≤ l) (hk : k^2 < 10^l) :
    (10^l-1-k^2) % 10^t = 10^t-1-((k % 10^t)^2 % 10^t) := by
  let P : ℕ := 10^t
  let w := 10^l-1-k^2
  have hp : 0 < P := pow_pos (by decide) _
  have hdiv : P ∣ 10^l := pow_dvd_pow 10 ht
  have hs : (k % P)^2 ≡ k^2 [MOD P] := (Nat.mod_modEq k P).pow 2
  let r := (k % P)^2 % P
  have hr : r < P := Nat.mod_lt _ hp
  have rr : r ≡ k^2 [MOD P] := (Nat.mod_modEq _ P).trans hs
  have hw : w + k^2 + 1 = 10^l := by dsimp [w]; omega
  have eq : w + (r+1) ≡ (P-1-r) + (r+1) [MOD P] := by
    calc
      w + (r+1) ≡ w + (k^2+1) [MOD P] := (Nat.ModEq.refl _).add (rr.add (Nat.ModEq.refl _))
      _ = 10^l := by omega
      _ ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr hdiv
      _ ≡ P [MOD P] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl P)).symm
      _ = (P-1-r) + (r+1) := by omega
  have out := Nat.ModEq.add_right_cancel' (r+1) eq
  change w % P = (P-1-r) % P at out
  rwa [Nat.mod_eq_of_lt (by omega : P-1-r < P)] at out

lemma digit_tree_mem (w x : ℕ) (keep : ℕ → ℕ → Bool)
    (hk : ∀ t, 1 ≤ t → t ≤ w → keep t (x % 10^t) = true) :
    x % 10^w ∈ Nat.rec (motive:=fun _ => List ℕ) [0] (fun t xs =>
      xs.flatMap (fun r => (List.range 10).filterMap (fun u =>
        let z := r + 10^t*u
        if keep (t+1) z then some z else none))) w := by
  induction w with
  | zero => simpa using Nat.mod_one x
  | succ w ih =>
    let P : ℕ := 10^w
    let z := x % 10^(w+1)
    have hp : 0 < P := pow_pos (by decide) _
    have hlow : z % P = x % P := Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega : w ≤ w+1))
    have hz : z < P*10 := by simpa [z,P,pow_succ] using Nat.mod_lt x (pow_pos (by decide : 0<10) (w+1))
    have hu : z / P < 10 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using hz)
    have hword : x%P + P*(z/P) = z := by rw [← hlow, Nat.mod_add_div]
    change z ∈ List.flatMap _ _
    apply List.mem_flatMap.mpr
    refine ⟨x % P, ih (fun t h1 h2 => hk t h1 (by omega)), ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨z/P,List.mem_range.mpr hu,?_⟩
    change (if keep (w+1) (x%P+P*(z/P)) then some (x%P+P*(z/P)) else none) = some z
    rw [hword, hk _ (by omega) (by omega)]
    rfl

/-- Every root in an interval of squares with the same high digits is one of
five predecessors of the square root of the upper endpoint. -/
lemma five_roots (j k w : ℕ) (hl : 10^j ≤ k) (he : k^2 + w + 1 = 10^(2*j+1)) :
    let P : ℕ := 10^(j+1)
    let cap := 10^(2*j+1)-1
    let r := Nat.sqrt (cap - (w/P)*P)
    ∃ i < 5, k = r-i := by
  let P : ℕ := 10^(j+1)
  let cap := 10^(2*j+1)-1
  let r := Nat.sqrt (cap-(w/P)*P)
  change ∃ i < 5, k = r-i
  have hp : 0 < P := pow_pos (by decide) _
  have hrem := Nat.mod_add_div w P
  have hb := Nat.mod_lt w hp
  have hw : cap-(w/P)*P = k^2+w%P := by
    dsimp [cap]
    rw [Nat.mul_comm (w/P) P]
    omega
  have hk : k ≤ r := Nat.le_sqrt'.2 (by rw [hw]; omega)
  have sq := Nat.sqrt_le (cap-(w/P)*P)
  change r*r ≤ _ at sq
  rw [hw] at sq
  have hup : r < k+5 := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    have Peq : P = 10^j*10 := by simp [P,pow_succ]
    nlinarith only [sq, hb, this, Peq, hl]
  exact ⟨r-k,by omega,by omega⟩

set_option maxHeartbeats 1200000 in
lemma split_digit_check (j lo hi score : ℕ) (budget : 9*(2*j+1) ≤ score+lo+hi+2) :
    let n : ℕ := j+1
    let P : ℕ := 10^n
    let L : ℕ := 2*j+1
    let fast : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ rec x => x % 10 + rec (x / 10))
    let tree : ℕ → (ℕ → ℕ → Bool) → List ℕ := fun (w : ℕ) (keep : ℕ → ℕ → Bool) =>
      Nat.rec (motive:=fun _ => List ℕ) [0] (fun t xs => xs.flatMap (fun r =>
        (List.range 10).filterMap (fun u => let z := r + 10^t*u
          if keep (t+1) z then some z else none))) w
    let low : List ℕ := tree n (fun (t r : ℕ) => @decide _ (Nat.decLe (fast t (10^t-1-r^2%10^t)) lo))
    let high : List ℕ := tree j (fun (t r : ℕ) => @decide _ (Nat.decLe (fast t r) hi))
    let ok : ℕ → Bool := fun k : ℕ => decide (10^j ≤ k → k^2 < 10^L → fast L (k^2) ≤ score)
    let root := fun v : ℕ => Nat.rec P (fun _ r => min r ((r+v/r)/2)) 12
    low.all ok = true →
    high.all (fun p => let v := 10^L-1-p*P
      let top := root v
      decide (top^2 ≤ v ∧ v < (top+1)^2) && (List.range 5).all (fun i => ok (top-i))) = true →
    ∀ k : ℕ, 10^j ≤ k → k^2 < 10^L → digitSum (k^2) ≤ score := by
  intro n P L fast tree low high ok root hlow hhigh k hmin hshort
  let w := 10^L-1-k^2
  have hs : k^2+w+1 = 10^L := by dsimp [w]; omega
  have capped (t z : ℕ) (hz : z < 10^t) : fast t z = digitSum z := bounded_digit_sum _ _ hz
  have finish (h : ok k) : digitSum (k^2) ≤ score := by
    change decide (10^j ≤ k → k^2 < 10^L → fast L (k^2) ≤ score) = true at h
    have h' := (of_decide_eq_true h) hmin hshort
    rwa [capped L _ hshort] at h'
  by_cases hlowWeight : digitSum (w % P) ≤ lo
  · have hmem : k%10^n ∈ low := by
      apply digit_tree_mem n k (fun (t r : ℕ) => @decide _ (Nat.decLe (fast t (10^t-1-r^2%10^t)) lo))
      intro t h1 h2
      apply decide_eq_true
      have hPow : 0 < (10:ℕ)^t := by positivity
      have htn : t ≤ L := by change t ≤ 2*j+1; change t ≤ j+1 at h2; omega
      rw [capped t _ (by omega), ← complement_residue L t k htn hshort]
      change digitSum (w%10^t) ≤ lo
      have h := mod_score_le t (w%P)
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 h2)] at h
      exact h.trans hlowWeight
    have kP : k < 10^n := by
      by_contra! ht
      have h := Nat.pow_le_pow_left ht 2
      have hh : (10:ℕ)^L ≤ (10^n)^2 := by
        rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); dsimp [L,n]; omega
      omega
    rw [Nat.mod_eq_of_lt kP] at hmem
    exact finish ((List.all_eq_true.mp hlow) k hmem)
  · by_contra! bad
    have digitCap := complement_sum L (k^2) hshort
    change digitSum w + _ = _ at digitCap
    have split := block_score_join n (w%P) (w/P) (Nat.mod_lt w (pow_pos (by decide) n))
    change digitSum (w%P+P*(w/P)) = _ at split
    rw [Nat.mod_add_div] at split
    have highWeight : digitSum (w/P) ≤ hi := by dsimp only [L] at digitCap; omega
    have hmem : (w/P) % 10^j ∈ high := by
      apply digit_tree_mem j (w/P) (fun (t r : ℕ) => @decide _ (Nat.decLe (fast t r) hi))
      intro t _ _
      apply decide_eq_true
      rw [capped t _ (Nat.mod_lt _ (by positivity))]
      exact (mod_score_le _ _).trans highWeight
    have wsmall : w < 10^L := by omega
    have highlt : w/P < 10^j := by
      apply (Nat.div_lt_iff_lt_mul (pow_pos (by decide) n)).2
      rwa [← pow_add, show j+n = L by dsimp [n,L]; omega]
    rw [Nat.mod_eq_of_lt highlt] at hmem
    have h := List.all_eq_true.mp hhigh (w/P) hmem
    obtain ⟨i, ih, heq⟩ := five_roots j k w hmin hs
    let v := 10^L-1-(w/P)*P
    change (decide ((root v)^2 ≤ v ∧ v < (root v+1)^2) &&
      (List.range 5).all (fun i => ok (root v-i))) = true at h
    obtain ⟨check, covers⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1,h2⟩ := of_decide_eq_true check
    have e : root v = v.sqrt := by
      have h1' := Nat.le_sqrt'.2 h1
      have h2' := Nat.sqrt_lt'.2 h2
      omega
    have hx := List.all_eq_true.mp covers i (List.mem_range.mpr ih)
    change ok (root v-i) = true at hx
    rw [e] at hx
    change ok (Nat.sqrt (10^L-1-(w/P)*P)-i) = true at hx
    rw [← heq] at hx
    exact (not_le_of_gt bad) (finish hx)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
lemma ten_digit_short (k : ℕ) (hl : 10^9 ≤ k) (hs : k^2 < 10^19) :
    digitSum (k^2) ≤ 162 := by
  apply split_digit_check 9 4 3 162 (by decide) _ _ k hl hs
  · decide
  · decide

set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
lemma eleven_digit_short (k : ℕ) (hl : 10^10 ≤ k) (hs : k^2 < 10^21) :
    digitSum (k^2) ≤ 180 := by
  apply split_digit_check 10 4 3 180 (by decide) _ _ k hl hs
  · decide
  · decide

/-- The short-square bounds and explicit long witnesses settle all root
widths up to 11, with the larger root winning every tie. -/
lemma verified_widths (j : ℕ) (hj : j < 11) : a (2*(j+1)) = b (j+1) := by
  by_cases old : j < 9
  · exact small_width j old
  have lower : 9 ≤ j := by omega
  apply compare_maximizers j
  intro k hk
  by_cases hlong : k ∈ nDigitSquareRoots (2*(j+1))
  · exact ⟨k,hlong,le_rfl⟩
  obtain ⟨hl, hs⟩ := short_bounds j k hk hlong
  have cut : (10:ℕ)^(2*j+1) = 10*(10^j)^2 := by
    rw [show 2*j=j*2 by omega, pow_succ,pow_mul]
    ring
  rw [← cut] at hs
  interval_cases j
  · exact ⟨9486778167, (roots_iff_length _ _).2 (by decide),
      (ten_digit_short k hl hs).trans (by decide)⟩
  · exact ⟨99497231067, (roots_iff_length _ _).2 (by decide),
      (eleven_digit_short k hl hs).trans (by decide)⟩

lemma sufficient_at (j B C : ℕ) (total : B + C = 9 * (2 * (j + 1) - 1))
    (benchmark : ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (y ^ 2) = B)
    (remaining : ∀ k : ℕ, 10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * (j + 1) - 1) →
      digitSum (10 ^ (2 * (j + 1) - 1) - 1 - k ^ 2) < C →
      digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2) →
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)) :
    a (2 * (j + 1)) = b (j + 1) := by
  apply compare_maximizers j
  intro k hk
  by_cases hlong : k ∈ nDigitSquareRoots (2 * (j + 1))
  · exact ⟨k, hlong, le_rfl⟩
  obtain ⟨hlo, hshort⟩ := short_bounds j k hk hlong
  have hcut : (10 : ℕ) ^ (2 * (j + 1) - 1) = 10 * (10 ^ j) ^ 2 := by
    rw [show 2 * (j + 1) - 1 = j * 2 + 1 by omega, pow_succ, pow_mul]
    ring
  rw [← hcut] at hshort
  by_cases hbench : digitSum (k ^ 2) ≤ B
  · obtain ⟨y, hy, hd⟩ := benchmark
    exact ⟨y, (roots_iff_length _ _).2 hy, hd ▸ hbench⟩
  by_cases href : digitSum (k ^ 2) ≤ digitSum ((10 ^ (j + 1) - k) ^ 2)
  · exact ⟨_, reflected_long j k hk hlong, href⟩
  have hcomp := complement_sum _ _ hshort
  obtain ⟨y, hy, hscore⟩ := remaining k hlo hshort (by omega) (by omega)
  exact ⟨y, (roots_iff_length _ _).2 hy, hscore⟩

lemma top_score_spec (s : Finset ℕ) (f : ℕ → ℕ) (hs : s.Nonempty) :
    let z := (s.filter (fun x => f x = s.sup f)).sup id
    z ∈ s ∧ f z = s.sup f := by
  obtain ⟨u, hu, hus⟩ := s.exists_mem_eq_sup hs f
  have hex : (s.filter (fun x => f x = s.sup f)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨hu, hus.symm⟩⟩
  obtain ⟨v, hv, hvs⟩ := Finset.exists_mem_eq_sup _ hex id
  dsimp only
  rw [hvs]
  exact Finset.mem_filter.mp hv

/-- Equality of the two maximizing roots gives a long witness for every short
square at that width. This also proves the necessity of both residual tests. -/
lemma necessary_at (n k : ℕ) (h : a (2 * n) = b n) (hl : 10 ^ (n - 1) ≤ k)
    (hs : k ^ 2 < 10 ^ (2 * n - 1)) (hex : (nDigitSquareRoots (2 * n)).Nonempty) :
    ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * n ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2) := by
  have hcut : (10 : ℕ) ^ (2 * n - 1) ≤ (10 ^ n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm n 2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : k ∈ nDigitNumbers n := by
    apply Finset.mem_Ico.mpr
    refine ⟨hl, ?_⟩
    by_contra! ht
    have hh := Nat.pow_le_pow_left ht 2
    omega
  have short := top_score_spec (nDigitNumbers n) (fun x => digitSum (x ^ 2)) ⟨k, hk⟩
  have long := top_score_spec (nDigitSquareRoots (2 * n)) (fun x => digitSum (x ^ 2)) hex
  change a (2 * n) ∈ nDigitSquareRoots (2 * n) ∧ _ at long
  have hb : digitSum ((b n) ^ 2) = maxDigitSumOfSq n := short.2
  refine ⟨a (2 * n), (roots_iff_length _ _).1 long.1, ?_⟩
  rw [h, hb]
  exact Finset.le_sup (f := fun x => digitSum (x ^ 2)) hk

lemma long_nonempty (j : ℕ) : (nDigitSquareRoots (2 * (j + 1))).Nonempty := by
  refine ⟨5 * 10 ^ j, (long_bounds j _).2 ⟨?_, ?_⟩⟩
  all_goals have hp : 0 < (10 ^ j : ℕ) ^ 2 := by positivity
  all_goals nlinarith

lemma residuals_necessary (h : ∀ n : ℕ, 1 ≤ n → a (2 * n) = b n) : H1 ∧ H2 := by
  have cover (j k : ℕ) (hl : 10 ^ j ≤ k) (hs : k ^ 2 < 10 ^ (2 * j + 1)) :
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2) := by
    exact necessary_at _ k (h (j + 1) (by omega)) (by simpa using hl)
      (by simpa only [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hs) (long_nonempty j)
  exact ⟨fun j k _ _ hl hs _ _ _ _ => cover j k hl hs,
    fun j k _ _ _ hl hs _ _ _ _ => cover j k hl hs⟩

lemma shift_score (k : ℕ) : digitSum ((10 * k) ^ 2) = digitSum (k ^ 2) := by
  have shift (z : ℕ) : digitSum (10 * z) = digitSum z := by
    rw [digit_step (10 * z)]
    simp
  rw [show (10 * k) ^ 2 = 10 * (10 * k ^ 2) by ring, shift, shift]

/-- Strip one trailing zero and lift a witness back by multiplying it by ten. -/
lemma trailing_zero (j v : ℕ) (prev : a (2 * (j + 1)) = b (j + 1))
    (lo : 10 ^ (j + 1) ≤ 10 * v) (hs : (10 * v) ^ 2 < 10 ^ (2 * (j + 1) + 1)) :
    ∃ z : ℕ, (Nat.digits 10 (z ^ 2)).length = 2 * (j + 2) ∧
      digitSum ((10 * v) ^ 2) ≤ digitSum (z ^ 2) := by
  have hl : 10 ^ j ≤ v := by rw [pow_succ] at lo; omega
  have hp : v ^ 2 < 10 ^ (2 * (j + 1) - 1) := by
    rw [show 2 * (j + 1) + 1 = (2 * (j + 1) - 1) + 2 by omega, pow_add] at hs
    nlinarith only [hs]
  obtain ⟨y, hy, hscore⟩ := necessary_at _ v prev (by simpa using hl) hp (long_nonempty j)
  refine ⟨10 * y, ?_, by simpa only [shift_score] using hscore⟩
  have bounds := (long_bounds j y).1 ((roots_iff_length _ _).2 hy)
  apply (roots_iff_length _ _).1
  apply (long_bounds (j + 1) _).2
  rw [pow_succ (10 : ℕ) j]
  constructor <;> nlinarith only [bounds.1, bounds.2]

lemma remaining_at (unitCase : H1) (otherCase : H2) (j : ℕ) (large : 11 ≤ j)
    (zeroCase : ∀ k : ℕ, 10 ∣ k → 10 ^ j ≤ k → k ^ 2 < 10 ^ (2 * j + 1) →
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2)) :
    a (2 * (j + 1)) = b (j + 1) := by
  have handle (k : ℕ) (lo : 10 ^ j ≤ k) (hs : k ^ 2 < 10 ^ (2 * (j + 1) - 1))
      (hd : digitSum (10 ^ (2 * (j + 1) - 1) - 1 - k ^ 2) <
        3 * (j / 2) + (if j % 2 = 0 then 2 else 11))
      (href : digitSum ((10 ^ (j + 1) - k) ^ 2) < digitSum (k ^ 2)) :
      ∃ y : ℕ, (Nat.digits 10 (y ^ 2)).length = 2 * (j + 1) ∧ digitSum (k ^ 2) ≤ digitSum (y ^ 2) := by
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hd hs
    by_cases hz : 10 ∣ k
    · exact zeroCase k hz lo hs
    have hmin := square_deficit _ _ (by omega : 3 ≤ 2 * j + 1) hs
    by_cases allBounds : ∀ d a : ℕ, 2 ≤ d → 0 < a → d ≤ 10^a → a+d*(2*a+1) ≤ j+1 →
        digitSum (10^(2*j+1)-1-k^2) + 9 < 18*d*(a+2) + 18*((j+1)/d)
    · by_cases hu : k.Coprime 10
      · exact unitCase j k large hu lo hs hmin hd allBounds href
      · exact otherCase j k large hu hz lo hs hmin hd allBounds href
    · push Not at allBounds
      obtain ⟨d, a, hD, ha, hA, hN, hbad⟩ := allBounds
      obtain ⟨y, hy, hscore⟩ := all_widths_block_bound d a (j+1) hD ha hA hN
      have complement := complement_sum (2*j+1) (k^2) hs
      exact ⟨y,hy,by omega⟩
  have parity : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
  obtain ⟨m, rfl | rfl⟩ := parity
  · apply sufficient_at (2 * m) (33 * m + 7) (3 * m + 2) (by omega) (odd_benchmark m)
    intro k hl hs hd hr
    exact handle k hl hs (by simpa [Nat.mul_comm 2 m] using hd) hr
  · apply sufficient_at (2 * m + 1) (33 * m + 16) (3 * m + 11) (by omega) (even_benchmark m)
    intro k hl hs hd hr
    exact handle k hl hs (by
      rw [if_neg (by omega : (2 * m + 1) % 2 ≠ 0), show (2 * m + 1) / 2 = m by omega]
      exact hd) hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379298.main := by
  intro units nonunits n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction j with
  | zero => exact small_width 0 (by decide)
  | succ j ih =>
    by_cases small : j + 1 < 11
    · exact verified_widths (j + 1) small
    apply remaining_at units nonunits (j + 1) (by omega)
    rintro k ⟨v, rfl⟩ lo hs
    exact trailing_zero j v ih lo hs

end OMA.R_oeis_a379298_R2
