import OMAStatements.S_oeis_a098034

namespace Insolite98034

open OMA.S_oeis_a098034

theorem digit_square_dvd {n d : ℕ} (h : IsInsolite n) (hd : d ∈ Nat.digits 10 n) :
    d ^ 2 ∣ n := by
  apply Dvd.dvd.trans _ h.2.2
  apply List.dvd_prod
  exact List.mem_map.2 ⟨d, hd, rfl⟩

private theorem sum_sq_mod_two (digits : List ℕ) (h : ∀ d ∈ digits, d % 2 = 1) :
    (digits.map (fun d => d ^ 2)).sum % 2 = digits.length % 2 := by
  induction digits with
  | nil => rfl
  | cons a ds ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have ha' : a ^ 2 % 2 = 1 := by rw [Nat.pow_mod, ha]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Every insolite number containing five uses odd digits, ends in 75,
and has an odd number of decimal places. -/
theorem insolite_digits {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n) :
    (∀ d ∈ Nat.digits 10 n, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) ∧
    n % 100 = 75 ∧ Odd (Nat.digits 10 n).length := by
  have hpos := h.1
  have h25 : 25 ∣ n := digit_square_dvd h hf
  have hn25 := Nat.le_of_dvd hpos h25
  have hd := Nat.digits_eq_cons_digits_div (b := 10) (by decide) hpos.ne'
  have hn0 : n % 10 ≠ 0 := by
    intro hz
    have hzmem : 0 ∈ Nat.digits 10 n := by rw [hd, hz]; exact List.mem_cons_self
    have hn := digit_square_dvd h hzmem
    simp at hn
    omega
  have hnodd : n % 2 = 1 := by omega
  have hmod {d : ℕ} (hdvd : d ∣ n) : d % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ d := by omega
    have := h2.trans hdvd
    omega
  have ho (d : ℕ) (hmem : d ∈ Nat.digits 10 n) : d % 2 = 1 :=
    hmod ((dvd_pow_self d (by decide : 2 ≠ 0)).trans (digit_square_dvd h hmem))
  refine ⟨?_, ?_, ?_⟩
  · intro d hmem
    have := Nat.digits_lt_base (by decide : 1 < 10) hmem
    have := ho d hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have ht : n / 10 % 10 ∈ Nat.digits 10 n := by
      rw [hd]
      apply List.mem_cons_of_mem
      rw [Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : n / 10 ≠ 0)]
      exact List.mem_cons_self
    have := ho _ ht
    omega
  · apply Nat.odd_iff.2
    exact (sum_sq_mod_two _ ho).symm.trans (hmod h.2.1)

/-- Decimal digits are stored from least to most significant in Mathlib. -/
theorem insolite_digits_tail {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n) :
    Nat.digits 10 n = 5 :: 7 :: Nat.digits 10 (n / 100) := by
  have hres := (insolite_digits h hf).2.1
  have hpos := h.1
  rw [Nat.digits_eq_cons_digits_div (b := 10) (by decide) hpos.ne',
    Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : n / 10 ≠ 0)]
  have hu : n % 10 = 5 := by omega
  have ht : n / 10 % 10 = 7 := by omega
  rw [hu, ht, Nat.div_div_eq_div_mul]

end Insolite98034

namespace Insolite98034

/-- The four statistics of a decimal word determined by the multiplicities of its odd digits. -/
structure DigitProfileFacts (xs : List ℕ) : Prop where
  length_eq : xs.length = xs.count 1 + xs.count 3 + xs.count 5 + xs.count 7 + xs.count 9
  square_sum : (xs.map (fun x => x ^ 2)).sum =
    xs.count 1 + 9 * xs.count 3 + 25 * xs.count 5 + 49 * xs.count 7 + 81 * xs.count 9
  square_prod : (xs.map (fun x => x ^ 2)).prod =
    9 ^ xs.count 3 * 25 ^ xs.count 5 * 49 ^ xs.count 7 * 81 ^ xs.count 9
  digit_sum : xs.sum = xs.count 1 + 3 * xs.count 3 + 5 * xs.count 5 + 7 * xs.count 7 +
    9 * xs.count 9

theorem odd_digit_profile (xs : List ℕ)
    (h : ∀ x ∈ xs, x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9) : DigitProfileFacts xs := by
  induction xs with
  | nil => constructor <;> decide
  | cons d xs ih =>
    have e := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h d List.mem_cons_self with rfl | rfl | rfl | rfl | rfl <;>
      constructor <;>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons,
        e.length_eq, e.square_sum, e.square_prod, e.digit_sum] <;>
      norm_num [pow_succ] <;> ring

theorem odd_digit_profile_of_mem (xs : List ℕ)
    (h : ∀ x ∈ xs, x ∈ ([1, 3, 5, 7, 9] : List ℕ)) : DigitProfileFacts xs :=
  odd_digit_profile xs (fun x hx => by simpa using h x hx)

theorem digits_mod_nine_profile {n : ℕ}
    (h : ∀ x ∈ Nat.digits 10 n, x ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    n ≡ (Nat.digits 10 n).count 1 + 3 * (Nat.digits 10 n).count 3 +
      5 * (Nat.digits 10 n).count 5 + 7 * (Nat.digits 10 n).count 7 +
      9 * (Nat.digits 10 n).count 9 [MOD 9] := by
  rw [← (odd_digit_profile_of_mem _ h).digit_sum]
  exact Nat.modEq_nine_digits_sum n

end Insolite98034

namespace Insolite98034

/-- Counts of the five possible decimal digits. -/
structure DigitCounts where
  c1 : ℕ
  c3 : ℕ
  c5 : ℕ
  c7 : ℕ
  c9 : ℕ
  deriving DecidableEq, Repr

namespace DigitCounts

def ofWord (w : List ℕ) : DigitCounts :=
  ⟨w.count 1, w.count 3, w.count 5, w.count 7, w.count 9⟩

def total (c : DigitCounts) : ℕ := c.c1 + c.c3 + c.c5 + c.c7 + c.c9

@[simp] theorem ofWord_reverse (w : List ℕ) : ofWord w.reverse = ofWord w := by
  simp [ofWord]

theorem total_ofWord {w : List ℕ} (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    (ofWord w).total = w.length :=
  (odd_digit_profile_of_mem _ hw).length_eq.symm

theorem ofWord_append (xs ys : List ℕ) : ofWord (xs ++ ys) =
    ⟨(ofWord xs).c1 + (ofWord ys).c1, (ofWord xs).c3 + (ofWord ys).c3,
      (ofWord xs).c5 + (ofWord ys).c5, (ofWord xs).c7 + (ofWord ys).c7,
      (ofWord xs).c9 + (ofWord ys).c9⟩ := by
  simp [ofWord]

end DigitCounts
end Insolite98034

namespace Insolite98034

open OMA.S_oeis_a098034

def proposedMinimum : ℕ := 1111111111131111131111111111175

/-- An inclusive bound for counterexamples with this decimal length. -/
def upperAt (L : ℕ) : ℕ := min (proposedMinimum - 1) (10 ^ L - 1)

def DigitCounts.squareSum (c : DigitCounts) : ℕ :=
  c.c1 + 9*c.c3 + 25*c.c5 + 49*c.c7 + 81*c.c9

def DigitCounts.squareProduct (c : DigitCounts) : ℕ :=
  9^c.c3 * 25^c.c5 * 49^c.c7 * 81^c.c9

def DigitCounts.digitSum (c : DigitCounts) : ℕ :=
  c.c1 + 3*c.c3 + 5*c.c5 + 7*c.c7 + 9*c.c9

def DigitCounts.divisor (c : DigitCounts) : ℕ :=
  Nat.lcm c.squareProduct c.squareSum

/-- Conditions checked before searching the permutations of a digit profile. -/
structure Necessary (n L : ℕ) (c : DigitCounts) : Prop where
  digits_allowed : ∀ d ∈ Nat.digits 10 n, d ∈ ([1,3,5,7,9] : List ℕ)
  length_le : L ≤ 31
  length_odd : Odd L
  total_eq : c.total = L
  five_pos : 0 < c.c5
  seven_pos : 0 < c.c7
  le_upper : n ≤ upperAt L
  divisor_pos : 0 < c.divisor
  divisor_dvd : c.divisor ∣ n
  divisor_le : c.divisor ≤ upperAt L
  nine_dvd : Nat.gcd c.divisor 9 ∣ c.digitSum

theorem necessary_of_candidate {n : ℕ} (h : IsInsolite n)
    (hf : 5 ∈ Nat.digits 10 n) (hb : n < proposedMinimum) :
    Necessary n (Nat.digits 10 n).length (DigitCounts.ofWord (Nat.digits 10 n)) := by
  let c := DigitCounts.ofWord (Nat.digits 10 n)
  have hpos := h.1
  obtain ⟨hd, _, ho⟩ := insolite_digits h hf
  have hseven : 7 ∈ Nat.digits 10 n := by rw [insolite_digits_tail h hf]; simp
  have facts := odd_digit_profile_of_mem _ hd
  have hsum : sumSqDigits n = c.squareSum := facts.square_sum
  have hprod : prodSqDigits n = c.squareProduct := facts.square_prod
  have hdiv : c.divisor ∣ n := by
    apply Nat.lcm_dvd
    · exact hprod ▸ h.2.2
    · exact hsum ▸ h.2.1
  have hcap : n ≤ upperAt (Nat.digits 10 n).length := by
    exact le_min (by omega) (by have := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10); omega)
  have hmod : n ≡ c.digitSum [MOD 9] := digits_mod_nine_profile hd
  have hg : n ≡ 0 [MOD Nat.gcd c.divisor 9] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left _ _).trans hdiv)
  exact
    { digits_allowed := hd
      length_le := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2
        (hb.trans_le (by decide +kernel : proposedMinimum ≤ 10^31))
      length_odd := ho
      total_eq := DigitCounts.total_ofWord hd
      five_pos := List.count_pos_iff.mpr hf
      seven_pos := List.count_pos_iff.mpr hseven
      le_upper := hcap
      divisor_pos := Nat.pos_of_dvd_of_pos hdiv hpos
      divisor_dvd := hdiv
      divisor_le := (Nat.le_of_dvd hpos hdiv).trans hcap
      nine_dvd := Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd (Nat.gcd_dvd_right _ _)).symm.trans hg) }

end Insolite98034

namespace Insolite98034

/-- Words of odd decimal digits of the same length are determined by their value
modulo the corresponding power of five. The first digit is the units digit. -/
theorem oddDigits_mod_injective (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hx : ∀ d ∈ xs, d < 10 ∧ d % 2 = 1)
    (hy : ∀ d ∈ ys, d < 10 ∧ d % 2 = 1)
    (hmod : Nat.ofDigits 10 xs ≡ Nat.ofDigits 10 ys [MOD 5 ^ xs.length]) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have h5 : Nat.ModEq 5 (a + 10 * Nat.ofDigits 10 xs) (b + 10 * Nat.ofDigits 10 ys) :=
        hmod.of_dvd (by simp [pow_succ])
      change (a + 10 * Nat.ofDigits 10 xs) % 5 = (b + 10 * Nat.ofDigits 10 ys) % 5 at h5
      have hab : a = b := by omega
      subst b
      have ht : 10 * Nat.ofDigits 10 xs ≡ 10 * Nat.ofDigits 10 ys [MOD 5 ^ (xs.length + 1)] :=
        Nat.ModEq.add_left_cancel' a hmod
      have hscaled : 5 * (2 * Nat.ofDigits 10 xs) ≡ 5 * (2 * Nat.ofDigits 10 ys)
          [MOD 5 * 5 ^ xs.length] := by
        simpa only [pow_succ', ← Nat.mul_assoc, Nat.reduceMul] using ht
      have htwo := Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) hscaled
      have hcop : Nat.Coprime (5 ^ xs.length) 2 :=
        (show Nat.Coprime 5 2 by decide).pow_left _
      exact congrArg (a :: ·) (ih ys (by simpa using hlen)
        (fun d hd => hx d (by simp [hd])) (fun d hd => hy d (by simp [hd]))
        (Nat.ModEq.cancel_left_of_coprime hcop htwo))

/-- Truncating to the units end of a decimal word preserves its value modulo
the corresponding power of five. -/
theorem ofDigits_take_mod (xs : List ℕ) (k : ℕ) (hk : k ≤ xs.length) :
    Nat.ofDigits 10 (xs.take k) ≡ Nat.ofDigits 10 xs [MOD 5 ^ k] := by
  have hdiv : 5 ^ k ∣ 10 ^ k := pow_dvd_pow_of_dvd (by decide) k
  have hz : 10 ^ k * Nat.ofDigits 10 (xs.drop k) ≡ 0 [MOD 5 ^ k] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdiv _)
  have heq : Nat.ofDigits 10 (xs.take k) + 10 ^ k * Nat.ofDigits 10 (xs.drop k) =
      Nat.ofDigits 10 xs := by
    calc
      _ = Nat.ofDigits (10 : ℕ) (xs.take k ++ xs.drop k) := by
        rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left hk]
      _ = _ := congrArg (Nat.ofDigits (10 : ℕ)) (List.take_append_drop k xs)
  rw [← heq]
  simpa only [Nat.add_zero] using hz.symm.add_left (Nat.ofDigits 10 (xs.take k))

/-- The least-significant-digit-first word of length 31 with residue zero. -/
def referenceDigits : List ℕ :=
  [5, 7, 3, 9, 5, 3, 3, 9, 1, 3, 7, 7, 3, 7, 7, 5, 1, 5, 7, 9, 3, 7, 3, 3, 9, 9, 9, 5, 3, 7, 1]

private theorem reference_mod_zero :
    Nat.ofDigits 10 referenceDigits ≡ 0 [MOD 5 ^ 31] := by decide +kernel

/-- Every odd-digit decimal multiple of `5^k` has this explicitly known ending
whenever `k ≤ 31` and the number has at least `k` digits. -/
theorem ending_for_multiple {n k : ℕ} (hk : k ≤ (Nat.digits 10 n).length)
    (hk31 : k ≤ 31) (hodd : ∀ d ∈ Nat.digits 10 n, d < 10 ∧ d % 2 = 1)
    (hdiv : 5 ^ k ∣ n) :
    (Nat.digits 10 n).take k = referenceDigits.take k := by
  have hl : referenceDigits.length = 31 := rfl
  have hvalid : ∀ d ∈ referenceDigits, d < 10 ∧ d % 2 = 1 := by
    simp [referenceDigits]
  have lhs := (ofDigits_take_mod (Nat.digits 10 n) k hk)
  rw [Nat.ofDigits_digits] at lhs
  have hz := reference_mod_zero.of_dvd (pow_dvd_pow 5 hk31)
  have rhs := (ofDigits_take_mod referenceDigits k (hl ▸ hk31)).trans hz
  apply oddDigits_mod_injective
  · simp [List.length_take, hl, Nat.min_eq_left hk, Nat.min_eq_left hk31]
  · exact fun d hd => hodd d (List.mem_of_mem_take hd)
  · exact fun d hd => hvalid d (List.mem_of_mem_take hd)
  · simpa [List.length_take, Nat.min_eq_left hk] using
      (lhs.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)).trans rhs.symm

end Insolite98034

namespace Insolite98034

def DigitCounts.addCounts (a b : DigitCounts) : DigitCounts :=
  ⟨a.c1 + b.c1, a.c3 + b.c3, a.c5 + b.c5, a.c7 + b.c7, a.c9 + b.c9⟩

/-- Arithmetic and digit-profile information after removing the suffix
forced by a power of five. Digits are stored least significant first. -/
structure SuffixProfileFacts (n k : ℕ) : Prop where
  decompose : n = 10 ^ k * (n / 10 ^ k) + Nat.ofDigits 10 (referenceDigits.take k)
  quot_digits : Nat.digits 10 (n / 10 ^ k) = (Nat.digits 10 n).drop k
  quot_allowed : ∀ d ∈ Nat.digits 10 (n / 10 ^ k), d ∈ ([1,3,5,7,9] : List ℕ)
  word_split : Nat.digits 10 n = referenceDigits.take k ++ Nat.digits 10 (n / 10 ^ k)
  counts : DigitCounts.ofWord (Nat.digits 10 n) =
    (DigitCounts.ofWord (referenceDigits.take k)).addCounts (DigitCounts.ofWord (Nat.digits 10 (n / 10 ^ k)))
  suffix_dvd : 5 ^ k ∣ Nat.ofDigits 10 (referenceDigits.take k)
  quot_length : (Nat.digits 10 (n / 10 ^ k)).length = (Nat.digits 10 n).length - k

theorem suffix_profile {n k : ℕ} (hk : k ≤ (Nat.digits 10 n).length)
    (hlen : (Nat.digits 10 n).length ≤ 31)
    (hallowed : ∀ d ∈ Nat.digits 10 n, d ∈ ([1,3,5,7,9] : List ℕ)) (hdiv : 5 ^ k ∣ n) :
    SuffixProfileFacts n k := by
  have hodd : ∀ d ∈ Nat.digits 10 n, d < 10 ∧ d % 2 = 1 := by
    intro d hd
    have h := hallowed d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have ht := ending_for_multiple hk (hk.trans hlen) hodd hdiv
  have hquot : Nat.digits 10 (n / 10 ^ k) = (Nat.digits 10 n).drop k := by
    rw [Nat.self_div_pow_eq_ofDigits_drop k n (by decide : 2 ≤ 10)]
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d hd => (hodd d (List.mem_of_mem_drop hd)).1
    · intro hne
      have h := (hodd _ (List.mem_of_mem_drop (List.getLast_mem hne))).2
      omega
  have hsplit : Nat.digits 10 n = referenceDigits.take k ++ Nat.digits 10 (n / 10 ^ k) := by
    rw [← ht, hquot, List.take_append_drop]
  refine ⟨?_, hquot, ?_, hsplit, ?_, ?_, by simp [hquot]⟩
  · have eq := Nat.mod_add_div n (10 ^ k)
    rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ 10), ht, Nat.add_comm] at eq
    exact eq.symm
  · intro d hd
    rw [hquot] at hd
    exact hallowed _ (List.mem_of_mem_drop hd)
  · exact (congrArg DigitCounts.ofWord hsplit).trans (DigitCounts.ofWord_append _ _)
  · have h := ofDigits_take_mod (Nat.digits 10 n) k hk
    rw [ht, Nat.ofDigits_digits] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))

end Insolite98034

namespace Insolite98034

/-- A certified root below `M` is the unique residue of every solution to a
linear congruence whose leading coefficient is invertible. -/
theorem linear_residue {a b M X R : ℕ} (hcop : Nat.Coprime a M) (hR : R < M)
    (hcert : M ∣ a * R + b) (hX : M ∣ a * X + b) : X % M = R := by
  have e := (Nat.modEq_zero_iff_dvd.mpr hX).trans (Nat.modEq_zero_iff_dvd.mpr hcert).symm
  exact Nat.mod_eq_of_modEq (Nat.ModEq.cancel_left_of_coprime hcop.symm
    (Nat.ModEq.add_right_cancel' b e)) hR

/-- Removing a fixed `s`-digit suffix cancels the entire factor `5^s`. -/
theorem decimal_prefix_dvd_iff {s X C M : ℕ} (hC : 5 ^ s ∣ C) :
    5 ^ s * M ∣ 10 ^ s * X + C ↔ M ∣ 2 ^ s * X + C / 5 ^ s := by
  have heq : 10 ^ s * X + C = 5 ^ s * (2 ^ s * X + C / 5 ^ s) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hC, ← Nat.mul_assoc, ← mul_pow]
    norm_num
  rw [heq, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5 ^ s)]

theorem decimal_prefix_residue {s X C M R : ℕ} (hC : 5 ^ s ∣ C) (hM : Nat.Coprime 2 M)
    (hR : R < M) (cert : M ∣ 2 ^ s * R + C / 5 ^ s) (hdiv : 5 ^ s * M ∣ 10 ^ s * X + C) :
    X % M = R :=
  linear_residue (hM.pow_left s) hR cert (decimal_prefix_dvd_iff hC |>.mp hdiv)

/-- A computable canonical representative of the solution to `a*X+b ≡ 0`
modulo `M`, calculated using the extended Euclidean algorithm. -/
def linearResidue (a b M : ℕ) : ℕ :=
  ((-(b : ℤ) * Nat.gcdA a M) % (M : ℤ)).toNat

theorem linearResidue_lt {a b M : ℕ} (hm : 0 < M) : linearResidue a b M < M := by
  unfold linearResidue
  rw [Int.toNat_lt (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hm.ne'))]
  exact Int.emod_lt_of_pos _ (by exact_mod_cast hm)

theorem linearResidue_dvd {a b M : ℕ} (hm : 0 < M) (hcop : Nat.Coprime a M) :
    M ∣ a * linearResidue a b M + b := by
  have hbez := Nat.gcd_eq_gcd_ab a M
  rw [hcop, Nat.cast_one] at hbez
  have hinv : (a : ℤ) * Nat.gcdA a M ≡ 1 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdB a M, by linarith only [hbez]⟩
  have hr : (linearResidue a b M : ℤ) ≡ -(b : ℤ) * Nat.gcdA a M [ZMOD (M : ℤ)] := by
    unfold linearResidue
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hm.ne'))]
    exact Int.mod_modEq _ _
  have result : (a : ℤ) * (linearResidue a b M : ℤ) + b ≡ 0 [ZMOD (M : ℤ)] := calc
    _ ≡ (a : ℤ) * (-(b : ℤ) * Nat.gcdA a M) + b [ZMOD (M : ℤ)] := (hr.mul_left _).add_right _
    _ = -(b : ℤ) * ((a : ℤ) * Nat.gcdA a M) + b := by ring
    _ ≡ -(b : ℤ) * 1 + b [ZMOD (M : ℤ)] := (hinv.mul_left _).add_right _
    _ = 0 := by ring
  exact_mod_cast (Int.modEq_zero_iff_dvd.mp result)

theorem decimal_prefix_mod {s X C M : ℕ} (hC : 5 ^ s ∣ C) (hm : 0 < M)
    (hM : Nat.Coprime 2 M) (hdiv : 5 ^ s * M ∣ 10 ^ s * X + C) :
    X % M = linearResidue (2 ^ s) (C / 5 ^ s) M :=
  decimal_prefix_residue hC hM (linearResidue_lt hm) (linearResidue_dvd hm (hM.pow_left s)) hdiv

end Insolite98034

namespace Insolite98034

/-- Test a length and the multiplicities of the digits 1, 3, 5, 7, and 9. -/
abbrev ProfileTest := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Check the closed interval from zero to `bound`, without constructing a list. -/
def everyUpto (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | k + 1 => p (k + 1) && everyUpto p k

theorem everyUpto_iff {p : ℕ → Bool} (bound : ℕ) :
    everyUpto p bound = true ↔ ∀ i ≤ bound, p i = true := by
  induction bound with
  | zero => simp [everyUpto]
  | succ k ih =>
    rw [everyUpto, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hnext, hprev⟩ i hi
      by_cases he : i = k + 1
      · simpa [he] using hnext
      · exact hprev i (by omega)
    · intro h
      exact ⟨h _ (by omega), fun i hi => h i (by omega)⟩

/-- Check a block with the multiplicity `a` of 3 fixed, assuming `a ≤ L`. -/
def everyProfileAt (test : ProfileTest) (L a : ℕ) : Bool :=
  everyUpto (fun b =>
    everyUpto (fun c =>
      everyUpto (fun d => test L (L - a - b - c - d) a b c d)
        (L - a - b - c)) (L - a - b)) (L - a)

/-- Check each profile of total multiplicity `L` exactly once. -/
def everyProfile (test : ProfileTest) (L : ℕ) : Bool :=
  everyUpto (everyProfileAt test L) L

theorem everyProfileAt_iff (test : ProfileTest) {L a : ℕ} (ha : a ≤ L) :
    everyProfileAt test L a = true ↔ ∀ b c d, a + b + c + d ≤ L →
      test L (L - a - b - c - d) a b c d = true := by
  simp only [everyProfileAt, everyUpto_iff]
  constructor
  · intro h b c d hs
    exact h b (by omega) c (by omega) d (by omega)
  · intro h b hb c hc d hd
    exact h b c d (by omega)

theorem everyProfile_iff (test : ProfileTest) (L : ℕ) :
    everyProfile test L = true ↔ ∀ a b c d, a + b + c + d ≤ L →
      test L (L - a - b - c - d) a b c d = true := by
  rw [everyProfile, everyUpto_iff]
  constructor
  · intro h a b c d hs
    have ha : a ≤ L := by omega
    exact (everyProfileAt_iff test ha).1 (h a ha) b c d hs
  · intro h a ha
    exact (everyProfileAt_iff test ha).2 (h a)

theorem everyProfile_sound {test : ProfileTest} {L a b c d : ℕ}
    (h : everyProfile test L = true) (hs : a + b + c + d ≤ L) :
    test L (L - a - b - c - d) a b c d = true :=
  (everyProfile_iff test L).1 h a b c d hs

theorem everyProfile_of_total {test : ProfileTest} {L c1 a b c d : ℕ}
    (h : everyProfile test L = true) (hs : c1 + a + b + c + d = L) :
    test L c1 a b c d = true := by
  have h1 : L - a - b - c - d = c1 := by omega
  simpa only [h1] using (everyProfile_sound h (show a + b + c + d ≤ L by omega))

end Insolite98034

namespace Insolite98034

open OMA.S_oeis_a098034

/-- Count at most L successive divisions by five. -/
def fiveDepth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L+1, m => if 5 ∣ m then fiveDepth L (m / 5) + 1 else 0

theorem fiveDepth_le (L m : ℕ) : fiveDepth L m ≤ L := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih =>
    simp only [fiveDepth]
    split <;> first | exact Nat.succ_le_succ (ih _) | omega

theorem fiveDepth_dvd (L m : ℕ) : 5 ^ fiveDepth L m ∣ m := by
  induction L generalizing m with
  | zero => simp [fiveDepth]
  | succ L ih =>
    simp only [fiveDepth]
    split
    · rename_i hm
      rw [pow_succ]
      obtain ⟨v, hv⟩ := ih (m / 5)
      refine ⟨v, ?_⟩
      calc
        m = m / 5 * 5 := (Nat.div_mul_cancel hm).symm
        _ = _ := by conv_lhs => rw [hv]
                    ring
    · simp

def DigitCounts.fits (s c : DigitCounts) : Bool :=
  decide (s.c1 ≤ c.c1 ∧ s.c3 ≤ c.c3 ∧ s.c5 ≤ c.c5 ∧ s.c7 ≤ c.c7 ∧ s.c9 ≤ c.c9)

def DigitCounts.minusCounts (c s : DigitCounts) : DigitCounts :=
  ⟨c.c1 - s.c1, c.c3 - s.c3, c.c5 - s.c5, c.c7 - s.c7, c.c9 - s.c9⟩

@[simp] theorem DigitCounts.fits_addCounts (s r : DigitCounts) :
    s.fits (s.addCounts r) = true := by simp [DigitCounts.fits, DigitCounts.addCounts]

@[simp] theorem DigitCounts.addCounts_minus (s r : DigitCounts) :
    (s.addCounts r).minusCounts s = r := by cases r; simp [DigitCounts.addCounts, DigitCounts.minusCounts]

abbrev PrefixTest := DigitCounts → ℕ → ℕ → ℕ → Bool

/-- A successful test excludes all words of the given profile in a bounded residue class. -/
def SoundPrefixTest (test : PrefixTest) : Prop :=
  ∀ {c M R maxX X}, 0 < M → X % M = R → X ≤ maxX →
    (∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ)) →
    DigitCounts.ofWord (Nat.digits 10 X) = c → test c M R maxX = true → False

/-- Check a full profile, stripping its forced suffix before checking the remaining word. -/
def verifyClass (test : PrefixTest) (L : ℕ) (c : DigitCounts) : Bool :=
  if c.c5 = 0 ∨ c.c7 = 0 ∨ L % 2 ≠ 1 then true else
  let cap := upperAt L
  let D := c.divisor
  if cap < D ∨ c.digitSum % (D.gcd 9) ≠ 0 then true else
  let s := fiveDepth L D
  let tail := referenceDigits.take s
  let sc := DigitCounts.ofWord tail
  let C := Nat.ofDigits (10 : ℕ) tail
  if !sc.fits c || cap < C then true else
  let M := D / 5^s
  if 0 < M ∧ Nat.Coprime 2 M then
    test (c.minusCounts sc) M (linearResidue (2^s) (C/5^s) M) ((cap-C)/10^s)
  else false

theorem verifyClass_excludes (test : PrefixTest) (hsound : SoundPrefixTest test)
    {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n) (hb : n < proposedMinimum)
    (checked : verifyClass test (Nat.digits 10 n).length (DigitCounts.ofWord (Nat.digits 10 n)) = true) :
    False := by
  let L := (Nat.digits 10 n).length
  let c := DigitCounts.ofWord (Nat.digits 10 n)
  let D := c.divisor
  let s := fiveDepth L D
  let sc := DigitCounts.ofWord (referenceDigits.take s)
  let C := Nat.ofDigits (10 : ℕ) (referenceDigits.take s)
  let X := n / 10^s
  let M := D / 5^s
  have N : Necessary n L c := necessary_of_candidate h hf hb
  have hfirst : ¬ (c.c5 = 0 ∨ c.c7 = 0 ∨ L % 2 ≠ 1) := by
    obtain ⟨j, hj⟩ := N.length_odd
    have hfpos := N.five_pos
    have hspos := N.seven_pos
    omega
  have hsecond : ¬ (upperAt L < D ∨ c.digitSum % (D.gcd 9) ≠ 0) := by
    have hle := N.divisor_le
    have hmod := Nat.mod_eq_zero_of_dvd N.nine_dvd
    change D ≤ upperAt L at hle
    exact not_or.mpr ⟨Nat.not_lt_of_ge hle, not_not_intro hmod⟩
  have hpow : 5^s ∣ D := fiveDepth_dvd L D
  have sf := suffix_profile (fiveDepth_le L D) N.length_le N.digits_allowed (hpow.trans N.divisor_dvd)
  have hsplit : n = 10^s * X + C := sf.decompose
  have hcounts : c = sc.addCounts (DigitCounts.ofWord (Nat.digits 10 X)) := sf.counts
  have hfits : sc.fits c = true := by rw [hcounts, DigitCounts.fits_addCounts]
  have hsub : DigitCounts.ofWord (Nat.digits 10 X) = c.minusCounts sc := by
    rw [hcounts, DigitCounts.addCounts_minus]
  have hncap := N.le_upper
  have hc : C ≤ upperAt L := by omega
  have hthird : (!sc.fits c || decide (upperAt L < C)) = false := by simp [hfits, Nat.not_lt_of_ge hc]
  change verifyClass test L c = true at checked
  unfold verifyClass at checked
  rw [if_neg hfirst, if_neg hsecond] at checked
  change (if (!sc.fits c || decide (upperAt L < C)) then true else
    if 0 < M ∧ Nat.Coprime 2 M then
      test (c.minusCounts sc) M (linearResidue (2^s) (C/5^s) M) ((upperAt L-C)/10^s)
    else false) = true at checked
  rw [hthird] at checked
  simp only [Bool.false_eq_true, if_false] at checked
  split at checked
  · rename_i hM
    have hfac : 5^s * M = D := Nat.mul_div_cancel' hpow
    have hmod : X % M = linearResidue (2^s) (C/5^s) M :=
      decimal_prefix_mod sf.suffix_dvd hM.1 hM.2 (by rw [hfac, ← hsplit]; exact N.divisor_dvd)
    have hmax : X ≤ (upperAt L-C)/10^s := by
      apply (Nat.le_div_iff_mul_le (by positivity)).2
      rw [Nat.mul_comm]
      omega
    exact hsound hM.1 hmod hmax sf.quot_allowed hsub checked
  · contradiction

end Insolite98034

namespace Insolite98034

open OMA.S_oeis_a098034

/-- The proposed minimum is divisible by both 119 and 99225. -/
theorem witness_mem : IsInsolite 1111111111131111131111111111175 ∧
    5 ∈ Nat.digits 10 1111111111131111131111111111175 := by
  have digits : Nat.digits 10 1111111111131111131111111111175 =
      [5,7,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1] := by
    norm_num [Nat.digits_def']
  unfold IsInsolite sumSqDigits prodSqDigits
  rw [digits]
  decide +kernel

/-- First index `k` with `lo ≤ residue + k * modulus`, for positive modulus. -/
def firstIndex (lo residue modulus : ℕ) : ℕ :=
  if lo ≤ residue then 0 else (lo - 1 - residue) / modulus + 1

theorem firstIndex_le_iff {lo residue modulus k : ℕ} (hm : 0 < modulus) :
    firstIndex lo residue modulus ≤ k ↔ lo ≤ residue + k * modulus := by
  unfold firstIndex
  split_ifs with h
  · omega
  · rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hm]
    omega

/-- A path chooses one most-significant digit at each step. The state may
store a multiset, packed digit counters, or any further restrictions. -/
inductive DigitPath {σ : Type*} (base : ℕ) (moves : σ → List (ℕ × σ)) :
    ℕ → σ → ℕ → ℕ → Prop
  | leaf (st : σ) (p : ℕ) : DigitPath base moves 0 st p p
  | push {r st p x d st'} (hs : (d, st') ∈ moves st) (hd : d < base)
      (path : DigitPath base moves r st' (p * base + d) x) :
      DigitPath base moves (r + 1) st p x

theorem DigitPath.interval {σ : Type*} {base : ℕ} {moves : σ → List (ℕ × σ)}
    {r st p x} (path : DigitPath base moves r st p x) :
    p * base ^ r ≤ x ∧ x < (p + 1) * base ^ r := by
  induction path with
  | leaf => simp
  | @push r st p x d st' hs hd path ih =>
    rw [pow_succ', ← Nat.mul_assoc, ← Nat.mul_assoc]
    refine ⟨le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) ih.1, ?_⟩
    apply lt_of_lt_of_le ih.2 (Nat.mul_le_mul_right _ ?_)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Describe the remaining digits by any representation `Rep`. A proof that
`moves` can consume the head of any represented word gives an entire path. -/
theorem path_of_representation {σ : Type*} {base : ℕ} {moves : σ → List (ℕ × σ)}
    (Rep : σ → List ℕ → Prop)
    (step : ∀ {st d w}, Rep st (d :: w) → ∃ t, (d, t) ∈ moves st ∧ Rep t w)
    {st : σ} {w : List ℕ} (rep : Rep st w) (hd : ∀ d ∈ w, d < base) (p : ℕ) :
    DigitPath base moves w.length st p (p * base ^ w.length + Nat.ofDigits base w.reverse) := by
  induction w generalizing st p with
  | nil => simpa using (DigitPath.leaf (base := base) (moves := moves) st p)
  | cons d w ih =>
    obtain ⟨t, ht, rep'⟩ := step rep
    have path := DigitPath.push ht (hd d (by simp))
      (ih rep' (fun i hi => hd i (by simp [hi])) (p * base + d))
    have eq : p * base ^ (d :: w).length + Nat.ofDigits base (d :: w).reverse =
        (p * base + d) * base ^ w.length + Nat.ofDigits base w.reverse := by
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring
    rw [eq]
    exact path

end Insolite98034

namespace Insolite98034
namespace DigitCounts

/-- Remove one copy of a digit if that copy is still available. -/
def take? (c : DigitCounts) : ℕ → Option DigitCounts
  | 1 => if c.c1 = 0 then none else some {c with c1 := c.c1 - 1}
  | 3 => if c.c3 = 0 then none else some {c with c3 := c.c3 - 1}
  | 5 => if c.c5 = 0 then none else some {c with c5 := c.c5 - 1}
  | 7 => if c.c7 = 0 then none else some {c with c7 := c.c7 - 1}
  | 9 => if c.c9 = 0 then none else some {c with c9 := c.c9 - 1}
  | _ => none

theorem take_cons {d : ℕ} (hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (w : List ℕ) :
    (ofWord (d :: w)).take? d = some (ofWord w) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [ofWord, take?]

def moves (c : DigitCounts) : List (ℕ × DigitCounts) :=
  [1, 3, 5, 7, 9].filterMap (fun d => (c.take? d).map (fun c' => (d, c')))

theorem moves_cons {d : ℕ} (hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (w : List ℕ) :
    (d, ofWord w) ∈ (ofWord (d :: w)).moves := by
  apply List.mem_filterMap.mpr
  exact ⟨d, hd, by simp [take_cons hd]⟩

private theorem lt_ten {d : ℕ} (hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)) : d < 10 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

/-- All descendants realizing a given word constitute a path in the decimal digit tree. -/
theorem profilePath (w : List ℕ) (h : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (p : ℕ) :
    DigitPath 10 moves w.length (ofWord w) p (p * 10 ^ w.length + Nat.ofDigits 10 w.reverse) := by
  let Rep := fun (c : DigitCounts) (v : List ℕ) =>
    c = ofWord v ∧ ∀ d ∈ v, d ∈ ([1, 3, 5, 7, 9] : List ℕ)
  apply path_of_representation Rep ?_ (show Rep (ofWord w) w from ⟨rfl, h⟩)
    (fun d hd => lt_ten (h d hd)) p
  rintro _ d v ⟨rfl, hd⟩
  exact ⟨_, moves_cons (hd _ List.mem_cons_self) v, rfl, fun x hx => hd _ (List.mem_cons_of_mem _ hx)⟩

end DigitCounts

namespace DigitCounts

/-- The five multiplicities fit in five-digit base 32 for the lengths in this problem. -/
def countWeight (c : DigitCounts) : ℕ :=
  c.c1 + 32*c.c3 + 1024*c.c5 + 32768*c.c7 + 1048576*c.c9

def digitWeight : ℕ → ℕ
  | 1 => 1
  | 3 => 32
  | 5 => 1024
  | 7 => 32768
  | 9 => 1048576
  | _ => 33554432

private theorem countWeight_cons {d : ℕ} (w : List ℕ)
    (h : d ∈ ([1,3,5,7,9] : List ℕ)) :
    countWeight (ofWord (d::w)) = digitWeight d + countWeight (ofWord w) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [countWeight,ofWord,digitWeight] <;> omega

/-- The 100 packed entries give the two-digit increments. The 25 admissible
pairs are checked exhaustively in the next lemma. -/
def pairData : ℕ := 14888085409441193763910839065001322581876937390794455753965679901216026125137135580082042613535821691553484579862203277422556515469915823145108768267036417269099487981905472264861802119099429600962061207735809023772834225199942714689739810448374442664996101030565828706186440111822511484811305807328934413077103682502104947504712114405897141515966280019569795386087977527330453125718823396336842610860132537956939309302998711175638094534833645328890859080431889934010145222239420450469294366701549496174051099070743494443810427403441042160088410895386682923289900919461674249954751097977147336370084349874898607559736048303281631691645880755272633071108936692501919223012321047265478598112107310631485187464959011290009088398018144156227094736780184462664493343039249204567804477440

def pairWeight (z : ℕ) : ℕ := (pairData >>> (26*z)) &&& ((1 <<< 26)-1)

private theorem pairWeight_digits {a b : ℕ}
    (ha : a ∈ ([1,3,5,7,9] : List ℕ)) (hb : b ∈ ([1,3,5,7,9] : List ℕ)) :
    pairWeight (a+10*b) = digitWeight a + digitWeight b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def readPairs : ℕ → ℕ → ℕ → Bool
  | 0, _, budget => budget == 0
  | 1, x, budget => budget == digitWeight (x%10)
  | r+2, x, budget =>
    let w := pairWeight (x%100)
    if w ≤ budget then readPairs r (x/100) (budget-w) else false

def pairLowMatch (r x : ℕ) (c : DigitCounts) : Bool := readPairs r x (countWeight c)

private theorem oddMember_lt_ten {d : ℕ} (hd : d ∈ ([1,3,5,7,9] : List ℕ)) : d < 10 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega

theorem pairLowMatch_word : ∀ (w : List ℕ),
    (∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) → ∀ p : ℕ,
    pairLowMatch w.length (p * 10 ^ w.length + Nat.ofDigits 10 w) (ofWord w) = true
  | [], _, _ => by simp [pairLowMatch,readPairs,countWeight,ofWord]
  | [a], h, p => by
    have ha := h a List.mem_cons_self
    have hlt := oddMember_lt_ten ha
    have he : (p * 10 + a) % 10 = a := by omega
    simp only [pairLowMatch,List.length_cons,List.length_nil,zero_add,pow_one,Nat.ofDigits_singleton,
      readPairs,he,countWeight_cons [] ha]
    simp [countWeight,ofWord]
  | a::b::w,h,p => by
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : a + 10*b < 100 := by have := oddMember_lt_ten ha; have := oddMember_lt_ten hb; omega
    have he : p*10^((a::b::w).length)+Nat.ofDigits 10 (a::b::w) =
        a+10*b+100*(p*10^w.length+Nat.ofDigits 10 w) := by
      simp only [List.length_cons,pow_succ,Nat.ofDigits_cons]
      ring
    have hlow : (a+10*b+100*(p*10^w.length+Nat.ofDigits 10 w))%100=a+10*b := by omega
    have hhigh : (a+10*b+100*(p*10^w.length+Nat.ofDigits 10 w))/100=p*10^w.length+Nat.ofDigits 10 w := by omega
    have budget : countWeight (ofWord (a::b::w)) = digitWeight a+digitWeight b+countWeight (ofWord w) := by
      rw [countWeight_cons (b::w) ha,countWeight_cons w hb,Nat.add_assoc]
    have all := pairLowMatch_word w (fun d hd => h d (by simp [hd])) p
    rw [he]
    simp only [pairLowMatch,List.length_cons,readPairs,hlow,hhigh,pairWeight_digits ha hb,budget,
      Nat.le_add_right,if_true,Nat.add_sub_cancel_left]
    exact all

/-- Form the admissible transitions directly in digit order. -/
def directMoves (c : DigitCounts) : List (ℕ × DigitCounts) :=
  let rest := if c.c9 = 0 then [] else [(9,{c with c9:=c.c9-1})]
  let rest := if c.c7 = 0 then rest else (7,{c with c7:=c.c7-1}) :: rest
  let rest := if c.c5 = 0 then rest else (5,{c with c5:=c.c5-1}) :: rest
  let rest := if c.c3 = 0 then rest else (3,{c with c3:=c.c3-1}) :: rest
  if c.c1 = 0 then rest else (1,{c with c1:=c.c1-1}) :: rest

theorem directMoves_eq (c : DigitCounts) : directMoves c = moves c := by
  by_cases h1 : c.c1=0 <;> by_cases h3 : c.c3=0 <;> by_cases h5 : c.c5=0 <;>
    by_cases h7 : c.c7=0 <;> by_cases h9 : c.c9=0 <;> simp [directMoves,moves,take?,h1,h3,h5,h7,h9]

theorem directMoves_cons {d : ℕ} (hd : d ∈ ([1,3,5,7,9] : List ℕ)) (w : List ℕ) :
    (d, ofWord w) ∈ (ofWord (d::w)).directMoves := by
  rw [directMoves_eq]
  exact moves_cons hd w

end DigitCounts

/-- Search a capped decimal prefix. For at most twelve progression points,
checking just the low places suffices. Otherwise branch on the next digit. -/
def visitProfile (M R maxX : ℕ) : ℕ → DigitCounts → ℕ → Bool
  | 0, _, p => !(decide (p ≤ maxX ∧ p % M = R))
  | r + 1, c, p =>
    let k := 10 ^ (r + 1)
    let low := firstIndex (p * k) R M
    let high := firstIndex (min ((p + 1) * k) (maxX + 1)) R M
    if high - low ≤ 12 then
      (List.range (high - low)).all fun j => !(DigitCounts.pairLowMatch (r + 1) (R + (low + j) * M) c)
    else c.directMoves.all fun (d, c') => visitProfile M R maxX r c' (p * 10 + d)

def clearProfile (c : DigitCounts) (M R maxX : ℕ) : Bool := visitProfile M R maxX c.total c 0

/-- No word below the cap and in the given residue class can survive a successful search. -/
theorem visitProfile_sound {M R maxX X : ℕ} (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (p : ℕ)
    (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hcheck : visitProfile M R maxX w.length (DigitCounts.ofWord w) p = true) : False := by
  induction w generalizing p with
  | nil =>
    simp at he
    subst X
    simp [visitProfile, hx, hr] at hcheck
  | cons d w ih =>
    have hb := (DigitCounts.profilePath (d :: w) hw p).interval
    rw [← he] at hb
    simp only [List.length_cons] at hb hcheck
    simp only [visitProfile] at hcheck
    split at hcheck
    · let lo := firstIndex (p * 10 ^ (w.length + 1)) R M
      let hi := firstIndex (min ((p + 1) * 10 ^ (w.length + 1)) (maxX + 1)) R M
      have repr : R + X / M * M = X := by
        have h := Nat.mod_add_div X M
        rwa [hr, Nat.mul_comm M] at h
      have hlo : lo ≤ X / M := (firstIndex_le_iff hM).2 (by rw [repr]; exact hb.1)
      have hhi : X / M < hi := by
        apply Nat.lt_of_not_ge
        intro hv
        have hle := (firstIndex_le_iff hM).1 (show hi ≤ X / M from hv)
        rw [repr] at hle
        have hm : X < min ((p + 1) * 10 ^ (w.length + 1)) (maxX + 1) := lt_min hb.2 (by omega)
        omega
      have hj : X / M - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
      have test := List.all_eq_true.mp hcheck (X / M - lo) hj
      change (!DigitCounts.pairLowMatch (w.length + 1) (R + (lo + (X / M - lo)) * M)
        (DigitCounts.ofWord (d :: w))) = true at test
      have hk : lo + (X / M - lo) = X / M := by omega
      rw [hk, repr] at test
      have hl := DigitCounts.pairLowMatch_word (d :: w).reverse
        (fun x h => hw x (List.mem_reverse.mp h)) p
      rw [List.length_reverse, DigitCounts.ofWord_reverse, ← he, List.length_cons] at hl
      simp [hl] at test
    · have hd := hw d List.mem_cons_self
      have hc := (List.all_eq_true.mp hcheck) (d, DigitCounts.ofWord w) (DigitCounts.directMoves_cons hd w)
      apply ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (p*10+d) ?_ hc
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

theorem clearProfile_sound {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1, 3, 5, 7, 9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : clearProfile c M R maxX = true) : False := by
  subst c
  apply visitProfile_sound hM hr hx (Nat.digits 10 X).reverse
    (fun d h => hd _ (List.mem_reverse.mp h)) 0
  · simp [Nat.ofDigits_digits]
  · simpa only [List.length_reverse, DigitCounts.ofWord_reverse, clearProfile,
      DigitCounts.total_ofWord hd] using hcheck

end Insolite98034

namespace Insolite98034

/-- Exhaustion of all multiplicity profiles for a fixed number of digits. -/
def testLength (test : PrefixTest) (L : ℕ) : Bool :=
  everyProfile (fun l e a b c d => verifyClass test l ⟨e,a,b,c,d⟩) L

theorem even_length_clear (test : PrefixTest) {L : ℕ} (he : Even L) :
    testLength test L = true := by
  obtain ⟨k, hk⟩ := he
  have hn : L % 2 ≠ 1 := by omega
  apply (everyProfile_iff _ _).2
  intro a b c d _
  simp [verifyClass, hn]


set_option maxRecDepth 20000 in
abbrev checked_length_1 : testLength clearProfile 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_3 : testLength clearProfile 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_5 : testLength clearProfile 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_7 : testLength clearProfile 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_9 : testLength clearProfile 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_11 : testLength clearProfile 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_13 : testLength clearProfile 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_15 : testLength clearProfile 15 = true := by decide +kernel

end Insolite98034

namespace Insolite98034


set_option maxRecDepth 20000 in
abbrev checked_length_17 : testLength clearProfile 17 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_19 : testLength clearProfile 19 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034


set_option maxRecDepth 20000 in
abbrev checked_length_21 : testLength clearProfile 21 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_31 : testLength clearProfile 31 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034
open OMA.S_oeis_a098034

/-- A residual digit profile and the progression on which it must be excluded. -/
structure Family where
  counts : DigitCounts
  modulus : ℕ
  residue : ℕ
  limit : ℕ
  deriving DecidableEq

/-- The key guides the search. The returned record is subsequently compared in full. -/
def Family.key (f : Family) : ℕ :=
  let c := f.counts
  let tag := ((((c.c1 * 32 + c.c3) * 32 + c.c5) * 32 + c.c7) * 32 + c.c9)
  let scale := 10 ^ 32
  ((tag * scale + f.modulus) * scale + f.residue) * scale + f.limit

def Family.valid (f : Family) : Prop :=
  ∀ {X : ℕ}, 0 < f.modulus → X % f.modulus = f.residue → X ≤ f.limit →
    (∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ)) →
    DigitCounts.ofWord (Nat.digits 10 X) = f.counts → False

theorem family_valid_of_check (test : PrefixTest) (hs : SoundPrefixTest test) (f : Family)
    (h : test f.counts f.modulus f.residue f.limit = true) : f.valid := by
  intro X hm hr hx hd hc
  exact hs hm hr hx hd hc h

inductive FamilyTree where
  | leaf (f : Family)
  | branch (pivot : ℕ) (lo hi : FamilyTree)

def FamilyTree.lookup : FamilyTree → ℕ → Family
  | .leaf f, _ => f
  | .branch pivot lo hi, key => if key ≤ pivot then lo.lookup key else hi.lookup key

def FamilyTree.valid : FamilyTree → Prop
  | .leaf f => f.valid
  | .branch _ lo hi => lo.valid ∧ hi.valid

theorem FamilyTree.lookup_valid (t : FamilyTree) (h : t.valid) (key : ℕ) :
    (t.lookup key).valid := by
  induction t with
  | leaf => exact h
  | branch pivot lo hi ihlo ihhi =>
    simp only [FamilyTree.lookup]
    split
    · exact ihlo h.1
    · exact ihhi h.2

def tableTest (t : FamilyTree) (c : DigitCounts) (M R limit : ℕ) : Bool :=
  let f : Family := ⟨c,M,R,limit⟩
  decide (t.lookup f.key = f)

theorem tableTest_sound (t : FamilyTree) (ht : t.valid) : SoundPrefixTest (tableTest t) := by
  intro c M R limit X hm hr hx hd hc h
  let f : Family := ⟨c,M,R,limit⟩
  have he : t.lookup f.key = f := of_decide_eq_true h
  have hv : (t.lookup f.key).valid := @FamilyTree.lookup_valid t ht f.key
  rw [he] at hv
  exact hv hm hr hx hd hc

/-- Different lengths may be discharged by different independently checked algorithms. -/
theorem minimum_of_profile_checks_by_length (test : ℕ → PrefixTest)
    (hsound : ∀ L, SoundPrefixTest (test L))
    (mem : IsInsolite proposedMinimum ∧ 5 ∈ Nat.digits 10 proposedMinimum)
    (checks : ∀ L ≤ 31, testLength (test L) L = true) :
    IsLeast {n : ℕ | IsInsolite n ∧ 5 ∈ Nat.digits 10 n} proposedMinimum := by
  refine ⟨mem, ?_⟩
  intro n hn
  by_contra! hb
  let ds := Nat.digits 10 n
  let c := DigitCounts.ofWord ds
  have h := necessary_of_candidate hn.1 hn.2 hb
  exact verifyClass_excludes (test ds.length) (hsound _) hn.1 hn.2 hb
    (everyProfile_of_total (checks ds.length h.length_le) h.total_eq)

end Insolite98034

namespace Insolite98034

def table23 : FamilyTree :=
(.branch 11632864000000000000003149484830081086770000000000000023621136225608150700000000000999999999999999999999
(.branch 9602176000000000000053380789893346442310000000000000300266943150073737900000000000009999999999999999999
(.branch 7667778000000000011600070866350275829590000000000029000177165875689573900000000000999999999999999999999
(.branch 6684675000000000031698486028373244363990000000000079246215070933110909900000000000999999999999999999999
(.branch 6425600000000000000000011486409248682270000000000000000084016802024052900000000000000000009999999999999
(.branch 4555808000000000000004943446081592522490000000000000036303432161695087000000000000000099999999999999999
(.leaf ⟨⟨4,11,1,1,0⟩,494344608159252249,363034321616950870,99999999999999999⟩)
(.branch 5571585000000000000017251617958210639710000000000000164429483664195159700000000000000099999999999999999
(.leaf ⟨⟨5,10,1,0,1⟩,1725161795821063971,1644294836641951597,99999999999999999⟩)
(.leaf ⟨⟨6,4,3,0,0⟩,1148640924868227,840168020240529,9999999999999⟩)))
(.branch 6554688000000000000006313234982116102110000000000000060173020923294098200000000000000099999999999999999
(.leaf ⟨⟨6,8,1,2,0⟩,631323498211610211,601730209232940982,99999999999999999⟩)
(.branch 6620193000000000000410306024772179366670000000000003333736451273957354100000000000009999999999999999999
(.leaf ⟨⟨6,10,1,1,1⟩,41030602477217936667,33337364512739573541,9999999999999999999⟩)
(.leaf ⟨⟨6,12,0,0,3⟩,3169848602837324436399,792462150709331109099,999999999999999999999⟩))))
(.branch 7603296000000000000150151617966468931470000000000001219981895977560068100000000000009999999999999999999
(.branch 6782976000000000000004338126153234254430000000000000010845315383085636000000000000999999999999999999999
(.leaf ⟨⟨6,15,0,0,0⟩,433812615323425443,108453153830856360,999999999999999999999⟩)
(.branch 7570465000000000000002868419331294426630000000000000007619238848750820700000000000000099999999999999999
(.leaf ⟨⟨7,7,1,1,1⟩,286841933129442663,76192388487508207,99999999999999999⟩)
(.leaf ⟨⟨7,8,1,3,0⟩,15015161796646893147,12199818959775600681,9999999999999999999⟩)))
(.branch 7635104000000000021824960901109505446230000000000054562402252773763615500000000000999999999999999999999
(.leaf ⟨⟨7,9,0,5,0⟩,2182496090110950544623,545624022527737636155,999999999999999999999⟩)
(.branch 7635970000000000000398603172823919517510000000000002242142847134547285900000000000009999999999999999999
(.leaf ⟨⟨7,9,1,0,2⟩,39860317282391951751,22421428471345472859,9999999999999999999⟩)
(.leaf ⟨⟨7,10,0,2,2⟩,1160007086635027582959,290001771658756895739,999999999999999999999⟩)))))
(.branch 8650881000000000004245049558010518559190000000000010612623895026296397900000000000999999999999999999999
(.branch 8553568000000000000001049698950531613830000000000000002788262837349599200000000000000099999999999999999
(.branch 8424480000000000000000004083563048050710000000000000000020776722148773600000000000000000009999999999999
(.leaf ⟨⟨8,1,3,1,0⟩,408356304805071,207767221487736,9999999999999⟩)
(.branch 8521760000000000000000324740932962410790000000000000001737871399056651400000000000000000999999999999999
(.leaf ⟨⟨8,4,2,1,0⟩,32474093296241079,17378713990566514,999999999999999⟩)
(.leaf ⟨⟨8,5,1,3,0⟩,104969895053161383,27882628373495992,99999999999999999⟩)))
(.branch 8586242000000000000001670234617136702610000000000000007046302291045464100000000000000099999999999999999
(.leaf ⟨⟨8,6,1,0,2⟩,167023461713670261,70463022910454641,99999999999999999⟩)
(.branch 8619073000000000000145868955639419411910000000000000820512875471734191900000000000009999999999999999999
(.leaf ⟨⟨8,7,1,2,1⟩,14586895563941941191,8205128754717341919,9999999999999999999⟩)
(.leaf ⟨⟨8,8,0,4,1⟩,424504955801051855919,106126238950262963979,999999999999999999999⟩))))
(.branch 9440257000000000000000000791046777054870000000000000000004519163716573200000000000000000009999999999999
(.branch 8683555000000000000064264799060702792370000000000000481985992955270942700000000000999999999999999999999
(.leaf ⟨⟨8,9,0,1,3⟩,6426479906070279237,4819859929552709427,999999999999999999999⟩)
(.branch 8781856000000000000001620690827847205590000000000000004051727069618013900000000000999999999999999999999
(.leaf ⟨⟨8,12,0,1,0⟩,162069082784720559,40517270696180139,999999999999999999999⟩)
(.leaf ⟨⟨9,0,3,0,1⟩,79104677705487,45191637165732,9999999999999⟩)))
(.branch 9537537000000000000000001799076147383970000000000000000004146308308423900000000000000000999999999999999
(.leaf ⟨⟨9,3,2,0,1⟩,179907614738397,41463083084239,999999999999999⟩)
(.branch 9569345000000000000000611222880009941010000000000000002578596525041938600000000000000099999999999999999
(.leaf ⟨⟨9,4,1,2,1⟩,61122288000994101,25785965250419386,99999999999999999⟩)
(.leaf ⟨⟨9,5,1,4,0⟩,5338078989334644231,3002669431500737379,9999999999999999999⟩))))))
(.branch 10649761000000000000008606318188322369970000000000000064547386412417774700000000000999999999999999999999
(.branch 10519652000000000001579305572105149122570000000000014805989738485773024000000000000009999999999999999999
(.branch 9666658000000000000023517723295952965170000000000000176382924719647238700000000000999999999999999999999
(.branch 9633984000000000001553477212129744712790000000000003883693030324361781900000000000999999999999999999999
(.leaf ⟨⟨9,6,0,6,0⟩,155347721212974471279,38836930303243617819,999999999999999999999⟩)
(.branch 9634850000000000000028256981923177011270000000000000158945523317870688300000000000009999999999999999999
(.leaf ⟨⟨9,6,1,1,2⟩,2825698192317701127,1589455233178706883,9999999999999999999⟩)
(.leaf ⟨⟨9,7,0,3,2⟩,2351772329595296517,1763829247196472387,999999999999999999999⟩)))
(.branch 9699332000000000000434922368525415601110000000000001087305921313539002700000000000999999999999999999999
(.leaf ⟨⟨9,8,0,0,4⟩,43492236852541560111,10873059213135390027,999999999999999999999⟩)
(.branch 9797633000000000000000327570249296758230000000000000000818925623241895500000000000999999999999999999999
(.leaf ⟨⟨9,11,0,0,1⟩,32757024929675823,8189256232418955,999999999999999999999⟩)
(.leaf ⟨⟨10,1,1,3,4⟩,157930557210514912257,148059897384857730240,9999999999999999999⟩))))
(.branch 10584134000000000033669811261726670679390000000000084174528154316676698400000000000999999999999999999999
(.branch 10520640000000000000000000658372478260770000000000000000006455136407947300000000000000000999999999999999
(.leaf ⟨⟨10,1,2,2,0⟩,65837247826077,64551364079473,999999999999999⟩)
(.branch 10552448000000000000000223677203917675410000000000000000943638204027693100000000000000099999999999999999
(.leaf ⟨⟨10,2,1,4,0⟩,22367720391767541,9436382040276931,99999999999999999⟩)
(.leaf ⟨⟨10,3,0,2,6⟩,3366981126172667067939,841745281543166766984,999999999999999999999⟩)))
(.branch 10585122000000000000000118293100870298130000000000000000499049019296570200000000000000099999999999999999
(.leaf ⟨⟨10,3,1,1,2⟩,11829310087029813,4990490192965702,99999999999999999⟩)
(.branch 10617953000000000000010340651363747600070000000000000058166163921080250300000000000009999999999999999999
(.leaf ⟨⟨10,4,1,3,1⟩,1034065136374760007,581661639210802503,9999999999999999999⟩)
(.leaf ⟨⟨10,5,0,5,1⟩,860631818832236997,645473864124177747,999999999999999999999⟩)))))
(.branch 11536417000000000000000004455641685686310000000000000000001566436530124000000000000000000999999999999999
(.branch 10748928000000000000000004167090905479110000000000000000023439886343319900000000000009999999999999999999
(.branch 10650627000000000000005459088983527343430000000000000030707375532341306700000000000009999999999999999999
(.leaf ⟨⟨10,5,1,0,3⟩,545908898352734343,307073755323413067,9999999999999999999⟩)
(.branch 10682435000000000000159159976654400679510000000000000397899941636001698700000000000999999999999999999999
(.leaf ⟨⟨10,6,0,2,3⟩,15915997665440067951,3978999416360016987,999999999999999999999⟩)
(.leaf ⟨⟨10,8,1,0,0⟩,416709090547911,234398863433199,9999999999999999999⟩)))
(.branch 10780736000000000000000119874435080249430000000000000000299686087700623500000000000999999999999999999999
(.leaf ⟨⟨10,9,0,2,0⟩,11987443508024943,2996860877006235,999999999999999999999⟩)
(.branch 11534656000000000000899258841174087251270000000000002248147102935218128100000000000999999999999999999999
(.leaf ⟨⟨11,0,0,10,0⟩,89925884117408725127,22481471029352181281,999999999999999999999⟩)
(.leaf ⟨⟨11,0,2,1,1⟩,445564168568631,15664365301240,999999999999999⟩))))
(.branch 11599911000000000031989039593985213032790000000000079972598984963032581900000000000999999999999999999999
(.branch 11567237000000000012321477951441203520990000000000030803694878603008802400000000000999999999999999999999
(.leaf ⟨⟨11,1,0,4,5⟩,1232147795144120352099,308036948786030088024,999999999999999999999⟩)
(.branch 11568225000000000000000043289397224445330000000000000000182627144540628700000000000000099999999999999999
(.leaf ⟨⟨11,1,1,3,1⟩,4328939722444533,1826271445406287,99999999999999999⟩)
(.leaf ⟨⟨11,2,0,1,7⟩,3198903959398521303279,799725989849630325819,999999999999999999999⟩)))
(.branch 11600899000000000000000001522295201632590000000000000000004995031130356900000000000000099999999999999999
(.leaf ⟨⟨11,2,1,0,3⟩,152229520163259,49950311303569,99999999999999999⟩)
(.branch 11601056000000000000003784164597524460870000000000000021285925861075092300000000000009999999999999999999
(.leaf ⟨⟨11,2,1,5,0⟩,378416459752446087,212859258610750923,9999999999999999999⟩)
(.leaf ⟨⟨11,3,0,7,0⟩,314948483008108677,236211362256081507,999999999999999999999⟩)))))))
(.branch 13763585000000000000000000060557696635590000000000000000000340637043575100000000000009999999999999999999
(.branch 12649507000000000000000055002524608482570000000000000000515648668204524000000000000009999999999999999999
(.branch 12583014000000000011706399034470125970390000000000029265997586175314925900000000000999999999999999999999
(.branch 11698212000000000000030698189864704182870000000000000076745474661760457100000000000999999999999999999999
(.branch 11633730000000000000001997755319227122630000000000000011237373670652564700000000000009999999999999999999
(.leaf ⟨⟨11,3,1,2,2⟩,199775531922712263,112373736706525647,9999999999999999999⟩)
(.branch 11665538000000000000058244643186589853910000000000000145611607966474634700000000000999999999999999999999
(.leaf ⟨⟨11,4,0,4,2⟩,5824464318658985391,1456116079664746347,999999999999999999999⟩)
(.leaf ⟨⟨11,5,0,1,4⟩,3069818986470418287,767454746617604571,999999999999999999999⟩)))
(.branch 11699200000000000000000000005884917227910000000000000000000015631811386600000000000000099999999999999999
(.leaf ⟨⟨11,5,1,0,0⟩,588491722791,156318113866,99999999999999999⟩)
(.branch 11796513000000000000000003432425432188410000000000000000025743190741413000000000000999999999999999999999
(.leaf ⟨⟨11,8,0,1,1⟩,343242543218841,257431907414130,999999999999999999999⟩)
(.leaf ⟨⟨12,0,0,3,6⟩,1170639903447012597039,292659975861753149259,999999999999999999999⟩))))
(.branch 12615688000000000006071661541397607775830000000000015179153853494019439500000000000999999999999999999999
(.branch 12583200000000000000420505243388415245270000000000001051263108471038113100000000000999999999999999999999
(.leaf ⟨⟨12,0,0,9,0⟩,42050524338841524527,10512631084710381131,999999999999999999999⟩)
(.branch 12584002000000000000000000557084404682190000000000000000001827933202863400000000000000099999999999999999
(.leaf ⟨⟨12,0,1,2,2⟩,55708440468219,18279332028634,99999999999999999⟩)
(.leaf ⟨⟨12,1,0,0,8⟩,607166154139760777583,151791538534940194395,999999999999999999999⟩)))
(.branch 12616833000000000000000731079183274549830000000000000004112320405919342700000000000009999999999999999999
(.leaf ⟨⟨12,1,1,4,1⟩,73107918327454983,41123204059193427,9999999999999999999⟩)
(.branch 12648641000000000000021314645372809364310000000000000053286613432023410700000000000999999999999999999999
(.leaf ⟨⟨12,2,0,6,1⟩,2131464537280936431,532866134320234107,999999999999999999999⟩)
(.leaf ⟨⟨12,2,1,1,3⟩,5500252460848257,5156486682045240,9999999999999999999⟩)))))
(.branch 13631744000000000000007800101133991050710000000000000019500252834977626700000000000999999999999999999999
(.branch 12747808000000000000000000060979554501390000000000000000000495458880323700000000000009999999999999999999
(.branch 12681315000000000000011234012172710675670000000000000028085030431776689100000000000999999999999999999999
(.leaf ⟨⟨12,3,0,3,3⟩,1123401217271067567,280850304317766891,999999999999999999999⟩)
(.branch 12713989000000000000005907474115644579030000000000000014768685289111447500000000000999999999999999999999
(.leaf ⟨⟨12,4,0,0,5⟩,590747411564457903,147686852891114475,999999999999999999999⟩)
(.leaf ⟨⟨12,5,1,1,0⟩,6097955450139,4954588803237,9999999999999999999⟩)))
(.branch 12779616000000000000000001256097159378810000000000000000009420728695341000000000000999999999999999999999
(.leaf ⟨⟨12,6,0,3,0⟩,125609715937881,94207286953410,999999999999999999999⟩)
(.branch 12812290000000000000000004782159673815510000000000000000011955399184538700000000000999999999999999999999
(.leaf ⟨⟨12,7,0,0,2⟩,478215967381551,119553991845387,999999999999999999999⟩)
(.leaf ⟨⟨13,0,0,8,0⟩,780010113399105071,195002528349776267,999999999999999999999⟩))))
(.branch 13665284000000000000000014807780597698830000000000000000120313217356302900000000000009999999999999999999
(.branch 13632610000000000000000020128191066143370000000000000000188701791245094000000000000009999999999999999999
(.leaf ⟨⟨13,0,1,3,2⟩,2012819106614337,1887017912450940,9999999999999999999⟩)
(.branch 13664418000000000000004111090264697200470000000000000010277725661743001100000000000999999999999999999999
(.leaf ⟨⟨13,1,0,5,2⟩,411109026469720047,102777256617430011,999999999999999999999⟩)
(.leaf ⟨⟨13,1,1,0,4⟩,1480778059769883,1203132173563029,9999999999999999999⟩)))
(.branch 13697092000000000000002161841998424422230000000000000005404604996061055500000000000999999999999999999999
(.leaf ⟨⟨13,2,0,2,4⟩,216184199842442223,54046049960610555,999999999999999999999⟩)
(.branch 13698080000000000000000000001288749739410000000000000000000005436912963100000000000000099999999999999999
(.leaf ⟨⟨13,2,1,1,0⟩,128874973941,54369129631,99999999999999999⟩)
(.leaf ⟨⟨13,4,1,0,1⟩,6055769663559,3406370435751,9999999999999999999⟩))))))
(.branch 15794273000000000000000000025341315771870000000000000000000063353289429600000000000999999999999999999999
(.branch 14746688000000000000000000022161108005190000000000000000000124656232529100000000000009999999999999999999
(.branch 14680288000000000000000143233930754980310000000000000000358084826887450700000000000999999999999999999999
(.branch 13795393000000000000000001750032826829910000000000000000004375082067074700000000000999999999999999999999
(.leaf ⟨⟨13,5,0,2,1⟩,175003282682991,43750820670747,999999999999999999999⟩)
(.branch 14680195000000000000000791126754796073430000000000000001977816886990183500000000000999999999999999999999
(.leaf ⟨⟨14,0,0,4,3⟩,79112675479607343,19778168869901835,999999999999999999999⟩)
(.leaf ⟨⟨14,0,0,7,0⟩,14323393075498031,3580848268874507,999999999999999999999⟩)))
(.branch 14712869000000000000000415156041907861590000000000000001037890104769653900000000000999999999999999999999
(.leaf ⟨⟨14,1,0,1,5⟩,41515604190786159,10378901047696539,999999999999999999999⟩)
(.branch 14713857000000000000000000000255458374290000000000000000000001077715016500000000000000099999999999999999
(.leaf ⟨⟨14,1,1,0,1⟩,25545837429,10777150165,99999999999999999⟩)
(.leaf ⟨⟨14,2,1,2,0⟩,2216110800519,1246562325291,9999999999999999999⟩))))
(.branch 15728646000000000000000003182980876140870000000000000000007957452190352100000000000999999999999999999999
(.branch 14778496000000000000000000640425059780310000000000000000001601062649450700000000000999999999999999999999
(.leaf ⟨⟨14,3,0,4,0⟩,64042505978031,16010626494507,999999999999999999999⟩)
(.branch 14811170000000000000000000069247968671070000000000000000000173119921677600000000000999999999999999999999
(.leaf ⟨⟨14,4,0,1,2⟩,6924796867107,1731199216776,999999999999999999999⟩)
(.leaf ⟨⟨15,0,0,0,6⟩,318298087614087,79574521903521,999999999999999999999⟩)))
(.branch 15728832000000000000000002597594369011670000000000000000006493985922529100000000000999999999999999999999
(.leaf ⟨⟨15,0,0,6,0⟩,259759436901167,64939859225291,999999999999999999999⟩)
(.branch 15762465000000000000000000000012759898410000000000000000000000119624047500000000000009999999999999999999
(.leaf ⟨⟨15,1,1,1,1⟩,1275989841,1196240475,9999999999999999999⟩)
(.leaf ⟨⟨15,2,0,3,1⟩,2534131577187,633532894296,999999999999999999999⟩)))))
(.branch 17825827000000000000000000004887041091030000000000000000000012217602727500000000000999999999999999999999
(.branch 16777376000000000000000000009273662424670000000000000000000023184156061600000000000999999999999999999999
(.branch 15826947000000000000000000068151138219990000000000000000000170377845549900000000000999999999999999999999
(.leaf ⟨⟨15,3,0,0,3⟩,6815113821999,1703778455499,999999999999999999999⟩)
(.branch 15925248000000000000000000000037238070870000000000000000000000093095177100000000000999999999999999999999
(.leaf ⟨⟨15,6,0,0,0⟩,3723807087,930951771,999999999999999999999⟩)
(.leaf ⟨⟨16,0,0,5,0⟩,927366242467,231841560616,999999999999999999999⟩)))
(.branch 16778242000000000000000000000860121315270000000000000000000004838182398300000000000009999999999999999999
(.leaf ⟨⟨16,0,1,0,2⟩,86012131527,48381823983,9999999999999999999⟩)
(.branch 16810050000000000000000000024939930325590000000000000000000062349825813900000000000999999999999999999999
(.leaf ⟨⟨16,1,0,2,2⟩,2493993032559,623498258139,999999999999999999999⟩)
(.leaf ⟨⟨17,0,0,1,3⟩,488704109103,122176027275,999999999999999999999⟩))))
(.branch 18874464000000000000000000000013777874390000000000000000000000034444685900000000000999999999999999999999
(.branch 17825920000000000000000000000115814852090000000000000000000000868611390600000000000999999999999999999999
(.leaf ⟨⟨17,0,0,4,0⟩,11581485209,8686113906,999999999999999999999⟩)
(.branch 17924128000000000000000000000002923049430000000000000000000000007307623500000000000999999999999999999999
(.leaf ⟨⟨17,3,0,1,0⟩,292304943,73076235,999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,3,0⟩,1377787439,344446859,999999999999999999999⟩)))
(.branch 19923008000000000000000000000000224709590000000000000000000000000561773900000000000999999999999999999999
(.branch 18939905000000000000000000000000614043990000000000000000000000001535109900000000000999999999999999999999
(.leaf ⟨⟨18,2,0,0,1⟩,61404399,15351099,999999999999999999999⟩)
(.leaf ⟨⟨19,0,0,2,0⟩,22470959,5617739,999999999999999999999⟩))
(.branch 20971552000000000000000000000000003433430000000000000000000000000008583500000000000999999999999999999999
(.leaf ⟨⟨20,0,0,1,0⟩,343343,85835,999999999999999999999⟩)
(.leaf ⟨⟨21,0,0,0,0⟩,931,232,999999999999999999999⟩))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_23 : testLength (tableTest table23) 23 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

/-- Rotate a bit mask toward higher indices, wrapping at the specified width. -/
def rotateBits (width shift bits : ℕ) : ℕ :=
  ((bits <<< shift) % (2 ^ width)) ||| (bits >>> (width - shift))

theorem rotateBits_contains {T s i bits : ℕ} (hs : s < T) (hi : i < T)
    (h : bits.testBit i = true) :
    (rotateBits T s bits).testBit ((i + s) % T) = true := by
  unfold rotateBits
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hlt : i + s < T
  · left
    simpa [Nat.mod_eq_of_lt hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hlt] using h
  · right
    rw [Nat.mod_eq_sub_mod (by omega : T ≤ i + s), Nat.mod_eq_of_lt (by omega),
      Nat.testBit_shiftRight, show T - s + (i + s - T) = i by omega]
    exact h

/-- Add one freely chosen digit to the low decimal word. -/
def shiftUnion (T weight bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => rotateBits T ((weight * d) % T) bits ||| shiftUnion T weight bits ds

theorem shiftUnion_contains (T weight bits s d : ℕ) {ds : List ℕ} (hT : 0 < T)
    (hd : d ∈ ds) (hbits : bits.testBit (s % T) = true) :
    (shiftUnion T weight bits ds).testBit ((s + weight * d) % T) = true := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [shiftUnion, Nat.testBit_or, Bool.or_eq_true]
      left
      rw [Nat.add_mod]
      exact rotateBits_contains (Nat.mod_lt _ hT) (Nat.mod_lt _ hT) hbits
    · rw [shiftUnion, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (ih hd)

/-- Successively add the allowed digits in the units, tens, ... places. -/
def digitsMask (T : ℕ) (allowed : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | n + 1, w, bits => digitsMask T allowed n (10 * w) (shiftUnion T w bits allowed)

theorem digitsMask_contains (T : ℕ) (allowed word : List ℕ) (hT : 0 < T)
    (hw : ∀ d ∈ word, d ∈ allowed) (s weight bits : ℕ) (h : bits.testBit (s % T) = true) :
    (digitsMask T allowed word.length weight bits).testBit
      ((s + weight * Nat.ofDigits 10 word) % T) = true := by
  induction word generalizing s weight bits with
  | nil => simpa [digitsMask] using h
  | cons d word ih =>
    have hs := shiftUnion_contains T weight bits s d hT (hw d (by simp)) h
    have ht := ih (fun a ha => hw a (by simp [ha])) (s + weight * d)
      (10 * weight) (shiftUnion T weight bits allowed) hs
    rw [List.length_cons, digitsMask, Nat.ofDigits_cons]
    rw [show s + weight * (d + 10 * Nat.ofDigits 10 word) =
      s + weight * d + 10 * weight * Nat.ofDigits 10 word by ring]
    exact ht

/-- A mask on progression indices: the first bit represents minus residue times inverse. -/
def progressionMask (T inv residue digits : ℕ) (allowed : List ℕ) : ℕ :=
  let start := T - residue * inv % T
  digitsMask T allowed digits inv (1 <<< (start % T))

/-- Every progression index with an allowed low decimal word is marked. The modulus
inverse is needed only modulo the power of ten on which the mask is built. -/
theorem progression_index_marked {T modulus residue inv j : ℕ} (hT : 0 < T)
    (hinv : modulus * inv ≡ 1 [MOD T]) {allowed word : List ℕ}
    (hw : ∀ d ∈ word, d ∈ allowed)
    (hword : Nat.ofDigits 10 word ≡ residue + j * modulus [MOD T]) :
    (progressionMask T inv residue word.length allowed).testBit (j % T) = true := by
  let s := T - residue * inv % T
  have hstart : (1 <<< (s % T)).testBit (s % T) = true := by simp
  have marked := digitsMask_contains T allowed word hT hw s inv _ hstart
  have hs : s + residue * inv ≡ 0 [MOD T] := by
    calc
      s + residue * inv ≡ s + residue * inv % T [MOD T] :=
        (Nat.mod_modEq _ _).symm.add_left _
      _ = T := by dsimp [s]; have := Nat.mod_lt (residue * inv) hT; omega
      _ ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl T)
  have hindex : s + inv * Nat.ofDigits 10 word ≡ j [MOD T] := by
    calc
      s + inv * Nat.ofDigits 10 word ≡ s + inv * (residue + j * modulus) [MOD T] :=
        (hword.mul_left inv).add_left s
      _ = (s + residue * inv) + j * (modulus * inv) := by ring
      _ ≡ 0 + j * 1 [MOD T] := hs.add (hinv.mul_left j)
      _ = j := by simp
  rwa [show (s + inv * Nat.ofDigits 10 word) % T = j % T from hindex] at marked

/-- Read a consecutive window of the periodic mask, including a possible wrap. -/
def bitsWindow (T bits start count : ℕ) : ℕ :=
  let low := bits % 2 ^ T
  ((low ||| (low <<< T)) >>> (start % T)) % 2 ^ count

theorem bitsWindow_contains {T bits start count i : ℕ} (hT : 0 < T)
    (hcount : count ≤ T) (hi : i < count) (hb : bits.testBit ((start + i) % T) = true) :
    (bitsWindow T bits start count).testBit i = true := by
  have hstart := Nat.mod_lt start hT
  have hj : (start + i) % T = (start % T + i) % T := by simp
  rw [hj] at hb
  simp only [bitsWindow, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
    Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true]
  by_cases hlow : start % T + i < T
  · left
    simpa [Nat.testBit_mod_two_pow, Nat.mod_eq_of_lt hlow, hlow] using hb
  · right
    have hwrap : start % T + i - T < T := by omega
    rw [Nat.mod_eq_sub_mod (by omega : T ≤ start % T + i), Nat.mod_eq_of_lt hwrap] at hb
    simpa [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, show T ≤ start % T + i by omega,
      hwrap] using hb

/-- Recursively split a bit window into halves. A zero half finishes immediately. -/
def checkBitTree (test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, start, bits => bits == 0 || test start
  | k + 1, start, bits =>
    if bits = 0 then true
    else
      let half := 2 ^ k
      checkBitTree test k start (bits % 2 ^ half) &&
        checkBitTree test k (start + half) (bits >>> half)

theorem checkBitTree_sound {test : ℕ → Bool} {k start bits i : ℕ}
    (hc : checkBitTree test k start bits = true) (hi : i < 2 ^ k) (hb : bits.testBit i = true) :
    test (start + i) = true := by
  induction k generalizing start bits i with
  | zero =>
    have hn : bits ≠ 0 := by rintro rfl; simp at hb
    have he : i = 0 := by simpa using hi
    simpa [checkBitTree, hn, he] using hc
  | succ k ih =>
    have hn : bits ≠ 0 := by rintro rfl; simp at hb
    simp only [checkBitTree, hn, if_false, Bool.and_eq_true] at hc
    by_cases hlow : i < 2 ^ k
    · exact ih hc.1 hlow
        (by simpa [Nat.testBit_mod_two_pow, hlow] using hb)
    · have he : 2 ^ k + (i - 2 ^ k) = i := by omega
      have hhigh : i - 2 ^ k < 2 ^ k := by rw [pow_succ] at hi; omega
      have hb' : (bits >>> (2 ^ k)).testBit (i - 2 ^ k) = true := by
        simpa [Nat.testBit_shiftRight, he] using hb
      have ht := ih hc.2 hhigh hb'
      simpa [Nat.add_assoc, he] using ht

theorem marked_tree_window_sound {T bits start count height j : ℕ} (hT : 0 < T)
    (hperiod : count ≤ T) (hsize : count ≤ 2 ^ height) (hl : start ≤ j)
    (hr : j < start + count) (test : ℕ → Bool) (hmarked : bits.testBit (j % T) = true)
    (hcheck : checkBitTree test height start (bitsWindow T bits start count) = true) :
    test j = true := by
  have hi : j - start < count := by omega
  have he : start + (j - start) = j := by omega
  have hw := bitsWindow_contains hT hperiod hi
    (show bits.testBit ((start + (j - start)) % T) = true by rwa [he])
  simpa [he] using checkBitTree_sound hcheck (hi.trans_le hsize) hw

end Insolite98034

namespace Insolite98034

/-- A decimal word in the most-significant-first order used in the prefix search. -/
def decimalWord (ds : List ℕ) : ℕ := Nat.ofDigits 10 ds.reverse

@[simp] theorem decimalWord_nil : decimalWord [] = 0 := rfl

theorem decimalWord_cons (a : ℕ) (ds : List ℕ) :
    decimalWord (a :: ds) = a * 10 ^ ds.length + decimalWord ds := by
  simp [decimalWord, Nat.ofDigits_append, Nat.add_comm, Nat.mul_comm]

theorem decimalWord_lt_pow {ds : List ℕ} (h : ∀ x ∈ ds, x < 10) :
    decimalWord ds < 10 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [decimalWord_cons, List.length_cons, pow_succ]
    nlinarith [Nat.mul_le_mul_right (10 ^ xs.length) (show x + 1 ≤ 10 by omega)]

/-- In most-significant-first order the sorted extreme of a multiset minimizes
or maximizes the decimal value among all permutations of its entries. -/
theorem decimalWord_le_sorted_perm {xs ys : List ℕ} (hp : xs.Perm ys)
    (hb : ∀ d ∈ xs, d < 10)
    (hs : xs.Pairwise (· ≤ ·) ∨ ys.Pairwise (· ≥ ·)) : decimalWord xs ≤ decimalWord ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (by simpa using hp.length_eq)
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using hp.length_eq
      have hb' : ∀ d ∈ xs, d < 10 := fun d hd => hb d (List.mem_cons_of_mem _ hd)
      rw [decimalWord_cons, decimalWord_cons, ← hlen]
      by_cases hxy : x = y
      · subst y
        apply Nat.add_le_add_left
        exact ih (hp.cons_inv) hb' (hs.imp (fun h => h.tail) (fun h => h.tail))
      · have hlt : x < y := by
          apply lt_of_le_of_ne _ hxy
          rcases hs with hs | hs
          · have hy : y ∈ x :: xs := hp.mem_iff.mpr List.mem_cons_self
            exact (List.pairwise_cons.mp hs).1 y ((List.mem_cons.mp hy).resolve_left (Ne.symm hxy))
          · have hx : x ∈ y :: ys := hp.mem_iff.mp List.mem_cons_self
            exact (List.pairwise_cons.mp hs).1 x ((List.mem_cons.mp hx).resolve_left hxy)
        have hword := decimalWord_lt_pow hb'
        have hprod := Nat.mul_le_mul_right (10 ^ xs.length) (show x + 1 ≤ y by omega)
        nlinarith

end Insolite98034

namespace Insolite98034

/-- Append a repeated digit. For `scale = 10 ^ k`, the quotient `scale / 9`
is a string of `k` ones. -/
private def appendBlock (pfx digit scale : ℕ) : ℕ :=
  pfx * scale + digit * (scale / 9)

/-- Smallest and largest possible high word with these five digit counts. -/
def profileBounds (c : DigitCounts) : ℕ × ℕ :=
  let a := 10 ^ c.c1
  let b := 10 ^ c.c3
  let e := 10 ^ c.c5
  let f := 10 ^ c.c7
  let g := 10 ^ c.c9
  (appendBlock (appendBlock (appendBlock (appendBlock (a / 9) 3 b) 5 e) 7 f) 9 g,
   appendBlock (appendBlock (appendBlock (appendBlock (9 * (g / 9)) 7 f) 5 e) 3 b) 1 a)

private theorem word_append (xs ys : List ℕ) :
    decimalWord (xs ++ ys) = decimalWord xs * 10 ^ ys.length + decimalWord ys := by
  simp [decimalWord, Nat.ofDigits_append, Nat.add_comm, Nat.mul_comm]

private theorem block_succ (k : ℕ) : 10 ^ (k + 1) / 9 = (10 ^ k / 9) * 10 + 1 := by
  have hmod : 10 ^ k % 9 = 1 := by
    simpa [Nat.ModEq] using (show 10 ≡ 1 [MOD 9] by decide).pow k
  rw [pow_succ]
  omega

private theorem repeated_word (n d : ℕ) :
    decimalWord (List.replicate n d) = d * (10 ^ n / 9) := by
  induction n with
  | zero => simp [decimalWord]
  | succ n ih =>
    rw [List.replicate_succ', word_append, ih, block_succ]
    simp [decimalWord]
    ring

private theorem word_append_block (xs : List ℕ) (n d : ℕ) :
    decimalWord (xs ++ List.replicate n d) = appendBlock (decimalWord xs) d (10 ^ n) := by
  rw [word_append, repeated_word, List.length_replicate]
  rfl

private def ascending (c : DigitCounts) : List ℕ :=
  List.replicate c.c1 1 ++ List.replicate c.c3 3 ++ List.replicate c.c5 5 ++
    List.replicate c.c7 7 ++ List.replicate c.c9 9

private theorem ascending_perm {w : List ℕ}
    (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    (ascending (DigitCounts.ofWord w)).Perm w := by
  apply List.perm_iff_count.mpr
  intro d
  by_cases hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      simp [ascending, DigitCounts.ofWord, List.count_replicate]
  · have hn : d ∉ w := fun h => hd (hw d h)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    rcases hd with ⟨h1, h3, h5, h7, h9⟩
    simp [ascending, DigitCounts.ofWord, List.count_replicate,
      Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h7, Ne.symm h9, List.count_eq_zero.mpr hn]

private theorem ascending_sorted (c : DigitCounts) : (ascending c).Pairwise (· ≤ ·) := by
  simp only [ascending, List.pairwise_append, List.pairwise_replicate_of_refl,
    List.mem_replicate, List.mem_append, true_and]
  grind

private theorem ascending_value (c : DigitCounts) : decimalWord (ascending c) = (profileBounds c).1 := by
  simp only [ascending, profileBounds, word_append_block, repeated_word, one_mul]

private theorem descending_value (c : DigitCounts) :
    decimalWord (ascending c).reverse = (profileBounds c).2 := by
  simp only [ascending, profileBounds, List.reverse_append, List.reverse_replicate,
    ← List.append_assoc, word_append_block, repeated_word]

theorem profileBounds_sound {w : List ℕ}
    (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    (profileBounds (DigitCounts.ofWord w)).1 ≤ decimalWord w ∧
      decimalWord w ≤ (profileBounds (DigitCounts.ofWord w)).2 := by
  let c := DigitCounts.ofWord w
  have hp := ascending_perm hw
  have hlt : ∀ d ∈ w, d < 10 := by
    intro d hd
    have := hw d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  rw [← ascending_value, ← descending_value]
  exact ⟨decimalWord_le_sorted_perm hp (fun d hd => hlt d (hp.mem_iff.mp hd))
      (.inl (ascending_sorted c)),
    decimalWord_le_sorted_perm (hp.symm.trans (List.reverse_perm _).symm) hlt
      (.inr (List.pairwise_reverse.mpr (ascending_sorted c)))⟩

end Insolite98034

namespace Insolite98034

private def activeDigits (c : DigitCounts) : List ℕ :=
  [1,3,5,7,9].filter (fun d => (c.take? d).isSome)

private theorem mem_activeDigits {d : ℕ} {w : List ℕ} (hd : d ∈ w)
    (ha : d ∈ ([1,3,5,7,9] : List ℕ)) : d ∈ activeDigits (DigitCounts.ofWord w) := by
  apply List.mem_filter.mpr
  refine ⟨ha, ?_⟩
  have hpos := List.count_pos_iff.mpr hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp [DigitCounts.take?, DigitCounts.ofWord, Nat.ne_of_gt hpos]

/-- Check the few exact candidates directly; handle larger intervals by their set bits. -/
private def bitWindowCheck (T mask start count : ℕ) (test : ℕ → Bool) : Bool :=
  if count ≤ 4 then (List.range count).all fun i => test (start+i)
  else checkBitTree test 10 start (bitsWindow T mask start count)

private theorem bitWindowCheck_sound {T mask start count j : ℕ} (hT : 0 < T)
    (hcount : count ≤ min T 1024) (hl : start ≤ j) (hr : j < start + count)
    (test : ℕ → Bool) (hm : mask.testBit (j % T) = true)
    (hc : bitWindowCheck T mask start count test = true) : test j = true := by
  simp only [bitWindowCheck] at hc
  split at hc
  · have h := List.all_eq_true.mp hc (j - start) (List.mem_range.mpr (by omega))
    simpa [show start + (j - start) = j by omega] using h
  · exact marked_tree_window_sound hT (hcount.trans (min_le_left _ _))
      (hcount.trans (min_le_right _ _)) hl hr test hm hc

def bitVisit (T mask M R maxX : ℕ) : ℕ → DigitCounts → ℕ → Bool
  | 0, _, p => !(decide (p ≤ maxX ∧ p % M = R))
  | r + 1, c, p =>
    let base := p * 10 ^ (r + 1)
    let bounds := profileBounds c
    let lo := firstIndex (base + bounds.1) R M
    let hi := firstIndex (min (base + bounds.2) maxX + 1) R M
    if hi - lo ≤ min T 1024 then
      bitWindowCheck T mask lo (hi-lo) fun j => !(DigitCounts.pairLowMatch (r+1) (R+j*M) c)
    else c.directMoves.all fun (d,c') => bitVisit T mask M R maxX r c' (p*10+d)

theorem bitVisit_sound {T mask M R maxX X : ℕ} (hM : 0 < M) (hr : X % M = R)
    (hx : X ≤ maxX) (hT : 0 < T) (hm : mask.testBit (X / M % T) = true)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (p : ℕ)
    (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hc : bitVisit T mask M R maxX w.length (DigitCounts.ofWord w) p = true) : False := by
  induction w generalizing p with
  | nil =>
    simp at he
    subst X
    simp [bitVisit, hx, hr] at hc
  | cons d w ih =>
    let c := DigitCounts.ofWord (d :: w)
    let base := p * 10 ^ (w.length + 1)
    let lo := firstIndex (base + (profileBounds c).1) R M
    let hi := firstIndex (min (base + (profileBounds c).2) maxX + 1) R M
    have hb := profileBounds_sound hw
    have hlow : base + (profileBounds c).1 ≤ X := by
      rw [he]
      exact Nat.add_le_add_left hb.1 _
    have hhigh : X ≤ base + (profileBounds c).2 := by
      rw [he]
      exact Nat.add_le_add_left hb.2 _
    have repr : R + X / M * M = X := by
      simpa only [hr, Nat.mul_comm M] using Nat.mod_add_div X M
    have hlo : lo ≤ X / M := (firstIndex_le_iff hM).2 (by rw [repr]; exact hlow)
    have hhi : X / M < hi := by
      apply Nat.lt_of_not_ge
      intro h
      have h' := (firstIndex_le_iff hM).1 (show hi ≤ X / M from h)
      rw [repr] at h'
      omega
    simp only [List.length_cons, bitVisit] at hc
    split at hc
    · rename_i small
      let test := fun j => !(DigitCounts.pairLowMatch (w.length+1) (R+j*M) c)
      have q := bitWindowCheck_sound hT (show hi-lo ≤ min T 1024 from small) hlo
        (show X/M < lo + (hi-lo) by omega) test hm hc
      have hl := DigitCounts.pairLowMatch_word (d :: w).reverse (fun x ht => hw x (List.mem_reverse.mp ht)) p
      rw [List.length_reverse, DigitCounts.ofWord_reverse, ← he, List.length_cons] at hl
      simp [test, c, repr, hl] at q
    · have hc' := List.all_eq_true.mp hc (d, DigitCounts.ofWord w)
        (DigitCounts.directMoves_cons (hw d List.mem_cons_self) w)
      apply ih (fun x h => hw x (List.mem_cons_of_mem _ h)) (p * 10 + d) ?_ hc'
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

/-- Profile filter with a selectable decimal ending width. -/
def bitClearProfileWith (width : ℕ) (c : DigitCounts) (M R maxX : ℕ) : Bool :=
  let k := min width c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  if M * inv % T = 1 % T then
    bitVisit T (progressionMask T inv R k (activeDigits c)) M R maxX c.total c 0
  else clearProfile c M R maxX

def bitClearProfile := bitClearProfileWith 5

theorem bitClearProfileWith_sound {width : ℕ} {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : bitClearProfileWith width c M R maxX = true) : False := by
  subst c
  let c := DigitCounts.ofWord (Nat.digits 10 X)
  let k := min width c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  have hk : k ≤ (Nat.digits 10 X).length := (min_le_right _ _).trans_eq (DigitCounts.total_ofWord hd)
  let w := (Nat.digits 10 X).take k
  have hw : w.length = k := by simp [w, List.length_take, hk]
  have he : Nat.ofDigits 10 w = X % T := (Nat.self_mod_pow_eq_ofDigits_take k X (by decide : 2 ≤ 10)).symm
  have repr : R + X / M * M = X := by
    simpa only [hr, Nat.mul_comm M] using Nat.mod_add_div X M
  simp only [bitClearProfileWith] at hcheck
  split at hcheck
  · rename_i hinv
    have hp : 0 < T := Nat.pow_pos (by decide)
    have hl : ∀ d ∈ w, d ∈ activeDigits c := fun d h =>
      mem_activeDigits (List.mem_of_mem_take h) (hd d (List.mem_of_mem_take h))
    have hm := progression_index_marked (T := T) (modulus := M) (residue := R)
      (inv := inv) (j := X/M) hp hinv hl
      (show Nat.ofDigits 10 w ≡ R + X / M * M [MOD T] by rw [he, repr]; exact Nat.mod_modEq _ _)
    rw [hw] at hm
    apply bitVisit_sound hM hr hx hp hm (Nat.digits 10 X).reverse
      (fun d h => hd d (List.mem_reverse.mp h)) 0
    · simp [Nat.ofDigits_digits]
    · change bitVisit T (progressionMask T inv R k (activeDigits c)) M R maxX c.total c 0 = true at hcheck
      rw [List.length_reverse, DigitCounts.ofWord_reverse, ← DigitCounts.total_ofWord hd]
      exact hcheck
  · exact clearProfile_sound hM hr hx hd rfl hcheck

theorem bitClearProfile_sound {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : bitClearProfile c M R maxX = true) : False :=
  bitClearProfileWith_sound hM hr hx hd hc hcheck

end Insolite98034

namespace Insolite98034
namespace HistogramDP

/-- One residue mask for each choice of the four digit counts other than the ones.
The length of the remaining word determines the number of ones. -/
abbrev Layer := Array (Array (Array (Array ℕ)))

def bounded (a b : DigitCounts) : Prop :=
  a.c3 ≤ b.c3 ∧ a.c5 ≤ b.c5 ∧ a.c7 ≤ b.c7 ∧ a.c9 ≤ b.c9

def lookup (a : Layer) (c : DigitCounts) : ℕ :=
  (((a.getD c.c3 #[]).getD c.c5 #[]).getD c.c7 #[]).getD c.c9 0

end HistogramDP

end Insolite98034

namespace Insolite98034
namespace HistogramDP

/-- Split off the digit sum, which is prescribed by the histogram. -/
def weightedValue : List ℕ → ℕ
  | [] => 0
  | d :: w => weightedValue w + d * (10^w.length / 9)

theorem weightedValue_spec (w : List ℕ) : Nat.ofDigits 10 w.reverse = w.sum + 9 * weightedValue w := by
  induction w with
  | nil => simp [weightedValue]
  | cons d w ih =>
    have hp : 10^w.length % 9 = 1 := by
      have h := (by decide : 10 ≡ 1 [MOD 9]).pow w.length
      simpa [Nat.ModEq] using h
    have he := Nat.mod_add_div (10^w.length) 9
    rw [hp] at he
    simp only [List.reverse_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,List.length_reverse,
      List.sum_cons,weightedValue,ih]
    linear_combination d * he.symm

def digitSum (c : DigitCounts) : ℕ := c.c1+3*c.c3+5*c.c5+7*c.c7+9*c.c9

def possible9 (q R base : ℕ) (a : List Layer) (c : DigitCounts) : Bool :=
  let mod9 := 9*q
  let offset := mod9 - (base + digitSum c) % mod9
  (lookup (a.headD #[]) c).testBit (((R + offset) % mod9) / 9)

end HistogramDP

end Insolite98034

namespace Insolite98034.HistogramDP

end Insolite98034.HistogramDP


namespace Insolite98034
namespace HistogramDP

def hybridVisit (T mask M R maxX q t : ℕ) : ℕ → DigitCounts → ℕ → List Layer → List Layer → Bool
  | 0,c,p,_,_ => bitVisit T mask M R maxX 0 c p
  | r+1,c,p,a,b =>
    let base := p * 10^(r+1)
    if possible9 q R base a c && possible9 t R base b c then
      let bounds := profileBounds c
      let lo := firstIndex (base+bounds.1) R M
      let hi := firstIndex (min (base+bounds.2) maxX+1) R M
      if hi-lo ≤ min T 1024 then bitVisit T mask M R maxX (r+1) c p
      else c.directMoves.all fun (d,c') => hybridVisit T mask M R maxX q t r c' (p*10+d) a.tail b.tail
    else true
end HistogramDP

end Insolite98034

namespace Insolite98034.HistogramDP

/-- Four multiplicities are stored in mixed radix; the number of ones follows from the length. -/
def packedIndex (b c : DigitCounts) : ℕ :=
  ((c.c3 * (b.c5+1) + c.c5) * (b.c7+1) + c.c7) * (b.c9+1) + c.c9

def digitStride (b : DigitCounts) : ℕ → ℕ
  | 3 => (b.c5+1) * (b.c7+1) * (b.c9+1)
  | 5 => (b.c7+1) * (b.c9+1)
  | 7 => b.c9+1
  | 9 => 1
  | _ => 0

private theorem packedIndex_cons (b : DigitCounts) (w : List ℕ) {d : ℕ}
    (hd : d ∈ ([1,3,5,7,9] : List ℕ)) :
    packedIndex b (DigitCounts.ofWord (d::w)) = packedIndex b (DigitCounts.ofWord w) + digitStride b d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> simp [packedIndex, DigitCounts.ofWord, digitStride] <;> ring

def gridCells (b : DigitCounts) : List DigitCounts :=
  (List.range (b.c3+1)).flatMap fun i => (List.range (b.c5+1)).flatMap fun j =>
  (List.range (b.c7+1)).flatMap fun k => (List.range (b.c9+1)).map fun l => ⟨0,i,j,k,l⟩

private theorem gridCells_mem {b c : DigitCounts} (h : bounded c b) :
    ⟨0,c.c3,c.c5,c.c7,c.c9⟩ ∈ gridCells b := by
  unfold gridCells
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.1),?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.2.1),?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.1),?_⟩
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.2),rfl⟩

def digitDestination (c : DigitCounts) : ℕ → Bool
  | 1 => true
  | 3 => c.c3 != 0
  | 5 => c.c5 != 0
  | 7 => c.c7 != 0
  | 9 => c.c9 != 0
  | _ => false

private theorem cons_destination (w : List ℕ) {d : ℕ} (hd : d ∈ ([1,3,5,7,9] : List ℕ)) :
    let c := DigitCounts.ofWord (d::w)
    digitDestination ⟨0,c.c3,c.c5,c.c7,c.c9⟩ d = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> simp [digitDestination,DigitCounts.ofWord]

/-- A mask has q useful bits in every slot of width 2q. The intervening zeroes allow all
slots to be rotated simultaneously. The digit test also discards carries between coordinates. -/
def packMask (b : DigitCounts) (q d : ℕ) : List DigitCounts → ℕ
  | [] => 0
  | c::cs =>
    if digitDestination c d then
      (((1 <<< q)-1) <<< (2*q*packedIndex b c)) ||| packMask b q d cs
    else packMask b q d cs

private theorem packMask_contains (b : DigitCounts) {q d i : ℕ} {c : DigitCounts}
    {cs : List DigitCounts} (hm : c ∈ cs) (hd : digitDestination c d = true) (hi : i < q) :
    (packMask b q d cs).testBit (2*q*packedIndex b c+i) = true := by
  induction cs with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hr
    · simp only [packMask,hd,if_true,Nat.testBit_or,Bool.or_eq_true]
      left
      rw [Nat.testBit_shiftLeft]
      simp only [Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left]
      simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,hi,decide_true]
    · specialize ih hr
      unfold packMask
      split
      · rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inr ih
      · exact ih

def packMove (width rotation offset dest values : ℕ) : ℕ :=
  (((values <<< rotation) ||| (values >>> (width-rotation))) <<< offset) &&& dest

private theorem packMove_contains {q s j base off dest values : ℕ} (hs : s < q) (hj : j < q)
    (hv : values.testBit (base+j) = true)
    (hd : dest.testBit (off+base + (j+s)%q) = true) :
    (packMove q s off dest values).testBit (off+base+(j+s)%q) = true := by
  rw [packMove,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨?_,hd⟩
  have ge : off ≤ off+base+(j+s)%q := by omega
  have sub : off+base+(j+s)%q-off = base+(j+s)%q := by omega
  simp only [Nat.testBit_shiftLeft,ge,decide_true,Bool.true_and,sub,Nat.testBit_or,Bool.or_eq_true]
  by_cases h : j+s < q
  · left
    rw [Nat.mod_eq_of_lt h]
    simpa [show s ≤ base+(j+s) by omega, show base+(j+s)-s = base+j by omega] using hv
  · right
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ j+s),Nat.mod_eq_of_lt (by omega), Nat.testBit_shiftRight]
    simpa only [show q-s+(base+(j+s-q))=base+j by omega] using hv

def packedNext (b : DigitCounts) (q weight prev : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => packMove q ((d*weight)%q) (2*q*digitStride b d)
      (packMask b q d (gridCells b)) prev ||| packedNext b q weight prev ds

private theorem packedNext_mem (b : DigitCounts) {q weight vs d idx : ℕ} (hq : 0 < q)
    (w : List ℕ) (hd : d ∈ ([1,3,5,7,9] : List ℕ))
    (hb : bounded (DigitCounts.ofWord (d::w)) b)
    (hv : vs.testBit (2*q*packedIndex b (DigitCounts.ofWord w)+idx%q) = true)
    {ds : List ℕ} (hin : d ∈ ds) :
    (packedNext b q weight vs ds).testBit
      (2*q*packedIndex b (DigitCounts.ofWord (d::w))+(idx+d*weight)%q) = true := by
  induction ds with
  | nil => simp at hin
  | cons e es ih =>
    rw [packedNext,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hin with rfl | hin
    · left
      have eqidx : 2*q*packedIndex b (DigitCounts.ofWord (d::w)) =
          2*q*digitStride b d+2*q*packedIndex b (DigitCounts.ofWord w) := by
        rw [packedIndex_cons _ _ hd]
        ring
      have heq : (idx+d*weight)%q = (idx%q + d*weight%q)%q := Nat.add_mod _ _ _
      have hdest := packMask_contains b (gridCells_mem hb) (cons_destination w hd)
        (Nat.mod_lt (idx+d*weight) hq)
      change (packMask b q d (gridCells b)).testBit
        (2*q*packedIndex b (DigitCounts.ofWord (d::w))+(idx+d*weight)%q) = true at hdest
      rw [eqidx,heq] at hdest ⊢
      exact packMove_contains (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hv hdest
    · exact Or.inr (ih hin)

def packedHistory (b : DigitCounts) (q : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let a := packedHistory b q n
    packedNext b q (10^n/9) (a.headD 0) [1,3,5,7,9] :: a

theorem packedHistory_contains (b : DigitCounts) {q : ℕ} (hq : 0 < q) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b) :
    ((packedHistory b q w.length).headD 0).testBit
      (2*q*packedIndex b (DigitCounts.ofWord w) + weightedValue w % q) = true := by
  induction w with
  | nil => simp [packedHistory,packedIndex,DigitCounts.ofWord,weightedValue]
  | cons d w ih =>
    have sub : w.Sublist (d::w) := List.sublist_cons_self _ _
    have htail : bounded (DigitCounts.ofWord w) b := ⟨(sub.count_le 3).trans hb.1,
      (sub.count_le 5).trans hb.2.1,(sub.count_le 7).trans hb.2.2.1,(sub.count_le 9).trans hb.2.2.2⟩
    exact packedNext_mem b hq w (hw d List.mem_cons_self) hb
      (ih (fun d h => hw d (List.mem_cons_of_mem _ h)) htail) (hw d List.mem_cons_self)

end Insolite98034.HistogramDP

namespace Insolite98034.HistogramDP

/-- Extract the q-bit words once; subsequent prefix queries read only individual slots. -/
def unpackSlots (b : DigitCounts) (q bits : ℕ) : Layer :=
  Array.ofFn fun i : Fin (b.c3+1) => Array.ofFn fun j : Fin (b.c5+1) =>
  Array.ofFn fun k : Fin (b.c7+1) => Array.ofFn fun l : Fin (b.c9+1) =>
    (bits >>> (2*q*packedIndex b ⟨0,i,j,k,l⟩)) &&& ((1 <<< q)-1)

private theorem getPacked_ofFn {α : Type} {n i : ℕ} (f : Fin n → α) (z : α) (h : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,h⟩ := by
  simp [Array.getD,h]

private theorem lookupUnpacked {b c : DigitCounts} (q bits : ℕ) (h : bounded c b) :
    lookup (unpackSlots b q bits) c =
      (bits >>> (2*q*packedIndex b c)) &&& ((1 <<< q)-1) := by
  simp only [lookup,unpackSlots,getPacked_ofFn _ _ (Nat.lt_succ_of_le h.1),
    getPacked_ofFn _ _ (Nat.lt_succ_of_le h.2.1),getPacked_ofFn _ _ (Nat.lt_succ_of_le h.2.2.1),
    getPacked_ofFn _ _ (Nat.lt_succ_of_le h.2.2.2)]
  rfl

def packedAsLayers (b : DigitCounts) (q : ℕ) : ℕ → List Layer
  | 0 => [unpackSlots b q 1]
  | n+1 => unpackSlots b q ((packedHistory b q (n+1)).headD 0) :: packedAsLayers b q n

private theorem packedAsLayers_head (b : DigitCounts) (q r : ℕ) :
    (packedAsLayers b q r).headD #[] = unpackSlots b q ((packedHistory b q r).headD 0) := by
  cases r <;> rfl

private theorem packedLayer_contains {q : ℕ} (b : DigitCounts) (hq : 0 < q) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b) :
    (lookup ((packedAsLayers b q w.length).headD #[]) (DigitCounts.ofWord w)).testBit
      (weightedValue w % q) = true := by
  rw [packedAsLayers_head,lookupUnpacked _ _ hb]
  have hi := Nat.mod_lt (weightedValue w) hq
  simpa only [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
    Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and,Nat.testBit_shiftRight] using
    packedHistory_contains b hq w hw hb

theorem possible9_packed_word {M R X q base : ℕ} (hq : 0 < q) (hdiv : 9*q ∣ M)
    (hr : X % M = R) (b : DigitCounts) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (he : X = base + Nat.ofDigits 10 w.reverse) :
    possible9 q R base (packedAsLayers b q w.length) (DigitCounts.ofWord w) = true := by
  let f := base + digitSum (DigitCounts.ofWord w)
  let off := 9*q - f % (9*q)
  have h9 : 0 < 9*q := by omega
  have hbase : f + off ≡ 0 [MOD 9*q] := calc
    f + off ≡ f % (9*q) + off [MOD 9*q] := (Nat.mod_modEq f _).symm.add_right off
    _ = 9*q := Nat.add_sub_of_le (Nat.mod_lt _ h9).le
    _ ≡ 0 [MOD 9*q] := Nat.modulus_modEq_zero
  have hx : X ≡ R [MOD 9*q] := (show X ≡ R [MOD M] from by rw [←hr]; exact (Nat.mod_modEq X M).symm).of_dvd hdiv
  have hc : w.sum = digitSum (DigitCounts.ofWord w) := (odd_digit_profile_of_mem w hw).digit_sum
  have hs : 9 * weightedValue w ≡ R + off [MOD 9*q] := calc
    9 * weightedValue w = 0 + 9 * weightedValue w := (Nat.zero_add _).symm
    _ ≡ (f + off) + 9 * weightedValue w [MOD 9*q] := hbase.symm.add_right _
    _ = X + off := by rw [he,weightedValue_spec,hc]; dsimp [f]; omega
    _ ≡ R + off [MOD 9*q] := hx.add_right off
  change (9 * weightedValue w) % (9*q) = (R+off)%(9*q) at hs
  have divhs := congrArg (· / 9) hs
  rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide : 0 < 9)] at divhs
  change (lookup ((packedAsLayers b q w.length).headD #[]) (DigitCounts.ofWord w)).testBit ((R+off)%(9*q)/9) = true
  rw [←divhs]
  exact packedLayer_contains b hq w hw hb

private theorem packed_bounded_tail {d : ℕ} {w : List ℕ} {b : DigitCounts}
    (h : bounded (DigitCounts.ofWord (d::w)) b) : bounded (DigitCounts.ofWord w) b := by
  have sub : w.Sublist (d::w) := List.sublist_cons_self _ _
  exact ⟨(sub.count_le 3).trans h.1, (sub.count_le 5).trans h.2.1,
    (sub.count_le 7).trans h.2.2.1, (sub.count_le 9).trans h.2.2.2⟩

theorem hybridVisit_packed_sound {T mask : ℕ} (hT : 0 < T) {M R maxX X q t : ℕ} (hq : 0 < q) (ht : 0 < t) (hqM : 9*q ∣ M) (htM : 9*t ∣ M)
    (hm : mask.testBit (X / M % T) = true) (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX) (b : DigitCounts)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (p : ℕ) (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hc : hybridVisit T mask M R maxX q t w.length (DigitCounts.ofWord w) p
      (packedAsLayers b q w.length) (packedAsLayers b t w.length) = true) : False := by
  induction w generalizing p with
  | nil => exact bitVisit_sound hM hr hx hT hm [] hw p he hc
  | cons d w ih =>
    have h1 := possible9_packed_word hq hqM hr b (d::w) hw hb he
    have h2 := possible9_packed_word ht htM hr b (d::w) hw hb he
    simp only [List.length_cons] at h1 h2 hc
    simp only [hybridVisit, h1, h2, Bool.true_and, if_true] at hc
    split at hc
    · exact bitVisit_sound hM hr hx hT hm (d::w) hw p he hc
    · have hd := hw d List.mem_cons_self
      have hstep := List.all_eq_true.mp hc (d, DigitCounts.ofWord w) (DigitCounts.directMoves_cons hd w)
      apply ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (packed_bounded_tail hb) (p*10+d) ?_ hstep
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

end Insolite98034.HistogramDP

namespace Insolite98034

private def packedDigits (c : DigitCounts) : List ℕ :=
  [1,3,5,7,9].filter (fun d => (c.take? d).isSome)

private theorem mem_packedDigits {d : ℕ} {w : List ℕ} (hd : d ∈ w)
    (ha : d ∈ ([1,3,5,7,9] : List ℕ)) : d ∈ packedDigits (DigitCounts.ofWord w) := by
  apply List.mem_filter.mpr
  refine ⟨ha, ?_⟩
  have hpos := List.count_pos_iff.mpr hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp [DigitCounts.take?, DigitCounts.ofWord, Nat.ne_of_gt hpos]

def packedClearWith (a b : ℕ) (c : DigitCounts) (M R maxX : ℕ) : Bool :=
  let k := min 5 c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  if 9 ∣ M ∧ M * inv % T = 1 % T then
    let q := (M/9).gcd a
    let t := (M/9).gcd b
    HistogramDP.hybridVisit T (progressionMask T inv R k (packedDigits c)) M R maxX q t c.total c 0
      (HistogramDP.packedAsLayers c q c.total) (HistogramDP.packedAsLayers c t c.total)
  else bitClearProfile c M R maxX

theorem packedClearWith_sound (a b : ℕ) {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : packedClearWith a b c M R maxX = true) : False := by
  subst c
  let c := DigitCounts.ofWord (Nat.digits 10 X)
  let k := min 5 c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  have hk : k ≤ (Nat.digits 10 X).length := (min_le_right _ _).trans_eq (DigitCounts.total_ofWord hd)
  let w := (Nat.digits 10 X).take k
  have hw : w.length = k := by simp [w, List.length_take, hk]
  have he : Nat.ofDigits 10 w = X % T := (Nat.self_mod_pow_eq_ofDigits_take k X (by decide : 2 ≤ 10)).symm
  have repr : R + X / M * M = X := by
    simpa only [hr, Nat.mul_comm M] using Nat.mod_add_div X M
  simp only [packedClearWith] at hcheck
  split at hcheck
  · rename_i hinv
    have hp : 0 < T := Nat.pow_pos (by decide)
    have hl : ∀ d ∈ w, d ∈ packedDigits c := fun d h =>
      mem_packedDigits (List.mem_of_mem_take h) (hd d (List.mem_of_mem_take h))
    have hm := progression_index_marked (T := T) (modulus := M) (residue := R)
      (inv := inv) (j := X/M) hp hinv.2 hl
      (show Nat.ofDigits 10 w ≡ R + X / M * M [MOD T] by rw [he, repr]; exact Nat.mod_modEq _ _)
    rw [hw] at hm
    have h9 : 9 ∣ M := hinv.1
    have he9 : 9*(M/9) = M := Nat.mul_div_cancel' h9
    have hpos : 0 < M/9 := by omega
    have divs (z : ℕ) : 9*((M/9).gcd z) ∣ M := by
      nth_rw 2 [← he9]
      exact Nat.mul_dvd_mul_left 9 (Nat.gcd_dvd_left _ _)
    let v := (Nat.digits 10 X).reverse
    apply HistogramDP.hybridVisit_packed_sound hp (q:=(M/9).gcd a) (t:=(M/9).gcd b)
      (Nat.gcd_pos_of_pos_left _ hpos) (Nat.gcd_pos_of_pos_left _ hpos) (divs _) (divs _)
      hm hM hr hx (DigitCounts.ofWord (Nat.digits 10 X)) v
      (fun d h => hd d (List.mem_reverse.mp h)) (by simp [v, HistogramDP.bounded]) 0
    · simp [v, Nat.ofDigits_digits]
    · simpa only [v, inv, T, k, c, List.length_reverse,DigitCounts.ofWord_reverse,DigitCounts.total_ofWord hd] using hcheck
  · exact bitClearProfile_sound hM hr hx hd rfl hcheck

end Insolite98034

namespace Insolite98034

/-- Removing a specified low digit leaves a new residue in the same modulus. -/
def stripDigitResidue (M R d : ℕ) : ℕ := linearResidue 10 (d + (M - R)) M

theorem stripDigitResidue_spec {M R X : ℕ} (hM : 0 < M) (hc : Nat.Coprime 10 M)
    (hR : X % M = R) : X / 10 % M = stripDigitResidue M R (X % 10) := by
  have hrlt : R < M := by rw [← hR]; exact Nat.mod_lt _ hM
  have repr := Nat.mod_add_div X 10
  have hmod : X ≡ R [MOD M] := by rw [← hR]; exact (Nat.mod_modEq _ _).symm
  have hm := hmod.add_right (M - R)
  have hsum : R + (M - R) = M := by omega
  have hdiv : M ∣ 10 * (X / 10) + (X % 10 + (M - R)) := by
    apply Nat.modEq_zero_iff_dvd.mp
    have e : 10 * (X / 10) + (X % 10 + (M - R)) = X + (M - R) := by omega
    rw [e]
    rw [hsum] at hm
    exact hm.trans Nat.modulus_modEq_zero
  exact linear_residue hc (linearResidue_lt hM) (linearResidue_dvd hM hc) hdiv

/-- Check the proper upper words individually after choosing one admissible unit digit. -/
def splitLow (test : PrefixTest) (c : DigitCounts) (M R cap : ℕ) : Bool :=
  if 0 < c.total ∧ Nat.Coprime 10 M then
    c.directMoves.all fun (d,t) => test t M (stripDigitResidue M R d) (cap / 10)
  else test c M R cap

theorem splitLow_sound (test : PrefixTest) (ht : SoundPrefixTest test) :
    SoundPrefixTest (splitLow test) := by
  intro c M R cap X hm hr hx hd hc hcheck
  unfold splitLow at hcheck
  split at hcheck
  · rename_i cond
    have hn : X ≠ 0 := by
      rintro rfl
      simp [DigitCounts.ofWord] at hc
      subst c
      simp [DigitCounts.total] at cond
    have eqDigits := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
    have hd0 : X % 10 ∈ ([1,3,5,7,9] : List ℕ) := hd _ (by rw [eqDigits]; exact List.mem_cons_self)
    have hdt : ∀ d ∈ Nat.digits 10 (X / 10), d ∈ ([1,3,5,7,9] : List ℕ) := by
      intro d h
      exact hd d (by rw [eqDigits]; exact List.mem_cons_of_mem _ h)
    have move : (X % 10, DigitCounts.ofWord (Nat.digits 10 (X/10))) ∈ c.directMoves := by
      rw [← hc, eqDigits]
      exact DigitCounts.directMoves_cons hd0 _
    exact ht hm (stripDigitResidue_spec hm cond.2 hr) (Nat.div_le_div_right hx) hdt rfl
      (List.all_eq_true.mp hcheck _ move)
  · exact ht hm hr hx hd hc hcheck

theorem splitLow_step (test : PrefixTest) {c : DigitCounts} {M R cap : ℕ}
    (good : 0 < c.total ∧ Nat.Coprime 10 M)
    (h : c.directMoves.all (fun (d,t) => test t M (stripDigitResidue M R d) (cap/10)) = true) :
    splitLow test c M R cap = true := by
  simpa only [splitLow,if_pos good] using h

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_10_2_1_3 : clearProfile ⟨7,9,1,0,2⟩ 39860317282391951751 22421428471345472859 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_11_2_2_2 : clearProfile ⟨6,10,1,1,1⟩ 41030602477217936667 33337364512739573541 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_2_4_5 : clearProfile ⟨10,1,1,3,4⟩ 157930557210514912257 148059897384857730240 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_9_2_4_1 : clearProfile ⟨7,8,1,3,0⟩ 15015161796646893147 12199818959775600681 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_12_3_1_2 : clearProfile ⟨5,10,1,0,1⟩ 1725161795821063971 1644294836641951597 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_13_3_2_1 : clearProfile ⟨4,11,1,1,0⟩ 494344608159252249 363034321616950870 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_10_3_3_1 : clearProfile ⟨6,8,1,2,0⟩ 631323498211610211 601730209232940982 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_7_4_2_2 : clearProfile ⟨8,4,2,1,0⟩ 32474093296241079 17378713990566514 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_5_1_3 : clearProfile ⟨9,0,3,0,1⟩ 79104677705487 45191637165732 9999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_8_5_1_2 : clearProfile ⟨6,4,3,0,0⟩ 1148640924868227 840168020240529 9999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_5_5_2_2 : clearProfile ⟨8,1,3,1,0⟩ 408356304805071 207767221487736 9999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_12_1_1_3 : clearProfile ⟨6,12,0,0,3⟩ 3169848602837324436399 792462150709331109099 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_1_2_7 : clearProfile ⟨11,2,0,1,7⟩ 3198903959398521303279 799725989849630325819 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_1_3_6 : clearProfile ⟨10,3,0,2,6⟩ 3366981126172667067939 841745281543166766984 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_10_1_3_2 : clearProfile ⟨7,10,0,2,2⟩ 1160007086635027582959 290001771658756895739 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_4_6 : clearProfile ⟨12,0,0,3,6⟩ 1170639903447012597039 292659975861753149259 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_1_1_5_5 : clearProfile ⟨11,1,0,4,5⟩ 1232147795144120352099 308036948786030088024 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_9_1_6_0 : clearProfile ⟨7,9,0,5,0⟩ 2182496090110950544623 545624022527737636155 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_8_2_3_2 : clearProfile ⟨8,7,1,2,1⟩ 14586895563941941191 8205128754717341919 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_8_3_1_3 : clearProfile ⟨8,6,1,0,2⟩ 167023461713670261 70463022910454641 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_9_3_2_2 : clearProfile ⟨7,7,1,1,1⟩ 286841933129442663 76192388487508207 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_7_3_4_1 : clearProfile ⟨8,5,1,3,0⟩ 104969895053161383 27882628373495992 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_1_1_1_8 : clearProfile ⟨12,1,0,0,8⟩ 607166154139760777583 151791538534940194395 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_2_5_1 : clearProfile ⟨9,5,1,4,0⟩ 5338078989334644231 3002669431500737379 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_3_3_2 : clearProfile ⟨9,4,1,2,1⟩ 61122288000994101 25785965250419386 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_8_1_5_1 : clearProfile ⟨8,8,0,4,1⟩ 424504955801051855919 106126238950262963979 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_7_2_2_3 : clearProfile ⟨9,6,1,1,2⟩ 2825698192317701127 1589455233178706883 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_4_2_3 : clearProfile ⟨11,0,2,1,1⟩ 445564168568631 15664365301240 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_3_5_1 : clearProfile ⟨10,2,1,4,0⟩ 22367720391767541 9436382040276931 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_10_0 : clearProfile ⟨12,0,0,9,0⟩ 42050524338841524527 10512631084710381131 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_4_1_3 : clearProfile ⟨9,3,2,0,1⟩ 179907614738397 41463083084239 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_1_7_0 : clearProfile ⟨9,6,0,6,0⟩ 155347721212974471279 38836930303243617819 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_8_1_1_4 : clearProfile ⟨9,8,0,0,4⟩ 43492236852541560111 10873059213135390027 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_5_3_2_3 : clearProfile ⟨10,3,1,1,2⟩ 11829310087029813 4990490192965702 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_5_2_4_2 : clearProfile ⟨10,4,1,3,1⟩ 1034065136374760007 581661639210802503 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_11_0 : clearProfile ⟨11,0,0,10,0⟩ 89925884117408725127 22481471029352181281 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_2_1_4 : clearProfile ⟨10,5,1,0,3⟩ 545908898352734343 307073755323413067 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_4_3_2 : clearProfile ⟨10,1,2,2,0⟩ 65837247826077 64551364079473 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_2_6_1 : clearProfile ⟨11,2,1,5,0⟩ 378416459752446087 212859258610750923 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_3_4_2 : clearProfile ⟨11,1,1,3,1⟩ 4328939722444533 1826271445406287 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_9_0 : clearProfile ⟨13,0,0,8,0⟩ 780010113399105071 195002528349776267 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_1_0 : clearProfile ⟨21,0,0,0,0⟩ 931 232 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_1_3_3 : clearProfile ⟨10,6,0,2,3⟩ 15915997665440067951 3978999416360016987 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_2_3_3 : clearProfile ⟨11,3,1,2,2⟩ 199775531922712263 112373736706525647 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_15_1_1_0 : clearProfile ⟨6,15,0,0,0⟩ 433812615323425443 108453153830856360 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_9_1_2_3 : clearProfile ⟨8,9,0,1,3⟩ 6426479906070279237 4819859929552709427 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_1_5_2 : clearProfile ⟨11,4,0,4,2⟩ 5824464318658985391 1456116079664746347 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_2_5_2 : clearProfile ⟨12,1,1,4,1⟩ 73107918327454983 41123204059193427 9999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_5_1_2_4 : clearProfile ⟨11,5,0,1,4⟩ 3069818986470418287 767454746617604571 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_1_1_5 : clearProfile ⟨12,4,0,0,5⟩ 590747411564457903 147686852891114475 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_7_1_4_2 : clearProfile ⟨9,7,0,3,2⟩ 2351772329595296517 1763829247196472387 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_1_7_1 : clearProfile ⟨12,2,0,6,1⟩ 2131464537280936431 532866134320234107 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_3_1_4 : clearProfile ⟨11,2,1,0,3⟩ 152229520163259 49950311303569 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_1_8_0 : clearProfile ⟨11,3,0,7,0⟩ 314948483008108677 236211362256081507 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_8_0 : clearProfile ⟨14,0,0,7,0⟩ 14323393075498031 3580848268874507 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_12_1_2_0 : clearProfile ⟨8,12,0,1,0⟩ 162069082784720559 40517270696180139 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_1_4_3 : clearProfile ⟨12,3,0,3,3⟩ 1123401217271067567 280850304317766891 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_3_3_3 : clearProfile ⟨12,0,1,2,2⟩ 55708440468219 18279332028634 99999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_1_2_0 : splitLow (bitClearProfile) ⟨17,3,0,1,0⟩ 292304943 73076235 999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,3,0,1,0⟩ : DigitCounts).directMoves = [(1,⟨16,3,0,1,0⟩),(3,⟨17,2,0,1,0⟩),(7,⟨17,3,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_1_1_3_2 : bitClearProfile ⟨16,1,0,2,2⟩ 2493993032559 623498258139 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_1_2_2 : bitClearProfile ⟨14,4,0,1,2⟩ 6924796867107 1731199216776 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_1_4_1 : packedClearWith 729 117649 ⟨15,2,0,3,1⟩ 2534131577187 633532894296 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_2_2_2 : packedClearWith 59049 64827 ⟨15,1,1,1,1⟩ 1275989841 1196240475 9999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_2_0 : clearProfile ⟨20,0,0,1,0⟩ 343343 85835 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_9_2_1_1 : clearProfile ⟨10,8,1,0,0⟩ 416709090547911 234398863433199 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_5_1_6_1 : clearProfile ⟨10,5,0,5,1⟩ 860631818832236997 645473864124177747 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_1_1_6_2 : clearProfile ⟨13,1,0,5,2⟩ 411109026469720047 102777256617430011 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_11_1_1_1 : clearProfile ⟨9,11,0,0,1⟩ 32757024929675823 8189256232418955 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_5_3 : clearProfile ⟨14,0,0,4,3⟩ 79112675479607343 19778168869901835 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_2_2_4 : clearProfile ⟨12,2,1,1,3⟩ 5500252460848257 5156486682045240 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_1_6 : clearProfile ⟨15,0,0,0,6⟩ 318298087614087 79574521903521 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_1_2_4_3 : clearProfile ⟨13,0,1,3,2⟩ 2012819106614337 1887017912450940 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_2_1_5 : clearProfile ⟨13,1,1,0,4⟩ 1480778059769883 1203132173563029 9999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_1_3_4 : clearProfile ⟨13,2,0,2,4⟩ 216184199842442223 54046049960610555 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_7_0 : clearProfile ⟨15,0,0,6,0⟩ 259759436901167 64939859225291 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_7_3_1_1 : clearProfile ⟨11,5,1,0,0⟩ 588491722791 156318113866 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_1_1_2_5 : clearProfile ⟨14,1,0,1,5⟩ 41515604190786159 10378901047696539 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_9_1_3_0 : clearProfile ⟨10,9,0,2,0⟩ 11987443508024943 2996860877006235 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_3_0 : clearProfile ⟨19,0,0,2,0⟩ 22470959 5617739 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_3_1_2 : bitClearProfile ⟨14,1,1,0,1⟩ 25545837429 10777150165 99999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_7_1_1_2 : bitClearProfile ⟨12,7,0,0,2⟩ 478215967381551 119553991845387 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_4_0 : bitClearProfile ⟨18,0,0,3,0⟩ 1377787439 344446859 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_4_3_2_1 : bitClearProfile ⟨13,2,1,1,0⟩ 128874973941 54369129631 99999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_1_2_1_3 : bitClearProfile ⟨16,0,1,0,2⟩ 86012131527 48381823983 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_6_0 : bitClearProfile ⟨16,0,0,5,0⟩ 927366242467 231841560616 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_5_2_1_2 : bitClearProfile ⟨13,4,1,0,1⟩ 6055769663559 3406370435751 9999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_2_2_1 : bitClearProfile ⟨12,5,1,1,0⟩ 6097955450139 4954588803237 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_8_1_2_1 : bitClearProfile ⟨11,8,0,1,1⟩ 343242543218841 257431907414130 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_2_3 : bitClearProfile ⟨17,0,0,1,3⟩ 488704109103 122176027275 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_0_1_5_0 : bitClearProfile ⟨17,0,0,4,0⟩ 11581485209 8686113906 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_1_5_0 : bitClearProfile ⟨14,3,0,4,0⟩ 64042505978031 16010626494507 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_2_1_1_1 : bitClearProfile ⟨18,2,0,0,1⟩ 61404399 15351099 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_1_4_0 : bitClearProfile ⟨12,6,0,3,0⟩ 125609715937881 94207286953410 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_2_3_1 : bitClearProfile ⟨14,2,1,2,0⟩ 2216110800519 1246562325291 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_6_1_1_0 : bitClearProfile ⟨15,6,0,0,0⟩ 3723807087 930951771 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_1_1_3 : bitClearProfile ⟨15,3,0,0,3⟩ 6815113821999 1703778455499 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_5_1_3_1 : bitClearProfile ⟨13,5,0,2,1⟩ 175003282682991 43750820670747 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
abbrev valid_table_23 : table23.valid :=
⟨
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_13_3_2_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_12_3_1_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_8_5_1_2)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_10_3_3_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_11_2_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_12_1_1_3)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_15_1_1_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_9_3_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_9_2_4_1)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_9_1_6_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_10_2_1_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_10_1_3_2)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_5_5_2_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_7_4_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_7_3_4_1)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_8_3_1_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_8_2_3_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_8_1_5_1)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_9_1_2_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_12_1_2_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_4_5_1_3)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_6_4_1_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_6_3_3_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_6_2_5_1)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_6_1_7_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_7_2_2_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_7_1_4_2)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_8_1_1_4),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_11_1_1_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_2_2_4_5)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_4_4_3_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_4_3_5_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_3_1_3_6)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_5_3_2_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_5_2_4_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_5_1_6_1)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_6_2_1_4),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_6_1_3_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_9_2_1_1)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_9_1_3_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_11_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_3_4_2_3)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_1_1_5_5),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_3_3_4_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_2_1_2_7)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_4_3_1_4),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_3_2_6_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_3_1_8_0)⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_4_2_3_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_4_1_5_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_5_1_2_4)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_7_3_1_1),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_8_1_2_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_4_6)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_10_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_2_3_3_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_1_1_1_8)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_2_2_5_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_2_1_7_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_3_2_2_4)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_3_1_4_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_4_1_1_5),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_6_2_2_1)⟩⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_6_1_4_0),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_7_1_1_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_9_0)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_1_2_4_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_1_1_6_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_2_2_1_5)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_2_1_3_4),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_4_3_2_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_5_2_1_2)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_5_1_3_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_5_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_8_0)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_1_1_2_5),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_3_3_1_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_3_2_3_1)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_3_1_5_0),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_4_1_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_1_6)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_7_0),
⟨
(family_valid_of_check (packedClearWith 59049 64827) (@packedClearWith_sound 59049 64827) _ family_23_2_2_2_2),
(family_valid_of_check (packedClearWith 729 117649) (@packedClearWith_sound 729 117649) _ family_23_2_1_4_1)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_3_1_1_3),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_6_1_1_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_0_1_6_0)⟩⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_1_2_1_3),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_1_1_3_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_0_1_2_3)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_0_1_5_0),
⟨
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_23_3_1_2_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_0_1_4_0)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_23_2_1_1_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_3_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_2_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_23_0_1_1_0)⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def table25 : FamilyTree :=
(.branch 12681317000000000002784136627113201030510000000000006960341567783002576200000000099999999999999999999999
(.branch 10617955000000000000146533506690168475290000000000000641084091769487079300000000000999999999999999999999
(.branch 8749184000000000033418684803549163506570000000000250640136026618726299200000000099999999999999999999999
(.branch 7570467000000000005205448723916926181970000000000047987730423609163240000000000000009999999999999999999
(.branch 5767201000000001272131584298774960009130000000009540986882240812200068400000000099999999999999999999999
(.branch 4751424000000000922165262398513922852070000000002305413155996284807130100000000099999999999999999999999
(.branch 3768321000000002519919319698729632583270000000006299798299246824081458100000000099999999999999999999999
(.leaf ⟨⟨3,19,0,0,1⟩,251991931969872963258327,62997982992468240814581,99999999999999999999999⟩)
(.leaf ⟨⟨4,17,0,2,0⟩,92216526239851392285207,23054131559962848071301,99999999999999999999999⟩))
(.branch 5669888000000000000187951837755242232630000000000000264307271843309389600000000000009999999999999999999
(.leaf ⟨⟨5,13,1,0,0⟩,18795183775524223263,2643072718433093896,9999999999999999999⟩)
(.leaf ⟨⟨5,16,0,1,1⟩,127213158429877496000913,95409868822408122000684,99999999999999999999999⟩)))
(.branch 6750304000000000465536950754665245996330000000003491527130659989344972400000000099999999999999999999999
(.branch 6718496000000000016061256319094105570010000000000070267996396036711868700000000000999999999999999999999
(.leaf ⟨⟨6,13,1,1,0⟩,1606125631909410557001,702679963960367118687,999999999999999999999⟩)
(.leaf ⟨⟨6,14,0,3,0⟩,46553695075466524599633,34915271306599893449724,99999999999999999999999⟩))
(.branch 6782978000000000249542837805731828600970000000001871571283542988714507200000000099999999999999999999999
(.leaf ⟨⟨6,15,0,0,2⟩,24954283780573182860097,18715712835429887145072,99999999999999999999999⟩)
(.leaf ⟨⟨7,7,1,1,3⟩,520544872391692618197,479877304236091632400,9999999999999999999⟩))))
(.branch 8392705000000000000000053328170739122370000000000000000257657348370906100000000000000000009999999999999
(.branch 7734273000000000000089890009361202806910000000000000280906279253758771500000000000999999999999999999999
(.branch 7668768000000000000022520143260588158010000000000000052781585767003495300000000000009999999999999999999
(.leaf ⟨⟨7,10,1,1,0⟩,2252014326058815801,527815857670034953,9999999999999999999⟩)
(.leaf ⟨⟨7,12,1,0,1⟩,8989000936120280691,2809062792537587715,999999999999999999999⟩))
(.branch 7766081000000000091320279465258667957770000000000684902095989440009683200000000099999999999999999999999
(.leaf ⟨⟨7,13,0,2,1⟩,9132027946525866795777,6849020959894400096832,99999999999999999999999⟩)
(.leaf ⟨⟨8,0,4,0,1⟩,5332817073912237,2576573483709061,9999999999999⟩)))
(.branch 8586244000000000002132844767570357509410000000000000999770984798605082500000000000009999999999999999999
(.branch 8553570000000000001904935586972190178770000000000017561124942399878210500000000000009999999999999999999
(.leaf ⟨⟨8,5,1,3,2⟩,190493558697219017877,175611249423998782105,9999999999999999999⟩)
(.leaf ⟨⟨8,6,1,0,4⟩,213284476757035750941,9997709847986050825,9999999999999999999⟩))
(.branch 8684545000000000000013216151769155519310000000000000043365497992541547700000000000009999999999999999999
(.leaf ⟨⟨8,9,1,0,1⟩,1321615176915551931,433654979925415477,9999999999999999999⟩)
(.branch 8717376000000000000032895277012078637310000000000000102797740662745741500000000000999999999999999999999
(.leaf ⟨⟨8,10,1,2,0⟩,3289527701207863731,1027977406627457415,999999999999999999999⟩)
(.leaf ⟨⟨8,11,0,4,0⟩,3341868480354916350657,2506401360266187262992,99999999999999999999999⟩))))))
(.branch 9699334000000003818601144035190767106090000000028639508580263930753295600000000099999999999999999999999
(.branch 9538560000000000000000006289078156239690000000000000000022048623614160600000000000000000999999999999999
(.branch 9440259000000000000000011209628302930890000000000000000074329468922754600000000000000000999999999999999
(.branch 8781858000000000017840896908467413666410000000000133806726813505602498000000000099999999999999999999999
(.leaf ⟨⟨8,12,0,1,2⟩,1784089690846741366641,1338067268135056024980,99999999999999999999999⟩)
(.leaf ⟨⟨9,0,3,0,3⟩,1120962830293089,743294689227546,999999999999999⟩))
(.branch 9536673000000000000697111773254111967570000000000006426499159686344701000000000000009999999999999999999
(.leaf ⟨⟨9,3,1,5,1⟩,69711177325411196757,64264991596863447010,9999999999999999999⟩)
(.leaf ⟨⟨9,3,3,0,0⟩,628907815623969,220486236141606,999999999999999⟩)))
(.branch 9634852000000000000400419132608994321690000000000001751833705164350157300000000000999999999999999999999
(.branch 9569347000000000000780515209104774939810000000000000365866504267863253000000000000009999999999999999999
(.leaf ⟨⟨9,4,1,2,3⟩,78051520910477493981,3658665042678632530,9999999999999999999⟩)
(.leaf ⟨⟨9,6,1,1,4⟩,40041913260899432169,17518337051643501573,999999999999999999999⟩))
(.branch 9635840000000000000000499451216608365210000000000000004194609826984317100000000000000099999999999999999
(.leaf ⟨⟨9,6,2,0,0⟩,49945121660836521,41946098269843171,99999999999999999⟩)
(.branch 9667648000000000000004836454869340405710000000000000015869617540023206200000000000009999999999999999999
(.leaf ⟨⟨9,7,1,2,0⟩,483645486934040571,158696175400232062,9999999999999999999⟩)
(.leaf ⟨⟨9,8,0,0,6⟩,381860114403519076710609,286395085802639307532956,99999999999999999999999⟩)))))
(.branch 9895936000000000000002342812315312556010000000000000017571092364844170000000000099999999999999999999999
(.branch 9764961000000000006528881798084173176810000000000048966613485631298826000000000099999999999999999999999
(.branch 9733153000000000000224652160819037966490000000000000982853203583291103300000000000999999999999999999999
(.leaf ⟨⟨9,9,1,1,1⟩,22465216081903796649,9828532035832911033,999999999999999999999⟩)
(.leaf ⟨⟨9,10,0,3,1⟩,652888179808417317681,489666134856312988260,99999999999999999999999⟩))
(.branch 9797635000000000000138920923558222519770000000000001041906926686668898200000000099999999999999999999999
(.leaf ⟨⟨9,11,0,0,3⟩,13892092355822251977,10419069266866688982,99999999999999999999999⟩)
(.leaf ⟨⟨9,14,0,0,0⟩,234281231531255601,175710923648441700,99999999999999999999999⟩)))
(.branch 10520642000000000000205013999156086052730000000000001081128511174672543600000000000000099999999999999999
(.branch 10519776000000000000255108271236568028370000000000002351779375462111511500000000000009999999999999999999
(.leaf ⟨⟨10,1,1,7,0⟩,25510827123656802837,23517793754621115115,9999999999999999999⟩)
(.leaf ⟨⟨10,1,2,2,2⟩,20501399915608605273,10811285111746725436,99999999999999999⟩))
(.branch 10552450000000000000285629784645719346210000000000000133888961552680943500000000000009999999999999999999
(.leaf ⟨⟨10,2,1,4,2⟩,28562978464571934621,1338889615526809435,9999999999999999999⟩)
(.branch 10585124000000000001043067123216022245390000000000008637899614132684219600000000000009999999999999999999
(.leaf ⟨⟨10,3,1,1,4⟩,104306712321602224539,86378996141326842196,9999999999999999999⟩)
(.leaf ⟨⟨10,4,1,3,3⟩,14653350669016847529,6410840917694870793,999999999999999999999⟩)))))))
(.branch 11632866000000000980734313199227719526730000000007355507348994207896450400000000099999999999999999999999
(.branch 10780738000000000000050838155382303348570000000000000381286165367275114200000000099999999999999999999999
(.branch 10683425000000000000000942577510756324590000000000000005449276234060001500000000000009999999999999999999
(.branch 10650629000000000047731594970798690469210000000000208825727997244270802700000000000999999999999999999999
(.branch 10649763000000002679965776301596446403530000000020099743322261973348026400000000099999999999999999999999
(.leaf ⟨⟨10,5,0,5,3⟩,267996577630159644640353,200997433222619733480264,99999999999999999999999⟩)
(.leaf ⟨⟨10,5,1,0,5⟩,4773159497079869046921,2088257279972442708027,999999999999999999999⟩))
(.branch 10682437000000001397418281790655849995690000000010480637113429918874967600000000099999999999999999999999
(.leaf ⟨⟨10,6,0,2,5⟩,139741828179065584999569,104806371134299188749676,99999999999999999999999⟩)
(.leaf ⟨⟨10,6,1,1,1⟩,94257751075632459,54492762340600015,9999999999999999999⟩)))
(.branch 10748064000000000002389246333973494863210000000000017919347504801211474000000000099999999999999999999999
(.branch 10716256000000000000082211528444827032090000000000000359675436946118265300000000000999999999999999999999
(.leaf ⟨⟨10,7,1,3,0⟩,8221152844482703209,3596754369461182653,999999999999999999999⟩)
(.leaf ⟨⟨10,8,0,5,0⟩,238924633397349486321,179193475048012114740,99999999999999999999999⟩))
(.branch 10748930000000000000043683921496521678330000000000000191117156547282342600000000000999999999999999999999
(.leaf ⟨⟨10,8,1,0,2⟩,4368392149652167833,1911171565472823426,999999999999999999999⟩)
(.leaf ⟨⟨10,9,0,2,2⟩,5083815538230334857,3812861653672751142,99999999999999999999999⟩))))
(.branch 11568227000000000000381710739649698126990000000000003161042062724062614100000000000009999999999999999999
(.branch 11536419000000000000039120357262972924890000000000000377450322029465329900000000000000099999999999999999
(.branch 11535553000000000000104526308936804168610000000000000048996707314126954000000000000009999999999999999999
(.leaf ⟨⟨11,0,1,6,1⟩,10452630893680416861,489967073141269540,9999999999999999999⟩)
(.leaf ⟨⟨11,0,2,1,3⟩,3912035726297292489,3774503220294653299,99999999999999999⟩))
(.branch 11537440000000000000000000447527916933930000000000000000002338158550387200000000000000000999999999999999
(.leaf ⟨⟨11,0,3,1,0⟩,44752791693393,23381585503872,999999999999999⟩)
(.leaf ⟨⟨11,1,1,3,3⟩,38171073964969812699,31610420627240626141,9999999999999999999⟩)))
(.branch 11600192000000001878004344265866649576170000000014085032581993999871821200000000099999999999999999999999
(.branch 11568384000000000064210969911501639892890000000000280922993362819674531300000000000999999999999999999999
(.leaf ⟨⟨11,1,1,8,0⟩,6421096991150163989289,2809229933628196745313,999999999999999999999⟩)
(.leaf ⟨⟨11,2,0,10,0⟩,187800434426586664957617,140850325819939998718212,99999999999999999999999⟩))
(.branch 11600901000000000000066282532155230352570000000000000155349684738821138800000000000009999999999999999999
(.leaf ⟨⟨11,2,1,0,5⟩,6628253215523035257,1553496847388211388,9999999999999999999⟩)
(.branch 11601058000000000000053623982558008612890000000000000234604923691287681300000000000999999999999999999999
(.leaf ⟨⟨11,2,1,5,2⟩,5362398255800861289,2346049236912876813,999999999999999999999⟩)
(.leaf ⟨⟨11,3,0,7,2⟩,98073431319922771952673,73555073489942078964504,99999999999999999999999⟩))))))
(.branch 11796515000000000000246623032292782510890000000000001849672742195868831600000000099999999999999999999999
(.branch 11666528000000000000000344936534571854190000000000000001994164340493532000000000000009999999999999999999
(.branch 11634720000000000000000001423200788956170000000000000000013286913615645400000000000000099999999999999999
(.branch 11633732000000000017467392093413756411610000000000076419840408685184300700000000000999999999999999999999
(.leaf ⟨⟨11,3,1,2,4⟩,1746739209341375641161,764198404086851843007,999999999999999999999⟩)
(.leaf ⟨⟨11,3,2,1,0⟩,142320078895617,132869136156454,99999999999999999⟩))
(.branch 11665540000000000511385656847944626709290000000003835392426359584700319600000000099999999999999999999999
(.leaf ⟨⟨11,4,0,4,4⟩,51138565684794462670929,38353924263595847003196,99999999999999999999999⟩)
(.leaf ⟨⟨11,4,1,3,0⟩,34493653457185419,19941643404935320,9999999999999999999⟩)))
(.branch 11699202000000000000000001245514255881210000000000000000009146745316627600000000000009999999999999999999
(.branch 11698214000000000007607963519570892112110000000000019019908798927230280200000000099999999999999999999999
(.leaf ⟨⟨11,5,0,1,6⟩,760796351957089211211,190199087989272302802,99999999999999999999999⟩)
(.leaf ⟨⟨11,5,1,0,2⟩,124551425588121,91467453166276,9999999999999999999⟩))
(.branch 11732033000000000000015986144720796913530000000000000069939383153486496600000000000999999999999999999999
(.leaf ⟨⟨11,6,1,2,1⟩,1598614472079691353,699393831534864966,999999999999999999999⟩)
(.branch 11763841000000000000018604238846656049370000000000000139531791349920370200000000099999999999999999999999
(.leaf ⟨⟨11,7,0,4,1⟩,1860423884665604937,1395317913499203702,99999999999999999999999⟩)
(.leaf ⟨⟨11,8,0,1,3⟩,24662303229278251089,18496727421958688316,99999999999999999999999⟩)))))
(.branch 12615969000000000358900028348017947657930000000002691750212610134607434400000000099999999999999999999999
(.branch 12584004000000000000024256113352340813370000000000000056850265669548781300000000000009999999999999999999
(.branch 11894816000000000000000175556003202416970000000000000001316670024018127200000000099999999999999999999999
(.leaf ⟨⟨11,11,0,1,0⟩,17555600320241697,13166700240181272,99999999999999999999999⟩)
(.leaf ⟨⟨12,0,1,2,4⟩,2425611335234081337,568502656695487813,9999999999999999999⟩))
(.branch 12584161000000000000019623713172043694490000000000000085853745127691163300000000000999999999999999999999
(.leaf ⟨⟨12,0,1,7,1⟩,1962371317204369449,858537451276911633,999999999999999999999⟩)
(.leaf ⟨⟨12,1,0,9,1⟩,35890002834801794765793,26917502126101346074344,99999999999999999999999⟩)))
(.branch 12648643000000000187141740907165835806890000000001403563056803743768551600000000099999999999999999999999
(.branch 12616835000000000006392197594312822610010000000000027965864475118598918700000000000999999999999999999999
(.leaf ⟨⟨12,1,1,4,3⟩,639219759431282261001,279658644751185989187,999999999999999999999⟩)
(.leaf ⟨⟨12,2,0,6,3⟩,18714174090716583580689,14035630568037437685516,99999999999999999999999⟩))
(.branch 12649509000000000003326939212911767635770000000000014555359056488983406400000000000999999999999999999999
(.leaf ⟨⟨12,2,1,1,5⟩,332693921291176763577,145553590564889834064,999999999999999999999⟩)
(.branch 12650497000000000000000006904146924576090000000000000000049353862781149300000000000000099999999999999999
(.leaf ⟨⟨12,2,2,0,1⟩,690414692457609,493538627811493,99999999999999999⟩)
(.leaf ⟨⟨12,3,0,3,5⟩,278413662711320103051,69603415677830025762,99999999999999999999999⟩))))))))
(.branch 14909473000000000000000002613852429390090000000000000000019603893220425600000000099999999999999999999999
(.branch 13698082000000000000000002595248497508310000000000000000010137689443391800000000000009999999999999999999
(.branch 12910593000000000000000035566351529052330000000000000000266747636467892400000000099999999999999999999999
(.branch 12746944000000000000006808227018872302170000000000000051061702641542266200000000099999999999999999999999
(.branch 12713991000000000050673449822619873240810000000000380050873669649049306000000000099999999999999999999999
(.branch 12682305000000000000000000455796331103610000000000000000003347254306542100000000000009999999999999999999
(.leaf ⟨⟨12,3,1,2,1⟩,45579633110361,33472543065421,9999999999999999999⟩)
(.leaf ⟨⟨12,4,0,0,7⟩,5067344982261987324081,3800508736696490493060,99999999999999999999999⟩))
(.branch 12715136000000000000005850134655484436730000000000000025594339117744410600000000000999999999999999999999
(.leaf ⟨⟨12,4,1,4,0⟩,585013465548443673,255943391177444106,999999999999999999999⟩)
(.leaf ⟨⟨12,5,0,6,0⟩,680822701887230217,510617026415422662,99999999999999999999999⟩)))
(.branch 12779618000000000000090251775725494712490000000000000676888317941210343600000000099999999999999999999999
(.branch 12747810000000000000003098977859105326170000000000000013558028133585801900000000000999999999999999999999
(.leaf ⟨⟨12,5,1,1,2⟩,309897785910532617,135580281335858019,999999999999999999999⟩)
(.leaf ⟨⟨12,6,0,3,2⟩,9025177572549471249,6768883179412103436,99999999999999999999999⟩))
(.branch 12812292000000000000047719387685576798730000000000000357895407641825990400000000099999999999999999999999
(.leaf ⟨⟨12,7,0,0,4⟩,4771938768557679873,3578954076418259904,99999999999999999999999⟩)
(.leaf ⟨⟨12,10,0,0,1⟩,3556635152905233,2667476364678924,99999999999999999999999⟩))))
(.branch 13633600000000000000000002526574724265690000000000000000011744624694828700000000000000099999999999999999
(.branch 13631808000000000022559667450323841042730000000000169197505877428807820400000000099999999999999999999999
(.branch 13631746000000000068484578557857822248490000000000513634339183933666863600000000099999999999999999999999
(.leaf ⟨⟨13,0,0,8,2⟩,6848457855785782224849,5136343391839336668636,99999999999999999999999⟩)
(.leaf ⟨⟨13,0,0,10,0⟩,2255966745032384104273,1691975058774288078204,99999999999999999999999⟩))
(.branch 13632612000000000001217494444475103504570000000000005326538194578577832400000000000999999999999999999999
(.leaf ⟨⟨13,0,1,3,4⟩,121749444447510350457,53265381945785778324,999999999999999999999⟩)
(.leaf ⟨⟨13,0,2,2,0⟩,252657472426569,117446246948287,99999999999999999⟩)))
(.branch 13665286000000000000632861985098569256730000000000002768771184806240498100000000000999999999999999999999
(.branch 13664420000000000001018855668602163644910000000000002547139171505409112200000000099999999999999999999999
(.leaf ⟨⟨13,1,0,5,4⟩,101885566860216364491,25471391715054091122,99999999999999999999999⟩)
(.leaf ⟨⟨13,1,1,0,6⟩,63286198509856925673,27687711848062404981,999999999999999999999⟩))
(.branch 13665408000000000000000000166798809782010000000000000000001224928759336600000000000009999999999999999999
(.leaf ⟨⟨13,1,1,4,0⟩,16679880978201,12249287593366,9999999999999999999⟩)
(.branch 13697094000000000018543964795627239087210000000000139079735967204293154000000000099999999999999999999999
(.leaf ⟨⟨13,2,0,2,6⟩,1854396479562723908721,1390797359672042931540,99999999999999999999999⟩)
(.leaf ⟨⟨13,2,1,1,2⟩,259524849750831,101376894433918,9999999999999999999⟩))))))
(.branch 14681185000000000000000000949731998554710000000000000000003709890619354300000000000009999999999999999999
(.branch 13795395000000000000017462924833572609930000000000000130971936251794574400000000099999999999999999999999
(.branch 13762721000000000000033027665526126018090000000000000247707491445945135600000000099999999999999999999999
(.branch 13730913000000000000001134071915822570970000000000000004961564631723747900000000000999999999999999999999
(.leaf ⟨⟨13,3,1,3,1⟩,113407191582257097,49615646317237479,999999999999999999999⟩)
(.leaf ⟨⟨13,4,0,5,1⟩,3302766552612601809,2477074914459451356,99999999999999999999999⟩))
(.branch 13763587000000000000000599092357078862010000000000000002621029062220021200000000000999999999999999999999
(.leaf ⟨⟨13,4,1,0,3⟩,59909235707886201,26210290622200212,999999999999999999999⟩)
(.leaf ⟨⟨13,5,0,2,3⟩,1746292483357260993,1309719362517945744,99999999999999999999999⟩)))
(.branch 13893696000000000000000013015517454847530000000000000000097616380911356400000000099999999999999999999999
(.branch 13861888000000000000000000090551790893970000000000000000000169784607926100000000000999999999999999999999
(.leaf ⟨⟨13,7,1,0,0⟩,9055179089397,1697846079261,999999999999999999999⟩)
(.leaf ⟨⟨13,8,0,2,0⟩,1301551745484753,976163809113564,99999999999999999999999⟩))
(.branch 14680197000000000006786169711065538949610000000000050896272832991542122000000000099999999999999999999999
(.leaf ⟨⟨14,0,0,4,5⟩,678616971106553894961,508962728329915421220,99999999999999999999999⟩)
(.branch 14680352000000000000422101088714367485290000000000003165758165357756139600000000099999999999999999999999
(.leaf ⟨⟨14,0,0,9,0⟩,42210108871436748529,31657581653577561396,99999999999999999999999⟩)
(.leaf ⟨⟨14,0,1,3,1⟩,94973199855471,37098906193543,9999999999999999999⟩)))))
(.branch 14745824000000000000012086484518858187690000000000000090648633891436407600000000099999999999999999999999
(.branch 14713859000000000000000002506405230970830000000000000000008224142164123000000000000009999999999999999999
(.branch 14712871000000000003524677056175468535370000000000026435077921316014015200000000099999999999999999999999
(.leaf ⟨⟨14,1,0,1,7⟩,352467705617546853537,264350779213160140152,99999999999999999999999⟩)
(.leaf ⟨⟨14,1,1,0,3⟩,250640523097083,82241421641230,9999999999999999999⟩))
(.branch 14714016000000000000000415013971938727770000000000000001815686127231933900000000000999999999999999999999
(.leaf ⟨⟨14,1,1,5,0⟩,41501397193872777,18156861272319339,999999999999999999999⟩)
(.leaf ⟨⟨14,2,0,7,0⟩,1208648451885818769,906486338914364076,99999999999999999999999⟩)))
(.branch 14778498000000000000006390562799178149130000000000000047929220993836118400000000099999999999999999999999
(.branch 14746690000000000000000219238035260836410000000000000000959166404266159200000000000999999999999999999999
(.leaf ⟨⟨14,2,1,2,2⟩,21923803526083641,9591664042661592,999999999999999999999⟩)
(.leaf ⟨⟨14,3,0,4,2⟩,639056279917814913,479292209938361184,99999999999999999999999⟩))
(.branch 14811172000000000000000481460455134525510000000000000001203651137836313700000000099999999999999999999999
(.leaf ⟨⟨14,4,0,1,4⟩,48146045513452551,12036511378363137,99999999999999999999999⟩)
(.branch 14812160000000000000000000000274207612770000000000000000000001499572882300000000000009999999999999999999
(.leaf ⟨⟨14,4,1,0,0⟩,27420761277,14995728823,9999999999999999999⟩)
(.leaf ⟨⟨14,7,0,1,1⟩,261385242939009,196038932204256,99999999999999999999999⟩)))))))
(.branch 17825829000000000000000009125228588013090000000000000000068439214410098100000000099999999999999999999999
(.branch 15892576000000000000000000956540113239690000000000000000007174050849297600000000099999999999999999999999
(.branch 15761601000000000000002338628453105736330000000000000017539713398293022400000000099999999999999999999999
(.branch 15728896000000000000007832669405949259690000000000000058745020544619447600000000099999999999999999999999
(.branch 15728648000000000000669181180800065340330000000000005018858856000490052400000000099999999999999999999999
(.leaf ⟨⟨15,0,0,0,8⟩,66918118080006534033,50188588560004900524,99999999999999999999999⟩)
(.leaf ⟨⟨15,0,0,8,0⟩,783266940594925969,587450205446194476,99999999999999999999999⟩))
(.branch 15729793000000000000000080230227505146810000000000000000351007245335017200000000000999999999999999999999
(.leaf ⟨⟨15,0,1,4,1⟩,8023022750514681,3510072453350172,999999999999999999999⟩)
(.leaf ⟨⟨15,1,0,6,1⟩,233862845310573633,175397133982930224,99999999999999999999999⟩)))
(.branch 15794275000000000000000176190603989939910000000000000000440476509974849700000000099999999999999999999999
(.branch 15762467000000000000000008455487040269010000000000000000015854038200504300000000000999999999999999999999
(.leaf ⟨⟨15,1,1,1,3⟩,845548704026901,158540382005043,999999999999999999999⟩)
(.leaf ⟨⟨15,2,0,3,3⟩,17619060398993991,4404765099748497,99999999999999999999999⟩))
(.branch 15826949000000000000000648912927314110410000000000000004866846954855828000000000099999999999999999999999
(.leaf ⟨⟨15,3,0,0,5⟩,64891292731411041,48668469548558280,99999999999999999999999⟩)
(.branch 15860768000000000000000000033188495764410000000000000000000145199668969200000000000999999999999999999999
(.leaf ⟨⟨15,4,1,1,0⟩,3318849576441,1451996689692,999999999999999999999⟩)
(.leaf ⟨⟨15,5,0,3,0⟩,95654011323969,71740508492976,99999999999999999999999⟩)))))
(.branch 16778244000000000000000008134284461248890000000000000000035587494517963800000000000999999999999999999999
(.branch 16777378000000000000000064477006581290310000000000000000161192516453225700000000099999999999999999999999
(.branch 15925250000000000000000000104219985745890000000000000000000781649893094100000000099999999999999999999999
(.leaf ⟨⟨15,6,0,0,2⟩,10421998574589,7816498930941,99999999999999999999999⟩)
(.leaf ⟨⟨16,0,0,5,2⟩,6447700658129031,1611925164532257,99999999999999999999999⟩))
(.branch 16777440000000000000000143898589366372330000000000000001079239420247792400000000099999999999999999999999
(.leaf ⟨⟨16,0,0,7,0⟩,14389858936637233,10792394202477924,99999999999999999999999⟩)
(.leaf ⟨⟨16,0,1,0,4⟩,813428446124889,355874945179638,999999999999999999999⟩)))
(.branch 16811040000000000000000000000015595431390000000000000000000000148643955400000000000009999999999999999999
(.branch 16810052000000000000000237469888504980810000000000000001781024163787356000000000099999999999999999999999
(.leaf ⟨⟨16,1,0,2,4⟩,23746988850498081,17810241637873560,99999999999999999999999⟩)
(.leaf ⟨⟨16,1,1,1,0⟩,1559543139,1486439554,9999999999999999999⟩))
(.branch 16876545000000000000000000006602075599770000000000000000000028884080748900000000000999999999999999999999
(.leaf ⟨⟨16,3,1,0,1⟩,660207559977,288840807489,999999999999999999999⟩)
(.branch 16908353000000000000000000038139336347490000000000000000000286045022606100000000099999999999999999999999
(.leaf ⟨⟨16,4,0,2,1⟩,3813933634749,2860450226061,99999999999999999999999⟩)
(.leaf ⟨⟨17,0,0,1,5⟩,912522858801309,684392144100981,99999999999999999999999⟩))))))
(.branch 18939907000000000000000000007445791331370000000000000000000055843434985200000000099999999999999999999999
(.branch 17891456000000000000000000013957102053090000000000000000000104678265398100000000099999999999999999999999
(.branch 17826817000000000000000000000027863451630000000000000000000000161085579700000000000009999999999999999999
(.branch 17825984000000000000000000074604538013390000000000000000000186511345033400000000099999999999999999999999
(.leaf ⟨⟨17,0,0,6,0⟩,7460453801339,1865113450334,99999999999999999999999⟩)
(.leaf ⟨⟨17,0,1,0,1⟩,2786345163,1610855797,9999999999999999999⟩))
(.branch 17859648000000000000000000002416031628570000000000000000000010570138374900000000000999999999999999999999
(.leaf ⟨⟨17,1,1,2,0⟩,241603162857,105701383749,999999999999999999999⟩)
(.leaf ⟨⟨17,2,0,4,0⟩,1395710205309,1046782653981,99999999999999999999999⟩)))
(.branch 18874528000000000000000000046645137867370000000000000000000349838534005200000000099999999999999999999999
(.branch 17924130000000000000000000005397437027430000000000000000000013493592568500000000099999999999999999999999
(.leaf ⟨⟨17,3,0,1,2⟩,539743702743,134935925685,99999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,5,0⟩,4664513786737,3498385340052,99999999999999999999999⟩))
(.branch 18875425000000000000000000000477787307130000000000000000000002090319468600000000000999999999999999999999
(.leaf ⟨⟨18,0,1,1,1⟩,47778730713,20903194686,999999999999999999999⟩)
(.branch 18907233000000000000000000001975193766630000000000000000000004937984416500000000099999999999999999999999
(.leaf ⟨⟨18,1,0,3,1⟩,197519376663,49379844165,99999999999999999999999⟩)
(.leaf ⟨⟨18,2,0,0,3⟩,744579133137,558434349852,99999999999999999999999⟩)))))
(.branch 20971616000000000000000000000013893170410000000000000000000000104198778000000000099999999999999999999999
(.branch 19923010000000000000000000002724789664170000000000000000000020435922481200000000099999999999999999999999
(.branch 19038208000000000000000000000003963959370000000000000000000000029729695200000000099999999999999999999999
(.leaf ⟨⟨18,5,0,0,0⟩,396395937,297296952,99999999999999999999999⟩)
(.leaf ⟨⟨19,0,0,2,2⟩,272478966417,204359224812,99999999999999999999999⟩))
(.branch 19923072000000000000000000000816353469610000000000000000000006122651022000000000099999999999999999999999
(.leaf ⟨⟨19,0,0,4,0⟩,81635346961,61226510220,99999999999999999999999⟩)
(.leaf ⟨⟨20,0,0,3,0⟩,1389317041,1041987780,99999999999999999999999⟩)))
(.branch 22020160000000000000000000000000227062570000000000000000000000001702969200000000099999999999999999999999
(.branch 21037088000000000000000000000000044730630000000000000000000000000111826500000000099999999999999999999999
(.leaf ⟨⟨20,2,0,1,0⟩,4473063,1118265,99999999999999999999999⟩)
(.leaf ⟨⟨21,0,0,2,0⟩,22706257,17029692,99999999999999999999999⟩))
(.branch 22052865000000000000000000000000013216770000000000000000000000000099125700000000099999999999999999999999
(.leaf ⟨⟨21,1,0,0,1⟩,1321677,991257,99999999999999999999999⟩)
(.branch 23068704000000000000000000000000000696290000000000000000000000000005222100000000099999999999999999999999
(.leaf ⟨⟨22,0,0,1,0⟩,69629,52221,99999999999999999999999⟩)
(.leaf ⟨⟨23,0,0,0,0⟩,4753,3564,99999999999999999999999⟩)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_25 : testLength (tableTest table25) 25 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_1_1_6 : clearProfile ⟨9,8,0,0,6⟩ 381860114403519076710609 286395085802639307532956 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_1_3_5 : clearProfile ⟨10,6,0,2,5⟩ 139741828179065584999569 104806371134299188749676 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_1_6_3 : clearProfile ⟨10,5,0,5,3⟩ 267996577630159644640353 200997433222619733480264 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_11_0 : clearProfile ⟨11,2,0,10,0⟩ 187800434426586664957617 140850325819939998718212 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_2_1_6 : clearProfile ⟨10,5,1,0,5⟩ 4773159497079869046921 2088257279972442708027 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_2_9_1 : clearProfile ⟨11,1,1,8,0⟩ 6421096991150163989289 2809229933628196745313 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_3_2_5 : clearProfile ⟨10,3,1,1,4⟩ 104306712321602224539 86378996141326842196 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_9_3_2_4 : clearProfile ⟨7,7,1,1,3⟩ 520544872391692618197 479877304236091632400 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_3_4_4 : clearProfile ⟨11,1,1,3,3⟩ 38171073964969812699 31610420627240626141 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_3_4_3 : clearProfile ⟨8,5,1,3,2⟩ 190493558697219017877 175611249423998782105 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_3_6_2 : clearProfile ⟨9,3,1,5,1⟩ 69711177325411196757 64264991596863447010 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_3_8_1 : clearProfile ⟨10,1,1,7,0⟩ 25510827123656802837 23517793754621115115 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_4_2_5 : clearProfile ⟨11,0,2,1,3⟩ 3912035726297292489 3774503220294653299 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_4_3_4 : clearProfile ⟨10,1,2,2,2⟩ 20501399915608605273 10811285111746725436 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_6_3_3 : clearProfile ⟨8,0,4,0,1⟩ 5332817073912237 2576573483709061 9999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_19_1_1_1 : clearProfile ⟨3,19,0,0,1⟩ 251991931969872963258327 62997982992468240814581 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_16_1_2_1 : clearProfile ⟨5,16,0,1,1⟩ 127213158429877496000913 95409868822408122000684 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_17_1_3_0 : clearProfile ⟨4,17,0,2,0⟩ 92216526239851392285207 23054131559962848071301 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_1_8_2 : clearProfile ⟨11,3,0,7,2⟩ 98073431319922771952673 73555073489942078964504 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_14_2_2_1 : clearProfile ⟨6,13,1,1,0⟩ 1606125631909410557001 702679963960367118687 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_2_3_5 : clearProfile ⟨11,3,1,2,4⟩ 1746739209341375641161 764198404086851843007 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_3_1_5 : clearProfile ⟨8,6,1,0,4⟩ 213284476757035750941 9997709847986050825 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_15_3_1_1 : clearProfile ⟨5,13,1,0,0⟩ 18795183775524223263 2643072718433093896 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_3_3_4 : clearProfile ⟨9,4,1,2,3⟩ 78051520910477493981 3658665042678632530 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_3_5_3 : clearProfile ⟨10,2,1,4,2⟩ 28562978464571934621 1338889615526809435 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_3_7_2 : clearProfile ⟨11,0,1,6,1⟩ 10452630893680416861 489967073141269540 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_5_1_5 : clearProfile ⟨9,0,3,0,3⟩ 1120962830293089 743294689227546 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_14_1_4_0 : clearProfile ⟨6,14,0,3,0⟩ 46553695075466524599633 34915271306599893449724 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_1_5_4 : clearProfile ⟨11,4,0,4,4⟩ 51138565684794462670929 38353924263595847003196 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_2_5_4 : clearProfile ⟨12,1,1,4,3⟩ 639219759431282261001 279658644751185989187 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_3_1_6 : clearProfile ⟨11,2,1,0,5⟩ 6628253215523035257 1553496847388211388 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_9_4_1_2 : clearProfile ⟨9,6,2,0,0⟩ 49945121660836521 41946098269843171 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_5_1_2 : clearProfile ⟨9,3,3,0,0⟩ 628907815623969 220486236141606 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_1_10_1 : clearProfile ⟨12,1,0,9,1⟩ 35890002834801794765793 26917502126101346074344 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_2_2_6 : clearProfile ⟨12,2,1,1,5⟩ 332693921291176763577 145553590564889834064 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_15_1_1_2 : clearProfile ⟨6,15,0,0,2⟩ 24954283780573182860097 18715712835429887145072 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_3_3_5 : clearProfile ⟨12,0,1,2,4⟩ 2425611335234081337 568502656695487813 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_7_3 : clearProfile ⟨12,2,0,6,3⟩ 18714174090716583580689 14035630568037437685516 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_12_3_2_1 : clearProfile ⟨7,10,1,1,0⟩ 2252014326058815801 527815857670034953 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_9_2 : clearProfile ⟨13,0,0,8,2⟩ 6848457855785782224849 5136343391839336668636 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_1_1_7 : clearProfile ⟨12,4,0,0,7⟩ 5067344982261987324081 3800508736696490493060 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_2_4_5 : clearProfile ⟨13,0,1,3,4⟩ 121749444447510350457 53265381945785778324 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_11_3_1_2 : clearProfile ⟨8,9,1,0,1⟩ 1321615176915551931 433654979925415477 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_5_2_2 : clearProfile ⟨11,0,3,1,0⟩ 44752791693393 23381585503872 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_2_1_7 : clearProfile ⟨13,1,1,0,6⟩ 63286198509856925673 27687711848062404981 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_13_1_3_1 : clearProfile ⟨7,13,0,2,1⟩ 9132027946525866795777 6849020959894400096832 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_11_0 : clearProfile ⟨13,0,0,10,0⟩ 2255966745032384104273 1691975058774288078204 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_11_1_5_0 : clearProfile ⟨8,11,0,4,0⟩ 3341868480354916350657 2506401360266187262992 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_9_3_3_1 : clearProfile ⟨9,7,1,2,0⟩ 483645486934040571 158696175400232062 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_2_2_5 : clearProfile ⟨9,6,1,1,4⟩ 40041913260899432169 17518337051643501573 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_1_0 : clearProfile ⟨23,0,0,0,0⟩ 4753 3564 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_5_5 : clearProfile ⟨14,0,0,4,5⟩ 678616971106553894961 508962728329915421220 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_1_8 : clearProfile ⟨15,0,0,0,8⟩ 66918118080006534033 50188588560004900524 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_12_1_2_2 : clearProfile ⟨8,12,0,1,2⟩ 1784089690846741366641 1338067268135056024980 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_3_6 : clearProfile ⟨13,2,0,2,6⟩ 1854396479562723908721 1390797359672042931540 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_10_2_2_2 : clearProfile ⟨9,9,1,1,1⟩ 22465216081903796649 9828532035832911033 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_10_0 : clearProfile ⟨14,0,0,9,0⟩ 42210108871436748529 31657581653577561396 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_1_2_6 : clearProfile ⟨11,5,0,1,6⟩ 760796351957089211211 190199087989272302802 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_2_4_4 : clearProfile ⟨10,4,1,3,3⟩ 14653350669016847529 6410840917694870793 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_4_1_3 : clearProfile ⟨12,2,2,0,1⟩ 690414692457609 493538627811493 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_10_1_4_1 : clearProfile ⟨9,10,0,3,1⟩ 652888179808417317681 489666134856312988260 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_13_2_1_2 : clearProfile ⟨7,12,1,0,1⟩ 8989000936120280691 2809062792537587715 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_4_3_2 : clearProfile ⟨13,0,2,2,0⟩ 252657472426569 117446246948287 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_1_6_0 : clearProfile ⟨10,8,0,5,0⟩ 238924633397349486321 179193475048012114740 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_2_4_1 : clearProfile ⟨10,7,1,3,0⟩ 8221152844482703209 3596754369461182653 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_9_2_1_3 : clearProfile ⟨10,8,1,0,2⟩ 4368392149652167833 1911171565472823426 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_1_2_7 : clearProfile ⟨14,1,0,1,7⟩ 352467705617546853537 264350779213160140152 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_3_2_2 : clearProfile ⟨10,6,1,1,1⟩ 94257751075632459 54492762340600015 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_3_4_1 : clearProfile ⟨11,4,1,3,0⟩ 34493653457185419 19941643404935320 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_11_2_3_1 : clearProfile ⟨8,10,1,2,0⟩ 3289527701207863731 1027977406627457415 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_2_6_3 : clearProfile ⟨11,2,1,5,2⟩ 5362398255800861289 2346049236912876813 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_1_4_5 : clearProfile ⟨12,3,0,3,5⟩ 278413662711320103051 69603415677830025762 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_2_8_2 : clearProfile ⟨12,0,1,7,1⟩ 1962371317204369449 858537451276911633 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_9_0 : clearProfile ⟨15,0,0,8,0⟩ 783266940594925969 587450205446194476 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_4_2_2 : clearProfile ⟨11,3,2,1,0⟩ 142320078895617 132869136156454 99999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_1_6_4 : clearProfile ⟨13,1,0,5,4⟩ 101885566860216364491 25471391715054091122 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_2_5_1 : clearProfile ⟨12,4,1,4,0⟩ 585013465548443673 255943391177444106 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_2_3_2 : clearProfile ⟨11,6,1,2,1⟩ 1598614472079691353 699393831534864966 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_14_1_1_0 : clearProfile ⟨9,14,0,0,0⟩ 234281231531255601 175710923648441700 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_2_0 : clearProfile ⟨22,0,0,1,0⟩ 69629 52221 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_11_1_1_3 : clearProfile ⟨9,11,0,0,3⟩ 13892092355822251977 10419069266866688982 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_1_1_4 : clearProfile ⟨12,7,0,0,4⟩ 4771938768557679873 3578954076418259904 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_1_2_3 : clearProfile ⟨11,8,0,1,3⟩ 24662303229278251089 18496727421958688316 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_2_2_3 : clearProfile ⟨12,5,1,1,2⟩ 309897785910532617 135580281335858019 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_2_6_1 : clearProfile ⟨14,1,1,5,0⟩ 41501397193872777 18156861272319339 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_8_0 : clearProfile ⟨16,0,0,7,0⟩ 14389858936637233 10792394202477924 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_2_1_4 : clearProfile ⟨13,4,1,0,3⟩ 59909235707886201 26210290622200212 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_3_1_2 : clearProfile ⟨17,0,1,0,1⟩ 2786345163 1610855797 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_3_1_4 : clearProfile ⟨14,1,1,0,3⟩ 250640523097083 82241421641230 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_8_0 : clearProfile ⟨14,2,0,7,0⟩ 1208648451885818769 906486338914364076 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_1_7_0 : clearProfile ⟨12,5,0,6,0⟩ 680822701887230217 510617026415422662 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_9_1_3_2 : clearProfile ⟨10,9,0,2,2⟩ 5083815538230334857 3812861653672751142 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_1_4_2 : clearProfile ⟨12,6,0,3,2⟩ 9025177572549471249 6768883179412103436 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_1_6_1 : clearProfile ⟨13,4,0,5,1⟩ 3302766552612601809 2477074914459451356 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_2_4_2 : clearProfile ⟨13,3,1,3,1⟩ 113407191582257097 49615646317237479 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_3_0 : bitClearProfile ⟨21,0,0,2,0⟩ 22706257 17029692 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_1_5_1 : bitClearProfile ⟨11,7,0,4,1⟩ 1860423884665604937 1395317913499203702 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_2_1_5 : bitClearProfile ⟨16,0,1,0,4⟩ 813428446124889 355874945179638 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_2_5_2 : bitClearProfile ⟨15,0,1,4,1⟩ 8023022750514681 3510072453350172 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_3_4_2 : bitClearProfile ⟨14,0,1,3,1⟩ 94973199855471 37098906193543 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_3_1_3 : bitClearProfile ⟨11,5,1,0,2⟩ 124551425588121 91467453166276 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_1_3_3 : bitClearProfile ⟨13,5,0,2,3⟩ 1746292483357260993 1309719362517945744 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_11_1_2_0 : bitClearProfile ⟨11,11,0,1,0⟩ 17555600320241697 13166700240181272 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_3_2_3 : bitClearProfile ⟨13,2,1,1,2⟩ 259524849750831 101376894433918 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_1_1_5 : bitClearProfile ⟨15,3,0,0,5⟩ 64891292731411041 48668469548558280 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_1_7_1 : bitClearProfile ⟨15,1,0,6,1⟩ 233862845310573633 175397133982930224 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_10_1_1_1 : bitClearProfile ⟨12,10,0,0,1⟩ 3556635152905233 2667476364678924 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_1_5_2 : bitClearProfile ⟨14,3,0,4,2⟩ 639056279917814913 479292209938361184 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_3_5_1 : bitClearProfile ⟨13,1,1,4,0⟩ 16679880978201 12249287593366 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_2_3_3 : bitClearProfile ⟨14,2,1,2,2⟩ 21923803526083641 9591664042661592 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_6_0 : bitClearProfile ⟨18,0,0,5,0⟩ 4664513786737 3498385340052 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_7_0 : bitClearProfile ⟨17,0,0,6,0⟩ 7460453801339 1865113450334 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_1_1_1 : bitClearProfile ⟨21,1,0,0,1⟩ 1321677 991257 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_6_2 : bitClearProfile ⟨16,0,0,5,2⟩ 6447700658129031 1611925164532257 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_4_0 : bitClearProfile ⟨20,0,0,3,0⟩ 1389317041 1041987780 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_3_3_2 : bitClearProfile ⟨12,3,1,2,1⟩ 45579633110361 33472543065421 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_2_2_2 : bitClearProfile ⟨18,0,1,1,1⟩ 47778730713 20903194686 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_3_1_1 : bitClearProfile ⟨14,4,1,0,0⟩ 27420761277 14995728823 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_3_2_1 : bitClearProfile ⟨16,1,1,1,0⟩ 1559543139 1486439554 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_5_0 : bitClearProfile ⟨19,0,0,4,0⟩ 81635346961 61226510220 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_2_5 : bitClearProfile ⟨17,0,0,1,5⟩ 912522858801309 684392144100981 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_2_1_1 : bitClearProfile ⟨13,7,1,0,0⟩ 9055179089397 1697846079261 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_1_2_4 : bitClearProfile ⟨14,4,0,1,4⟩ 48146045513452551 12036511378363137 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_1_3_4 : bitClearProfile ⟨16,1,0,2,4⟩ 23746988850498081 17810241637873560 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_8_1_3_0 : bitClearProfile ⟨13,8,0,2,0⟩ 1301551745484753 976163809113564 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_2_2_4 : bitClearProfile ⟨15,1,1,1,3⟩ 845548704026901 158540382005043 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_2_0 : splitLow (bitClearProfile) ⟨20,2,0,1,0⟩ 4473063 1118265 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,2,0,1,0⟩ : DigitCounts).directMoves = [(1,⟨19,2,0,1,0⟩),(3,⟨20,1,0,1,0⟩),(7,⟨20,2,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_2_3_1 : bitClearProfile ⟨17,1,1,2,0⟩ 241603162857 105701383749 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_1_1_0 : splitLow (bitClearProfile) ⟨18,5,0,0,0⟩ 396395937 297296952 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,5,0,0,0⟩ : DigitCounts).directMoves = [(1,⟨17,5,0,0,0⟩),(3,⟨18,4,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_3_2 : splitLow (bitClearProfile) ⟨19,0,0,2,2⟩ 272478966417 204359224812 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,0,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨18,0,0,2,2⟩),(7,⟨19,0,0,1,2⟩),(9,⟨19,0,0,2,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_4_3 : bitClearProfile ⟨15,2,0,3,3⟩ 17619060398993991 4404765099748497 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_2_1_2 : bitClearProfile ⟨16,3,1,0,1⟩ 660207559977 288840807489 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_2_2_1 : bitClearProfile ⟨15,4,1,1,0⟩ 3318849576441 1451996689692 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_7_1_2_1 : bitClearProfile ⟨14,7,0,1,1⟩ 261385242939009 196038932204256 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_1_3 : splitLow (bitClearProfile) ⟨18,2,0,0,3⟩ 744579133137 558434349852 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,2,0,0,3⟩ : DigitCounts).directMoves = [(1,⟨17,2,0,0,3⟩),(3,⟨18,1,0,0,3⟩),(9,⟨18,2,0,0,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_1_4_0 : packedClearWith 6561 117649 ⟨15,5,0,3,0⟩ 95654011323969 71740508492976 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_6_1_1_2 : packedClearWith 59049 80703 ⟨15,6,0,0,2⟩ 10421998574589 7816498930941 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_5_0 : packedClearWith 9 117649 ⟨17,2,0,4,0⟩ 1395710205309 1046782653981 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_1_1_4_1 : packedClearWith 81 117649 ⟨18,1,0,3,1⟩ 197519376663 49379844165 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_4_1_3_1 : packedClearWith 59049 117649 ⟨16,4,0,2,1⟩ 3813933634749 2860450226061 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_3_1_2_2 : packedClearWith 59049 112847 ⟨17,3,0,1,2⟩ 539743702743 134935925685 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
abbrev valid_table_25 : table25.valid :=
⟨
⟨
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_19_1_1_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_17_1_3_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_15_3_1_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_16_1_2_1)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_14_2_2_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_14_1_4_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_15_1_1_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_9_3_2_4)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_12_3_2_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_13_2_1_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_13_1_3_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_6_3_3)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_7_3_4_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_8_3_1_5)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_11_3_1_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_11_2_3_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_11_1_5_0)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_12_1_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_5_1_5)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_3_6_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_7_5_1_2)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_6_3_3_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_7_2_2_5)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_9_4_1_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_9_3_3_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_8_1_1_6)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_10_2_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_10_1_4_1)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_11_1_1_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_14_1_1_0)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_3_8_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_4_3_4)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_3_5_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_3_2_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_2_4_4)⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_1_6_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_6_2_1_6)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_6_1_3_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_8_3_2_2)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_8_2_4_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_8_1_6_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_9_2_1_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_9_1_3_2)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_3_7_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_4_2_5)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_5_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_3_4_4)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_2_9_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_1_11_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_3_1_6),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_2_6_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_1_8_2)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_2_3_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_6_4_2_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_1_5_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_6_3_4_1)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_1_2_6),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_7_3_1_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_7_2_3_2),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_7_1_5_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_8_1_2_3)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_11_1_2_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_3_3_5)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_1_2_8_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_1_1_10_1)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_2_5_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_1_7_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_2_2_6),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_4_1_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_1_4_5)⟩⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_5_3_3_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_1_1_7)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_2_5_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_1_7_0)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_6_2_2_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_6_1_4_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_7_1_1_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_10_1_1_1)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_9_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_11_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_1_2_4_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_4_3_2)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_1_1_6_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_2_1_7)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_3_3_5_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_1_3_6),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_4_3_2_3)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_2_4_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_4_1_6_1)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_5_2_1_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_5_1_3_3)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_8_2_1_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_8_1_3_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_5_5),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_10_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_2_3_4_2)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_1_1_2_7),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_3_3_1_4)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_2_6_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_1_8_0)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_3_2_3_3),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_3_1_5_2)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_4_1_2_4),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_6_3_1_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_7_1_2_1)⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_1_8),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_9_0)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_1_2_5_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_1_1_7_1)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_2_2_2_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_2_1_4_3)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_3_1_1_5),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_5_2_2_1),
(family_valid_of_check (packedClearWith 6561 117649) (@packedClearWith_sound 6561 117649) _ family_25_5_1_4_0)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (packedClearWith 59049 80703) (@packedClearWith_sound 59049 80703) _ family_25_6_1_1_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_0_1_6_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_8_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_1_2_1_5)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_1_1_3_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_3_3_2_1)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_4_2_1_2),
⟨
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_25_4_1_3_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_0_1_2_5)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_0_1_7_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_2_3_1_2)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_2_2_3_1),
(family_valid_of_check (packedClearWith 9 117649) (@packedClearWith_sound 9 117649) _ family_25_2_1_5_0)⟩⟩,
⟨
⟨
(family_valid_of_check (packedClearWith 59049 112847) (@packedClearWith_sound 59049 112847) _ family_25_3_1_2_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_0_1_6_0)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_1_2_2_2),
⟨
(family_valid_of_check (packedClearWith 81 117649) (@packedClearWith_sound 81 117649) _ family_25_1_1_4_1),
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_25_2_1_1_3)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_25_5_1_1_0),
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_25_0_1_3_2)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_0_1_5_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_0_1_4_0)⟩⟩,
⟨
⟨
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_25_2_1_2_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_0_1_3_0)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_25_1_1_1_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_2_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_25_0_1_1_0)⟩⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def table27 : FamilyTree :=
(.branch 13632736000000000000420819626911603670730000000000003616418668771594045300000000000999999999999999999999
(.branch 10748066000000022008730289335800962604030000000055021825723339502406510000000009999999999999999999999999
(.branch 9505888000000000000109950381563130529470000000000000958844636092534793100000000000000099999999999999999
(.branch 8491008000000000000002178250666344152190000000000000001898524140343902100000000000000000999999999999999
(.branch 7604288000000000024949572373797461007030000000000234876833675202660261400000000000009999999999999999999
(.branch 5865504000000009697750972657233477010110000000024244377431643083692525200000009999999999999999999999999
(.branch 3866624000000005307915162769664545228590000000013269787906924161363071400000009999999999999999999999999
(.leaf ⟨⟨3,22,0,0,0⟩,530791516276966454522859,132697879069241613630714,9999999999999999999999999⟩)
(.leaf ⟨⟨5,19,0,1,0⟩,969775097265723347701011,242443774316430836925252,9999999999999999999999999⟩))
(.branch 6782980000000047771236464926980907057310000000119428091162317452267643200000009999999999999999999999999
(.leaf ⟨⟨6,15,0,0,4⟩,4777123646492698090705731,1194280911623174522676432,9999999999999999999999999⟩)
(.branch 6881281000000001924193712204940121334270000000004810484280512350303335600000009999999999999999999999999
(.leaf ⟨⟨6,18,0,0,1⟩,192419371220494012133427,48104842805123503033356,9999999999999999999999999⟩)
(.leaf ⟨⟨7,8,2,2,0⟩,2494957237379746100703,2348768336752026602614,9999999999999999999⟩))))
(.branch 7766083000000017481898910576083090663710000000043704747276440207726659200000009999999999999999999999999
(.branch 7668770000000000212622559415375984817390000000001229224171620142412225500000000000999999999999999999999
(.leaf ⟨⟨7,10,1,1,2⟩,21262255941537598481739,12292241716201424122255,999999999999999999999⟩)
(.branch 7733409000000326143582244988610001785830000000815358955612471525004464500000009999999999999999999999999
(.leaf ⟨⟨7,12,0,5,1⟩,32614358224498861000178583,8153589556124715250044645,9999999999999999999999999⟩)
(.leaf ⟨⟨7,13,0,2,3⟩,1748189891057608309066371,437047472764402077266592,9999999999999999999999999⟩)))
(.branch 7832576000000000024343848898820287434990000000000197793772302914835409200000000099999999999999999999999
(.leaf ⟨⟨7,15,1,0,0⟩,2434384889882028743499,1977937723029148354092,99999999999999999999999⟩)
(.branch 7864384000000000704159290200283681043070000000001760398225500709202607600000009999999999999999999999999
(.leaf ⟨⟨7,16,0,2,0⟩,70415929020028368104307,17603982255007092026076,9999999999999999999999999⟩)
(.leaf ⟨⟨8,3,4,0,0⟩,217825066634415219,18985241403439021,999999999999999⟩)))))
(.branch 8716512000000119352345826888835941821030000000298380864567222089854552500000009999999999999999999999999
(.branch 8620065000000000000489401162077659726510000000000003919032743200009528600000000000009999999999999999999
(.branch 8522785000000000000300451667403456644670000000000000178979997183699759000000000000000099999999999999999
(.leaf ⟨⟨8,4,3,1,1⟩,30045166740345664467,1789799971836997590,99999999999999999⟩)
(.leaf ⟨⟨8,7,2,1,1⟩,48940116207765972651,39190327432000095286,9999999999999999999⟩))
(.branch 8651873000000000077809292052479460378990000000000449834969678396880316000000000000999999999999999999999
(.leaf ⟨⟨8,8,1,3,1⟩,7780929205247946037899,4498349696783968803160,999999999999999999999⟩)
(.branch 8684547000000000024490941641411346573570000000000195162191204996668008100000000000999999999999999999999
(.leaf ⟨⟨8,9,1,0,3⟩,2449094164141134657357,1951621912049966680081,999999999999999999999⟩)
(.leaf ⟨⟨8,10,0,7,0⟩,11935234582688883594182103,2983808645672220898545525,9999999999999999999999999⟩))))
(.branch 8781860000000164342823339311712468261630000000410857058348279281170654000000009999999999999999999999999
(.branch 8717378000000010732434011318874804257070000000087201026341965857784588600000000099999999999999999999999
(.leaf ⟨⟨8,10,1,2,2⟩,1073243401131887480425707,872010263419658577845886,99999999999999999999999⟩)
(.branch 8749186000000006397506368586065462686110000000015993765921465163656715200000009999999999999999999999999
(.leaf ⟨⟨8,11,0,4,2⟩,639750636858606546268611,159937659214651636567152,9999999999999999999999999⟩)
(.leaf ⟨⟨8,12,0,1,4⟩,16434282333931171246826163,4108570583482792811706540,9999999999999999999999999⟩)))
(.branch 8782848000000000000102601727856726436170000000000000881733598768742810800000000000999999999999999999999
(.leaf ⟨⟨8,12,1,0,0⟩,10260172785672643617,8817335987687428108,999999999999999999999⟩)
(.branch 8880161000000000138945439015321029626430000000000347363597538302574066000000009999999999999999999999999
(.leaf ⟨⟨8,15,0,1,1⟩,13894543901532102962643,3473635975383025740660,9999999999999999999999999⟩)
(.leaf ⟨⟨9,2,3,3,0⟩,10995038156313052947,9588446360925347931,99999999999999999⟩))))))
(.branch 9831456000000000000350984671793069096790000000000000219365419870668185400000000099999999999999999999999
(.branch 9667650000000000008962467745927243274370000000000071419664850357719842600000000000999999999999999999999
(.branch 9603168000000000000179096508176872580910000000000000090947445558568107400000000000009999999999999999999
(.branch 9538562000000000000057606279848761843710000000000000232337827905650795400000000000000099999999999999999
(.leaf ⟨⟨9,3,3,0,2⟩,5760627984876184371,2323378279056507954,99999999999999999⟩)
(.leaf ⟨⟨9,5,2,3,0⟩,17909650817687258091,909474455585681074,9999999999999999999⟩))
(.branch 9634976000000000028474334738302573444590000000000164617247705811752726500000000000999999999999999999999
(.leaf ⟨⟨9,6,1,5,0⟩,2847433473830257344459,1646172477058117527265,999999999999999999999⟩)
(.branch 9635842000000000004600734115487016390030000000000045468192625711529167000000000000009999999999999999999
(.leaf ⟨⟨9,6,2,0,2⟩,460073411548701639003,454681926257115291670,9999999999999999999⟩)
(.leaf ⟨⟨9,7,1,2,2⟩,896246774592724327437,714196648503577198426,999999999999999999999⟩))))
(.branch 9733155000000002057753922477621819164910000000016719250620130677280714800000000099999999999999999999999
(.branch 9700481000000003927537579816585643197870000000031911242836009758350982600000000099999999999999999999999
(.leaf ⟨⟨9,8,1,4,1⟩,392753757981658564319787,319112428360097583509826,99999999999999999999999⟩)
(.branch 9732289000000002341169454500098030164510000000005852923636250245075411200000009999999999999999999999999
(.leaf ⟨⟨9,9,0,6,1⟩,234116945450009803016451,58529236362502450754112,9999999999999999999999999⟩)
(.leaf ⟨⟨9,9,1,1,3⟩,205775392247762181916491,167192506201306772807148,99999999999999999999999⟩)))
(.branch 9764963000000060141307550325776807848830000000150353268875814442019622000000009999999999999999999999999
(.leaf ⟨⟨9,10,0,3,3⟩,6014130755032577680784883,1503532688758144420196220,9999999999999999999999999⟩)
(.branch 9797637000000031472183843896899879284670000000078680459609742249698211600000009999999999999999999999999
(.leaf ⟨⟨9,11,0,0,5⟩,3147218384389689987928467,786804596097422496982116,9999999999999999999999999⟩)
(.leaf ⟨⟨9,12,1,1,0⟩,35098467179306909679,2193654198706681854,99999999999999999999999⟩)))))
(.branch 10618945000000000001683640087072752073230000000000004011798644978042049400000000000009999999999999999999
(.branch 9895938000000000003897957678663067172370000000000029234682589973003792700000009999999999999999999999999
(.branch 9863264000000000050847126821488460925630000000000127117817053721152314000000009999999999999999999999999
(.leaf ⟨⟨9,13,0,3,0⟩,5084712682148846092563,1271178170537211523140,9999999999999999999999999⟩)
(.leaf ⟨⟨9,14,0,0,2⟩,389795767866306717237,292346825899730037927,9999999999999999999999999⟩))
(.branch 10489888000000000000000091817638698982770000000000000000413134541314026400000000000000000999999999999999
(.leaf ⟨⟨10,0,4,1,0⟩,9181763869898277,4131345413140264,999999999999999⟩)
(.branch 10521665000000000000021081036109873066110000000000000045497158010565894600000000000000099999999999999999
(.leaf ⟨⟨10,1,3,2,1⟩,2108103610987306611,454971580105658946,99999999999999999⟩)
(.leaf ⟨⟨10,4,2,2,1⟩,168364008707275207323,40117986449780420494,9999999999999999999⟩))))
(.branch 10683584000000001437283604502304851290670000000011677929286581226916736600000000099999999999999999999999
(.branch 10650753000000000003279817871966363527170000000000026136048667231959357100000000000999999999999999999999
(.leaf ⟨⟨10,5,1,4,1⟩,327981787196636352717,261360486672319593571,999999999999999999999⟩)
(.branch 10683427000000000008586765843726211565130000000000073792518969522130637800000000000999999999999999999999
(.leaf ⟨⟨10,6,1,1,3⟩,858676584372621156513,737925189695221306378,999999999999999999999⟩)
(.leaf ⟨⟨10,6,1,6,0⟩,143728360450230485129067,116779292865812269167366,99999999999999999999999⟩)))
(.branch 10715392000000000856751693378255657738910000000002141879233445639144347200000009999999999999999999999999
(.leaf ⟨⟨10,7,0,8,0⟩,85675169337825565773891,21418792334456391443472,9999999999999999999999999⟩)
(.branch 10716258000000000753035690880775794515310000000006118414988406303330436800000000099999999999999999999999
(.leaf ⟨⟨10,7,1,3,2⟩,75303569088077579451531,61184149884063033304368,99999999999999999999999⟩)
(.leaf ⟨⟨10,8,0,5,2⟩,2200873028933580096260403,550218257233395024065100,9999999999999999999999999⟩)))))))
(.branch 11894818000000000000390532240445809276710000000000000976330601114523191700000009999999999999999999999999
(.branch 11634722000000000000322422538877201189070000000000000365244282321829471900000000000009999999999999999999
(.branch 10879041000000000001426458830432864545170000000000010698441228246484088700000009999999999999999999999999
(.branch 10780740000000011517255511232503674769470000000028793138778081259186923600000009999999999999999999999999
(.branch 10748932000000000011252594808216024101370000000000049230102285945105443400000000099999999999999999999999
(.leaf ⟨⟨10,8,1,0,4⟩,1125259480821602410137,492301022859451054434,99999999999999999999999⟩)
(.leaf ⟨⟨10,9,0,2,4⟩,1151725551123250367476947,287931387780812591869236,9999999999999999999999999⟩))
(.branch 10781728000000000000007384654023119694090000000000000026538600395586400600000000000999999999999999999999
(.leaf ⟨⟨10,9,1,1,0⟩,738465402311969409,265386003955864006,999999999999999999999⟩)
(.branch 10847233000000000000344124379271675392110000000000002796010581582362560800000000099999999999999999999999
(.leaf ⟨⟨10,11,1,0,1⟩,34412437927167539211,27960105815823625608,99999999999999999999999⟩)
(.leaf ⟨⟨10,12,0,2,1⟩,142645883043286454517,106984412282464840887,9999999999999999999999999⟩))))
(.branch 11600903000000000077444328974192636462370000000000036302029206652798341700000000000999999999999999999999
(.branch 11537442000000000000000115279263905449770000000000000000025892803416263100000000000000099999999999999999
(.leaf ⟨⟨11,0,3,1,2⟩,11527926390544977,258928034162631,99999999999999999⟩)
(.branch 11568229000000000629068344220893264419970000000005012888368010243200846600000000000999999999999999999999
(.leaf ⟨⟨11,1,1,3,5⟩,62906834422089326441997,50128883680102432008466,999999999999999999999⟩)
(.leaf ⟨⟨11,2,1,0,7⟩,7744432897419263646237,363020292066527983417,999999999999999999999⟩)))
(.branch 11602048000000000000616128615921609164430000000000003008440507429732248100000000000009999999999999999999
(.leaf ⟨⟨11,2,2,4,0⟩,61612861592160916443,30084405074297322481,9999999999999999999⟩)
(.branch 11633856000000000001200250375032958211970000000000009564495176043885751600000000000999999999999999999999
(.leaf ⟨⟨11,3,1,6,0⟩,120025037503295821197,95644951760438857516,999999999999999999999⟩)
(.leaf ⟨⟨11,3,2,1,2⟩,32242253887720118907,3652442823218294719,9999999999999999999⟩)))))
(.branch 11732035000000000004117890585966571234170000000000018015771313603749149400000000099999999999999999999999
(.branch 11699204000000000000547511875200053460270000000000000427743652500041765800000000000999999999999999999999
(.branch 11666530000000000003142329643466946192330000000000027004395373544068840300000000000999999999999999999999
(.leaf ⟨⟨11,4,1,3,2⟩,314232964346694619233,270043953735440688403,999999999999999999999⟩)
(.leaf ⟨⟨11,5,1,0,4⟩,54751187520005346027,4277436525000417658,999999999999999999999⟩))
(.branch 11699361000000000275573646365606261641710000000002239035876720550875838800000000099999999999999999999999
(.leaf ⟨⟨11,5,1,5,1⟩,27557364636560626164171,22390358767205508758388,99999999999999999999999⟩)
(.branch 11731169000000008054101726062377398447230000000020135254315155943496118000000009999999999999999999999999
(.leaf ⟨⟨11,6,0,7,1⟩,805410172606237739844723,201352543151559434961180,9999999999999999999999999⟩)
(.leaf ⟨⟨11,6,1,2,3⟩,411789058596657123417,180157713136037491494,99999999999999999999999⟩))))
(.branch 11797505000000000000000482014017026028270000000000000002786643535931725900000000000999999999999999999999
(.branch 11763843000000004214743252929315854766270000000010536858132323289636915600000009999999999999999999999999
(.leaf ⟨⟨11,7,0,4,3⟩,421474325292931585476627,105368581323232896369156,9999999999999999999999999⟩)
(.branch 11796517000000002201904810216859774973310000000005504762025542149437433200000009999999999999999999999999
(.leaf ⟨⟨11,8,0,1,5⟩,220190481021685977497331,55047620255421494374332,9999999999999999999999999⟩)
(.leaf ⟨⟨11,8,1,0,1⟩,48201401702602827,27866435359317259,999999999999999999999⟩)))
(.branch 11830336000000000000125932424116947510510000000000001023200945950198522800000000099999999999999999999999
(.leaf ⟨⟨11,9,1,2,0⟩,12593242411694751051,10232009459501985228,99999999999999999999999⟩)
(.branch 11862144000000000000522013054697349149970000000000003915097910230118624700000009999999999999999999999999
(.leaf ⟨⟨11,10,0,4,0⟩,52201305469734914997,39150979102301186247,9999999999999999999999999⟩)
(.leaf ⟨⟨11,11,0,1,2⟩,39053224044580927671,9763306011145231917,9999999999999999999999999⟩))))))
(.branch 12746946000000001542386610316001732555070000000003855966525790004331387600000009999999999999999999999999
(.branch 12650499000000000000061641746037816964110000000000000146880722980735734700000000000009999999999999999999
(.branch 12617825000000000000117990628843798209870000000000000428637831346610684200000000000009999999999999999999
(.branch 12584006000000000028340776385769931435170000000000013284738930829655360200000000000999999999999999999999
(.leaf ⟨⟨12,0,1,2,6⟩,2834077638576993143517,132847389308296553602,999999999999999999999⟩)
(.leaf ⟨⟨12,1,2,3,1⟩,11799062884379820987,4286378313466106842,9999999999999999999⟩))
(.branch 12649511000000005416469606801866189500630000000003385293504251166368437800000000099999999999999999999999
(.leaf ⟨⟨12,2,1,1,7⟩,541646960680186618950063,33852935042511663684378,99999999999999999999999⟩)
(.branch 12649633000000000001149936514855073587530000000000009882266924535788642800000000000999999999999999999999
(.leaf ⟨⟨12,2,1,5,1⟩,114993651485507358753,98822669245357886428,999999999999999999999⟩)
(.leaf ⟨⟨12,2,2,0,3⟩,6164174603781696411,1468807229807357347,9999999999999999999⟩))))
(.branch 12682464000000000100846261991132545984110000000000819375878677951936120800000000099999999999999999999999
(.branch 12651520000000000000000000688535315665470000000000000000003852839217542100000000000000099999999999999999
(.leaf ⟨⟨12,2,3,0,0⟩,68853531566547,38528392175421,99999999999999999⟩)
(.branch 12682307000000000000200362141800842609070000000000000156532923281908288300000000000999999999999999999999
(.leaf ⟨⟨12,3,1,2,3⟩,20036214180084260907,1565329232819082883,999999999999999999999⟩)
(.leaf ⟨⟨12,3,1,7,0⟩,10084626199113254598411,8193758786779519361208,99999999999999999999999⟩)))
(.branch 12714272000000002947401043175700066098430000000007368502607939250165246000000009999999999999999999999999
(.leaf ⟨⟨12,4,0,9,0⟩,294740104317570006609843,73685026079392501652460,9999999999999999999999999⟩)
(.branch 12715138000000000001506943346579139998970000000000006592877141283737495400000000099999999999999999999999
(.leaf ⟨⟨12,4,1,4,2⟩,150694334657913999897,65928771412837374954,99999999999999999999999⟩)
(.leaf ⟨⟨12,5,0,6,2⟩,154238661031600173255507,38559665257900043313876,9999999999999999999999999⟩)))))
(.branch 12812294000000000084063502390790297698470000000000210158755976975744246100000009999999999999999999999999
(.branch 12748800000000000000000010932847357179510000000000000000034592212341075700000000000009999999999999999999
(.branch 12747812000000000027539938120551942791790000000000223761997229484535183200000000099999999999999999999999
(.leaf ⟨⟨12,5,1,1,4⟩,2753993812055194279179,2237619972294845351832,99999999999999999999999⟩)
(.leaf ⟨⟨12,5,2,0,0⟩,1093284735717951,345922123410757,9999999999999999999⟩))
(.branch 12779620000000000805787753289236445619710000000002014469383223091114049200000009999999999999999999999999
(.leaf ⟨⟨12,6,0,3,4⟩,80578775328923644561971,20144693832230911140492,9999999999999999999999999⟩)
(.branch 12780608000000000000000176393180137097070000000000000001019773072667592400000000000999999999999999999999
(.leaf ⟨⟨12,6,1,2,0⟩,17639318013709707,10197730726675924,999999999999999999999⟩)
(.leaf ⟨⟨12,7,0,0,6⟩,8406350239079029769847,2101587559769757442461,9999999999999999999999999⟩))))
(.branch 12910595000000000000380443574973171475710000000000000951108937432928689200000009999999999999999999999999
(.branch 12846113000000000000024595170010886253870000000000000199835756338450812600000000099999999999999999999999
(.leaf ⟨⟨12,8,1,1,1⟩,2459517001088625387,1998357563384508126,99999999999999999999999⟩)
(.branch 12877921000000000000142915395413868019110000000000000357288488534670047700000009999999999999999999999999
(.leaf ⟨⟨12,9,0,3,1⟩,14291539541386801911,3572884885346700477,9999999999999999999999999⟩)
(.leaf ⟨⟨12,10,0,0,3⟩,38044357497317147571,9511089374329286892,9999999999999999999999999⟩)))
(.branch 13008896000000000000000036119913420555090000000000000000270899350654163100000009999999999999999999999999
(.leaf ⟨⟨12,13,0,0,0⟩,3611991342055509,2708993506541631,9999999999999999999999999⟩)
(.branch 13632614000000001982158744997908965247830000000001238849215623693103279800000000099999999999999999999999
(.leaf ⟨⟨13,0,1,3,6⟩,198215874499790896524783,12388492156236931032798,99999999999999999999999⟩)
(.leaf ⟨⟨13,0,1,7,0⟩,42081962691160367073,36164186687715940453,999999999999999999999⟩))))))))
(.branch 15826951000000000005581352399427410647230000000000013953380998568526618000000009999999999999999999999999
(.branch 14713152000000000206555845996639258628670000000000516389614991598146571600000009999999999999999999999999
(.branch 13763589000000000005254479638113945894830000000000042692647059675810395400000000099999999999999999999999
(.branch 13697096000000150273696695962087981361790000000375684241739905219953404400000009999999999999999999999999
(.branch 13664422000000290960887288679159084656830000000727402218221697897711642000000009999999999999999999999999
(.branch 13633602000000000000022557816222648762510000000000000110145587024652160600000000000009999999999999999999
(.leaf ⟨⟨13,0,2,2,2⟩,2255781622264876251,1101455870246521606,9999999999999999999⟩)
(.leaf ⟨⟨13,1,0,5,6⟩,29096088728867915908465683,7274022182216978977116420,9999999999999999999999999⟩))
(.branch 13665288000000005117282968371651901628910000000041577924118019671700734800000000099999999999999999999999
(.leaf ⟨⟨13,1,1,0,8⟩,511728296837165190162891,415779241180196717007348,99999999999999999999999⟩)
(.branch 13665410000000000000073322588395644429870000000000000057283272184097210800000000000999999999999999999999
(.leaf ⟨⟨13,1,1,4,2⟩,7332258839564442987,572832721840972108,999999999999999999999⟩)
(.leaf ⟨⟨13,2,0,2,8⟩,15027369669596208798136179,3756842417399052199534044,9999999999999999999999999⟩))))
(.branch 13730049000000000564436861967492784615870000000001411092154918731961539600000009999999999999999999999999
(.branch 13698084000000000000114797803450315244490000000000000986543623401146632300000000000999999999999999999999
(.leaf ⟨⟨13,2,1,1,4⟩,11479780345031524449,9865436234011466323,999999999999999999999⟩)
(.branch 13698241000000000000551466388528656475770000000000002412665449812872081400000000099999999999999999999999
(.leaf ⟨⟨13,2,1,6,1⟩,55146638852865647577,24126654498128720814,99999999999999999999999⟩)
(.leaf ⟨⟨13,3,0,8,1⟩,56443686196749278461587,14110921549187319615396,9999999999999999999999999⟩)))
(.branch 13730915000000000010078248960134920689390000000000081885772801096230601200000000099999999999999999999999
(.leaf ⟨⟨13,3,1,3,3⟩,1007824896013492068939,818857728010962306012,99999999999999999999999⟩)
(.branch 13762723000000000294878280086489362282110000000000737195700216223405705200000009999999999999999999999999
(.leaf ⟨⟨13,4,0,5,3⟩,29487828008648936228211,7371957002162234057052,9999999999999999999999999⟩)
(.leaf ⟨⟨13,4,1,0,5⟩,525447963811394589483,426926470596758103954,99999999999999999999999⟩)))))
(.branch 13861890000000000000000683787326478784290000000000000004701037869541641900000000099999999999999999999999
(.branch 13796385000000000000000103223916046056330000000000000000370960948290514900000000000999999999999999999999
(.branch 13795397000000000030763064965750267455270000000000076907662414375668638100000009999999999999999999999999
(.leaf ⟨⟨13,5,0,2,5⟩,3076306496575026745527,769076624143756686381,9999999999999999999999999⟩)
(.leaf ⟨⟨13,5,1,1,1⟩,10322391604605633,3709609482905149,999999999999999999999⟩))
(.branch 13829216000000000000009000610150302986670000000000000073129957471211766600000000099999999999999999999999
(.leaf ⟨⟨13,6,1,3,0⟩,900061015030298667,731299574712117666,99999999999999999999999⟩)
(.branch 13861024000000000000052299933605959017510000000000000130749834014897543700000009999999999999999999999999
(.leaf ⟨⟨13,7,0,5,0⟩,5229993360595901751,1307498340148975437,9999999999999999999999999⟩)
(.leaf ⟨⟨13,7,1,0,2⟩,68378732647878429,47010378695416419,99999999999999999999999⟩))))
(.branch 14680199000000054992706259260017260059390000000137481765648150043150148400000009999999999999999999999999
(.branch 13893698000000000000139223445131928778110000000000000348058612829821945200000009999999999999999999999999
(.leaf ⟨⟨13,8,0,2,2⟩,13922344513192877811,3480586128298219452,9999999999999999999999999⟩)
(.branch 14680105000000000032433949741328540056890000000000121627311529982025213300000000999999999999999999999999
(.leaf ⟨⟨14,0,0,1,9⟩,3243394974132854005689,1216273115299820252133,999999999999999999999999⟩)
(.leaf ⟨⟨14,0,0,4,7⟩,5499270625926001726005939,1374817656481500431501484,9999999999999999999999999⟩)))
(.branch 14681187000000000000042010292041488630090000000000000361025947231542914800000000000999999999999999999999
(.leaf ⟨⟨14,0,1,3,3⟩,4201029204148863009,3610259472315429148,999999999999999999999⟩)
(.branch 14681344000000000000201809297189041944570000000000000882915675202058507400000000099999999999999999999999
(.leaf ⟨⟨14,0,1,8,0⟩,20180929718904194457,8829156752020585074,99999999999999999999999⟩)
(.leaf ⟨⟨14,1,0,10,0⟩,20655584599663925862867,5163896149915981465716,9999999999999999999999999⟩))))))
(.branch 14876801000000000000050948863246724736510000000000000127372158116811841200000009999999999999999999999999
(.branch 14747680000000000000000003897523729232910000000000000000009287068261062700000000000009999999999999999999
(.branch 14714018000000000003688138355934147930990000000000029966124141964951939200000000099999999999999999999999
(.branch 14713861000000000000003127486296517718310000000000000016126101216419485000000000000999999999999999999999
(.leaf ⟨⟨14,1,1,0,5⟩,312748629651771831,161261012164194850,999999999999999999999⟩)
(.leaf ⟨⟨14,1,1,5,2⟩,368813835593414793099,299661241419649519392,99999999999999999999999⟩))
(.branch 14745826000000000107910798733068276000510000000000269776996832670690001200000009999999999999999999999999
(.leaf ⟨⟨14,2,0,7,2⟩,10791079873306827600051,2697769968326706900012,9999999999999999999999999⟩)
(.branch 14746692000000000001922878465342414890030000000000015623387530907120981400000000099999999999999999999999
(.leaf ⟨⟨14,2,1,2,4⟩,192287846534241489003,156233875309071209814,99999999999999999999999⟩)
(.leaf ⟨⟨14,2,2,1,0⟩,389752372923291,92870682610627,9999999999999999999⟩))))
(.branch 14811174000000000029319578709925250888190000000000073298946774813127220400000009999999999999999999999999
(.branch 14778500000000000011257753236208869404070000000000028144383090522173510100000009999999999999999999999999
(.leaf ⟨⟨14,3,0,4,4⟩,1125775323620886940407,281443830905221735101,9999999999999999999999999⟩)
(.branch 14779488000000000000000037774824329611530000000000000000135753274934541400000000000999999999999999999999
(.leaf ⟨⟨14,3,1,3,0⟩,3777482432961153,1357532749345414,999999999999999999999⟩)
(.leaf ⟨⟨14,4,0,1,6⟩,2931957870992525088819,732989467748131272204,9999999999999999999999999⟩)))
(.branch 14812162000000000000000004013323713395010000000000000000011914554774141400000000000999999999999999999999
(.leaf ⟨⟨14,4,1,0,2⟩,401332371339501,119145547741414,999999999999999999999⟩)
(.branch 14844993000000000000000250232185775881890000000000000001720346277209187900000000099999999999999999999999
(.leaf ⟨⟨14,5,1,2,1⟩,25023218577588189,17203462772091879,99999999999999999999999⟩)
(.leaf ⟨⟨14,6,0,4,1⟩,5094886324672473651,1273721581168118412,9999999999999999999999999⟩)))))
(.branch 15729795000000000000703677975199990573230000000000005717383548499923407400000000099999999999999999999999
(.branch 15007776000000000000000019003916417238270000000000000000047509791043095600000009999999999999999999999999
(.branch 14909475000000000000027036377952413425470000000000000067590944881033563600000009999999999999999999999999
(.leaf ⟨⟨14,7,0,1,3⟩,2703637795241342547,675909448810335636,9999999999999999999999999⟩)
(.leaf ⟨⟨14,10,0,1,0⟩,1900391641723827,475097910430956,9999999999999999999999999⟩))
(.branch 15728650000000005355573211369167706128510000000013388933028422919265321200000009999999999999999999999999
(.leaf ⟨⟨15,0,0,0,10⟩,535557321136916770612851,133889330284229192653212,9999999999999999999999999⟩)
(.branch 15728929000000000039489990513351155414910000000000098724976283377888537200000009999999999999999999999999
(.leaf ⟨⟨15,0,0,9,1⟩,3948999051335115541491,987249762833778885372,9999999999999999999999999⟩)
(.leaf ⟨⟨15,0,1,4,3⟩,70367797519999057323,57173835484999234074,99999999999999999999999⟩))))
(.branch 15763457000000000000000000756876289925070000000000000000004641780371806000000000000009999999999999999999
(.branch 15761603000000000004119778314302316024870000000000010299445785755790062100000009999999999999999999999999
(.leaf ⟨⟨15,1,0,6,3⟩,411977831430231602487,102994457857557900621,9999999999999999999999999⟩)
(.branch 15762469000000000000366364281824690277870000000000002976709789825608507600000000099999999999999999999999
(.leaf ⟨⟨15,1,1,1,5⟩,36636428182469027787,29767097898256085076,99999999999999999999999⟩)
(.leaf ⟨⟨15,1,2,0,1⟩,75687628992507,46417803718060,9999999999999999999⟩)))
(.branch 15794277000000000010729508989869002801790000000000026823772474672507004400000009999999999999999999999999
(.leaf ⟨⟨15,2,0,3,5⟩,1072950898986900280179,268237724746725070044,9999999999999999999999999⟩)
(.branch 15795265000000000000000001468677066889410000000000000000004360135042327900000000000999999999999999999999
(.leaf ⟨⟨15,2,1,2,1⟩,146867706688941,43601350423279,999999999999999999999⟩)
(.leaf ⟨⟨15,3,0,0,7⟩,558135239942741064723,139533809985685266180,9999999999999999999999999⟩)))))))
(.branch 17859650000000000000000000962236698996510000000000000000003006989684364000000000099999999999999999999999
(.branch 16811042000000000000000000158133420995130000000000000000000370625205457300000000000999999999999999999999
(.branch 15925252000000000000005234896417468725630000000000000013087241043671814000000009999999999999999999999999
(.branch 15859904000000000000018644752424231990910000000000000046611881060579977200000009999999999999999999999999
(.branch 15828096000000000000000091572546570323490000000000000000629561257670973900000000099999999999999999999999
(.leaf ⟨⟨15,3,1,4,0⟩,9157254657032349,6295612576709739,99999999999999999999999⟩)
(.leaf ⟨⟨15,4,0,6,0⟩,1864475242423199091,466118810605799772,9999999999999999999999999⟩))
(.branch 15860770000000000000000339810117786652590000000000000002760957207016552200000000099999999999999999999999
(.leaf ⟨⟨15,4,1,1,2⟩,33981011778665259,27609572070165522,99999999999999999999999⟩)
(.branch 15892578000000000000009893970959266062270000000000000024734927398165155600000009999999999999999999999999
(.leaf ⟨⟨15,5,0,3,2⟩,989397095926606227,247349273981651556,9999999999999999999999999⟩)
(.leaf ⟨⟨15,6,0,0,4⟩,523489641746872563,130872410436718140,9999999999999999999999999⟩))))
(.branch 16778246000000000000069712678415927204910000000000000566415512129408539800000000099999999999999999999999
(.branch 16023553000000000000000003859556521310910000000000000000009648891303277200000009999999999999999999999999
(.leaf ⟨⟨15,9,0,0,1⟩,385955652131091,96488913032772,9999999999999999999999999⟩)
(.branch 16777380000000000003926467167303075099390000000000009816167918257687748400000009999999999999999999999999
(.leaf ⟨⟨16,0,0,5,4⟩,392646716730307509939,98161679182576877484,9999999999999999999999999⟩)
(.leaf ⟨⟨16,0,1,0,6⟩,6971267841592720491,5664155121294085398,99999999999999999999999⟩)))
(.branch 16778368000000000000000000537462831519810000000000000000001595592781074400000000000999999999999999999999
(.leaf ⟨⟨16,0,1,4,0⟩,53746283151981,15955927810744,999999999999999999999⟩)
(.branch 16810054000000000002042497654477246298430000000000005106244136193115746000000009999999999999999999999999
(.leaf ⟨⟨16,1,0,2,6⟩,204249765447724629843,51062441361931157460,9999999999999999999999999⟩)
(.leaf ⟨⟨16,1,1,1,2⟩,15813342099513,3706252054573,999999999999999999999⟩)))))
(.branch 16974848000000000000000000007023933465570000000000000000000048289542575700000000099999999999999999999999
(.branch 16875681000000000000003620701763938091070000000000000009051754409845227600000009999999999999999999999999
(.branch 16843873000000000000000124353618778502190000000000000001010373152575330200000000099999999999999999999999
(.leaf ⟨⟨16,2,1,3,1⟩,12435361877850219,10103731525753302,99999999999999999999999⟩)
(.leaf ⟨⟨16,3,0,5,1⟩,362070176393809107,90517544098452276,9999999999999999999999999⟩))
(.branch 16876547000000000000000002629418984638110000000000000000008216934326994000000000099999999999999999999999
(.leaf ⟨⟨16,3,1,0,3⟩,262941898463811,82169343269940,99999999999999999999999⟩)
(.branch 16908355000000000000001915711979628472830000000000000004789279949071182000000009999999999999999999999999
(.leaf ⟨⟨16,4,0,2,3⟩,191571197962847283,47892799490711820,9999999999999999999999999⟩)
(.leaf ⟨⟨16,6,1,0,0⟩,702393346557,482895425757,99999999999999999999999⟩))))
(.branch 17826819000000000000000000039296060199270000000000000000000006140009406100000000000999999999999999999999
(.branch 17006656000000000000000001412405914901310000000000000000003531014787253200000009999999999999999999999999
(.leaf ⟨⟨16,7,0,2,0⟩,141240591490131,35310147872532,9999999999999999999999999⟩)
(.branch 17825831000000000000055476450471204974610000000000000416073378534037309500000009999999999999999999999999
(.leaf ⟨⟨17,0,0,1,7⟩,5547645047120497461,4160733785340373095,9999999999999999999999999⟩)
(.leaf ⟨⟨17,0,1,0,3⟩,3929606019927,61400094061,999999999999999999999⟩)))
(.branch 17826976000000000000000045507245646575790000000000000000369746370878428200000000099999999999999999999999
(.leaf ⟨⟨17,0,1,5,0⟩,4550724564657579,3697463708784282,99999999999999999999999⟩)
(.branch 17858784000000000000001324996941809991870000000000000003312492354524979600000009999999999999999999999999
(.leaf ⟨⟨17,1,0,7,0⟩,132499694180999187,33124923545249796,9999999999999999999999999⟩)
(.leaf ⟨⟨17,1,1,2,2⟩,96223669899651,30069896843640,99999999999999999999999⟩))))))
(.branch 19038210000000000000000000056760975843390000000000000000000141902439608400000009999999999999999999999999
(.branch 18874561000000000000000256551441766591230000000000000000641378604416478000000009999999999999999999999999
(.branch 17924132000000000000000369948487435136190000000000000000924871218587840400000009999999999999999999999999
(.branch 17891458000000000000000701055397513788030000000000000001752638493784470000000009999999999999999999999999
(.leaf ⟨⟨17,2,0,4,2⟩,70105539751378803,17526384937844700,9999999999999999999999999⟩)
(.leaf ⟨⟨17,3,0,1,4⟩,36994848743513619,9248712185878404,9999999999999999999999999⟩))
(.branch 17925120000000000000000000000208585278090000000000000000000000749603343100000000000999999999999999999999
(.leaf ⟨⟨17,3,1,0,0⟩,20858527809,7496033431,999999999999999999999⟩)
(.branch 18022433000000000000000000011369069483310000000000000000000028422673708200000009999999999999999999999999
(.leaf ⟨⟨17,6,0,1,1⟩,1136906948331,284226737082,9999999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,6,1⟩,25655144176659123,6413786044164780,9999999999999999999999999⟩))))
(.branch 18939909000000000000000014254218706196070000000000000000035635546765490100000009999999999999999999999999
(.branch 18875427000000000000000004641681004504110000000000000000037713658161595800000000099999999999999999999999
(.leaf ⟨⟨18,0,1,1,3⟩,464168100450411,377136581615958,99999999999999999999999⟩)
(.branch 18907235000000000000000135382764568169790000000000000000338456911420424400000009999999999999999999999999
(.leaf ⟨⟨18,1,0,3,3⟩,13538276456816979,3384569114204244,9999999999999999999999999⟩)
(.leaf ⟨⟨18,2,0,0,5⟩,1425421870619607,356355467654901,9999999999999999999999999⟩)))
(.branch 18973728000000000000000000003611051250030000000000000000000029339791406400000000099999999999999999999999
(.leaf ⟨⟨18,3,1,1,0⟩,361105125003,293397914064,99999999999999999999999⟩)
(.branch 19005536000000000000000000004160514529710000000000000000000010401286324200000009999999999999999999999999
(.leaf ⟨⟨18,4,0,3,0⟩,416051452971,104012863242,9999999999999999999999999⟩)
(.leaf ⟨⟨18,5,0,0,2⟩,5676097584339,1419024396084,9999999999999999999999999⟩)))))
(.branch 21004416000000000000000000007601408950590000000000000000000019003522376400000009999999999999999999999999
(.branch 19989505000000000000000000000719502026670000000000000000000005845953966600000000099999999999999999999999
(.branch 19923012000000000000000005216335789296870000000000000000013040839473242100000009999999999999999999999999
(.leaf ⟨⟨19,0,0,2,4⟩,521633578929687,130408394732421,9999999999999999999999999⟩)
(.branch 19924000000000000000000000000015280372170000000000000000000000131315698300000000000999999999999999999999
(.leaf ⟨⟨19,0,1,1,0⟩,1528037217,1313156983,999999999999999999999⟩)
(.leaf ⟨⟨19,2,1,0,1⟩,71950202667,58459539666,99999999999999999999999⟩)))
(.branch 20021313000000000000000000020771696844990000000000000000000051929242112400000009999999999999999999999999
(.leaf ⟨⟨19,3,0,2,1⟩,2077169684499,519292421124,9999999999999999999999999⟩)
(.branch 20972608000000000000000000000263301991470000000000000000000002139328680600000000099999999999999999999999
(.leaf ⟨⟨20,0,1,2,0⟩,26330199147,21393286806,99999999999999999999999⟩)
(.leaf ⟨⟨20,1,0,4,0⟩,760140895059,190035223764,9999999999999999999999999⟩))))
(.branch 22052867000000000000000000000813248219070000000000000000000002033120547600000009999999999999999999999999
(.branch 21037090000000000000000000004121447186430000000000000000000010303617966000000009999999999999999999999999
(.leaf ⟨⟨20,2,0,1,2⟩,412144718643,103036179660,9999999999999999999999999⟩)
(.branch 22020193000000000000000000001508244885630000000000000000000003770612214000000009999999999999999999999999
(.leaf ⟨⟨21,0,0,3,1⟩,150824488563,37706122140,9999999999999999999999999⟩)
(.leaf ⟨⟨21,1,0,0,3⟩,81324821907,20331205476,9999999999999999999999999⟩)))
(.branch 22151168000000000000000000000000421150590000000000000000000000001052876400000009999999999999999999999999
(.leaf ⟨⟨21,4,0,0,0⟩,42115059,10528764,9999999999999999999999999⟩)
(.branch 24150048000000000000000000000000006698790000000000000000000000000016746900000009999999999999999999999999
(.leaf ⟨⟨23,1,0,1,0⟩,669879,167469,9999999999999999999999999⟩)
(.leaf ⟨⟨24,0,0,0,1⟩,710451,177612,9999999999999999999999999⟩)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_27 : testLength (tableTest table27) 27 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_2_1_9 : clearProfile ⟨13,1,1,0,8⟩ 511728296837165190162891 415779241180196717007348 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_2_2_4 : clearProfile ⟨9,9,1,1,3⟩ 205775392247762181916491 167192506201306772807148 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_11_2_3_3 : clearProfile ⟨8,10,1,2,2⟩ 1073243401131887480425707 872010263419658577845886 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_2_5_2 : clearProfile ⟨9,8,1,4,1⟩ 392753757981658564319787 319112428360097583509826 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_2_7_1 : clearProfile ⟨10,6,1,6,0⟩ 143728360450230485129067 116779292865812269167366 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_11_3_1_4 : clearProfile ⟨8,9,1,0,3⟩ 2449094164141134657357 1951621912049966680081 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_12_3_2_3 : clearProfile ⟨7,10,1,1,2⟩ 21262255941537598481739 12292241716201424122255 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_3_4_6 : clearProfile ⟨11,1,1,3,5⟩ 62906834422089326441997 50128883680102432008466 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_3_4_2 : clearProfile ⟨8,8,1,3,1⟩ 7780929205247946037899 4498349696783968803160 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_3_6_1 : clearProfile ⟨9,6,1,5,0⟩ 2847433473830257344459 1646172477058117527265 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_4_1_4 : clearProfile ⟨9,6,2,0,2⟩ 460073411548701639003 454681926257115291670 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_4_2_3 : clearProfile ⟨8,7,2,1,1⟩ 48940116207765972651 39190327432000095286 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_4_3_3 : clearProfile ⟨10,4,2,2,1⟩ 168364008707275207323 40117986449780420494 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_11_4_3_2 : clearProfile ⟨7,8,2,2,0⟩ 2494957237379746100703 2348768336752026602614 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_4_5_2 : clearProfile ⟨11,2,2,4,0⟩ 61612861592160916443 30084405074297322481 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_5_1_4 : clearProfile ⟨9,3,3,0,2⟩ 5760627984876184371 2323378279056507954 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_5_2_3 : clearProfile ⟨8,4,3,1,1⟩ 30045166740345664467 1789799971836997590 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_5_3_3 : clearProfile ⟨10,1,3,2,1⟩ 2108103610987306611 454971580105658946 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_5_4_2 : clearProfile ⟨9,2,3,3,0⟩ 10995038156313052947 9588446360925347931 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_6_3_2 : clearProfile ⟨8,3,4,0,0⟩ 217825066634415219 18985241403439021 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_6_4_2 : clearProfile ⟨10,0,4,1,0⟩ 9181763869898277 4131345413140264 999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_12_1_2_4 : clearProfile ⟨8,12,0,1,4⟩ 16434282333931171246826163 4108570583482792811706540 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_1_3_8 : clearProfile ⟨13,2,0,2,8⟩ 15027369669596208798136179 3756842417399052199534044 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_6_6 : clearProfile ⟨13,1,0,5,6⟩ 29096088728867915908465683 7274022182216978977116420 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_12_1_6_1 : clearProfile ⟨7,12,0,5,1⟩ 32614358224498861000178583 8153589556124715250044645 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_1_8_0 : clearProfile ⟨8,10,0,7,0⟩ 11935234582688883594182103 2983808645672220898545525 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_2_2_8 : clearProfile ⟨12,2,1,1,7⟩ 541646960680186618950063 33852935042511663684378 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_2_4_7 : clearProfile ⟨13,0,1,3,6⟩ 198215874499790896524783 12388492156236931032798 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_2_4_3 : clearProfile ⟨10,7,1,3,2⟩ 75303569088077579451531 61184149884063033304368 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_3_1_8 : clearProfile ⟨11,2,1,0,7⟩ 7744432897419263646237 363020292066527983417 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_3_2_4 : clearProfile ⟨10,6,1,1,3⟩ 858676584372621156513 737925189695221306378 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_3_3_7 : clearProfile ⟨12,0,1,2,6⟩ 2834077638576993143517 132847389308296553602 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_3_3_3 : clearProfile ⟨9,7,1,2,2⟩ 896246774592724327437 714196648503577198426 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_4_2_4 : clearProfile ⟨11,3,2,1,2⟩ 32242253887720118907 3652442823218294719 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_4_4_3 : clearProfile ⟨12,1,2,3,1⟩ 11799062884379820987 4286378313466106842 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_4_4_2 : clearProfile ⟨9,5,2,3,0⟩ 17909650817687258091 909474455585681074 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_15_1_1_4 : clearProfile ⟨6,15,0,0,4⟩ 4777123646492698090705731 1194280911623174522676432 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_1_4_3 : clearProfile ⟨9,10,0,3,3⟩ 6014130755032577680784883 1503532688758144420196220 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_5_7 : clearProfile ⟨14,0,0,4,7⟩ 5499270625926001726005939 1374817656481500431501484 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_4_1_5 : clearProfile ⟨12,2,2,0,3⟩ 6164174603781696411 1468807229807357347 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_11_1_1_5 : clearProfile ⟨9,11,0,0,5⟩ 3147218384389689987928467 786804596097422496982116 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_2_6_2 : clearProfile ⟨11,5,1,5,1⟩ 27557364636560626164171 22390358767205508758388 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_3_4_3 : clearProfile ⟨11,4,1,3,2⟩ 314232964346694619233 270043953735440688403 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_3_5_2 : clearProfile ⟨10,5,1,4,1⟩ 327981787196636352717 261360486672319593571 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_4_3_4 : clearProfile ⟨13,0,2,2,2⟩ 2255781622264876251 1101455870246521606 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_1_6_2 : clearProfile ⟨10,8,0,5,2⟩ 2200873028933580096260403 550218257233395024065100 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_1_10 : clearProfile ⟨15,0,0,0,10⟩ 535557321136916770612851 133889330284229192653212 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_22_1_1_0 : clearProfile ⟨3,22,0,0,0⟩ 530791516276966454522859 132697879069241613630714 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_13_1_3_3 : clearProfile ⟨7,13,0,2,3⟩ 1748189891057608309066371 437047472764402077266592 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_3_6_2 : clearProfile ⟨12,2,1,5,1⟩ 114993651485507358753 98822669245357886428 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_3_7_1 : clearProfile ⟨11,3,1,6,0⟩ 120025037503295821197 95644951760438857516 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_1_3_4 : clearProfile ⟨10,9,0,2,4⟩ 1151725551123250367476947 287931387780812591869236 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_5_2_4 : clearProfile ⟨11,0,3,1,2⟩ 11527926390544977 258928034162631 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_1_8_1 : clearProfile ⟨11,6,0,7,1⟩ 805410172606237739844723 201352543151559434961180 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_2_8_1 : clearProfile ⟨12,3,1,7,0⟩ 10084626199113254598411 8193758786779519361208 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_3_8_1 : clearProfile ⟨13,0,1,7,0⟩ 42081962691160367073 36164186687715940453 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_19_1_2_0 : clearProfile ⟨5,19,0,1,0⟩ 969775097265723347701011 242443774316430836925252 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_11_1_5_2 : clearProfile ⟨8,11,0,4,2⟩ 639750636858606546268611 159937659214651636567152 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_3_1_5 : clearProfile ⟨11,5,1,0,4⟩ 54751187520005346027 4277436525000417658 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_1_5_3 : clearProfile ⟨11,7,0,4,3⟩ 421474325292931585476627 105368581323232896369156 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_10_0 : clearProfile ⟨12,4,0,9,0⟩ 294740104317570006609843 73685026079392501652460 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_16_2_1_1 : clearProfile ⟨7,15,1,0,0⟩ 2434384889882028743499 1977937723029148354092 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_18_1_1_1 : clearProfile ⟨6,18,0,0,1⟩ 192419371220494012133427 48104842805123503033356 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_1_7_1 : clearProfile ⟨9,9,0,6,1⟩ 234116945450009803016451 58529236362502450754112 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_1_2_5 : clearProfile ⟨11,8,0,1,5⟩ 220190481021685977497331 55047620255421494374332 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_2_2_5 : clearProfile ⟨12,5,1,1,4⟩ 2753993812055194279179 2237619972294845351832 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_16_1_3_0 : clearProfile ⟨7,16,0,2,0⟩ 70415929020028368104307 17603982255007092026076 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_1_7_2 : clearProfile ⟨12,5,0,6,2⟩ 154238661031600173255507 38559665257900043313876 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_3_3_4 : clearProfile ⟨12,3,1,2,3⟩ 20036214180084260907 1565329232819082883 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_14_3_1_1 : clearProfile ⟨8,12,1,0,0⟩ 10260172785672643617 8817335987687428108 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_2_9 : clearProfile ⟨14,0,0,1,9⟩ 3243394974132854005689 1216273115299820252133 999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_1_9_0 : clearProfile ⟨10,7,0,8,0⟩ 85675169337825565773891 21418792334456391443472 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_2_1_5 : clearProfile ⟨10,8,1,0,4⟩ 1125259480821602410137 492301022859451054434 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_1_4_4 : clearProfile ⟨12,6,0,3,4⟩ 80578775328923644561971 20144693832230911140492 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_1_9_1 : clearProfile ⟨13,3,0,8,1⟩ 56443686196749278461587 14110921549187319615396 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_2_1_6 : clearProfile ⟨13,4,1,0,5⟩ 525447963811394589483 426926470596758103954 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_3_2_5 : clearProfile ⟨13,2,1,1,4⟩ 11479780345031524449 9865436234011466323 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_11_0 : clearProfile ⟨14,1,0,10,0⟩ 20655584599663925862867 5163896149915981465716 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_3_4_4 : clearProfile ⟨14,0,1,3,3⟩ 4201029204148863009 3610259472315429148 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_2_4_4 : clearProfile ⟨13,3,1,3,3⟩ 1007824896013492068939 818857728010962306012 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_3_5_3 : clearProfile ⟨13,1,1,4,2⟩ 7332258839564442987 572832721840972108 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_6_3 : clearProfile ⟨13,4,0,5,3⟩ 29487828008648936228211 7371957002162234057052 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_5_1_2 : clearProfile ⟨12,2,3,0,0⟩ 68853531566547 38528392175421 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_10_1 : clearProfile ⟨15,0,0,9,1⟩ 3948999051335115541491 987249762833778885372 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_2_3_4 : clearProfile ⟨11,6,1,2,3⟩ 411789058596657123417 180157713136037491494 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_2_6_3 : clearProfile ⟨14,1,1,5,2⟩ 368813835593414793099 299661241419649519392 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_13_1_4_0 : clearProfile ⟨9,13,0,3,0⟩ 5084712682148846092563 1271178170537211523140 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_1_1_6 : clearProfile ⟨12,7,0,0,6⟩ 8406350239079029769847 2101587559769757442461 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_15_1_2_1 : clearProfile ⟨8,15,0,1,1⟩ 13894543901532102962643 3473635975383025740660 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_11_3_2_1 : clearProfile ⟨10,9,1,1,0⟩ 738465402311969409 265386003955864006 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_2_9_1 : clearProfile ⟨14,0,1,8,0⟩ 20180929718904194457 8829156752020585074 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_2_1_7 : clearProfile ⟨16,0,1,0,6⟩ 6971267841592720491 5664155121294085398 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_2_5_4 : clearProfile ⟨15,0,1,4,3⟩ 70367797519999057323 57173835484999234074 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_2_3_5 : clearProfile ⟨14,2,1,2,4⟩ 192287846534241489003 156233875309071209814 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_1_8_2 : clearProfile ⟨14,2,0,7,2⟩ 10791079873306827600051 2697769968326706900012 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_13_2_2_1 : clearProfile ⟨9,12,1,1,0⟩ 35098467179306909679 2193654198706681854 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_12_2_1_2 : clearProfile ⟨10,11,1,0,1⟩ 34412437927167539211 27960105815823625608 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_2_5_3 : clearProfile ⟨12,4,1,4,2⟩ 150694334657913999897 65928771412837374954 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_3_1_6 : clearProfile ⟨14,1,1,0,5⟩ 312748629651771831 161261012164194850 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_1_1 : clearProfile ⟨24,0,0,0,1⟩ 710451 177612 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_2_6 : clearProfile ⟨14,4,0,1,6⟩ 2931957870992525088819 732989467748131272204 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_1_1_7 : clearProfile ⟨15,3,0,0,7⟩ 558135239942741064723 139533809985685266180 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_4_1_2 : clearProfile ⟨12,5,2,0,0⟩ 1093284735717951 345922123410757 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_1_3_5 : clearProfile ⟨13,5,0,2,5⟩ 3076306496575026745527 769076624143756686381 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_14_1_1_2 : clearProfile ⟨9,14,0,0,2⟩ 389795767866306717237 292346825899730037927 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_2_7_2 : clearProfile ⟨13,2,1,6,1⟩ 55146638852865647577 24126654498128720814 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_6_4 : clearProfile ⟨16,0,0,5,4⟩ 392646716730307509939 98161679182576877484 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_2_2_6 : clearProfile ⟨15,1,1,1,5⟩ 36636428182469027787 29767097898256085076 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_3_1_2 : clearProfile ⟨11,8,1,0,1⟩ 48201401702602827 27866435359317259 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_2_3_1 : clearProfile ⟨11,9,1,2,0⟩ 12593242411694751051 10232009459501985228 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_1_5_4 : clearProfile ⟨14,3,0,4,4⟩ 1125775323620886940407 281443830905221735101 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_4_2_2 : clearProfile ⟨14,2,2,1,0⟩ 389752372923291 92870682610627 9999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_1_4_5 : clearProfile ⟨15,2,0,3,5⟩ 1072950898986900280179 268237724746725070044 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_7_3 : clearProfile ⟨15,1,0,6,3⟩ 411977831430231602487 102994457857557900621 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_4_1_3 : clearProfile ⟨15,1,2,0,1⟩ 75687628992507 46417803718060 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_1_5_0 : clearProfile ⟨11,10,0,4,0⟩ 52201305469734914997 39150979102301186247 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_2_7 : clearProfile ⟨17,0,0,1,7⟩ 5547645047120497461 4160733785340373095 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_1_1_3 : clearProfile ⟨12,10,0,0,3⟩ 38044357497317147571 9511089374329286892 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_3_6 : clearProfile ⟨16,1,0,2,6⟩ 204249765447724629843 51062441361931157460 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_3_3_1 : bitClearProfile ⟨12,6,1,2,0⟩ 17639318013709707 10197730726675924 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_3_2_1 : bitClearProfile ⟨19,0,1,1,0⟩ 1528037217 1313156983 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_12_1_3_1 : bitClearProfile ⟨10,12,0,2,1⟩ 142645883043286454517 106984412282464840887 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_2_2_2 : bitClearProfile ⟨12,8,1,1,1⟩ 2459517001088625387 1998357563384508126 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_3_5_1 : bitClearProfile ⟨16,0,1,4,0⟩ 53746283151981 15955927810744 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_11_1_2_2 : bitClearProfile ⟨11,11,0,1,2⟩ 39053224044580927671 9763306011145231917 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_2_6_1 : bitClearProfile ⟨17,0,1,5,0⟩ 4550724564657579 3697463708784282 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_2_4_1 : bitClearProfile ⟨13,6,1,3,0⟩ 900061015030298667 731299574712117666 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_13_1_1_0 : bitClearProfile ⟨12,13,0,0,0⟩ 3611991342055509 2708993506541631 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_1_6_0 : bitClearProfile ⟨13,7,0,5,0⟩ 5229993360595901751 1307498340148975437 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_3_4_1 : bitClearProfile ⟨14,3,1,3,0⟩ 3777482432961153 1357532749345414 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_3_1_4 : bitClearProfile ⟨17,0,1,0,3⟩ 3929606019927 61400094061 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_2_0 : bitClearProfile ⟨23,1,0,1,0⟩ 669879 167469 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_3_2_2 : bitClearProfile ⟨13,5,1,1,1⟩ 10322391604605633 3709609482905149 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_2_1_3 : bitClearProfile ⟨13,7,1,0,2⟩ 68378732647878429 47010378695416419 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_7_0 : bitClearProfile ⟨15,4,0,6,0⟩ 1864475242423199091 466118810605799772 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_1_4_1 : bitClearProfile ⟨12,9,0,3,1⟩ 14291539541386801911 3572884885346700477 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_8_0 : bitClearProfile ⟨17,1,0,7,0⟩ 132499694180999187 33124923545249796 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_3_1_3 : bitClearProfile ⟨14,4,1,0,2⟩ 401332371339501 119145547741414 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_2_3_1 : bitClearProfile ⟨20,0,1,2,0⟩ 26330199147 21393286806 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_8_1_3_2 : bitClearProfile ⟨13,8,0,2,2⟩ 13922344513192877811 3480586128298219452 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_1_1_4 : bitClearProfile ⟨15,6,0,0,4⟩ 523489641746872563 130872410436718140 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_7_1 : bitClearProfile ⟨18,0,0,6,1⟩ 25655144176659123 6413786044164780 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_1_5_1 : bitClearProfile ⟨14,6,0,4,1⟩ 5094886324672473651 1273721581168118412 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_1_2_3 : bitClearProfile ⟨14,7,0,1,3⟩ 2703637795241342547 675909448810335636 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_3_1_1 : bitClearProfile ⟨17,3,1,0,0⟩ 20858527809 7496033431 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_2_2_4 : bitClearProfile ⟨18,0,1,1,3⟩ 464168100450411 377136581615958 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_10_1_2_0 : bitClearProfile ⟨14,10,0,1,0⟩ 1900391641723827 475097910430956 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_1_0 : splitLow (bitClearProfile) ⟨21,4,0,0,0⟩ 42115059 10528764 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨21,4,0,0,0⟩ : DigitCounts).directMoves = [(1,⟨20,4,0,0,0⟩),(3,⟨21,3,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_2_2_3 : bitClearProfile ⟨15,4,1,1,2⟩ 33981011778665259 27609572070165522 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_2_5_1 : bitClearProfile ⟨15,3,1,4,0⟩ 9157254657032349 6295612576709739 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_2_3_2 : bitClearProfile ⟨14,5,1,2,1⟩ 25023218577588189 17203462772091879 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_1_6_1 : bitClearProfile ⟨16,3,0,5,1⟩ 362070176393809107 90517544098452276 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_9_1_1_1 : bitClearProfile ⟨15,9,0,0,1⟩ 385955652131091 96488913032772 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_3_3_2 : bitClearProfile ⟨15,2,1,2,1⟩ 146867706688941 43601350423279 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_2_1_1 : splitLow (bitClearProfile) ⟨16,6,1,0,0⟩ 702393346557 482895425757 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,6,1,0,0⟩ : DigitCounts).directMoves = [(1,⟨15,6,1,0,0⟩),(3,⟨16,5,1,0,0⟩),(5,⟨16,6,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_1_4_2 : bitClearProfile ⟨15,5,0,3,2⟩ 989397095926606227 247349273981651556 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_3_2_3 : bitClearProfile ⟨16,1,1,1,2⟩ 15813342099513 3706252054573 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_2_1_2 : splitLow (bitClearProfile) ⟨19,2,1,0,1⟩ 71950202667 58459539666 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,2,1,0,1⟩ : DigitCounts).directMoves = [(1,⟨18,2,1,0,1⟩),(3,⟨19,1,1,0,1⟩),(5,⟨19,2,0,0,1⟩),(9,⟨19,2,1,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_3_4 : splitLow (bitClearProfile) ⟨19,0,0,2,4⟩ 521633578929687 130408394732421 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,0,0,2,4⟩ : DigitCounts).directMoves = [(1,⟨18,0,0,2,4⟩),(7,⟨19,0,0,1,4⟩),(9,⟨19,0,0,2,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_4_1 : packedClearWith 9 117649 ⟨21,0,0,3,1⟩ 150824488563 37706122140 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_2_4_2 : packedClearWith 59049 117649 ⟨16,2,1,3,1⟩ 12435361877850219 10103731525753302 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_5_0 : packedClearWith 1 117649 ⟨20,1,0,4,0⟩ 760140895059 190035223764 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_1_3 : packedClearWith 59049 51009 ⟨21,1,0,0,3⟩ 81324821907 20331205476 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_1_1_5 : packedClearWith 59049 45423 ⟨18,2,0,0,5⟩ 1425421870619607 356355467654901 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_3_3 : packedClearWith 59049 117649 ⟨16,4,0,2,3⟩ 191571197962847283 47892799490711820 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_1_5_2 : splitLow (packedClearWith 59049 117649) ⟨17,2,0,4,2⟩ 70105539751378803 17526384937844700 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,2,0,4,2⟩ : DigitCounts).directMoves = [(1,⟨16,2,0,4,2⟩),(3,⟨17,1,0,4,2⟩),(7,⟨17,2,0,3,2⟩),(9,⟨17,2,0,4,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_1_2_4 : splitLow (packedClearWith 59049 72177) ⟨17,3,0,1,4⟩ 36994848743513619 9248712185878404 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,3,0,1,4⟩ : DigitCounts).directMoves = [(1,⟨16,3,0,1,4⟩),(3,⟨17,2,0,1,4⟩),(7,⟨17,3,0,0,4⟩),(9,⟨17,3,0,1,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_2_1_4 : packedClearWith 59049 75411 ⟨16,3,1,0,3⟩ 262941898463811 82169343269940 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_2_2_1 : packedClearWith 59049 97069 ⟨18,3,1,1,0⟩ 361105125003 293397914064 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_1_1_4_3 : packedClearWith 59049 117649 ⟨18,1,0,3,3⟩ 13538276456816979 3384569114204244 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_1_3_0 : splitLow (packedClearWith 59049 117649) ⟨16,7,0,2,0⟩ 141240591490131 35310147872532 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,7,0,2,0⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,0⟩),(3,⟨16,6,0,2,0⟩),(7,⟨16,7,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_5_1_1_2 : packedClearWith 59049 43953 ⟨18,5,0,0,2⟩ 5676097584339 1419024396084 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_2_3_3 : packedClearWith 59049 117649 ⟨17,1,1,2,2⟩ 96223669899651 30069896843640 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_1_2_2 : packedClearWith 59049 110789 ⟨20,2,0,1,2⟩ 412144718643 103036179660 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_4_0 : splitLow (packedClearWith 729 117649) ⟨18,4,0,3,0⟩ 416051452971 104012863242 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,4,0,3,0⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,3,0⟩),(3,⟨18,3,0,3,0⟩),(7,⟨18,4,0,2,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_1_3_1 : packedClearWith 6561 117649 ⟨19,3,0,2,1⟩ 2077169684499 519292421124 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_1_2_1 : splitLow (packedClearWith 59049 79233) ⟨17,6,0,1,1⟩ 1136906948331 284226737082 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,6,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,1,1⟩),(3,⟨17,5,0,1,1⟩),(7,⟨17,6,0,0,1⟩),(9,⟨17,6,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
abbrev valid_table_27 : table27.valid :=
⟨
⟨
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_22_1_1_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_19_1_2_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_15_1_1_4),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_18_1_1_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_11_4_3_2)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_12_3_2_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_12_1_6_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_13_1_3_3)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_16_2_1_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_16_1_3_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_6_3_2)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_5_2_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_4_2_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_3_4_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_11_3_1_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_1_8_0)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_11_2_3_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_11_1_5_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_12_1_2_4)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_14_3_1_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_15_1_2_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_5_4_2)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_5_1_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_4_4_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_3_6_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_9_4_1_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_9_3_3_3)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_9_2_5_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_9_1_7_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_2_2_4)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_1_4_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_11_1_1_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_13_2_2_1)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_13_1_4_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_14_1_1_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_6_4_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_5_3_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_4_3_3)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_3_5_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_3_2_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_2_7_1)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_1_9_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_2_4_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_1_6_2)⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_9_2_1_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_9_1_3_4)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_11_3_2_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_12_2_1_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_12_1_3_1)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_5_2_4),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_3_4_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_3_1_8)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_4_5_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_3_7_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_4_2_4)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_3_4_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_3_1_5)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_2_6_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_1_8_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_2_3_4)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_1_5_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_1_2_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_3_1_2)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_2_3_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_1_5_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_11_1_2_2)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_3_3_7),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_4_4_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_2_2_8),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_3_6_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_4_1_5)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_5_1_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_3_3_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_2_8_1)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_1_10_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_2_5_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_1_7_2)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_2_2_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_8_4_1_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_6_1_4_4),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_8_3_3_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_7_1_1_6)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_9_2_2_2),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_9_1_4_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_10_1_1_3)⟩⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_13_1_1_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_2_4_7),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_3_8_1)⟩⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_4_3_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_1_6_6)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_2_1_9),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_3_5_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_1_3_8)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_3_2_5),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_2_7_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_1_9_1)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_2_4_4),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_1_6_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_2_1_6)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_1_3_5),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_7_3_2_2)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_7_2_4_1),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_7_1_6_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_8_2_1_3)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_8_1_3_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_1_2_9),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_0_1_5_7)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_3_4_4),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_2_9_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_1_11_0)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_3_1_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_2_6_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_1_8_2),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_2_3_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_5_4_2_2)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_1_5_4),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_5_3_4_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_1_2_6)⟩⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_6_3_1_3),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_6_2_3_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_6_1_5_1)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_7_1_2_3),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_10_1_2_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_0_1_1_10),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_0_1_10_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_2_5_4)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_1_7_3),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_2_2_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_4_4_1_3)⟩⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_2_1_4_5),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_4_3_3_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_3_1_1_7)⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_4_2_5_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_4_1_7_0)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_5_2_2_3),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_5_1_4_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_6_1_1_4)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_9_1_1_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_0_1_6_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_2_1_7)⟩⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_2_3_5_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_1_1_3_6),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_3_3_2_3)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_27_3_2_4_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_3_1_6_1)⟩,
⟨
(family_valid_of_check (packedClearWith 59049 75411) (@packedClearWith_sound 59049 75411) _ family_27_4_2_1_4),
⟨
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_27_4_1_3_3),
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_27_7_2_1_1)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649)) _ family_27_7_1_3_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_0_1_2_7),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_2_3_1_4)⟩⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_1_2_6_1),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_1_1_8_0),
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_27_2_2_3_3)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649)) _ family_27_2_1_5_2),
(family_valid_of_check (splitLow (packedClearWith 59049 72177)) (splitLow_sound (packedClearWith 59049 72177) (@packedClearWith_sound 59049 72177)) _ family_27_3_1_2_4)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_5_3_1_1),
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 79233)) (splitLow_sound (packedClearWith 59049 79233) (@packedClearWith_sound 59049 79233)) _ family_27_6_1_2_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_0_1_7_1)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_1_2_2_4),
⟨
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_27_1_1_4_3),
(family_valid_of_check (packedClearWith 59049 45423) (@packedClearWith_sound 59049 45423) _ family_27_2_1_1_5)⟩⟩,
⟨
(family_valid_of_check (packedClearWith 59049 97069) (@packedClearWith_sound 59049 97069) _ family_27_4_2_2_1),
⟨
(family_valid_of_check (splitLow (packedClearWith 729 117649)) (splitLow_sound (packedClearWith 729 117649) (@packedClearWith_sound 729 117649)) _ family_27_4_1_4_0),
(family_valid_of_check (packedClearWith 59049 43953) (@packedClearWith_sound 59049 43953) _ family_27_5_1_1_2)⟩⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_27_0_1_3_4),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_2_3_2_1),
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_27_3_2_1_2)⟩⟩,
⟨
(family_valid_of_check (packedClearWith 6561 117649) (@packedClearWith_sound 6561 117649) _ family_27_3_1_3_1),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_1_2_3_1),
(family_valid_of_check (packedClearWith 1 117649) (@packedClearWith_sound 1 117649) _ family_27_1_1_5_0)⟩⟩⟩,
⟨
⟨
(family_valid_of_check (packedClearWith 59049 110789) (@packedClearWith_sound 59049 110789) _ family_27_2_1_2_2),
⟨
(family_valid_of_check (packedClearWith 9 117649) (@packedClearWith_sound 9 117649) _ family_27_0_1_4_1),
(family_valid_of_check (packedClearWith 59049 51009) (@packedClearWith_sound 59049 51009) _ family_27_1_1_1_3)⟩⟩,
⟨
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_27_4_1_1_0),
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_27_1_1_2_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_27_0_1_1_1)⟩⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def table29 : FamilyTree :=
(.branch 13992001000000000000218305020171067320330000000000001637287651283004902400000999999999999999999999999999
(.branch 11733025000000000002634856761488814487170000000000024187161677729351737600000000000999999999999999999999
(.branch 9798784000000031858289290029598718224770000000219025738868953491187795200000009999999999999999999999999
(.branch 8621088000000000002437118918225113587570000000000005973797348383823344500000000000009999999999999999999
(.branch 6881283000003791299039443750393805548330000028434742795828127953541612400000999999999999999999999999999
(.branch 6622208000000000004927606876800481142430000000000032962995220784468579700000000000009999999999999999999
(.branch 2753536000000039085557107667529833046890000000042749828086511360754895000000000099999999999999999999999
(.leaf ⟨⟨2,20,1,0,0⟩,3908555710766752983304689,427498280865113607548950,99999999999999999999999⟩)
(.branch 5801024000001273000093397403868692875610000005569375408613641925531330700000009999999999999999999999999
(.leaf ⟨⟨5,17,1,2,0⟩,127300009339740386869287561,55693754086136419255313307,9999999999999999999999999⟩)
(.leaf ⟨⟨6,10,3,0,0⟩,492760687680048114243,329629952207844685797,9999999999999999999⟩)))
(.branch 6816801000000176019045246189986888742030000001430154742625293643471028900000009999999999999999999999999
(.branch 6751296000000026664310459565540875658790000000137487850807134820140115600000000099999999999999999999999
(.leaf ⟨⟨6,14,1,2,0⟩,2666431045956554087565879,1374878508071348201401156,99999999999999999999999⟩)
(.leaf ⟨⟨6,16,1,1,1⟩,17601904524618998688874203,14301547426252936434710289,9999999999999999999999999⟩))
(.branch 6848609000035899874044636649175909322290000269249055334774868819319917100000999999999999999999999999999
(.leaf ⟨⟨6,17,0,3,1⟩,3589987404463664917590932229,2692490553347748688193199171,999999999999999999999999999⟩)
(.leaf ⟨⟨6,18,0,0,3⟩,379129903944375039380554833,284347427958281279535416124,999999999999999999999999999⟩))))
(.branch 7831712000013137570123635512066965139890000098531775927266340502238549100000999999999999999999999999999
(.branch 7767073000000001718999336290412623015170000000013698275961064225589652100000000099999999999999999999999
(.branch 6979584000000014422516957424644067338290000000108168877180684830505037100000999999999999999999999999999
(.leaf ⟨⟨6,21,0,0,0⟩,1442251695742464406733829,1081688771806848305050371,999999999999999999999999999⟩)
(.leaf ⟨⟨7,13,1,1,1⟩,171899933629041262301517,136982759610642255896521,99999999999999999999999⟩))
(.branch 7799904000000064414224605411089547305230000000523365574918965102571854900000009999999999999999999999999
(.leaf ⟨⟨7,14,1,3,0⟩,6441422460541108954730523,5233655749189651025718549,9999999999999999999999999⟩)
(.leaf ⟨⟨7,15,0,5,0⟩,1313757012363551206696513989,985317759272663405022385491,999999999999999999999999999⟩)))
(.branch 7864386000001387427068084810958013583530000010405703010636082185101876400000999999999999999999999999999
(.branch 7832578000000237891106840494965527063170000001635501359528402887998559200000009999999999999999999999999
(.leaf ⟨⟨7,15,1,0,2⟩,23789110684049496552706317,16355013595284028879985592,9999999999999999999999999⟩)
(.leaf ⟨⟨7,16,0,2,2⟩,138742706808481095801358353,104057030106360821851018764,999999999999999999999999999⟩))
(.branch 8491010000000000002664517437978369622110000000000010128548952471488041000000000000000099999999999999999
(.leaf ⟨⟨8,3,4,0,2⟩,266451743797836962211,101285489524714880410,99999999999999999⟩)
(.leaf ⟨⟨8,7,3,1,0⟩,243711891822511358757,59737973483838233445,9999999999999999999⟩)))))
(.branch 9474113000000000000975080988962972940510000000000002030625204065956831600000000000000099999999999999999
(.branch 8815681000000087056324877919282461587970000000598512233535695066923417200000009999999999999999999999999
(.branch 8750176000000000629068344220893264419970000000005012888368010243200846600000000099999999999999999999999
(.branch 8718368000000000038840655863072449203930000000000180548361238500838096300000000000999999999999999999999
(.leaf ⟨⟨8,10,2,1,0⟩,3884065586307244920393,1805483612385008380963,999999999999999999999⟩)
(.leaf ⟨⟨8,11,1,3,0⟩,62906834422089326441997,50128883680102432008466,99999999999999999999999⟩))
(.branch 8782850000000000994861764514628483785830000000000155447150705410700591500000000099999999999999999999999
(.leaf ⟨⟨8,12,1,0,2⟩,99486176451462848378583,1554471507054107005915,99999999999999999999999⟩)
(.leaf ⟨⟨8,13,1,2,1⟩,8705632487791928246158797,5985122335356950669234172,9999999999999999999999999⟩)))
(.branch 8880163000001337219313885234378005517810000010029144854139257835041383500000999999999999999999999999999
(.branch 8847489000000507729369070512286265906730000003807970268028842146994300400000999999999999999999999999999
(.leaf ⟨⟨8,14,0,4,1⟩,50772936907051228626590673,38079702680288421469943004,999999999999999999999999999⟩)
(.leaf ⟨⟨8,15,0,1,3⟩,133721931388523437800551781,100291448541392578350413835,999999999999999999999999999⟩))
(.branch 8978464000000001055905252689918026296530000000007919289395174385197223900000999999999999999999999999999
(.leaf ⟨⟨8,18,0,1,0⟩,105590525268991802629653,79192893951743851972239,999999999999999999999999999⟩)
(.leaf ⟨⟨9,1,4,2,1⟩,97508098896297294051,20306252040659568316,99999999999999999⟩))))
(.branch 9734145000000000037435102989424550768610000000000133070092657720082810200000000000999999999999999999999
(.branch 9635844000000001554843835558790624359890000000006984650042549254757866600000000000999999999999999999999
(.branch 9634978000000034830868006746356407957710000000114288785647136481963611200000000099999999999999999999999
(.leaf ⟨⟨9,6,1,5,2⟩,3483086800674635640795771,1142887856471364819636112,99999999999999999999999⟩)
(.leaf ⟨⟨9,6,2,0,4⟩,155484383555879062435989,69846500425492547578666,999999999999999999999⟩))
(.branch 9636865000000000000469425604441836880530000000000002690945603587482899100000000000009999999999999999999
(.leaf ⟨⟨9,6,3,0,1⟩,46942560444183688053,26909456035874828991,9999999999999999999⟩)
(.leaf ⟨⟨9,9,2,0,1⟩,3743510298942455076861,1330700926577200828102,999999999999999999999⟩)))
(.branch 9765953000000000364069973571044503821030000000000056885933370475703722000000000099999999999999999999999
(.branch 9764965000020325091378850684240590744290000152438185341380131804430582100000999999999999999999999999999
(.leaf ⟨⟨9,10,0,3,5⟩,2032509137885068424059074429,1524381853413801318044305821,999999999999999999999999999⟩)
(.leaf ⟨⟨9,10,1,2,1⟩,36406997357104450382103,568859333704757037220,99999999999999999999999⟩))
(.branch 9797639000037639391494683831229224155070000094098478736709578073060387600000999999999999999999999999999
(.leaf ⟨⟨9,11,0,0,7⟩,3763939149468383122922415507,940984787367095780730603876,999999999999999999999999999⟩)
(.leaf ⟨⟨9,11,1,4,0⟩,3185828929002959871822477,2190257388689534911877952,9999999999999999999999999⟩))))))
(.branch 10846369000000179079917327615105168186610000001343099379957113288761399500000999999999999999999999999999
(.branch 10618947000000000568995587437380931121490000000001133545896847907323718500000000000999999999999999999999
(.branch 9895940000000257192616523293745691530770000001928944623924703092686480700000999999999999999999999999999
(.branch 9831458000000016768352016266855209412130000000115282420111834629564708300000009999999999999999999999999
(.branch 9830592000000185803721252598689121237930000001393527909394490168409284400000999999999999999999999999999
(.leaf ⟨⟨9,12,0,6,0⟩,18580372125259868912123793,13935279093944901684092844,999999999999999999999999999⟩)
(.leaf ⟨⟨9,12,1,1,2⟩,1676835201626685520941213,1152824201118346295647083,9999999999999999999999999⟩))
(.branch 9863266000000489355825733645441486244210000003670168693002340811146831500000999999999999999999999999999
(.leaf ⟨⟨9,13,0,3,2⟩,48935582573364544148624421,36701686930023408111468315,999999999999999999999999999⟩)
(.leaf ⟨⟨9,14,0,0,4⟩,25719261652329374569153077,19289446239247030926864807,999999999999999999999999999⟩)))
(.branch 10489890000000000003891278677661140621590000000000033906185548272975777400000000000000099999999999999999
(.branch 9994241000000000209827797306145861184370000000001573708479796093958882700000999999999999999999999999999
(.leaf ⟨⟨9,17,0,0,1⟩,20982779730614586118437,15737084797960939588827,999999999999999999999999999⟩)
(.leaf ⟨⟨10,0,4,1,2⟩,389127867766114062159,339061855482729757774,99999999999999999⟩))
(.branch 10618081000000012746367030056089275340110000000041824016817371542934709700000000099999999999999999999999
(.leaf ⟨⟨10,4,1,7,1⟩,1274636703005608927534011,418240168173715429347097,99999999999999999999999⟩)
(.leaf ⟨⟨10,4,2,2,3⟩,56899558743738093112149,11335458968479073237185,999999999999999999999⟩))))
(.branch 10749056000000000133231520582849848144230000000000020817425091070288772500000000099999999999999999999999
(.branch 10717248000000000013699387635666567047010000000000014448572896992082432300000000000999999999999999999999
(.branch 10619968000000000000171786446618632883730000000000000447919738741943163600000000000009999999999999999999
(.leaf ⟨⟨10,4,3,2,0⟩,17178644661863288373,4479197387419431636,9999999999999999999⟩)
(.leaf ⟨⟨10,7,2,2,0⟩,1369938763566656704701,144485728969920824323,999999999999999999999⟩))
(.branch 10748068000007437973540713381018390241890000055784801555350357637926814100000999999999999999999999999999
(.leaf ⟨⟨10,8,0,5,4⟩,743797354071338101839024189,557848015553503576379268141,999999999999999999999999999⟩)
(.leaf ⟨⟨10,8,1,4,0⟩,13323152058284984814423,208174250910702887725,99999999999999999999999⟩)))
(.branch 10781730000000000000400419132608994321690000000000003941625836619787854100000000099999999999999999999999
(.branch 10780742000013774147077996628376980215870000034435367694991570942450539600000999999999999999999999999999
(.leaf ⟨⟨10,9,0,2,6⟩,1377414707799662837698021587,344353676949915709424505396,999999999999999999999999999⟩)
(.leaf ⟨⟨10,9,1,1,2⟩,40041913260899432169,39416258366197878541,99999999999999999999999⟩))
(.branch 10814561000000006136383659664185239719330000000042187637660191273523070300000009999999999999999999999999
(.leaf ⟨⟨10,10,1,3,1⟩,613638365966418523971933,421876376601912735230703,9999999999999999999999999⟩)
(.leaf ⟨⟨10,11,0,5,1⟩,17907991732761510516818661,13430993799571132887613995,999999999999999999999999999⟩)))))
(.branch 11603968000000000000000004102166979932490000000000000000011527329574956700000000000000099999999999999999
(.branch 10977344000000000076786547985376651837170000000000575899109890324888778700000999999999999999999999999999
(.branch 10879043000000094119718377141942296199570000000705897887828564567221496700000999999999999999999999999999
(.branch 10847235000000003222875536541401255857090000000022157269313722133634017400000009999999999999999999999999
(.leaf ⟨⟨10,11,1,0,3⟩,322287553654140125585709,221572693137221336340174,9999999999999999999999999⟩)
(.leaf ⟨⟨10,12,0,2,3⟩,9411971837714194229619957,7058978878285645672214967,999999999999999999999999999⟩))
(.branch 10945536000000000000106233647426876044530000000000000199188088925392583400000009999999999999999999999999
(.leaf ⟨⟨10,14,1,0,0⟩,10623364742687604453,1991880889253925834,9999999999999999999999999⟩)
(.leaf ⟨⟨10,15,0,2,0⟩,7678654798537665183717,5758991098903248887787,999999999999999999999999999⟩)))
(.branch 11601184000000004664536997281614136578510000000015305512022330296385648200000000099999999999999999999999
(.branch 11537444000000000033679698153889855724370000000000266740578152389384692000000000000009999999999999999999
(.leaf ⟨⟨11,0,3,1,4⟩,3367969815388985572437,2667405781523893846920,9999999999999999999⟩)
(.leaf ⟨⟨11,2,1,9,0⟩,466453699728161413657851,153055120223302963856482,99999999999999999999999⟩))
(.branch 11602050000000000208224113006729403387090000000001976502322681064258713300000000000999999999999999999999
(.leaf ⟨⟨11,2,2,4,2⟩,20822411300672940338709,19765023226810642587133,999999999999999999999⟩)
(.leaf ⟨⟨11,2,4,0,0⟩,410216697993249,115273295749567,99999999999999999⟩))))
(.branch 11666532000000026385262815151806166143270000000136049011390626500544176200000000099999999999999999999999
(.branch 11634724000000000385603624702461531787470000000000436816606108257203977900000000000999999999999999999999
(.branch 11633858000000050867227238683948109937990000000389452208546173977716712700000000099999999999999999999999
(.leaf ⟨⟨11,3,1,6,2⟩,5086722723868394810993799,3894522085461739777167127,99999999999999999999999⟩)
(.leaf ⟨⟨11,3,2,1,4⟩,38560362470246153178747,4368166061082572039779,999999999999999999999⟩))
(.branch 11635745000000000000033017337409154995890000000000000008705743262179539900000000000009999999999999999999
(.leaf ⟨⟨11,3,3,1,1⟩,3301733740915499589,87057432621795399,9999999999999999999⟩)
(.leaf ⟨⟨11,4,1,3,4⟩,2638526281515180616614327,1360490113906265005441762,99999999999999999999999⟩)))
(.branch 11731171000002721928741236523064343083490000020414465559273922982573126100000999999999999999999999999999
(.branch 11699206000000000911460179465497952210970000000008972186141613495467076700000000099999999999999999999999
(.leaf ⟨⟨11,5,1,0,6⟩,91146017946549795221097,89721861416134954670767,99999999999999999999999⟩)
(.leaf ⟨⟨11,6,0,7,3⟩,272192874123652306434308349,204144655592739229825731261,999999999999999999999999999⟩))
(.branch 11732037000001203072497755099536330220770000008271123422066309312270267700000009999999999999999999999999
(.leaf ⟨⟨11,6,1,2,5⟩,120307249775509953633022077,82711234220663093122702677,9999999999999999999999999⟩)
(.leaf ⟨⟨11,6,2,1,1⟩,263485676148881448717,241871616777293517376,999999999999999999999⟩)))))))
(.branch 12813441000000000431606303205519567940290000000002967293334537947029589400000009999999999999999999999999
(.branch 12618848000000000000012082704941225597490000000000000086254465937850700800000000000009999999999999999999
(.branch 11830338000000001179412309592425608186690000000008108459628447926056283400000009999999999999999999999999
(.branch 11796519000018277082056384234907238482130000137078115422881761804288615900000999999999999999999999999999
(.branch 11763845000005040653426957766305918228670000012601633567394415764795571600000999999999999999999999999999
(.leaf ⟨⟨11,7,0,4,5⟩,504065342695776630591822867,126016335673944157647955716,999999999999999999999999999⟩)
(.branch 11764833000000000000146533506690168475290000000000001442439206481345928600000000099999999999999999999999
(.leaf ⟨⟨11,7,1,3,1⟩,14653350669016847529,14424392064813459286,99999999999999999999999⟩)
(.leaf ⟨⟨11,8,0,1,7⟩,1827708205638423490723848213,1370781154228817618042886159,999999999999999999999999999⟩)))
(.branch 11797664000000002245611517581726681994530000000015438579183374370938712300000009999999999999999999999999
(.branch 11797507000000000004486328649027303726690000000000024534609799368067255300000000099999999999999999999999
(.leaf ⟨⟨11,8,1,0,3⟩,448632864902730372669,245346097993680672553,99999999999999999999999⟩)
(.leaf ⟨⟨11,8,1,5,0⟩,224561151758172668199453,154385791833743709387123,9999999999999999999999999⟩))
(.branch 11829472000000065534351699985347890385010000000491507637749890109177887500000999999999999999999999999999
(.leaf ⟨⟨11,9,0,7,0⟩,6553435169998534789038501,4915076377498901091778875,999999999999999999999999999⟩)
(.leaf ⟨⟨11,9,1,2,2⟩,117941230959242560818669,81084596284479260562834,9999999999999999999999999⟩))))
(.branch 11993121000000000015171436024407451521810000000000113785770183055886413500000999999999999999999999999999
(.branch 11894820000000018065710005919996811687730000000135492825044399976087657900000999999999999999999999999999
(.branch 11862146000000034443140348044170622340370000000258323552610331279667552700000999999999999999999999999999
(.leaf ⟨⟨11,10,0,4,2⟩,3444314034804417062234037,2583235526103312796675527,999999999999999999999999999⟩)
(.leaf ⟨⟨11,11,0,1,4⟩,1806571000591999681168773,1354928250443999760876579,999999999999999999999999999⟩))
(.branch 11895808000000000000003732806224875986370000000000000011081768480100584500000000099999999999999999999999
(.leaf ⟨⟨11,11,1,0,0⟩,373280622487598637,110817684801005845,99999999999999999999999⟩)
(.leaf ⟨⟨11,14,0,1,1⟩,1517143602440745152181,1137857701830558864135,999999999999999999999999999⟩)))
(.branch 12616961000000018614877701582100199963590000000142520157402737954655971200000000099999999999999999999999
(.branch 12585153000000000076199679214930238916690000000000532802444510645029925200000000000999999999999999999999
(.leaf ⟨⟨12,0,2,6,1⟩,7619967921493023891669,5328024445106450299252,999999999999999999999⟩)
(.leaf ⟨⟨12,1,1,8,1⟩,1861487770158210019996359,1425201574027379546559712,99999999999999999999999⟩))
(.branch 12617827000000000141111766942632241704270000000000512632590846281190566200000000000999999999999999999999
(.leaf ⟨⟨12,1,2,3,3⟩,14111176694263224170427,5126325908462811905662,999999999999999999999⟩)
(.leaf ⟨⟨12,1,3,3,0⟩,1208270494122559749,862544659378507008,9999999999999999999⟩)))))
(.branch 12716128000000000000964226655134071571970000000000006440732735465868703300000000000999999999999999999999
(.branch 12682309000000000333549137463292269967770000000003283374321904283282495200000000099999999999999999999999
(.branch 12650501000000000511662105102999213550530000000000219854810786444974572400000000000999999999999999999999
(.branch 12649635000000009655695171342704862812070000000049787178227235821948874700000000099999999999999999999999
(.leaf ⟨⟨12,2,1,5,3⟩,965569517134270486281207,497871782272358219488747,99999999999999999999999⟩)
(.leaf ⟨⟨12,2,2,0,5⟩,51166210510299921355053,2198548107864449745724,999999999999999999999⟩))
(.branch 12651522000000000000001266687998231190570000000000000001867869997391697000000000000009999999999999999999
(.leaf ⟨⟨12,2,3,0,2⟩,126668799823119057,18678699973916970,9999999999999999999⟩)
(.leaf ⟨⟨12,3,1,2,5⟩,33354913746329226996777,32833743219042832824952,99999999999999999999999⟩)))
(.branch 12714274000000996090673328591964256629090000007470680049964439731924718100000999999999999999999999999999
(.branch 12682466000000849371548457373948984027330000005839429395644445899265187800000009999999999999999999999999
(.leaf ⟨⟨12,3,1,7,2⟩,84937154845737394898402733,58394293956444458992651878,9999999999999999999999999⟩)
(.leaf ⟨⟨12,4,0,9,2⟩,99609067332859196425662909,74706800499644397319247181,999999999999999999999999999⟩))
(.branch 12715140000000440264756456331959568489570000003026820200637282222033365700000009999999999999999999999999
(.leaf ⟨⟨12,4,1,4,4⟩,44026475645633195956848957,30268202006372822220333657,9999999999999999999999999⟩)
(.leaf ⟨⟨12,4,2,3,0⟩,96422665513407157197,64407327354658687033,999999999999999999999⟩))))
(.branch 12748802000000000000505744800143332964130000000000002429945719438670101000000000000999999999999999999999
(.branch 12747814000000227978232731798308059879810000001567350350031113367911673600000009999999999999999999999999
(.branch 12746948000001844628696559304511585073470000004611571741398261278962683600000999999999999999999999999999
(.leaf ⟨⟨12,5,0,6,4⟩,184462869655930451158507347,46115717413982612789626836,999999999999999999999999999⟩)
(.leaf ⟨⟨12,5,1,1,6⟩,22797823273179830805987981,15673503500311133679116736,9999999999999999999999999⟩))
(.branch 12747936000000000000053623982558008612890000000000000527861078305397283100000000099999999999999999999999
(.leaf ⟨⟨12,5,1,5,0⟩,5362398255800861289,5278610783053972831,99999999999999999999999⟩)
(.leaf ⟨⟨12,5,2,0,2⟩,50574480014333296413,24299457194386701010,999999999999999999999⟩)))
(.branch 12780610000000000001641773370875561080290000000000008978448121975724657800000000099999999999999999999999
(.branch 12779622000006688503889251417163889589330000050163779169385628729171919900000999999999999999999999999999
(.leaf ⟨⟨12,6,0,3,6⟩,668850388925141716388958933,501637791693856287291719199,999999999999999999999999999⟩)
(.leaf ⟨⟨12,6,1,2,2⟩,164177337087556108029,89784481219757246578,99999999999999999999999⟩))
(.branch 12812296000003461243223867891252993152370000025959324179009184397448642700000999999999999999999999999999
(.leaf ⟨⟨12,7,0,0,8⟩,346124322386789125299315237,259593241790091843974486427,999999999999999999999999999⟩)
(.leaf ⟨⟨12,7,1,4,1⟩,43160630320551956794029,29672933345379470295894,9999999999999999999999999⟩))))))
(.branch 13730051000000675042447864485616874830270000001687606119661214042187075600000999999999999999999999999999
(.branch 13632738000000003533504664897703760952870000000018219633428378785017413200000000099999999999999999999999
(.branch 12910597000000000494452254219845294336670000000001236130635549613235841600000999999999999999999999999999
(.branch 12846115000000000045247361984816358350970000000000197957208683571567785400000009999999999999999999999999
(.branch 12845249000000012604477972207598485633170000000094533584791556988642248700000999999999999999999999999999
(.leaf ⟨⟨12,8,0,6,1⟩,1260447797220759848563317,945335847915569886422487,999999999999999999999999999⟩)
(.leaf ⟨⟨12,8,1,1,3⟩,4524736198481635835097,1979572086835715677854,9999999999999999999999999⟩))
(.branch 12877923000000006611152221340331099658930000000049583641660052483247441900000999999999999999999999999999
(.leaf ⟨⟨12,9,0,3,3⟩,661115222134033109965893,495836416600524832474419,999999999999999999999999999⟩)
(.leaf ⟨⟨12,10,0,0,5⟩,49445225421984529433667,12361306355496132358416,999999999999999999999999999⟩)))
(.branch 12976224000000000005551991753483050008210000000000041639938151122875061500000999999999999999999999999999
(.branch 12944416000000000000191695853608421149890000000000001317908993557895405400000009999999999999999999999999
(.leaf ⟨⟨12,11,1,1,0⟩,19169585360842114989,13179089935578954054,9999999999999999999999999⟩)
(.leaf ⟨⟨12,12,0,3,0⟩,555199175348305000821,416399381511228750615,999999999999999999999999999⟩))
(.branch 13008898000000000000596542789397073173130000000000004474070920478048798400000999999999999999999999999999
(.leaf ⟨⟨12,13,0,0,2⟩,59654278939707317313,44740709204780487984,999999999999999999999999999⟩)
(.leaf ⟨⟨13,0,1,7,2⟩,353350466489770376095287,182196334283787850174132,99999999999999999999999⟩))))
(.branch 13665569000000310827783546129378373822530000002136941011879639476320029800000009999999999999999999999999
(.branch 13634625000000000000000463544868732371370000000000000002711556409870023900000000000009999999999999999999
(.branch 13633604000000000187242907232479974353730000000001484777740945056046633000000000000999999999999999999999
(.leaf ⟨⟨13,0,2,2,4⟩,18724290723247997435373,14847777409450560466330,999999999999999999999⟩)
(.leaf ⟨⟨13,0,3,2,1⟩,46354486873237137,27115564098700239,9999999999999999999⟩))
(.branch 13665412000000000122062411072910339916570000000001201551858998961158553700000000099999999999999999999999
(.leaf ⟨⟨13,1,1,4,4⟩,12206241107291033991657,12015518589989611585537,99999999999999999999999⟩)
(.leaf ⟨⟨13,1,1,9,1⟩,31082778354612937837382253,21369410118796394763200298,9999999999999999999999999⟩)))
(.branch 13698086000000000947792086885489559440230000000000148092513575857743662500000000099999999999999999999999
(.branch 13697377000000364519693135489911016638690000002733897698516174332624790100000999999999999999999999999999
(.leaf ⟨⟨13,2,0,11,1⟩,36451969313548991101663869,27338976985161743326247901,999999999999999999999999999⟩)
(.leaf ⟨⟨13,2,1,1,6⟩,94779208688548955944023,1480925135758577436625,99999999999999999999999⟩))
(.branch 13698243000000161115025186961291712230370000001107665798160358880521583700000009999999999999999999999999
(.leaf ⟨⟨13,2,1,6,3⟩,16111502518696129171223037,11076657981603588805215837,9999999999999999999999999⟩)
(.leaf ⟨⟨13,3,0,8,3⟩,67504244786448561687483027,16876061196612140421870756,999999999999999999999999999⟩)))))
(.branch 13796544000000000157946461514472257677890000000001085881922911996771535400000009999999999999999999999999
(.branch 13763591000000001233152007512144288285430000000000770720004695090180178300000009999999999999999999999999
(.branch 13731905000000000000185077467633614151330000000000000426545726186845114300000000000999999999999999999999
(.branch 13730917000000083428705500540731237886210000000573572350316217527260467600000009999999999999999999999999
(.leaf ⟨⟨13,3,1,3,5⟩,8342870550054073123788621,5735723503162175272604676,9999999999999999999999999⟩)
(.leaf ⟨⟨13,3,2,2,1⟩,18507746763361415133,4265457261868451143,999999999999999999999⟩))
(.branch 13762725000002447660088110448500304664530000018357450660828363752284983900000999999999999999999999999999
(.leaf ⟨⟨13,4,0,5,5⟩,244766008811044850030466453,183574506608283637522849839,999999999999999999999999999⟩)
(.leaf ⟨⟨13,4,1,0,7⟩,123315200751214428828543,7707200046950901801783,9999999999999999999999999⟩)))
(.branch 13795399000001266643039248103474841725170000009499822794360776061312938700000999999999999999999999999999
(.branch 13763713000000000000600807478047892417890000000000003285665895574411660300000000099999999999999999999999
(.leaf ⟨⟨13,4,1,4,1⟩,60080747804789241789,32856658955744116603,99999999999999999999999⟩)
(.leaf ⟨⟨13,5,0,2,7⟩,126664303924810347484172517,94998227943607760613129387,999999999999999999999999999⟩))
(.branch 13796387000000000000944198201584171795590000000000002508026472957956332000000000099999999999999999999999
(.leaf ⟨⟨13,5,1,1,3⟩,94419820158417179559,25080264729579563320,99999999999999999999999⟩)
(.leaf ⟨⟨13,5,1,6,0⟩,15794646151447225767789,10858819229119967715354,9999999999999999999999999⟩))))
(.branch 13861892000000000043318812693066916311810000000000297816837264835049643600000009999999999999999999999999
(.branch 13829218000000000016558286255989037707770000000000072442502369952039971400000009999999999999999999999999
(.branch 13828352000000004612612652228386520957970000000034594594891712898907184700000999999999999999999999999999
(.leaf ⟨⟨13,6,0,8,0⟩,461261265222838652095797,345945948917128989071847,999999999999999999999999999⟩)
(.leaf ⟨⟨13,6,1,3,2⟩,1655828625598903770777,724425023699520399714,9999999999999999999999999⟩))
(.branch 13861026000000002419353221069674587758130000000018145149158022559408185900000999999999999999999999999999
(.leaf ⟨⟨13,7,0,5,2⟩,241935322106967458775813,181451491580225594081859,999999999999999999999999999⟩)
(.leaf ⟨⟨13,7,1,0,4⟩,4331881269306691631181,2978168372648350496436,9999999999999999999999999⟩)))
(.branch 13894688000000000000000115279263905449770000000000000000702483014423834500000000099999999999999999999999
(.branch 13893700000000000180944956924531100701470000000000452362392311327751753600000999999999999999999999999999
(.leaf ⟨⟨13,8,0,2,4⟩,18094495692453110070147,4523623923113277517536,999999999999999999999999999⟩)
(.leaf ⟨⟨13,8,1,1,0⟩,11527926390544977,7024830144238345,99999999999999999999999⟩))
(.branch 13960193000000000000037630722212938997730000000000000258711215213955609300000009999999999999999999999999
(.leaf ⟨⟨13,10,1,0,1⟩,3763072221293899773,2587112152139556093,9999999999999999999999999⟩)
(.leaf ⟨⟨13,11,0,2,1⟩,21830502017106732033,16372876512830049024,999999999999999999999999999⟩))))))))
(.branch 16942176000000000000000985178447662058370000000000000006773101827676651200000009999999999999999999999999
(.branch 15762593000000000000126446674920736358790000000000000335873980258205953000000000099999999999999999999999
(.branch 14812164000000000000180687998614943015910000000000000028232499783584846200000000099999999999999999999999
(.branch 14715008000000000000067729157108414506530000000000000664063220086407856900000000000999999999999999999999
(.branch 14681346000000058960093807939957537123170000000405350644929587208067721700000009999999999999999999999999
(.branch 14680480000000133396095597974588683272290000001000470716984809415124542100000999999999999999999999999999
(.leaf ⟨⟨14,0,0,13,0⟩,13339609559797458868327229,10004707169848094151245421,999999999999999999999999999⟩)
(.branch 14681189000000000346844810335628781011430000000000054194501614941997033000000000099999999999999999999999
(.leaf ⟨⟨14,0,1,3,5⟩,34684481033562878101143,541945016149419970330,99999999999999999999999⟩)
(.leaf ⟨⟨14,0,1,8,2⟩,5896009380793995753712317,4053506449295872080677217,9999999999999999999999999⟩)))
(.branch 14713863000000000179379599589796619498310000000001373375059359380368033900000000099999999999999999999999
(.branch 14713154000000247031994714621241596779070000000617579986786553103991947600000999999999999999999999999999
(.leaf ⟨⟨14,1,0,10,2⟩,24703199471462124159677907,6175799867865531039919476,999999999999999999999999999⟩)
(.leaf ⟨⟨14,1,1,0,7⟩,17937959958979661949831,13733750593593803680339,99999999999999999999999⟩))
(.branch 14714020000000030530760845419645740308610000000209898980812260064464621600000009999999999999999999999999
(.leaf ⟨⟨14,1,1,5,4⟩,3053076084541964574030861,2098989808122600644646216,9999999999999999999999999⟩)
(.leaf ⟨⟨14,1,2,4,0⟩,6772915710841450653,6640632200864078569,999999999999999999999⟩))))
(.branch 14747682000000000000005065506478668881070000000000000040563626098715649100000000000999999999999999999999
(.branch 14746694000000000451272362450336600544630000000000282045226531460375340300000009999999999999999999999999
(.branch 14745828000000895721974021214273621627730000006717914805159107052162207900000999999999999999999999999999
(.leaf ⟨⟨14,2,0,7,4⟩,89572197402121427362162773,67179148051591070521622079,999999999999999999999999999⟩)
(.leaf ⟨⟨14,2,1,2,6⟩,45127236245033660054463,2820452265314603753403,9999999999999999999999999⟩))
(.branch 14746816000000000000219865684315346699490000000000001202390461099552262800000000099999999999999999999999
(.leaf ⟨⟨14,2,1,6,0⟩,21986568431534669949,12023904610995522628,99999999999999999999999⟩)
(.leaf ⟨⟨14,2,2,1,2⟩,506550647866888107,405636260987156491,999999999999999999999⟩)))
(.branch 14779490000000000000345529626886693565190000000000000917813071417779782500000000099999999999999999999999
(.branch 14778502000000463528415978463106705529970000003476463119838473300291474700000999999999999999999999999999
(.leaf ⟨⟨14,3,0,4,6⟩,46352841597846310670552997,34764631198384733002914747,999999999999999999999999999⟩)
(.leaf ⟨⟨14,3,1,3,2⟩,34552962688669356519,9178130714177797825,99999999999999999999999⟩))
(.branch 14811176000000239654454638676582480360210000001797408409790074368602701500000999999999999999999999999999
(.leaf ⟨⟨14,4,0,1,8⟩,23965445463867658248036021,17974084097900743686027015,999999999999999999999999999⟩)
(.leaf ⟨⟨14,4,1,0,4⟩,18068799861494301591,282324997835848462,99999999999999999999999⟩)))))
(.branch 14975104000000000000079888790341523035530000000000000599165927561422766400000999999999999999999999999999
(.branch 14876803000000000066216863523212798778270000000000165542158808031996945600000999999999999999999999999999
(.branch 14844129000000000885363067183095364305330000000006640223003873215232289900000999999999999999999999999999
(.branch 14812321000000000006059510029054973256570000000000026510356377115507997400000009999999999999999999999999
(.leaf ⟨⟨14,4,1,5,1⟩,605951002905497325657,265103563771155079974,9999999999999999999999999⟩)
(.leaf ⟨⟨14,5,0,7,1⟩,88536306718309536430533,66402230038732152322899,999999999999999999999999999⟩))
(.branch 14844995000000000015852533040093532398210000000000108986164650643035237600000009999999999999999999999999
(.leaf ⟨⟨14,5,1,2,3⟩,1585253304009353239821,1089861646506430352376,9999999999999999999999999⟩)
(.leaf ⟨⟨14,6,0,4,3⟩,6621686352321279877827,1655421588080319969456,999999999999999999999999999⟩)))
(.branch 14910465000000000000000158180310496913670000000000000000420166449757426900000000099999999999999999999999
(.branch 14909477000000000048450715045688312924490000000000363380362842662346933600000999999999999999999999999999
(.leaf ⟨⟨14,7,0,1,5⟩,4845071504568831292449,3633803628426623469336,999999999999999999999999999⟩)
(.leaf ⟨⟨14,7,1,0,1⟩,15818031049691367,4201664497574269,99999999999999999999999⟩))
(.branch 14943296000000000000013770974551633368930000000000000094675450042479411300000009999999999999999999999999
(.leaf ⟨⟨14,8,1,2,0⟩,1377097455163336893,946754500424794113,9999999999999999999999999⟩)
(.leaf ⟨⟨14,9,0,4,0⟩,7988879034152303553,5991659275614227664,999999999999999999999999999⟩))))
(.branch 15729797000000000165143262039819871651830000000000103214538774887419782300000009999999999999999999999999
(.branch 15728931000000327789736263517066143198930000002458423021976377996073991900000999999999999999999999999999
(.branch 15007778000000000000213666725082165694290000000000001602500438116242707100000999999999999999999999999999
(.leaf ⟨⟨14,10,0,1,2⟩,21366672508216569429,16025004381162427071,999999999999999999999999999⟩)
(.leaf ⟨⟨15,0,0,9,3⟩,32778973626351706614319893,24584230219763779960739919,999999999999999999999999999⟩))
(.branch 15729024000000063553241885875296649243730000000476649314144064724869327900000999999999999999999999999999
(.leaf ⟨⟨15,0,0,12,0⟩,6355324188587529664924373,4766493141440647248693279,999999999999999999999999999⟩)
(.leaf ⟨⟨15,0,1,4,5⟩,16514326203981987165183,1032145387748874197823,9999999999999999999999999⟩)))
(.branch 15761605000000169628368657870739094646770000001272212764934030543209850700000999999999999999999999999999
(.branch 15730785000000000000001853723678598381870000000000000000941344055538240700000000000999999999999999999999
(.leaf ⟨⟨15,0,2,3,1⟩,185372367859838187,9413440555382407,999999999999999999999⟩)
(.leaf ⟨⟨15,1,0,6,5⟩,16962836865787073909464677,12722127649340305432098507,999999999999999999999999999⟩))
(.branch 15762471000000002987527148395706634129090000000020539249145220483109637400000009999999999999999999999999
(.leaf ⟨⟨15,1,1,1,7⟩,298752714839570663412909,205392491452204831096374,9999999999999999999999999⟩)
(.leaf ⟨⟨15,1,1,5,1⟩,12644667492073635879,3358739802582059530,99999999999999999999999⟩))))))
(.branch 15990881000000000000078191404804493191890000000000000586435536033698939100000999999999999999999999999999
(.branch 15828098000000000005801239419183748100610000000000039883521006888268191600000009999999999999999999999999
(.branch 15795267000000000000066122829549531806310000000000000010331692117114344700000000099999999999999999999999
(.branch 15764480000000000000000000075364907725170000000000000000000373144611490800000000000009999999999999999999
(.branch 15763459000000000000001356365024654637690000000000000000370881061429002400000000000999999999999999999999
(.leaf ⟨⟨15,1,2,0,3⟩,135636502465463769,3708810614290024,999999999999999999999⟩)
(.leaf ⟨⟨15,1,3,0,0⟩,7536490772517,3731446114908,9999999999999999999⟩))
(.branch 15794279000000087701622555626043977342610000000657762169167195329830069500000999999999999999999999999999
(.leaf ⟨⟨15,2,0,3,7⟩,8770162255562604397734261,6577621691671953298300695,999999999999999999999999999⟩)
(.leaf ⟨⟨15,2,1,2,3⟩,6612282954953180631,103316921171143447,99999999999999999999999⟩)))
(.branch 15826953000000009060986489980538466097290000000067957398674854038495729600000999999999999999999999999999
(.branch 15795424000000000002217479588440937477370000000000009701473199429101463400000009999999999999999999999999
(.leaf ⟨⟨15,2,1,7,0⟩,221747958844093747737,97014731994291014634,9999999999999999999999999⟩)
(.leaf ⟨⟨15,3,0,0,9⟩,906098648998053846609729,679573986748540384957296,999999999999999999999999999⟩))
(.branch 15827232000000000323998891069442458420530000000002429991683020818438153900000999999999999999999999999999
(.leaf ⟨⟨15,3,0,9,0⟩,32399889106944245842053,24299916830208184381539,999999999999999999999999999⟩)
(.leaf ⟨⟨15,3,1,4,2⟩,580123941918374810061,398835210068882681916,9999999999999999999999999⟩))))
(.branch 15892580000000000017730554309510385510090000000000132979157321327891325600000999999999999999999999999999
(.branch 15860772000000000003030332448016216286370000000000020833535580111486968700000009999999999999999999999999
(.branch 15859906000000000024232081895935669847070000000000060580204739839174617600000999999999999999999999999999
(.leaf ⟨⟨15,4,0,6,2⟩,2423208189593566984707,605802047398391746176,999999999999999999999999999⟩)
(.leaf ⟨⟨15,4,1,1,4⟩,303033244801621628637,208335355801114869687,9999999999999999999999999⟩))
(.branch 15861760000000000000000005981543772071490000000000000000017524054019740600000000000999999999999999999999
(.leaf ⟨⟨15,4,2,0,0⟩,598154377207149,175240540197406,999999999999999999999⟩)
(.leaf ⟨⟨15,5,0,3,4⟩,1773055430951038551009,1329791573213278913256,999999999999999999999999999⟩)))
(.branch 15925254000000000046260667544888099083410000000000346955006586660743125500000999999999999999999999999999
(.branch 15893568000000000000000057886134050158470000000000000000153760043570733400000000099999999999999999999999
(.leaf ⟨⟨15,5,1,2,0⟩,5788613405015847,1537600435707334,99999999999999999999999⟩)
(.leaf ⟨⟨15,6,0,0,6⟩,4626066754488809908341,3469550065866607431255,999999999999999999999999999⟩))
(.branch 15959073000000000000002692109868850797570000000000000018508255348349233200000009999999999999999999999999
(.leaf ⟨⟨15,7,1,1,1⟩,269210986885079757,185082553483492332,9999999999999999999999999⟩)
(.leaf ⟨⟨15,8,0,3,1⟩,7819140480449319189,5864355360336989391,999999999999999999999999999⟩)))))
(.branch 16811044000000000000001403694566378123670000000000000012501654731805163900000000099999999999999999999999
(.branch 16777568000000001205045945383762746582290000000009037844590378220599367100000999999999999999999999999999
(.branch 16121856000000000000000027262923156510930000000000000000204471923673831900000999999999999999999999999999
(.branch 16023555000000000000005952312628856302590000000000000014880781572140756400000999999999999999999999999999
(.leaf ⟨⟨15,9,0,0,3⟩,595231262885630259,148807815721407564,999999999999999999999999999⟩)
(.leaf ⟨⟨15,12,0,0,0⟩,2726292315651093,2044719236738319,999999999999999999999999999⟩))
(.branch 16777382000000032094436176811176892181010000000240708271326083826691357500000999999999999999999999999999
(.leaf ⟨⟨16,0,0,5,6⟩,3209443617681117689218101,2407082713260838266913575,999999999999999999999999999⟩)
(.leaf ⟨⟨16,0,0,11,0⟩,120504594538376274658229,90378445903782205993671,999999999999999999999999999⟩)))
(.branch 16778370000000000000024197670133885972710000000000000003780885958419683200000000099999999999999999999999
(.branch 16778248000000000564615492435780503439330000000003881731510495990961145300000009999999999999999999999999
(.leaf ⟨⟨16,0,1,0,8⟩,56461549243578050343933,38817315104959909611453,9999999999999999999999999⟩)
(.leaf ⟨⟨16,0,1,4,2⟩,2419767013388597271,37808859584196832,99999999999999999999999⟩))
(.branch 16810056000000003315870837135081977914890000000024869031278513114834361600000999999999999999999999999999
(.leaf ⟨⟨16,1,0,2,8⟩,331587083713508197791489,248690312785131148343616,999999999999999999999999999⟩)
(.leaf ⟨⟨16,1,1,1,4⟩,140369456637812367,125016547318051639,99999999999999999999999⟩))))
(.branch 16875683000000000006488501889519042159690000000000048663764171392816197600000999999999999999999999999999
(.branch 16843009000000000008867737941189078387870000000000022169344852972695969600000999999999999999999999999999
(.branch 16811201000000000002122965378061298459010000000000014595386974171426905600000009999999999999999999999999
(.leaf ⟨⟨16,1,1,6,1⟩,212296537806129845901,145953869741714269056,9999999999999999999999999⟩)
(.leaf ⟨⟨16,2,0,8,1⟩,886773794118907838787,221693448529726959696,999999999999999999999999999⟩))
(.branch 16843875000000000001108951106186089819170000000000007624038855029367506700000009999999999999999999999999
(.leaf ⟨⟨16,2,1,3,3⟩,110895110618608981917,76240388550293675067,9999999999999999999999999⟩)
(.leaf ⟨⟨16,3,0,5,3⟩,648850188951904215969,486637641713928161976,999999999999999999999999999⟩)))
(.branch 16908357000000000016929105742307015073810000000000126968293067302613053500000999999999999999999999999999
(.branch 16876549000000000000011803738602986227170000000000000081150702895530311700000009999999999999999999999999
(.leaf ⟨⟨16,3,1,0,5⟩,1180373860298622717,811507028955303117,9999999999999999999999999⟩)
(.leaf ⟨⟨16,4,0,2,5⟩,1692910574230701507381,1269682930673026130535,999999999999999999999999999⟩))
(.branch 16909345000000000000000000083717693468010000000000000000000091566227230600000000099999999999999999999999
(.leaf ⟨⟨16,4,1,1,1⟩,8371769346801,915662272306,99999999999999999999999⟩)
(.leaf ⟨⟨16,5,1,3,0⟩,98517844766205837,67731018276766512,9999999999999999999999999⟩)))))))
(.branch 19136513000000000000000000001708524356490000000000000000000012813932673600000999999999999999999999999999
(.branch 17957953000000000000000191890255394619810000000000000001319245505838011100000009999999999999999999999999
(.branch 17826978000000000000405821003803200983970000000000002790019401147006764700000009999999999999999999999999
(.branch 17006658000000000000002178250666344152190000000000000005445626665860380400000999999999999999999999999999
(.branch 16973984000000000000028614169019294033490000000000000214606267644705251100000999999999999999999999999999
(.leaf ⟨⟨16,6,0,5,0⟩,2861416901929403349,2146062676447052511,999999999999999999999999999⟩)
(.branch 16974850000000000000000524361501725989410000000000000003604985324366177100000009999999999999999999999999
(.leaf ⟨⟨16,6,1,0,2⟩,52436150172598941,36049853243661771,9999999999999999999999999⟩)
(.leaf ⟨⟨16,7,0,2,2⟩,217825066634415219,54456266658603804,999999999999999999999999999⟩)))
(.branch 17826112000000000003245151470323880080670000000000008112878675809700201600000999999999999999999999999999
(.branch 17825833000000003131678036134944589937490000000023487585271012084424531100000999999999999999999999999999
(.leaf ⟨⟨17,0,0,1,9⟩,313167803613494458993749,234875852710120844245311,999999999999999999999999999⟩)
(.leaf ⟨⟨17,0,0,10,0⟩,324515147032388008067,81128786758097002016,999999999999999999999999999⟩))
(.branch 17826821000000000000000482014017026028270000000000000002786643535931725900000000099999999999999999999999
(.leaf ⟨⟨17,0,1,0,5⟩,48201401702602827,27866435359317259,99999999999999999999999⟩)
(.leaf ⟨⟨17,0,1,5,2⟩,40582100380320098397,27900194011470067647,9999999999999999999999999⟩))))
(.branch 17891460000000000006195211535936464440210000000000046464086519523483301500000999999999999999999999999999
(.branch 17859652000000000000004319581829868911970000000000000029697125080348769700000009999999999999999999999999
(.branch 17858786000000000002374469293817287033290000000000017808519703629652749600000999999999999999999999999999
(.leaf ⟨⟨17,1,0,7,2⟩,237446929381728703329,178085197036296527496,999999999999999999999999999⟩)
(.leaf ⟨⟨17,1,1,2,4⟩,431958182986891197,296971250803487697,9999999999999999999999999⟩))
(.branch 17860640000000000000000000060979554501390000000000000000000450200617217200000000000999999999999999999999
(.leaf ⟨⟨17,1,2,1,0⟩,6097955450139,4502006172172,999999999999999999999⟩)
(.leaf ⟨⟨17,2,0,4,4⟩,619521153593646444021,464640865195234833015,999999999999999999999999999⟩)))
(.branch 17924134000000000003228070291279917185970000000000024210527184599378894700000999999999999999999999999999
(.branch 17892448000000000000000000030636516082410000000000000000000033508689465100000000099999999999999999999999
(.leaf ⟨⟨17,2,1,3,0⟩,3063651608241,335086894651,99999999999999999999999⟩)
(.leaf ⟨⟨17,3,0,1,6⟩,322807029127991718597,242105271845993788947,999999999999999999999999999⟩))
(.branch 17925122000000000000000002198870846802630000000000000000016835104920832600000000099999999999999999999999
(.leaf ⟨⟨17,3,1,0,2⟩,219887084680263,168351049208326,99999999999999999999999⟩)
(.leaf ⟨⟨17,4,1,2,1⟩,19189025539461981,13192455058380111,9999999999999999999999999⟩)))))
(.branch 18907237000000000001181313331712098942770000000000008859849987840742070700000999999999999999999999999999
(.branch 18874563000000000002267139597284476622610000000000017003546979633574669500000999999999999999999999999999
(.branch 18022435000000000000002963355195687149970000000000000022225163967653624700000999999999999999999999999999
(.branch 17989761000000000000000797131511948225790000000000000001992828779870564400000999999999999999999999999999
(.leaf ⟨⟨17,5,0,4,1⟩,79713151194822579,19928287798705644,999999999999999999999999999⟩)
(.leaf ⟨⟨17,6,0,1,3⟩,296335519568714997,222251639676536247,999999999999999999999999999⟩))
(.branch 18120736000000000000000002055734472936690000000000000000015418008547025100000999999999999999999999999999
(.leaf ⟨⟨17,9,0,1,0⟩,205573447293669,154180085470251,999999999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,6,3⟩,226713959728447662261,170035469796335746695,999999999999999999999999999⟩)))
(.branch 18875429000000000000040340961233736510690000000000000277344108481938510900000009999999999999999999999999
(.branch 18874656000000000000425292779366271965330000000000003189695845247039739900000999999999999999999999999999
(.leaf ⟨⟨18,0,0,9,0⟩,42529277936627196533,31896958452470397399,999999999999999999999999999⟩)
(.leaf ⟨⟨18,0,1,1,5⟩,4034096123373651069,2773441084819385109,9999999999999999999999999⟩))
(.branch 18876417000000000000000000082958349309570000000000000000000761531722177600000000000999999999999999999999
(.leaf ⟨⟨18,0,2,0,1⟩,8295834930957,7615317221776,999999999999999999999⟩)
(.leaf ⟨⟨18,1,0,3,5⟩,118131333171209894277,88598499878407420707,999999999999999999999999999⟩))))
(.branch 18972864000000000000000291710525863083390000000000000000729276314657708400000999999999999999999999999999
(.branch 18939911000000000000614702387247821214930000000000004610267904358659111900000999999999999999999999999999
(.branch 18908225000000000000000000804677473429830000000000000000006160811905947100000000099999999999999999999999
(.leaf ⟨⟨18,1,1,2,1⟩,80467747342983,61608119059471,99999999999999999999999⟩)
(.leaf ⟨⟨18,2,0,0,7⟩,61470238724782121493,46102679043586591119,999999999999999999999999999⟩))
(.branch 18941056000000000000000070222298918226210000000000000000482778305062805100000009999999999999999999999999
(.leaf ⟨⟨18,2,1,4,0⟩,7022229891822621,4827783050628051,9999999999999999999999999⟩)
(.leaf ⟨⟨18,3,0,6,0⟩,29171052586308339,7292763146577084,999999999999999999999999999⟩)))
(.branch 19005538000000000000001084440759769066770000000000000008133305698268000700000999999999999999999999999999
(.branch 18973730000000000000000007450874718652890000000000000000032597576894106300000009999999999999999999999999
(.leaf ⟨⟨18,3,1,1,2⟩,745087471865289,325975768941063,9999999999999999999999999⟩)
(.leaf ⟨⟨18,4,0,3,2⟩,108444075976906677,81333056982680007,999999999999999999999999999⟩))
(.branch 19038212000000000000000574182071961237810000000000000004306365539709283500000999999999999999999999999999
(.leaf ⟨⟨18,5,0,0,4⟩,57418207196123781,43063655397092835,999999999999999999999999999⟩)
(.leaf ⟨⟨18,8,0,0,1⟩,170852435649,128139326736,999999999999999999999999999⟩))))))
(.branch 22020195000000000000000002971742059993770000000000000000022288065449953200000999999999999999999999999999
(.branch 20087808000000000000000000005336502002370000000000000000000036688451266200000009999999999999999999999999
(.branch 19956833000000000000000002726649931334490000000000000000011929093449588300000009999999999999999999999999
(.branch 19923200000000000000001579561189973135530000000000000011846708924798516400000999999999999999999999999999
(.branch 19923014000000000000224950530678557954130000000000001687128980089184655900000999999999999999999999999999
(.leaf ⟨⟨19,0,0,2,6⟩,22495053067855795413,16871289800891846559,999999999999999999999999999⟩)
(.leaf ⟨⟨19,0,0,8,0⟩,157956118997313553,118467089247985164,999999999999999999999999999⟩))
(.branch 19924002000000000000000000156066317452710000000000000000000804716949365500000000099999999999999999999999
(.leaf ⟨⟨19,0,1,1,2⟩,15606631745271,8047169493655,99999999999999999999999⟩)
(.leaf ⟨⟨19,1,1,3,1⟩,272664993133449,119290934495883,9999999999999999999999999⟩)))
(.branch 19989507000000000000000001030240186963470000000000000000008370701519078100000009999999999999999999999999
(.branch 19988641000000000000000396851434873575570000000000000002976385761551816700000999999999999999999999999999
(.leaf ⟨⟨19,2,0,5,1⟩,39685143487357557,29763857615518167,999999999999999999999999999⟩)
(.leaf ⟨⟨19,2,1,0,3⟩,103024018696347,83707015190781,9999999999999999999999999⟩))
(.branch 20021315000000000000000210122108638764210000000000000001575915814790731500000999999999999999999999999999
(.leaf ⟨⟨19,3,0,2,3⟩,21012210863876421,15759158147907315,999999999999999999999999999⟩)
(.leaf ⟨⟨19,5,1,0,0⟩,533650200237,366884512662,9999999999999999999999999⟩))))
(.branch 21004418000000000000000076894251309506610000000000000000576706884821299500000999999999999999999999999999
(.branch 20971744000000000000000145227906589156370000000000000001089209299418672700000999999999999999999999999999
(.branch 20119616000000000000000000000625235022090000000000000000000004689262665600000999999999999999999999999999
(.leaf ⟨⟨19,6,0,2,0⟩,62523502209,46892626656,999999999999999999999999999⟩)
(.leaf ⟨⟨20,0,0,7,0⟩,14522790658915637,10892092994186727,999999999999999999999999999⟩))
(.branch 20972610000000000000000000377016718320270000000000000000003063260836352100000009999999999999999999999999
(.leaf ⟨⟨20,0,1,2,2⟩,37701671832027,30632608363521,9999999999999999999999999⟩)
(.leaf ⟨⟨20,1,0,4,2⟩,7689425130950661,5767068848212995,999999999999999999999999999⟩)))
(.branch 21038080000000000000000000000007551776610000000000000000000000041298778300000000099999999999999999999999
(.branch 21037092000000000000000008120616266396970000000000000000060904621997977200000999999999999999999999999999
(.leaf ⟨⟨20,2,0,1,4⟩,812061626639697,609046219979772,999999999999999999999999999⟩)
(.leaf ⟨⟨20,2,1,0,0⟩,755177661,412987783,99999999999999999999999⟩))
(.branch 21135393000000000000000000030891714050610000000000000000000231687855379500000999999999999999999999999999
(.leaf ⟨⟨20,5,0,1,1⟩,3089171405061,2316878553795,999999999999999999999999999⟩)
(.leaf ⟨⟨21,0,0,3,3⟩,297174205999377,222880654499532,999999999999999999999999999⟩)))))
(.branch 23134273000000000000000000002261652610770000000000000000000016962394580700000999999999999999999999999999
(.branch 22118496000000000000000000011304832409010000000000000000000084786243067500000999999999999999999999999999
(.branch 22052869000000000000000007826750077080690000000000000000058700625578105100000999999999999999999999999999
(.branch 22020288000000000000000002638287753382610000000000000000019787158150369500000999999999999999999999999999
(.leaf ⟨⟨21,0,0,6,0⟩,263828775338261,197871581503695,999999999999999999999999999⟩)
(.leaf ⟨⟨21,1,0,0,5⟩,782675007708069,587006255781051,999999999999999999999999999⟩))
(.branch 22086688000000000000000000000392721317730000000000000000000002699959059300000009999999999999999999999999
(.leaf ⟨⟨21,2,1,1,0⟩,39272131773,26999590593,9999999999999999999999999⟩)
(.leaf ⟨⟨21,3,0,3,0⟩,1130483240901,847862430675,999999999999999999999999999⟩)))
(.branch 23068832000000000000000000047198789355410000000000000000000353990920165500000999999999999999999999999999
(.branch 22151170000000000000000000006180217733970000000000000000000046351633004700000999999999999999999999999999
(.leaf ⟨⟨21,4,0,0,2⟩,618021773397,463516330047,999999999999999999999999999⟩)
(.leaf ⟨⟨22,0,0,5,0⟩,4719878935541,3539909201655,999999999999999999999999999⟩))
(.branch 23102465000000000000000000000011197461870000000000000000000000090979377600000009999999999999999999999999
(.leaf ⟨⟨22,1,1,0,1⟩,1119746187,909793776,9999999999999999999999999⟩)
(.leaf ⟨⟨22,2,0,2,1⟩,226165261077,169623945807,999999999999999999999999999⟩))))
(.branch 25165920000000000000000000000000057648010000000000000000000000000432360000000999999999999999999999999999
(.branch 24150050000000000000000000000449431977330000000000000000000003370739829900000999999999999999999999999999
(.branch 24117376000000000000000000000827652479570000000000000000000006207393596700000999999999999999999999999999
(.leaf ⟨⟨23,0,0,4,0⟩,82765247957,62073935967,999999999999999999999999999⟩)
(.leaf ⟨⟨23,1,0,1,2⟩,44943197733,33707398299,999999999999999999999999999⟩))
(.branch 25165827000000000000000000000088798476690000000000000000000000665988575100000999999999999999999999999999
(.leaf ⟨⟨24,0,0,0,3⟩,8879847669,6659885751,999999999999999999999999999⟩)
(.leaf ⟨⟨24,0,0,3,0⟩,5764801,4323600,999999999999999999999999999⟩)))
(.branch 26214464000000000000000000000000231768530000000000000000000000001738263900000999999999999999999999999999
(.branch 25231360000000000000000000000000000357210000000000000000000000000001339500000099999999999999999999999999
(.leaf ⟨⟨24,2,0,0,0⟩,35721,13395,99999999999999999999999999⟩)
(.leaf ⟨⟨25,0,0,2,0⟩,23176853,17382639,999999999999999999999999999⟩))
(.branch 27263008000000000000000000000000003577490000000000000000000000000026831100000999999999999999999999999999
(.leaf ⟨⟨26,0,0,1,0⟩,357749,268311,999999999999999999999999999⟩)
(.leaf ⟨⟨27,0,0,0,0⟩,4949,3711,999999999999999999999999999⟩)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_29 : testLength (tableTest table29) 29 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_2_2_6 : bitClearProfile ⟨18,0,1,1,5⟩ 4034096123373651069 2773441084819385109 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_7_3 : bitClearProfile ⟨18,0,0,6,3⟩ 226713959728447662261 170035469796335746695 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_2_1_2 : bitClearProfile ⟨13,10,1,0,1⟩ 3763072221293899773 2587112152139556093 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_1_7 : bitClearProfile ⟨18,2,0,0,7⟩ 61470238724782121493 46102679043586591119 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_13_1_1_2 : bitClearProfile ⟨12,13,0,0,2⟩ 59654278939707317313 44740709204780487984 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_9_0 : bitClearProfile ⟨19,0,0,8,0⟩ 157956118997313553 118467089247985164 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_7_2 : bitClearProfile ⟨15,4,0,6,2⟩ 2423208189593566984707 605802047398391746176 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_2_4_4 : bitClearProfile ⟨16,2,1,3,3⟩ 110895110618608981917 76240388550293675067 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_4_2_2 : bitClearProfile ⟨17,1,2,1,0⟩ 6097955450139 4502006172172 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_3_5 : bitClearProfile ⟨16,4,0,2,5⟩ 1692910574230701507381 1269682930673026130535 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_4_4 : bitClearProfile ⟨15,5,0,3,4⟩ 1773055430951038551009 1329791573213278913256 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_9_1 : bitClearProfile ⟨16,2,0,8,1⟩ 886773794118907838787 221693448529726959696 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_3_1_2 : bitClearProfile ⟨14,7,1,0,1⟩ 15818031049691367 4201664497574269 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_3_1_1 : bitClearProfile ⟨20,2,1,0,0⟩ 755177661 412987783 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_3_6 : bitClearProfile ⟨19,0,0,2,6⟩ 22495053067855795413 16871289800891846559 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_3_2_5 : bitClearProfile ⟨16,1,1,1,4⟩ 140369456637812367 125016547318051639 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_8_0 : bitClearProfile ⟨20,0,0,7,0⟩ 14522790658915637 10892092994186727 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_2_6 : bitClearProfile ⟨17,3,0,1,6⟩ 322807029127991718597 242105271845993788947 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_8_2 : bitClearProfile ⟨17,1,0,7,2⟩ 237446929381728703329 178085197036296527496 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_3_2_1 : bitClearProfile ⟨13,8,1,1,0⟩ 11527926390544977 7024830144238345 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_4_0 : bitClearProfile ⟨24,0,0,3,0⟩ 5764801 4323600 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_5_4 : bitClearProfile ⟨17,2,0,4,4⟩ 619521153593646444021 464640865195234833015 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_6_3 : bitClearProfile ⟨16,3,0,5,3⟩ 648850188951904215969 486637641713928161976 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_1_3 : bitClearProfile ⟨24,0,0,0,3⟩ 8879847669 6659885751 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_1_1_0 : bitClearProfile ⟨15,12,0,0,0⟩ 2726292315651093 2044719236738319 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_2_3_1 : bitClearProfile ⟨14,8,1,2,0⟩ 1377097455163336893 946754500424794113 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_3_3_1 : bitClearProfile ⟨15,5,1,2,0⟩ 5788613405015847 1537600435707334 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_7_0 : bitClearProfile ⟨21,0,0,6,0⟩ 263828775338261 197871581503695 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_6_0 : splitLow (bitClearProfile) ⟨22,0,0,5,0⟩ 4719878935541 3539909201655 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨22,0,0,5,0⟩ : DigitCounts).directMoves = [(1,⟨21,0,0,5,0⟩),(7,⟨22,0,0,4,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_4_5 : bitClearProfile ⟨18,1,0,3,5⟩ 118131333171209894277 88598499878407420707 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_2_1_6 : bitClearProfile ⟨16,3,1,0,5⟩ 1180373860298622717 811507028955303117 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_5_0 : bitClearProfile ⟨14,9,0,4,0⟩ 7988879034152303553 5991659275614227664 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_3_2_3 : bitClearProfile ⟨19,0,1,1,2⟩ 15606631745271 8047169493655 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_1_3_1 : bitClearProfile ⟨13,11,0,2,1⟩ 21830502017106732033 16372876512830049024 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_1_2_2 : bitClearProfile ⟨14,10,0,1,2⟩ 21366672508216569429 16025004381162427071 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_5_0 : splitLow (bitClearProfile) ⟨23,0,0,4,0⟩ 82765247957 62073935967 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨23,0,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨22,0,0,4,0⟩),(7,⟨23,0,0,3,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_6_0 : bitClearProfile ⟨16,6,0,5,0⟩ 2861416901929403349 2146062676447052511 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_1_3 : splitLow (packedClearWith 59049 78057) ⟨15,9,0,0,3⟩ 595231262885630259 148807815721407564 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨15,9,0,0,3⟩ : DigitCounts).directMoves = [(1,⟨14,9,0,0,3⟩),(3,⟨15,8,0,0,3⟩),(9,⟨15,9,0,0,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_2_1_3 : splitLow (packedClearWith 59049 61887) ⟨16,6,1,0,2⟩ 52436150172598941 36049853243661771 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,6,1,0,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,1,0,2⟩),(3,⟨16,5,1,0,2⟩),(5,⟨16,6,0,0,2⟩),(9,⟨16,6,1,0,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_2_1_2 : packedClearWith 59049 56889 ⟨22,1,1,0,1⟩ 1119746187 909793776 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_2_2_2 : packedClearWith 59049 58359 ⟨15,7,1,1,1⟩ 269210986885079757 185082553483492332 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_3_1_3 : packedClearWith 59049 63063 ⟨17,3,1,0,2⟩ 219887084680263 168351049208326 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_2_3_5 : packedClearWith 59049 117649 ⟨17,1,1,2,4⟩ 431958182986891197 296971250803487697 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_4_1 : splitLow (packedClearWith 59049 117649) ⟨15,8,0,3,1⟩ 7819140480449319189 5864355360336989391 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨15,8,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨14,8,0,3,1⟩),(3,⟨15,7,0,3,1⟩),(7,⟨15,8,0,2,1⟩),(9,⟨15,8,0,3,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_1_5 : packedClearWith 59049 74823 ⟨21,1,0,0,5⟩ 782675007708069 587006255781051 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_2_4_1 : packedClearWith 59049 117649 ⟨16,5,1,3,0⟩ 98517844766205837 67731018276766512 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_2_5_1 : packedClearWith 6561 117649 ⟨18,2,1,4,0⟩ 7022229891822621 4827783050628051 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_2_1_1 : packedClearWith 59049 111573 ⟨19,5,1,0,0⟩ 533650200237 366884512662 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_2_2_1 : packedClearWith 6561 95011 ⟨21,2,1,1,0⟩ 39272131773 26999590593 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_3_3_2 : packedClearWith 59049 117649 ⟨18,1,1,2,1⟩ 80467747342983 61608119059471 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_2_3_3 : packedClearWith 59049 117649 ⟨20,0,1,2,2⟩ 37701671832027 30632608363521 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_1_4 : splitLow (packedClearWith 59049 67767) ⟨18,5,0,0,4⟩ 57418207196123781 43063655397092835 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,5,0,0,4⟩ : DigitCounts).directMoves = [(1,⟨17,5,0,0,4⟩),(3,⟨18,4,0,0,4⟩),(9,⟨18,5,0,0,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_7_0 : splitLow (packedClearWith 81 117649) ⟨18,3,0,6,0⟩ 29171052586308339 7292763146577084 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,3,0,6,0⟩ : DigitCounts).directMoves = [(1,⟨17,3,0,6,0⟩),(3,⟨18,2,0,6,0⟩),(7,⟨18,3,0,5,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_2_2 : packedClearWith 6561 108731 ⟨23,1,0,1,2⟩ 44943197733 33707398299 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_2_0 : splitLow (packedClearWith 59049 75803) ⟨17,9,0,1,0⟩ 205573447293669 154180085470251 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,9,0,1,0⟩ : DigitCounts).directMoves = [(1,⟨16,9,0,1,0⟩),(3,⟨17,8,0,1,0⟩),(7,⟨17,9,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_3_4_1 : packedClearWith 59049 117649 ⟨17,2,1,3,0⟩ 3063651608241 335086894651 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_4_3 : packedClearWith 59049 117649 ⟨21,0,0,3,3⟩ 297174205999377 222880654499532 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_2_3 : splitLow (splitLow (packedClearWith 59049 64239)) ⟨17,6,0,1,3⟩ 296335519568714997 222251639676536247 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,6,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,1,3⟩),(3,⟨17,5,0,1,3⟩),(7,⟨17,6,0,0,3⟩),(9,⟨17,6,0,1,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,6,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,1,3⟩),(3,⟨16,5,0,1,3⟩),(7,⟨16,6,0,0,3⟩),(9,⟨16,6,0,1,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,5,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,1,3⟩),(3,⟨17,4,0,1,3⟩),(7,⟨17,5,0,0,3⟩),(9,⟨17,5,0,1,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,6,0,0,3⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,0,3⟩),(3,⟨17,5,0,0,3⟩),(9,⟨17,6,0,0,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,6,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,1,2⟩),(3,⟨17,5,0,1,2⟩),(7,⟨17,6,0,0,2⟩),(9,⟨17,6,0,1,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_2_3_2 : splitLow (packedClearWith 59049 117649) ⟨17,4,1,2,1⟩ 19189025539461981 13192455058380111 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,4,1,2,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,1,2,1⟩),(3,⟨17,3,1,2,1⟩),(5,⟨17,4,0,2,1⟩),(7,⟨17,4,1,1,1⟩),(9,⟨17,4,1,2,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_6_1 : splitLow (packedClearWith 729 117649) ⟨19,2,0,5,1⟩ 39685143487357557 29763857615518167 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,2,0,5,1⟩ : DigitCounts).directMoves = [(1,⟨18,2,0,5,1⟩),(3,⟨19,1,0,5,1⟩),(7,⟨19,2,0,4,1⟩),(9,⟨19,2,0,5,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_5_2 : splitLow (packedClearWith 6561 117649) ⟨20,1,0,4,2⟩ 7689425130950661 5767068848212995 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,1,0,4,2⟩ : DigitCounts).directMoves = [(1,⟨19,1,0,4,2⟩),(3,⟨20,0,0,4,2⟩),(7,⟨20,1,0,3,2⟩),(9,⟨20,1,0,4,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_2_4_2 : packedClearWith 59049 117649 ⟨19,1,1,3,1⟩ 272664993133449 119290934495883 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_2_1_4 : packedClearWith 59049 88641 ⟨19,2,1,0,3⟩ 103024018696347 83707015190781 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_1_3_2 : splitLow (splitLow (splitLow (packedClearWith 59049 117649))) ⟨16,7,0,2,2⟩ 217825066634415219 54456266658603804 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,7,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,2⟩),(3,⟨16,6,0,2,2⟩),(7,⟨16,7,0,1,2⟩),(9,⟨16,7,0,2,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨15,7,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,2,2⟩),(3,⟨15,6,0,2,2⟩),(7,⟨15,7,0,1,2⟩),(9,⟨15,7,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨14,7,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨13,7,0,2,2⟩),(3,⟨14,6,0,2,2⟩),(7,⟨14,7,0,1,2⟩),(9,⟨14,7,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,6,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨14,6,0,2,2⟩),(3,⟨15,5,0,2,2⟩),(7,⟨15,6,0,1,2⟩),(9,⟨15,6,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,1,2⟩),(3,⟨15,6,0,1,2⟩),(7,⟨15,7,0,0,2⟩),(9,⟨15,7,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,2,1⟩),(3,⟨15,6,0,2,1⟩),(7,⟨15,7,0,1,1⟩),(9,⟨15,7,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,6,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,2,2⟩),(3,⟨16,5,0,2,2⟩),(7,⟨16,6,0,1,2⟩),(9,⟨16,6,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,6,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨14,6,0,2,2⟩),(3,⟨15,5,0,2,2⟩),(7,⟨15,6,0,1,2⟩),(9,⟨15,6,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,2,2⟩),(3,⟨16,4,0,2,2⟩),(7,⟨16,5,0,1,2⟩),(9,⟨16,5,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,1,2⟩),(3,⟨16,5,0,1,2⟩),(7,⟨16,6,0,0,2⟩),(9,⟨16,6,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,2,1⟩),(3,⟨16,5,0,2,1⟩),(7,⟨16,6,0,1,1⟩),(9,⟨16,6,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,7,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,1,2⟩),(3,⟨16,6,0,1,2⟩),(7,⟨16,7,0,0,2⟩),(9,⟨16,7,0,1,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,1,2⟩),(3,⟨15,6,0,1,2⟩),(7,⟨15,7,0,0,2⟩),(9,⟨15,7,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,1,2⟩),(3,⟨16,5,0,1,2⟩),(7,⟨16,6,0,0,2⟩),(9,⟨16,6,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,0,2⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,0,2⟩),(3,⟨16,6,0,0,2⟩),(9,⟨16,7,0,0,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,1,1⟩),(3,⟨16,6,0,1,1⟩),(7,⟨16,7,0,0,1⟩),(9,⟨16,7,0,1,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,7,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,1⟩),(3,⟨16,6,0,2,1⟩),(7,⟨16,7,0,1,1⟩),(9,⟨16,7,0,2,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,2,1⟩),(3,⟨15,6,0,2,1⟩),(7,⟨15,7,0,1,1⟩),(9,⟨15,7,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,2,1⟩),(3,⟨16,5,0,2,1⟩),(7,⟨16,6,0,1,1⟩),(9,⟨16,6,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,1,1⟩),(3,⟨16,6,0,1,1⟩),(7,⟨16,7,0,0,1⟩),(9,⟨16,7,0,1,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,2,0⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,0⟩),(3,⟨16,6,0,2,0⟩),(7,⟨16,7,0,1,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_1_2 : packedClearWith 59049 43071 ⟨21,4,0,0,2⟩ 618021773397 463516330047 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_2_2_3 : splitLow (packedClearWith 59049 91581) ⟨18,3,1,1,2⟩ 745087471865289 325975768941063 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,3,1,1,2⟩ : DigitCounts).directMoves = [(1,⟨17,3,1,1,2⟩),(3,⟨18,2,1,1,2⟩),(5,⟨18,3,0,1,2⟩),(7,⟨18,3,1,0,2⟩),(9,⟨18,3,1,1,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_5_1 : splitLow (splitLow (splitLow (packedClearWith 59049 117649))) ⟨17,5,0,4,1⟩ 79713151194822579 19928287798705644 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,5,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,4,1⟩),(3,⟨17,4,0,4,1⟩),(7,⟨17,5,0,3,1⟩),(9,⟨17,5,0,4,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,5,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,4,1⟩),(3,⟨16,4,0,4,1⟩),(7,⟨16,5,0,3,1⟩),(9,⟨16,5,0,4,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,5,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨14,5,0,4,1⟩),(3,⟨15,4,0,4,1⟩),(7,⟨15,5,0,3,1⟩),(9,⟨15,5,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,4,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨15,4,0,4,1⟩),(3,⟨16,3,0,4,1⟩),(7,⟨16,4,0,3,1⟩),(9,⟨16,4,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,3,1⟩),(3,⟨16,4,0,3,1⟩),(7,⟨16,5,0,2,1⟩),(9,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,4,0⟩),(3,⟨16,4,0,4,0⟩),(7,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,4,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,4,1⟩),(3,⟨17,3,0,4,1⟩),(7,⟨17,4,0,3,1⟩),(9,⟨17,4,0,4,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,4,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨15,4,0,4,1⟩),(3,⟨16,3,0,4,1⟩),(7,⟨16,4,0,3,1⟩),(9,⟨16,4,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,3,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨16,3,0,4,1⟩),(3,⟨17,2,0,4,1⟩),(7,⟨17,3,0,3,1⟩),(9,⟨17,3,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,3,1⟩),(3,⟨17,3,0,3,1⟩),(7,⟨17,4,0,2,1⟩),(9,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,4,0⟩),(3,⟨17,3,0,4,0⟩),(7,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,5,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,3,1⟩),(3,⟨17,4,0,3,1⟩),(7,⟨17,5,0,2,1⟩),(9,⟨17,5,0,3,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,3,1⟩),(3,⟨16,4,0,3,1⟩),(7,⟨16,5,0,2,1⟩),(9,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,3,1⟩),(3,⟨17,3,0,3,1⟩),(7,⟨17,4,0,2,1⟩),(9,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,5,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,2,1⟩),(3,⟨17,4,0,2,1⟩),(7,⟨17,5,0,1,1⟩),(9,⟨17,5,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,5,0,3,0⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,3,0⟩),(3,⟨17,4,0,3,0⟩),(7,⟨17,5,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,5,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,4,0⟩),(3,⟨17,4,0,4,0⟩),(7,⟨17,5,0,3,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,4,0⟩),(3,⟨16,4,0,4,0⟩),(7,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,4,0⟩),(3,⟨17,3,0,4,0⟩),(7,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,5,0,3,0⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,3,0⟩),(3,⟨17,4,0,3,0⟩),(7,⟨17,5,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_3_2_2 : splitLow (packedClearWith 59049 64827) ⟨16,4,1,1,1⟩ 8371769346801 915662272306 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,4,1,1,1⟩ : DigitCounts).directMoves = [(1,⟨15,4,1,1,1⟩),(3,⟨16,3,1,1,1⟩),(5,⟨16,4,0,1,1⟩),(7,⟨16,4,1,0,1⟩),(9,⟨16,4,1,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_3_1 : packedClearWith 729 117649 ⟨22,2,0,2,1⟩ 226165261077 169623945807 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_4_2 : splitLow (splitLow (packedClearWith 59049 117649)) ⟨18,4,0,3,2⟩ 108444075976906677 81333056982680007 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,4,0,3,2⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,3,2⟩),(3,⟨18,3,0,3,2⟩),(7,⟨18,4,0,2,2⟩),(9,⟨18,4,0,3,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,4,0,3,2⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,3,2⟩),(3,⟨17,3,0,3,2⟩),(7,⟨17,4,0,2,2⟩),(9,⟨17,4,0,3,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,3,0,3,2⟩ : DigitCounts).directMoves = [(1,⟨17,3,0,3,2⟩),(3,⟨18,2,0,3,2⟩),(7,⟨18,3,0,2,2⟩),(9,⟨18,3,0,3,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,4,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,2,2⟩),(3,⟨18,3,0,2,2⟩),(7,⟨18,4,0,1,2⟩),(9,⟨18,4,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,4,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,3,1⟩),(3,⟨18,3,0,3,1⟩),(7,⟨18,4,0,2,1⟩),(9,⟨18,4,0,3,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_4_0 : packedClearWith 81 117649 ⟨21,3,0,3,0⟩ 1130483240901 847862430675 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_3_3 : splitLow (splitLow (packedClearWith 59049 117649)) ⟨19,3,0,2,3⟩ 21012210863876421 15759158147907315 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,3,0,2,3⟩ : DigitCounts).directMoves = [(1,⟨18,3,0,2,3⟩),(3,⟨19,2,0,2,3⟩),(7,⟨19,3,0,1,3⟩),(9,⟨19,3,0,2,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,3,0,2,3⟩ : DigitCounts).directMoves = [(1,⟨17,3,0,2,3⟩),(3,⟨18,2,0,2,3⟩),(7,⟨18,3,0,1,3⟩),(9,⟨18,3,0,2,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨19,2,0,2,3⟩ : DigitCounts).directMoves = [(1,⟨18,2,0,2,3⟩),(3,⟨19,1,0,2,3⟩),(7,⟨19,2,0,1,3⟩),(9,⟨19,2,0,2,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨19,3,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨18,3,0,1,3⟩),(3,⟨19,2,0,1,3⟩),(7,⟨19,3,0,0,3⟩),(9,⟨19,3,0,1,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨19,3,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨18,3,0,2,2⟩),(3,⟨19,2,0,2,2⟩),(7,⟨19,3,0,1,2⟩),(9,⟨19,3,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_2_4 : splitLow (packedClearWith 59049 99813) ⟨20,2,0,1,4⟩ 812061626639697 609046219979772 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,2,0,1,4⟩ : DigitCounts).directMoves = [(1,⟨19,2,0,1,4⟩),(3,⟨20,1,0,1,4⟩),(7,⟨20,2,0,0,4⟩),(9,⟨20,2,0,1,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_1_1 : splitLow (packedClearWith 59049 107163) ⟨18,8,0,0,1⟩ 170852435649 128139326736 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,8,0,0,1⟩ : DigitCounts).directMoves = [(1,⟨17,8,0,0,1⟩),(3,⟨18,7,0,0,1⟩),(9,⟨18,8,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_2_1 : splitLow (packedClearWith 59049 92267) ⟨20,5,0,1,1⟩ 3089171405061 2316878553795 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,5,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨19,5,0,1,1⟩),(3,⟨20,4,0,1,1⟩),(7,⟨20,5,0,0,1⟩),(9,⟨20,5,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_3_0 : splitLow (packedClearWith 59049 117649) ⟨19,6,0,2,0⟩ 62523502209 46892626656 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,6,0,2,0⟩ : DigitCounts).directMoves = [(1,⟨18,6,0,2,0⟩),(3,⟨19,5,0,2,0⟩),(7,⟨19,6,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_2_7 : clearProfile ⟨11,8,0,1,7⟩ 1827708205638423490723848213 1370781154228817618042886159 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_1_4_5 : clearProfile ⟨9,10,0,3,5⟩ 2032509137885068424059074429 1524381853413801318044305821 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_17_1_4_1 : clearProfile ⟨6,17,0,3,1⟩ 3589987404463664917590932229 2692490553347748688193199171 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_16_2_1_3 : clearProfile ⟨7,15,1,0,2⟩ 23789110684049496552706317 16355013595284028879985592 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_2_2_7 : clearProfile ⟨12,5,1,1,6⟩ 22797823273179830805987981 15673503500311133679116736 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_17_2_2_2 : clearProfile ⟨6,16,1,1,1⟩ 17601904524618998688874203 14301547426252936434710289 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_2_3_6 : clearProfile ⟨11,6,1,2,5⟩ 120307249775509953633022077 82711234220663093122702677 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_18_2_3_1 : clearProfile ⟨5,17,1,2,0⟩ 127300009339740386869287561 55693754086136419255313307 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_2_5_5 : clearProfile ⟨12,4,1,4,4⟩ 44026475645633195956848957 30268202006372822220333657 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_2_7_4 : clearProfile ⟨13,2,1,6,3⟩ 16111502518696129171223037 11076657981603588805215837 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_2_8_3 : clearProfile ⟨12,3,1,7,2⟩ 84937154845737394898402733 58394293956444458992651878 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_2_10_2 : clearProfile ⟨13,1,1,9,1⟩ 31082778354612937837382253 21369410118796394763200298 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_22_3_1_1 : clearProfile ⟨2,20,1,0,0⟩ 3908555710766752983304689 427498280865113607548950 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_15_3_2_2 : clearProfile ⟨7,13,1,1,1⟩ 171899933629041262301517 136982759610642255896521 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_16_3_3_1 : clearProfile ⟨6,14,1,2,0⟩ 2666431045956554087565879 1374878508071348201401156 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_3_4_5 : clearProfile ⟨11,4,1,3,4⟩ 2638526281515180616614327 1360490113906265005441762 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_3_6_4 : clearProfile ⟨12,2,1,5,3⟩ 965569517134270486281207 497871782272358219488747 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_3_6_3 : clearProfile ⟨9,6,1,5,2⟩ 3483086800674635640795771 1142887856471364819636112 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_3_7_3 : clearProfile ⟨11,3,1,6,2⟩ 5086722723868394810993799 3894522085461739777167127 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_3_8_3 : clearProfile ⟨13,0,1,7,2⟩ 353350466489770376095287 182196334283787850174132 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_3_8_2 : clearProfile ⟨10,4,1,7,1⟩ 1274636703005608927534011 418240168173715429347097 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_3_9_2 : clearProfile ⟨12,1,1,8,1⟩ 1861487770158210019996359 1425201574027379546559712 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_3_10_1 : clearProfile ⟨11,2,1,9,0⟩ 466453699728161413657851 153055120223302963856482 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_4_1_7 : clearProfile ⟨12,2,2,0,5⟩ 51166210510299921355053 2198548107864449745724 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_4_1_6 : clearProfile ⟨9,6,2,0,4⟩ 155484383555879062435989 69846500425492547578666 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_4_1_3 : clearProfile ⟨9,9,2,0,1⟩ 3743510298942455076861 1330700926577200828102 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_4_2_6 : clearProfile ⟨11,3,2,1,4⟩ 38560362470246153178747 4368166061082572039779 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_13_4_2_2 : clearProfile ⟨8,10,2,1,0⟩ 3884065586307244920393 1805483612385008380963 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_4_3_6 : clearProfile ⟨13,0,2,2,4⟩ 18724290723247997435373 14847777409450560466330 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_4_3_5 : clearProfile ⟨10,4,2,2,3⟩ 56899558743738093112149 11335458968479073237185 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_4_4_5 : clearProfile ⟨12,1,2,3,3⟩ 14111176694263224170427 5126325908462811905662 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_4_5_4 : clearProfile ⟨11,2,2,4,2⟩ 20822411300672940338709 19765023226810642587133 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_4_7_3 : clearProfile ⟨12,0,2,6,1⟩ 7619967921493023891669 5328024445106450299252 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_5_1_3 : clearProfile ⟨9,6,3,0,1⟩ 46942560444183688053 26909456035874828991 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_14_5_1_2 : clearProfile ⟨6,10,3,0,0⟩ 492760687680048114243 329629952207844685797 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_5_2_6 : clearProfile ⟨11,0,3,1,4⟩ 3367969815388985572437 2667405781523893846920 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_5_2_2 : clearProfile ⟨8,7,3,1,0⟩ 243711891822511358757 59737973483838233445 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_6_3_4 : clearProfile ⟨8,3,4,0,2⟩ 266451743797836962211 101285489524714880410 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_6_4_4 : clearProfile ⟨10,0,4,1,2⟩ 389127867766114062159 339061855482729757774 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_6_5_3 : clearProfile ⟨9,1,4,2,1⟩ 97508098896297294051 20306252040659568316 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_1_1_7 : clearProfile ⟨9,11,0,0,7⟩ 3763939149468383122922415507 940984787367095780730603876 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_3_6 : clearProfile ⟨10,9,0,2,6⟩ 1377414707799662837698021587 344353676949915709424505396 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_4_6 : clearProfile ⟨12,6,0,3,6⟩ 668850388925141716388958933 501637791693856287291719199 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_6_4 : clearProfile ⟨10,8,0,5,4⟩ 743797354071338101839024189 557848015553503576379268141 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_15_1_6_0 : clearProfile ⟨7,15,0,5,0⟩ 1313757012363551206696513989 985317759272663405022385491 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_14_2_3_2 : clearProfile ⟨8,13,1,2,1⟩ 8705632487791928246158797 5985122335356950669234172 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_2_4_6 : clearProfile ⟨13,3,1,3,5⟩ 8342870550054073123788621 5735723503162175272604676 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_15_2_4_1 : clearProfile ⟨7,14,1,3,0⟩ 6441422460541108954730523 5233655749189651025718549 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_3_1_7 : clearProfile ⟨11,5,1,0,6⟩ 91146017946549795221097 89721861416134954670767 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_14_3_1_3 : clearProfile ⟨8,12,1,0,2⟩ 99486176451462848378583 1554471507054107005915 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_13_3_4_1 : clearProfile ⟨8,11,1,3,0⟩ 62906834422089326441997 50128883680102432008466 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_4_3_2 : clearProfile ⟨10,7,2,2,0⟩ 1369938763566656704701 144485728969920824323 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_5_3_2 : clearProfile ⟨10,4,3,2,0⟩ 17178644661863288373 4479197387419431636 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_18_1_1_3 : clearProfile ⟨6,18,0,0,3⟩ 379129903944375039380554833 284347427958281279535416124 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_1_5_5 : clearProfile ⟨11,7,0,4,5⟩ 504065342695776630591822867 126016335673944157647955716 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_2_9_3 : clearProfile ⟨14,0,1,8,2⟩ 5896009380793995753712317 4053506449295872080677217 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_3_2_7 : clearProfile ⟨13,2,1,1,6⟩ 94779208688548955944023 1480925135758577436625 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_1_1_8 : clearProfile ⟨12,7,0,0,8⟩ 346124322386789125299315237 259593241790091843974486427 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_8_3 : clearProfile ⟨11,6,0,7,3⟩ 272192874123652306434308349 204144655592739229825731261 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_2_5_1 : clearProfile ⟨9,11,1,4,0⟩ 3185828929002959871822477 2190257388689534911877952 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_2_6_5 : clearProfile ⟨14,1,1,5,4⟩ 3053076084541964574030861 2098989808122600644646216 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_3_3_6 : clearProfile ⟨12,3,1,2,5⟩ 33354913746329226996777 32833743219042832824952 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_3_3_2 : clearProfile ⟨9,10,1,2,1⟩ 36406997357104450382103 568859333704757037220 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_3_4_6 : clearProfile ⟨14,0,1,3,5⟩ 34684481033562878101143 541945016149419970330 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_4_2_3 : clearProfile ⟨11,6,2,1,1⟩ 263485676148881448717 241871616777293517376 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_6_5 : clearProfile ⟨13,4,0,5,5⟩ 244766008811044850030466453 183574506608283637522849839 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_5_2_3 : clearProfile ⟨11,3,3,1,1⟩ 3301733740915499589 87057432621795399 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_3_1_8 : clearProfile ⟨14,1,1,0,7⟩ 17937959958979661949831 13733750593593803680339 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_7_4 : clearProfile ⟨12,5,0,6,4⟩ 184462869655930451158507347 46115717413982612789626836 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_13_2_2_3 : clearProfile ⟨9,12,1,1,2⟩ 1676835201626685520941213 1152824201118346295647083 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_15_1_2_3 : clearProfile ⟨8,15,0,1,3⟩ 133721931388523437800551781 100291448541392578350413835 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_16_1_3_2 : clearProfile ⟨7,16,0,2,2⟩ 138742706808481095801358353 104057030106360821851018764 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_3_7 : clearProfile ⟨13,5,0,2,7⟩ 126664303924810347484172517 94998227943607760613129387 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_9_3 : clearProfile ⟨13,3,0,8,3⟩ 67504244786448561687483027 16876061196612140421870756 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_3_5_5 : clearProfile ⟨13,1,1,4,4⟩ 12206241107291033991657 12015518589989611585537 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_3_5_1 : clearProfile ⟨10,8,1,4,0⟩ 13323152058284984814423 208174250910702887725 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_5_4_2 : clearProfile ⟨12,1,3,3,0⟩ 1208270494122559749 862544659378507008 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_10_2 : clearProfile ⟨12,4,0,9,2⟩ 99609067332859196425662909 74706800499644397319247181 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_4_4_2 : clearProfile ⟨12,4,2,3,0⟩ 96422665513407157197 64407327354658687033 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_8_4 : clearProfile ⟨14,2,0,7,4⟩ 89572197402121427362162773 67179148051591070521622079 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_13_1_4_2 : clearProfile ⟨9,13,0,3,2⟩ 48935582573364544148624421 36701686930023408111468315 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_5_6 : clearProfile ⟨14,3,0,4,6⟩ 46352841597846310670552997 34764631198384733002914747 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_14_1_5_1 : clearProfile ⟨8,14,0,4,1⟩ 50772936907051228626590673 38079702680288421469943004 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_10_3 : clearProfile ⟨15,0,0,9,3⟩ 32778973626351706614319893 24584230219763779960739919 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_4_1_4 : clearProfile ⟨12,5,2,0,2⟩ 50574480014333296413 24299457194386701010 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_13_0 : clearProfile ⟨15,0,0,12,0⟩ 6355324188587529664924373 4766493141440647248693279 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_2_4_2 : clearProfile ⟨10,10,1,3,1⟩ 613638365966418523971933 421876376601912735230703 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_14_1_1_4 : clearProfile ⟨9,14,0,0,4⟩ 25719261652329374569153077 19289446239247030926864807 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_12_1 : clearProfile ⟨13,2,0,11,1⟩ 36451969313548991101663869 27338976985161743326247901 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_2_1_4 : clearProfile ⟨10,11,1,0,3⟩ 322287553654140125585709 221572693137221336340174 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_14_0 : clearProfile ⟨14,0,0,13,0⟩ 13339609559797458868327229 10004707169848094151245421 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_2_8 : clearProfile ⟨14,4,0,1,8⟩ 23965445463867658248036021 17974084097900743686027015 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_1_7_0 : clearProfile ⟨9,12,0,6,0⟩ 18580372125259868912123793 13935279093944901684092844 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_11_2 : clearProfile ⟨14,1,0,10,2⟩ 24703199471462124159677907 6175799867865531039919476 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_2_2_8 : clearProfile ⟨15,1,1,1,7⟩ 298752714839570663412909 205392491452204831096374 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_2_6_1 : clearProfile ⟨11,8,1,5,0⟩ 224561151758172668199453 154385791833743709387123 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_1_0 : clearProfile ⟨27,0,0,0,0⟩ 4949 3711 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_1_6_1 : clearProfile ⟨10,11,0,5,1⟩ 17907991732761510516818661 13430993799571132887613995 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_8_0 : clearProfile ⟨11,9,0,7,0⟩ 6553435169998534789038501 4915076377498901091778875 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_2_1_9 : clearProfile ⟨16,0,1,0,8⟩ 56461549243578050343933 38817315104959909611453 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_7_5 : clearProfile ⟨15,1,0,6,5⟩ 16962836865787073909464677 12722127649340305432098507 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_4_3_3 : clearProfile ⟨13,3,2,2,1⟩ 18507746763361415133 4265457261868451143 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_6_3_2 : clearProfile ⟨11,2,4,0,0⟩ 410216697993249 115273295749567 99999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_21_1_1_0 : clearProfile ⟨6,21,0,0,0⟩ 1442251695742464406733829 1081688771806848305050371 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_5_1_4 : clearProfile ⟨12,2,3,0,2⟩ 126668799823119057 18678699973916970 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_2_1_8 : clearProfile ⟨13,4,1,0,7⟩ 123315200751214428828543 7707200046950901801783 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_6_6 : clearProfile ⟨16,0,0,5,6⟩ 3209443617681117689218101 2407082713260838266913575 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_4_5_2 : clearProfile ⟨14,1,2,4,0⟩ 6772915710841450653 6640632200864078569 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_1_3_3 : clearProfile ⟨10,12,0,2,3⟩ 9411971837714194229619957 7058978878285645672214967 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_5_3_3 : clearProfile ⟨13,0,3,2,1⟩ 46354486873237137 27115564098700239 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_4_7 : clearProfile ⟨15,2,0,3,7⟩ 8770162255562604397734261 6577621691671953298300695 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_2_3_3 : clearProfile ⟨11,9,1,2,2⟩ 117941230959242560818669 81084596284479260562834 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_3_1_4 : clearProfile ⟨11,8,1,0,3⟩ 448632864902730372669 245346097993680672553 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_1_5_2 : clearProfile ⟨11,10,0,4,2⟩ 3444314034804417062234037 2583235526103312796675527 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_12_0 : clearProfile ⟨16,0,0,11,0⟩ 120504594538376274658229 90378445903782205993671 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_2_5_2 : clearProfile ⟨12,7,1,4,1⟩ 43160630320551956794029 29672933345379470295894 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_2_3_7 : clearProfile ⟨14,2,1,2,6⟩ 45127236245033660054463 2820452265314603753403 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_2_9 : clearProfile ⟨17,0,0,1,9⟩ 313167803613494458993749 234875852710120844245311 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_1_2_4 : clearProfile ⟨11,11,0,1,4⟩ 1806571000591999681168773 1354928250443999760876579 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_9_0 : clearProfile ⟨13,6,0,8,0⟩ 461261265222838652095797 345945948917128989071847 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_1_9 : clearProfile ⟨15,3,0,0,9⟩ 906098648998053846609729 679573986748540384957296 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_2_5_6 : clearProfile ⟨15,0,1,4,5⟩ 16514326203981987165183 1032145387748874197823 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_2_7_1 : clearProfile ⟨13,5,1,6,0⟩ 15794646151447225767789 10858819229119967715354 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_7_1 : clearProfile ⟨12,8,0,6,1⟩ 1260447797220759848563317 945335847915569886422487 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_3_3_3 : clearProfile ⟨12,6,1,2,2⟩ 164177337087556108029 89784481219757246578 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_4_3 : clearProfile ⟨12,9,0,3,3⟩ 661115222134033109965893 495836416600524832474419 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_2_1_5 : clearProfile ⟨13,7,1,0,4⟩ 4331881269306691631181 2978168372648350496436 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_18_1_2_0 : clearProfile ⟨8,18,0,1,0⟩ 105590525268991802629653 79192893951743851972239 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_3_8 : clearProfile ⟨16,1,0,2,8⟩ 331587083713508197791489 248690312785131148343616 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_3_2_4 : clearProfile ⟨13,5,1,1,3⟩ 94419820158417179559 25080264729579563320 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_10_1_1_5 : clearProfile ⟨12,10,0,0,5⟩ 49445225421984529433667 12361306355496132358416 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_3_5_2 : clearProfile ⟨13,4,1,4,1⟩ 60080747804789241789 32856658955744116603 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_17_1_1_1 : clearProfile ⟨9,17,0,0,1⟩ 20982779730614586118437 15737084797960939588827 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_3_7_1 : clearProfile ⟨14,2,1,6,0⟩ 21986568431534669949 12023904610995522628 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_2_0 : clearProfile ⟨26,0,0,1,0⟩ 357749 268311 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_11_0 : clearProfile ⟨17,0,0,10,0⟩ 324515147032388008067 81128786758097002016 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_1_6_2 : clearProfile ⟨13,7,0,5,2⟩ 241935322106967458775813 181451491580225594081859 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_2_2_4 : clearProfile ⟨12,8,1,1,3⟩ 4524736198481635835097 1979572086835715677854 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_4_2_4 : clearProfile ⟨14,2,2,1,2⟩ 506550647866888107 405636260987156491 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_4_4_3 : clearProfile ⟨15,0,2,3,1⟩ 185372367859838187 9413440555382407 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_10_0 : clearProfile ⟨15,3,0,9,0⟩ 32399889106944245842053 24299916830208184381539 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_11_3_2_3 : clearProfile ⟨10,9,1,1,2⟩ 40041913260899432169 39416258366197878541 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_3_1_5 : clearProfile ⟨14,4,1,0,4⟩ 18068799861494301591 282324997835848462 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_3_4_3 : clearProfile ⟨14,3,1,3,2⟩ 34552962688669356519 9178130714177797825 99999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_4_1_5 : clearProfile ⟨15,1,2,0,3⟩ 135636502465463769 3708810614290024 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_13_3_1_1 : clearProfile ⟨11,11,1,0,0⟩ 373280622487598637 110817684801005845 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_10_0 : clearProfile ⟨18,0,0,9,0⟩ 42529277936627196533 31896958452470397399 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_15_1_3_0 : clearProfile ⟨10,15,0,2,0⟩ 7678654798537665183717 5758991098903248887787 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_3_6_1 : clearProfile ⟨12,5,1,5,0⟩ 5362398255800861289 5278610783053972831 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_5_1_2 : clearProfile ⟨15,1,3,0,0⟩ 7536490772517 3731446114908 9999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_8_1 : clearProfile ⟨14,5,0,7,1⟩ 88536306718309536430533 66402230038732152322899 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_3_6_2 : clearProfile ⟨15,1,1,5,1⟩ 12644667492073635879 3358739802582059530 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_3_4_2 : clearProfile ⟨11,7,1,3,1⟩ 14653350669016847529 14424392064813459286 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_2_4_3 : clearProfile ⟨13,6,1,3,2⟩ 1655828625598903770777 724425023699520399714 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_2_3_4 : clearProfile ⟨14,5,1,2,3⟩ 1585253304009353239821 1089861646506430352376 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_1_6 : clearProfile ⟨15,6,0,0,6⟩ 4626066754488809908341 3469550065866607431255 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_3_1_6 : clearProfile ⟨17,0,1,0,5⟩ 48201401702602827 27866435359317259 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_3_5_3 : clearProfile ⟨16,0,1,4,2⟩ 2419767013388597271 37808859584196832 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_2_8_1 : clearProfile ⟨15,2,1,7,0⟩ 221747958844093747737 97014731994291014634 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_2_6_2 : clearProfile ⟨14,4,1,5,1⟩ 605951002905497325657 265103563771155079974 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_15_2_1_1 : bitClearProfile ⟨10,14,1,0,0⟩ 10623364742687604453 1991880889253925834 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_3_3_4 : bitClearProfile ⟨15,2,1,2,3⟩ 6612282954953180631 103316921171143447 99999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_2_5_3 : bitClearProfile ⟨15,3,1,4,2⟩ 580123941918374810061 398835210068882681916 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_4_1_2 : bitClearProfile ⟨15,4,2,0,0⟩ 598154377207149 175240540197406 999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_3_4 : bitClearProfile ⟨13,8,0,2,4⟩ 18094495692453110070147 4523623923113277517536 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_2_7_2 : bitClearProfile ⟨16,1,1,6,1⟩ 212296537806129845901 145953869741714269056 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_2_2_5 : bitClearProfile ⟨15,4,1,1,4⟩ 303033244801621628637 208335355801114869687 9999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_2_6_3 : bitClearProfile ⟨17,0,1,5,2⟩ 40582100380320098397 27900194011470067647 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_3_0 : bitClearProfile ⟨25,0,0,2,0⟩ 23176853 17382639 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_1_4_0 : bitClearProfile ⟨12,12,0,3,0⟩ 555199175348305000821 416399381511228750615 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_1_2_5 : bitClearProfile ⟨14,7,0,1,5⟩ 4845071504568831292449 3633803628426623469336 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_12_2_2_1 : bitClearProfile ⟨12,11,1,1,0⟩ 19169585360842114989 13179089935578954054 9999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_1_0 : bitClearProfile ⟨24,2,0,0,0⟩ 35721 13395 99999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_4_1_3 : bitClearProfile ⟨18,0,2,0,1⟩ 8295834930957 7615317221776 999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_14_1_2_1 : bitClearProfile ⟨11,14,0,1,1⟩ 1517143602440745152181 1137857701830558864135 999999999999999999999999999 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_5_3 : bitClearProfile ⟨14,6,0,4,3⟩ 6621686352321279877827 1655421588080319969456 999999999999999999999999999 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
abbrev valid_table_29 : table29.valid :=
⟨
⟨
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_22_3_1_1),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_18_2_3_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_14_5_1_2)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_16_3_3_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_17_2_2_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_17_1_4_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_18_1_1_3)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_21_1_1_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_15_3_2_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_15_2_4_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_15_1_6_0)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_16_2_1_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_16_1_3_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_6_3_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_11_5_2_2)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_13_4_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_13_3_4_1)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_14_3_1_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_14_2_3_2)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_14_1_5_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_15_1_2_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_18_1_2_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_6_5_3)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_3_6_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_4_1_6)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_5_1_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_12_4_1_3)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_1_4_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_12_3_3_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_11_1_1_7),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_12_2_5_1)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_12_1_7_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_13_2_2_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_13_1_4_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_14_1_1_4)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_17_1_1_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_6_4_4)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_3_8_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_4_3_5)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_5_3_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_4_3_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_1_6_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_3_5_1)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_1_3_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_11_3_2_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_11_2_4_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_11_1_6_1)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_12_2_1_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_12_1_3_3)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_15_2_1_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_15_1_3_0)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_5_2_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_3_10_1)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_4_5_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_6_3_2)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_3_7_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_4_2_6)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_5_2_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_3_4_5)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_3_1_7),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_1_8_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_2_3_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_4_2_3)⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_1_5_5),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_3_4_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_1_2_7)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_3_1_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_2_6_1)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_1_8_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_2_3_3)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_1_5_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_11_1_2_4)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_13_3_1_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_14_1_2_1)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_4_7_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_3_9_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_4_4_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_5_4_2)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_3_6_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_4_1_7)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_5_1_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_3_3_6)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_2_8_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_1_10_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_2_5_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_4_4_2)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_1_7_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_2_2_7)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_3_6_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_4_1_4)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_1_4_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_3_3_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_1_1_8),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_2_5_2)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_1_7_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_2_2_4)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_9_1_4_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_10_1_1_5)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_12_2_2_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_12_1_4_0)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_13_1_1_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_3_8_3)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_4_3_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_5_3_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_3_5_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_2_10_2)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_1_12_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_3_2_7)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_2_7_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_1_9_3)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_2_4_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_4_3_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_1_6_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_2_1_8)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_3_5_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_1_3_7)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_3_2_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_2_7_1)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_1_9_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_2_4_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_7_1_6_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_8_2_1_5)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_8_1_3_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_10_3_2_1)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_11_2_1_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_11_1_3_1)⟩⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_14_0),
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_3_4_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_1_2_9_3)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_1_1_11_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_3_1_8)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_2_6_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_4_5_2)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_1_8_4),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_2_3_7)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_3_7_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_4_2_4)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_1_5_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_3_4_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_1_2_8),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_3_1_5)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_2_6_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_1_8_1)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_2_3_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_6_1_5_3)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_7_1_2_5),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_9_3_1_2)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_9_2_3_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_9_1_5_0)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_10_1_2_2),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_10_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_13_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_1_2_5_6)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_4_4_3),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_1_1_7_5)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_2_2_8),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_3_6_2)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_4_4_1_5),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_5_5_1_2)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_1_4_7),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_4_3_3_4)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_2_8_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_1_1_9)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_3_1_10_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_4_2_5_3)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_4_1_7_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_5_2_2_5)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_7_4_1_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_5_1_4_4)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_7_3_3_1),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_6_1_1_6)⟩,
⟨
(family_valid_of_check (packedClearWith 59049 58359) (@packedClearWith_sound 59049 58359) _ family_29_8_2_2_2),
(family_valid_of_check (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649)) _ family_29_8_1_4_1)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 78057)) (splitLow_sound (packedClearWith 59049 78057) (@packedClearWith_sound 59049 78057)) _ family_29_9_1_1_3),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_12_1_1_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_6_6),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_12_0)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_1_2_1_9),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_3_5_3)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_1_1_3_8),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_3_3_2_5)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_2_2_7_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_2_1_9_1)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_3_2_4_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_3_1_6_3)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_4_2_1_6),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_4_1_3_5)⟩,
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 64827)) (splitLow_sound (packedClearWith 59049 64827) (@packedClearWith_sound 59049 64827)) _ family_29_6_3_2_2),
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_29_6_2_4_1)⟩⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_6_1_6_0),
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 61887)) (splitLow_sound (packedClearWith 59049 61887) (@packedClearWith_sound 59049 61887)) _ family_29_7_2_1_3),
(family_valid_of_check (splitLow (splitLow (splitLow (packedClearWith 59049 117649)))) (splitLow_sound (splitLow (splitLow (packedClearWith 59049 117649))) (splitLow_sound (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649)))) _ family_29_7_1_3_2)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_2_9),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_11_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_2_3_1_6),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_1_2_6_3)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_1_1_8_2),
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_29_2_2_3_5)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_4_4_2_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_2_1_5_4)⟩⟩,
⟨
⟨
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_29_4_3_4_1),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_3_1_2_6)⟩,
⟨
(family_valid_of_check (packedClearWith 59049 63063) (@packedClearWith_sound 59049 63063) _ family_29_5_3_1_3),
(family_valid_of_check (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649)) _ family_29_5_2_3_2)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (splitLow (splitLow (splitLow (packedClearWith 59049 117649)))) (splitLow_sound (splitLow (splitLow (packedClearWith 59049 117649))) (splitLow_sound (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649)))) _ family_29_5_1_5_1),
(family_valid_of_check (splitLow (splitLow (packedClearWith 59049 64239))) (splitLow_sound (splitLow (packedClearWith 59049 64239)) (splitLow_sound (packedClearWith 59049 64239) (@packedClearWith_sound 59049 64239))) _ family_29_6_1_2_3)⟩,
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 75803)) (splitLow_sound (packedClearWith 59049 75803) (@packedClearWith_sound 59049 75803)) _ family_29_9_1_2_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_7_3)⟩⟩,
⟨
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_10_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_1_2_2_6)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_3_4_1_3),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_1_1_4_5)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_29_3_3_3_2),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_2_1_1_7)⟩,
⟨
(family_valid_of_check (packedClearWith 6561 117649) (@packedClearWith_sound 6561 117649) _ family_29_3_2_5_1),
(family_valid_of_check (splitLow (packedClearWith 81 117649)) (splitLow_sound (packedClearWith 81 117649) (@packedClearWith_sound 81 117649)) _ family_29_3_1_7_0)⟩⟩,
⟨
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 91581)) (splitLow_sound (packedClearWith 59049 91581) (@packedClearWith_sound 59049 91581)) _ family_29_4_2_2_3),
(family_valid_of_check (splitLow (splitLow (packedClearWith 59049 117649))) (splitLow_sound (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649))) _ family_29_4_1_4_2)⟩,
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 67767)) (splitLow_sound (packedClearWith 59049 67767) (@packedClearWith_sound 59049 67767)) _ family_29_5_1_1_4),
(family_valid_of_check (splitLow (packedClearWith 59049 107163)) (splitLow_sound (packedClearWith 59049 107163) (@packedClearWith_sound 59049 107163)) _ family_29_8_1_1_1)⟩⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_3_6),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_9_0)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_2_3_2_3),
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_29_2_2_4_2)⟩⟩,
⟨
⟨
(family_valid_of_check (splitLow (packedClearWith 729 117649)) (splitLow_sound (packedClearWith 729 117649) (@packedClearWith_sound 729 117649)) _ family_29_2_1_6_1),
(family_valid_of_check (packedClearWith 59049 88641) (@packedClearWith_sound 59049 88641) _ family_29_3_2_1_4)⟩,
⟨
(family_valid_of_check (splitLow (splitLow (packedClearWith 59049 117649))) (splitLow_sound (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649))) _ family_29_3_1_3_3),
(family_valid_of_check (packedClearWith 59049 111573) (@packedClearWith_sound 59049 111573) _ family_29_6_2_1_1)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 117649)) (splitLow_sound (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649)) _ family_29_6_1_3_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_8_0)⟩,
⟨
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_29_1_2_3_3),
(family_valid_of_check (splitLow (packedClearWith 6561 117649)) (splitLow_sound (packedClearWith 6561 117649) (@packedClearWith_sound 6561 117649)) _ family_29_1_1_5_2)⟩⟩,
⟨
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 99813)) (splitLow_sound (packedClearWith 59049 99813) (@packedClearWith_sound 59049 99813)) _ family_29_2_1_2_4),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_4_3_1_1)⟩,
⟨
(family_valid_of_check (splitLow (packedClearWith 59049 92267)) (splitLow_sound (packedClearWith 59049 92267) (@packedClearWith_sound 59049 92267)) _ family_29_5_1_2_1),
(family_valid_of_check (packedClearWith 59049 117649) (@packedClearWith_sound 59049 117649) _ family_29_0_1_4_3)⟩⟩⟩⟩,
⟨
⟨
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_7_0),
(family_valid_of_check (packedClearWith 59049 74823) (@packedClearWith_sound 59049 74823) _ family_29_1_1_1_5)⟩,
⟨
(family_valid_of_check (packedClearWith 6561 95011) (@packedClearWith_sound 6561 95011) _ family_29_3_2_2_1),
(family_valid_of_check (packedClearWith 81 117649) (@packedClearWith_sound 81 117649) _ family_29_3_1_4_0)⟩⟩,
⟨
⟨
(family_valid_of_check (packedClearWith 59049 43071) (@packedClearWith_sound 59049 43071) _ family_29_4_1_1_2),
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_29_0_1_6_0)⟩,
⟨
(family_valid_of_check (packedClearWith 59049 56889) (@packedClearWith_sound 59049 56889) _ family_29_2_2_1_2),
(family_valid_of_check (packedClearWith 729 117649) (@packedClearWith_sound 729 117649) _ family_29_2_1_3_1)⟩⟩⟩,
⟨
⟨
⟨
(family_valid_of_check (splitLow (bitClearProfile)) (splitLow_sound (bitClearProfile) @bitClearProfile_sound) _ family_29_0_1_5_0),
(family_valid_of_check (packedClearWith 6561 108731) (@packedClearWith_sound 6561 108731) _ family_29_1_1_2_2)⟩,
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_1_3),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_4_0)⟩⟩,
⟨
⟨
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_3_1_1_0),
(family_valid_of_check (bitClearProfile) @bitClearProfile_sound _ family_29_0_1_3_0)⟩,
⟨
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_2_0),
(family_valid_of_check (clearProfile) @clearProfile_sound _ family_29_0_1_1_0)⟩⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def lengthTest : ℕ → PrefixTest
  | 23 => tableTest table23
  | 25 => tableTest table25
  | 27 => tableTest table27
  | 29 => tableTest table29
  | _ => clearProfile

theorem lengthTest_sound (L : ℕ) : SoundPrefixTest (lengthTest L) := by
  unfold lengthTest
  split
  · exact tableTest_sound _ valid_table_23
  · exact tableTest_sound _ valid_table_25
  · exact tableTest_sound _ valid_table_27
  · exact tableTest_sound _ valid_table_29
  · exact @clearProfile_sound

abbrev all_lengths_checked (L : ℕ) (hL : L ≤ 31) : testLength (lengthTest L) L = true := by
  interval_cases L
  · exact even_length_clear _ (by decide)
  · exact checked_length_1
  · exact even_length_clear _ (by decide)
  · exact checked_length_3
  · exact even_length_clear _ (by decide)
  · exact checked_length_5
  · exact even_length_clear _ (by decide)
  · exact checked_length_7
  · exact even_length_clear _ (by decide)
  · exact checked_length_9
  · exact even_length_clear _ (by decide)
  · exact checked_length_11
  · exact even_length_clear _ (by decide)
  · exact checked_length_13
  · exact even_length_clear _ (by decide)
  · exact checked_length_15
  · exact even_length_clear _ (by decide)
  · exact checked_length_17
  · exact even_length_clear _ (by decide)
  · exact checked_length_19
  · exact even_length_clear _ (by decide)
  · exact checked_length_21
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_23
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_25
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_27
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_29
  · exact even_length_clear _ (by decide)
  · exact checked_length_31

end Insolite98034

theorem OMA.solution : type_of% @OMA.S_oeis_a098034.main :=
  Insolite98034.minimum_of_profile_checks_by_length _ Insolite98034.lengthTest_sound
    Insolite98034.witness_mem Insolite98034.all_lengths_checked
