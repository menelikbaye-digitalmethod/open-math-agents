import OMAReductions.R_oeis_a164734_R1

-- Proof of oeis-a164734.R1.H1: lower bound on n-digit Kaprekar 2-cycles (OEIS A164734).
-- Credit: @GusEllerm

/-!
Lower bound for OEIS A164734 (`OMA.R_oeis_a164734_R1.H1`): for every `n : ℕ`, the `n`-th
coefficient of Kimura's generating function
`x^5 + x^13 / (1 - x^2) + x^16 / ((1 - x^7)(1 - x^9)(1 - x^14))`
is at most `a n`, the number of `n`-digit 2-cycles of the unpadded base-10 Kaprekar map `kap`.

We exhibit the three explicit families of Mayne, Shapiro, and Van Cott:
1. Family 1 (`n = 5`): `{53955, 59994}`.
2. Family 2 (`n = 2 * x + 9`, `x ≥ 2`): explicit `(2x+9)`-digit 2-cycle `{fam2 x, fam2Hi x}`.
3. Family 3 (`n = 16 + 7a + 9b + 14c`, `a, b, c ≥ 0`): explicit `n`-digit 2-cycle
   `{fam3 a b c, fam3Hi a b c}` via a unified 3-parameter digit-run template.

We then verify injectivity of Family 3 and pairwise disjointness across the three families using
base-10 digit counts (`count 0`, `count 1`, `count 6`, `count 9`), equate the `n`-th coefficient
of Kimura's series to the combined family count, and conclude by `Finset.card_le_card`.
-/

namespace A164734H1

/-! ## Shared Digit-Run and Sorting Helpers -/

section DigitHelpers

open OMA.S_oeis_a164734

private lemma nine_mul_ofDigits_replicate (k d : ℕ) :
    (9 : ℤ) * ((Nat.ofDigits 10 (List.replicate k d) : ℕ) : ℤ) = (d : ℤ) * ((10 : ℤ) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [pow_succ]
    linear_combination 10 * ih

private lemma nine_mul_ofDigits_append (l1 l2 : List ℕ) :
    (9 : ℤ) * ((Nat.ofDigits 10 (l1 ++ l2) : ℕ) : ℤ) =
      9 * ((Nat.ofDigits 10 l1 : ℕ) : ℤ) +
        (10 : ℤ) ^ l1.length * (9 * ((Nat.ofDigits 10 l2 : ℕ) : ℤ)) := by
  rw [Nat.ofDigits_append]
  push_cast
  ring

private lemma nine_mul_ofDigits_cons (d : ℕ) (l : List ℕ) :
    (9 : ℤ) * ((Nat.ofDigits 10 (d :: l) : ℕ) : ℤ) =
      9 * (d : ℤ) + 10 * (9 * ((Nat.ofDigits 10 l : ℕ) : ℤ)) := by
  rw [Nat.ofDigits_cons]
  push_cast
  ring

private lemma nine_mul_ofDigits_nil :
    (9 : ℤ) * ((Nat.ofDigits 10 [] : ℕ) : ℤ) = 0 := by
  simp

private lemma nine_mul_ofDigits_singleton (d : ℕ) :
    (9 : ℤ) * ((Nat.ofDigits 10 [d] : ℕ) : ℤ) = 9 * (d : ℤ) := by
  simp

private lemma nat_sub_eq_of_nine_mul {x y z : ℕ}
    (h : (9 : ℤ) * (x : ℤ) - 9 * (y : ℤ) = 9 * (z : ℤ)) : x - y = z := by
  omega

private lemma insertionSort_le_eq {l s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hp : l.Perm s) :
    l.insertionSort (· ≤ ·) = s :=
  List.Perm.eq_of_sortedLE List.sortedLE_insertionSort (List.sortedLE_iff_pairwise.mpr hs)
    ((List.perm_insertionSort (· ≤ ·) l).trans hp)

private lemma insertionSort_ge_eq {l s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hp : l.Perm s) :
    l.insertionSort (· ≥ ·) = s.reverse := by
  have h : s = (l.insertionSort (· ≥ ·)).reverse :=
    List.Perm.eq_reverse_of_sortedLE_of_sortedGE
      (hp.symm.trans (List.perm_insertionSort (· ≥ ·) l).symm)
      (List.sortedLE_iff_pairwise.mpr hs)
      List.sortedGE_insertionSort
  rw [h, List.reverse_reverse]

private lemma digits_ofDigits_ten {l : List ℕ}
    (hlt : ∀ d ∈ l, d < 10)
    (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    Nat.digits 10 (Nat.ofDigits 10 l) = l :=
  Nat.digits_ofDigits 10 (by decide) l hlt hlast

private lemma kap_ofDigits_eq {l s : List ℕ}
    (hlt : ∀ d ∈ l, d < 10)
    (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0)
    (hs : s.Pairwise (· ≤ ·))
    (hp : l.Perm s) :
    kap (Nat.ofDigits 10 l) = Nat.ofDigits 10 s - Nat.ofDigits 10 s.reverse := by
  unfold kap
  rw [digits_ofDigits_ten hlt hlast, insertionSort_le_eq hs hp, insertionSort_ge_eq hs hp]

private lemma mem_Ico_of_digits_length {x n : ℕ} {l : List ℕ}
    (hd : Nat.digits 10 x = l) (hlen : l.length = n) (hn : 1 ≤ n) :
    x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) := by
  rw [Finset.mem_Ico]
  refine ⟨(Nat.lt_digits_length_iff (b := 10) (by decide) x).mp ?_,
    (Nat.digits_length_le_iff (b := 10) (by decide) x).mp ?_⟩
  · rw [hd, hlen]; omega
  · rw [hd, hlen]

end DigitHelpers

/-! ## Section 1: Family 1 (`n = 5`) and Family 2 (`n = 2 * x + 9`, `x ≥ 2`) -/

section Families12

open OMA.S_oeis_a164734

private lemma getLast_append_singleton_ne_zero (l : List ℕ) {d : ℕ} (hd : d ≠ 0) :
    ∀ h : l ++ [d] ≠ [], (l ++ [d]).getLast h ≠ 0 := by
  intro h
  rw [List.getLast_append_singleton]
  exact hd

private lemma count_eq_zero_of_not_mem {a : ℕ} : ∀ {l : List ℕ}, a ∉ l → l.count a = 0
  | [], _ => rfl
  | b :: t, h => by
    have hne : b ≠ a := by intro hab; exact h (by simp [hab])
    have hnot : a ∉ t := by intro hat; exact h (by simp [hat])
    rw [List.count_cons_of_ne hne]
    exact count_eq_zero_of_not_mem hnot

private lemma perm_of_count_ten {l₁ l₂ : List ℕ}
    (h₁ : ∀ d ∈ l₁, d < 10) (h₂ : ∀ d ∈ l₂, d < 10)
    (h0 : l₁.count 0 = l₂.count 0) (h1 : l₁.count 1 = l₂.count 1)
    (h2 : l₁.count 2 = l₂.count 2) (h3 : l₁.count 3 = l₂.count 3)
    (h4 : l₁.count 4 = l₂.count 4) (h5 : l₁.count 5 = l₂.count 5)
    (h6 : l₁.count 6 = l₂.count 6) (h7 : l₁.count 7 = l₂.count 7)
    (h8 : l₁.count 8 = l₂.count 8) (h9 : l₁.count 9 = l₂.count 9) :
    List.Perm l₁ l₂ := by
  rw [List.perm_iff_count]
  intro d
  by_cases hd : d < 10
  · interval_cases d <;> assumption
  · rw [count_eq_zero_of_not_mem (fun h => hd (h₁ d h)),
        count_eq_zero_of_not_mem (fun h => hd (h₂ d h))]

private lemma pairwise_le_replicate_append {k d : ℕ} {l : List ℕ}
    (hl : l.Pairwise (· ≤ ·)) (hle : ∀ x ∈ l, d ≤ x) :
    (List.replicate k d ++ l).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hl, ?_⟩
  intro a ha b hb
  rw [(List.mem_replicate.mp ha).2]
  exact hle b hb

private def sortedAsc10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : List ℕ :=
  List.replicate c0 0 ++ (List.replicate c1 1 ++ (List.replicate c2 2 ++
  (List.replicate c3 3 ++ (List.replicate c4 4 ++ (List.replicate c5 5 ++
  (List.replicate c6 6 ++ (List.replicate c7 7 ++ (List.replicate c8 8 ++
  List.replicate c9 9))))))))

private def sortedDesc10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : List ℕ :=
  List.replicate c9 9 ++ (List.replicate c8 8 ++ (List.replicate c7 7 ++
  (List.replicate c6 6 ++ (List.replicate c5 5 ++ (List.replicate c4 4 ++
  (List.replicate c3 3 ++ (List.replicate c2 2 ++ (List.replicate c1 1 ++
  List.replicate c0 0))))))))

private lemma pairwise_le_sortedAsc10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) :
    (sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).Pairwise (· ≤ ·) := by
  unfold sortedAsc10
  refine pairwise_le_replicate_append (pairwise_le_replicate_append
    (pairwise_le_replicate_append (pairwise_le_replicate_append
    (pairwise_le_replicate_append (pairwise_le_replicate_append
    (pairwise_le_replicate_append (pairwise_le_replicate_append
    (pairwise_le_replicate_append (List.pairwise_replicate.mpr (Or.inr le_rfl)) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    omega

private lemma sortedAsc10_lt_ten (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) :
    ∀ d ∈ sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9, d < 10 := by
  intro d hd
  unfold sortedAsc10 at hd
  simp only [List.mem_append, List.mem_replicate] at hd
  omega

private lemma sortedAsc10_reverse (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) :
    (sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).reverse =
      sortedDesc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 := by
  simp only [sortedAsc10, sortedDesc10, List.reverse_append, List.reverse_replicate,
    List.append_assoc]

private lemma nine_mul_ofDigits_sortedAsc10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) :
    9 * ((Nat.ofDigits 10 (sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) : ℕ) : ℤ) =
      9 * (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9)
      - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8)
      - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)
      - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6)
      - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5)
      - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4)
      - (10 : ℤ) ^ (c0 + c1 + c2 + c3)
      - (10 : ℤ) ^ (c0 + c1 + c2)
      - (10 : ℤ) ^ (c0 + c1)
      - (10 : ℤ) ^ c0 := by
  simp only [sortedAsc10, nine_mul_ofDigits_append,
    nine_mul_ofDigits_replicate, List.length_replicate, pow_add]
  push_cast
  ring

private lemma nine_mul_ofDigits_sortedDesc10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) :
    9 * ((Nat.ofDigits 10 (sortedDesc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) : ℕ) : ℤ) =
      (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1)
      + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4 + c3 + c2)
      + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4 + c3)
      + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4)
      + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5)
      + (10 : ℤ) ^ (c9 + c8 + c7 + c6)
      + (10 : ℤ) ^ (c9 + c8 + c7)
      + (10 : ℤ) ^ (c9 + c8)
      + (10 : ℤ) ^ c9
      - 9 := by
  simp only [sortedDesc10, nine_mul_ofDigits_append,
    nine_mul_ofDigits_replicate, List.length_replicate, pow_add]
  push_cast
  ring

private lemma kap_eq_of_counts {l l_out : List ℕ} {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ}
    (h1 : ∀ d ∈ l, d < 10)
    (h2 : ∀ h : l ≠ [], l.getLast h ≠ 0)
    (h0 : l.count 0 = c0) (h1' : l.count 1 = c1) (h2' : l.count 2 = c2)
    (h3 : l.count 3 = c3) (h4 : l.count 4 = c4) (h5 : l.count 5 = c5)
    (h6 : l.count 6 = c6) (h7 : l.count 7 = c7) (h8 : l.count 8 = c8)
    (h9 : l.count 9 = c9)
    (h9eq :
      (9 * (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9)
        - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8)
        - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)
        - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5 + c6)
        - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4 + c5)
        - (10 : ℤ) ^ (c0 + c1 + c2 + c3 + c4)
        - (10 : ℤ) ^ (c0 + c1 + c2 + c3)
        - (10 : ℤ) ^ (c0 + c1 + c2)
        - (10 : ℤ) ^ (c0 + c1)
        - (10 : ℤ) ^ c0)
      - ((10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1)
        + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4 + c3 + c2)
        + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4 + c3)
        + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5 + c4)
        + (10 : ℤ) ^ (c9 + c8 + c7 + c6 + c5)
        + (10 : ℤ) ^ (c9 + c8 + c7 + c6)
        + (10 : ℤ) ^ (c9 + c8 + c7)
        + (10 : ℤ) ^ (c9 + c8)
        + (10 : ℤ) ^ c9
        - 9) = 9 * ((Nat.ofDigits 10 l_out : ℕ) : ℤ)) :
    kap (Nat.ofDigits 10 l) = Nat.ofDigits 10 l_out := by
  have hperm : List.Perm l (sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) := by
    refine perm_of_count_ten h1 (sortedAsc10_lt_ten c0 c1 c2 c3 c4 c5 c6 c7 c8 c9)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [sortedAsc10, List.count_replicate, *]
  have hpw := pairwise_le_sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  rw [kap_ofDigits_eq h1 h2 hpw hperm]
  have hsub :
      9 * ((Nat.ofDigits 10 (sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) : ℕ) : ℤ) -
        9 * ((Nat.ofDigits 10 (sortedAsc10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).reverse : ℕ) : ℤ) =
        9 * ((Nat.ofDigits 10 l_out : ℕ) : ℤ) := by
    rw [sortedAsc10_reverse, nine_mul_ofDigits_sortedAsc10, nine_mul_ofDigits_sortedDesc10]
    exact h9eq
  omega

private lemma ofDigits_lt_of_last_lt {lo₁ lo₂ : List ℕ} {d₁ d₂ : ℕ}
    (h1 : ∀ d ∈ lo₁, d < 10)
    (hlen : lo₁.length = lo₂.length)
    (hd : d₁ < d₂) :
    Nat.ofDigits 10 (lo₁ ++ [d₁]) < Nat.ofDigits 10 (lo₂ ++ [d₂]) := by
  rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.ofDigits_singleton,
    hlen]
  have hlt : Nat.ofDigits 10 lo₁ < 10 ^ lo₂.length := by
    rw [← hlen]
    exact Nat.ofDigits_lt_base_pow_length (by decide) h1
  have hmul : 10 ^ lo₂.length * d₁ + 10 ^ lo₂.length ≤ 10 ^ lo₂.length * d₂ := by
    calc 10 ^ lo₂.length * d₁ + 10 ^ lo₂.length
        = 10 ^ lo₂.length * (d₁ + 1) := by ring
      _ ≤ 10 ^ lo₂.length * d₂ := Nat.mul_le_mul_left _ hd
  omega

/-- Smaller element of the unique 5-digit Kaprekar 2-cycle `{53955, 59994}`. -/
def fam1 : ℕ := 53955

lemma digits_fam1 : Nat.digits 10 fam1 = [5, 5, 9, 3, 5] := by
  have h : fam1 = Nat.ofDigits 10 [5, 5, 9, 3, 5] := by decide
  rw [h]
  exact Nat.digits_ofDigits 10 (by decide) [5, 5, 9, 3, 5] (by decide) (fun _ => by simp)

lemma fam1_count_zero : (Nat.digits 10 fam1).count 0 = 0 := by
  rw [digits_fam1]
  decide

lemma fam1_count_one : (Nat.digits 10 fam1).count 1 = 0 := by
  rw [digits_fam1]
  decide

private lemma digits_59994 : Nat.digits 10 59994 = [4, 9, 9, 9, 5] := by
  have h : (59994 : ℕ) = Nat.ofDigits 10 [4, 9, 9, 9, 5] := by decide
  rw [h]
  exact Nat.digits_ofDigits 10 (by decide) [4, 9, 9, 9, 5] (by decide) (fun _ => by simp)

lemma kap_fam1 : kap fam1 = 59994 := by
  unfold kap
  rw [digits_fam1]
  decide

lemma kap_kap_fam1 : kap (kap fam1) = fam1 := by
  rw [kap_fam1]
  unfold kap
  rw [digits_59994]
  decide

theorem fam1_cycle :
    fam1 ∈ Finset.Ico (10 ^ 4) (10 ^ 5) ∧
    kap fam1 ∈ Finset.Ico (10 ^ 4) (10 ^ 5) ∧
    fam1 < kap fam1 ∧
    kap (kap fam1) = fam1 := by
  refine ⟨?_, ?_, ?_, kap_kap_fam1⟩
  · rw [Finset.mem_Ico]; norm_num [fam1]
  · rw [kap_fam1, Finset.mem_Ico]; norm_num
  · rw [kap_fam1]; norm_num [fam1]

/-- Little-endian base-10 digit list of the smaller element of Family 2 for parameter `x ≥ 2`.
Big-endian: `8 7 3^x 2 0 9 8 7 6^x 2 2` (length `2 * x + 9`). -/
def fam2_le (x : ℕ) : List ℕ :=
  [2, 2] ++ List.replicate x 6 ++ [7, 8, 9, 0, 2] ++ List.replicate x 3 ++ [7, 8]

/-- Little-endian base-10 digit list of the larger element of Family 2 for parameter `x ≥ 2`.
Big-endian: `9 6 6 5 4 3^(x-2) 2 9 6^(x-1) 5 4 3 3 1` (length `2 * x + 9`). -/
def fam2Hi_le (x : ℕ) : List ℕ :=
  [1, 3, 3, 4, 5] ++ List.replicate (x - 1) 6 ++ [9, 2] ++ List.replicate (x - 2) 3 ++ [4, 5, 6, 6, 9]

/-- Smaller element of the Family 2 Kaprekar 2-cycle (`n = 2 * x + 9`, `x ≥ 2`). -/
def fam2 (x : ℕ) : ℕ :=
  Nat.ofDigits 10 (fam2_le x)

/-- Larger element of the Family 2 Kaprekar 2-cycle (`n = 2 * x + 9`, `x ≥ 2`). -/
def fam2Hi (x : ℕ) : ℕ :=
  Nat.ofDigits 10 (fam2Hi_le x)

private lemma forall_lt_ten_append {l₁ l₂ : List ℕ}
    (h₁ : ∀ d ∈ l₁, d < 10) (h₂ : ∀ d ∈ l₂, d < 10) :
    ∀ d ∈ l₁ ++ l₂, d < 10 := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact h₁ d h
  · exact h₂ d h

private lemma forall_lt_ten_replicate {k d : ℕ} (hd : d < 10) :
    ∀ x ∈ List.replicate k d, x < 10 := by
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  exact hd

private lemma fam2_le_lt_ten (x : ℕ) : ∀ d ∈ fam2_le x, d < 10 :=
  forall_lt_ten_append
    (forall_lt_ten_append
      (forall_lt_ten_append
        (forall_lt_ten_append (by decide) (forall_lt_ten_replicate (by decide)))
        (by decide))
      (forall_lt_ten_replicate (by decide)))
    (by decide)

private lemma fam2Hi_le_lt_ten (x : ℕ) : ∀ d ∈ fam2Hi_le x, d < 10 :=
  forall_lt_ten_append
    (forall_lt_ten_append
      (forall_lt_ten_append
        (forall_lt_ten_append (by decide) (forall_lt_ten_replicate (by decide)))
        (by decide))
      (forall_lt_ten_replicate (by decide)))
    (by decide)

private lemma fam2_le_split_last (x : ℕ) :
    fam2_le x = ([2, 2] ++ List.replicate x 6 ++ [7, 8, 9, 0, 2] ++ List.replicate x 3 ++ [7]) ++ [8] := by
  simp only [fam2_le, List.append_assoc]
  rfl

private lemma fam2Hi_le_split_last (x : ℕ) :
    fam2Hi_le x =
      ([1, 3, 3, 4, 5] ++ List.replicate (x - 1) 6 ++ [9, 2] ++ List.replicate (x - 2) 3 ++
        [4, 5, 6, 6]) ++ [9] := by
  simp only [fam2Hi_le, List.append_assoc]
  rfl

private lemma fam2_le_getLast_ne_zero (x : ℕ) :
    ∀ h : fam2_le x ≠ [], (fam2_le x).getLast h ≠ 0 := by
  rw [fam2_le_split_last]
  exact getLast_append_singleton_ne_zero _ (by decide)

private lemma fam2Hi_le_getLast_ne_zero (x : ℕ) :
    ∀ h : fam2Hi_le x ≠ [], (fam2Hi_le x).getLast h ≠ 0 := by
  rw [fam2Hi_le_split_last]
  exact getLast_append_singleton_ne_zero _ (by decide)

lemma digits_fam2 (x : ℕ) : Nat.digits 10 (fam2 x) = fam2_le x :=
  digits_ofDigits_ten (fam2_le_lt_ten x) (fam2_le_getLast_ne_zero x)

lemma digits_fam2Hi (x : ℕ) : Nat.digits 10 (fam2Hi x) = fam2Hi_le x :=
  digits_ofDigits_ten (fam2Hi_le_lt_ten x) (fam2Hi_le_getLast_ne_zero x)

lemma fam2_count_zero (x : ℕ) : (Nat.digits 10 (fam2 x)).count 0 = 1 := by
  rw [digits_fam2]
  simp [fam2_le, List.count_replicate]

lemma fam2_count_one (x : ℕ) : (Nat.digits 10 (fam2 x)).count 1 = 0 := by
  rw [digits_fam2]
  simp [fam2_le, List.count_replicate]

lemma fam2_mem_Ico (x : ℕ) :
    fam2 x ∈ Finset.Ico (10 ^ (2 * x + 9 - 1)) (10 ^ (2 * x + 9)) :=
  mem_Ico_of_digits_length (digits_fam2 x) (by
    simp only [fam2_le, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega) (by omega)

lemma fam2Hi_mem_Ico (x : ℕ) (hx : 2 ≤ x) :
    fam2Hi x ∈ Finset.Ico (10 ^ (2 * x + 9 - 1)) (10 ^ (2 * x + 9)) :=
  mem_Ico_of_digits_length (digits_fam2Hi x) (by
    simp only [fam2Hi_le, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega) (by omega)

private lemma fam2Hi_le_add_two (k : ℕ) :
    fam2Hi_le (k + 2) =
      [1, 3, 3, 4, 5] ++ List.replicate (k + 1) 6 ++ [9, 2] ++
      List.replicate k 3 ++ [4, 5, 6, 6, 9] := by
  simp [fam2Hi_le]

lemma fam2_lt_fam2Hi (x : ℕ) (hx : 2 ≤ x) : fam2 x < fam2Hi x := by
  unfold fam2 fam2Hi
  rw [fam2_le_split_last, fam2Hi_le_split_last]
  refine ofDigits_lt_of_last_lt ?_ ?_ (by decide)
  · exact forall_lt_ten_append
      (forall_lt_ten_append
        (forall_lt_ten_append
          (forall_lt_ten_append (by decide) (forall_lt_ten_replicate (by decide)))
          (by decide))
        (forall_lt_ten_replicate (by decide)))
      (by decide)
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega

private lemma kap_fam2_add_two (k : ℕ) : kap (fam2 (k + 2)) = fam2Hi (k + 2) := by
  unfold fam2 fam2Hi
  refine kap_eq_of_counts (c0 := 1) (c1 := 0) (c2 := 3) (c3 := k + 2) (c4 := 0)
    (c5 := 0) (c6 := k + 2) (c7 := 2) (c8 := 2) (c9 := 1)
    (fam2_le_lt_ten (k + 2)) (fam2_le_getLast_ne_zero (k + 2))
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate])
    (by simp [fam2_le, List.count_replicate]) ?_
  rw [fam2Hi_le_add_two]
  simp only [nine_mul_ofDigits_append, nine_mul_ofDigits_cons,
    nine_mul_ofDigits_nil, nine_mul_ofDigits_replicate,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    pow_add, pow_zero, pow_one]
  push_cast
  ring

private lemma kap_fam2Hi_add_two (k : ℕ) : kap (fam2Hi (k + 2)) = fam2 (k + 2) := by
  unfold fam2 fam2Hi
  refine kap_eq_of_counts (c0 := 0) (c1 := 1) (c2 := 1) (c3 := k + 2) (c4 := 2)
    (c5 := 2) (c6 := k + 3) (c7 := 0) (c8 := 0) (c9 := 2)
    (fam2Hi_le_lt_ten (k + 2)) (fam2Hi_le_getLast_ne_zero (k + 2))
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate])
    (by simp [fam2Hi_le_add_two, List.count_replicate]) ?_
  simp only [fam2_le, nine_mul_ofDigits_append, nine_mul_ofDigits_cons,
    nine_mul_ofDigits_nil, nine_mul_ofDigits_replicate,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    pow_add, pow_zero, pow_one]
  push_cast
  ring

lemma kap_fam2 (x : ℕ) (hx : 2 ≤ x) : kap (fam2 x) = fam2Hi x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
  exact kap_fam2_add_two k

lemma kap_fam2Hi (x : ℕ) (hx : 2 ≤ x) : kap (fam2Hi x) = fam2 x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
  exact kap_fam2Hi_add_two k

theorem fam2_cycle (x : ℕ) (hx : 2 ≤ x) :
    let n := 2 * x + 9
    fam2 x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧
    kap (fam2 x) ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧
    fam2 x < kap (fam2 x) ∧
    kap (kap (fam2 x)) = fam2 x := by
  refine ⟨fam2_mem_Ico x, ?_, ?_, ?_⟩
  · rw [kap_fam2 x hx]; exact fam2Hi_mem_Ico x hx
  · rw [kap_fam2 x hx]; exact fam2_lt_fam2Hi x hx
  · rw [kap_fam2 x hx, kap_fam2Hi x hx]

end Families12

/-! ## Section 2: Family 3 (`n = 16 + 7a + 9b + 14c`) -/

section Family3

open OMA.S_oeis_a164734

private lemma getLast_replicate_succ (k d : ℕ) (h : List.replicate (k + 1) d ≠ []) :
    (List.replicate (k + 1) d).getLast h = d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ]
    rw [List.getLast_cons (by simp)]
    exact ih (by simp)

private lemma getLast_append_replicate_succ (l : List ℕ) (k d : ℕ)
    (h : l ++ List.replicate (k + 1) d ≠ []) :
    (l ++ List.replicate (k + 1) d).getLast h = d := by
  induction l with
  | nil => exact getLast_replicate_succ k d (by simp)
  | cons a t ih =>
    simp only [List.cons_append]
    rw [List.getLast_cons (by simp)]
    exact ih (by simp)

/-- Sorted ascending little-endian digit list for the 3-parameter Family 3 master template. -/
private def fam3S (e1 w w' : ℕ) : List ℕ :=
  List.replicate (e1 + 1) 1 ++
  List.replicate (e1 + 2 * w + w' + 1) 2 ++
  List.replicate (e1 + w' + 1) 3 ++
  List.replicate (e1 + w + w' + 1) 4 ++
  List.replicate (e1 + w + w' + 1) 5 ++
  List.replicate (e1 + w' + 1) 6 ++
  List.replicate (e1 + 2 * w + w' + 1) 7 ++
  List.replicate (e1 + 1) 8 ++
  List.replicate (e1 + w + w' + 1) 9

/-- Little-endian digit list of the Kaprekar image of `fam3S e1 w w'`. -/
private def fam3K (e1 w w' : ℕ) : List ℕ :=
  [2] ++
  List.replicate e1 1 ++
  List.replicate (w + w') 2 ++
  List.replicate (e1 + 1) 3 ++
  List.replicate w 4 ++
  List.replicate (e1 + w' + 1) 5 ++
  List.replicate w 6 ++
  List.replicate (e1 + w' + 1) 7 ++
  List.replicate (e1 + w + w' + 1) 9 ++
  [1] ++
  List.replicate (e1 + w') 2 ++
  List.replicate w 3 ++
  List.replicate (e1 + w' + 1) 4 ++
  List.replicate w 5 ++
  List.replicate (e1 + 1) 6 ++
  List.replicate (w + w') 7 ++
  List.replicate (e1 + 1) 8

private lemma fam3K_length (e1 w w' : ℕ) :
    (fam3K e1 w w').length = 9 * e1 + 7 * w + 7 * w' + 9 := by
  simp only [fam3K, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private lemma fam3S_pairwise (e1 w w' : ℕ) : (fam3S e1 w w').Pairwise (· ≤ ·) := by
  simp only [fam3S, List.pairwise_append, List.pairwise_replicate, List.mem_append,
    List.mem_replicate, le_refl, or_true, true_and]
  repeat' apply And.intro
  all_goals
    intro a ha b hb
    omega

private lemma fam3K_perm_fam3S (e1 w w' : ℕ) :
    (fam3K e1 w w').Perm (fam3S e1 w' w) := by
  rw [List.perm_iff_count]
  intro d
  simp only [fam3K, fam3S, List.count_append, List.count_replicate, List.count_cons,
    List.count_nil, beq_iff_eq]
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp <;> omega
  | _ + 10 => simp

private lemma fam3K_lt_ten (e1 w w' : ℕ) : ∀ d ∈ fam3K e1 w w', d < 10 := by
  intro d hd
  have hs : d ∈ fam3S e1 w' w := (fam3K_perm_fam3S e1 w w').mem_iff.mp hd
  simp only [fam3S, List.mem_append, List.mem_replicate] at hs
  omega

private lemma fam3K_getLast_ne_zero (e1 w w' : ℕ) (h : fam3K e1 w w' ≠ []) :
    (fam3K e1 w w').getLast h ≠ 0 := by
  have heq : fam3K e1 w w' =
      ([2] ++ List.replicate e1 1 ++ List.replicate (w + w') 2 ++ List.replicate (e1 + 1) 3 ++
       List.replicate w 4 ++ List.replicate (e1 + w' + 1) 5 ++ List.replicate w 6 ++
       List.replicate (e1 + w' + 1) 7 ++ List.replicate (e1 + w + w' + 1) 9 ++ [1] ++
       List.replicate (e1 + w') 2 ++ List.replicate w 3 ++ List.replicate (e1 + w' + 1) 4 ++
       List.replicate w 5 ++ List.replicate (e1 + 1) 6 ++ List.replicate (w + w') 7) ++
      List.replicate (e1 + 1) 8 := by
    simp only [fam3K, List.append_assoc]
  have h8 : ∀ h', (fam3K e1 w w').getLast h' = 8 := by
    rw [heq]
    intro h'
    exact getLast_append_replicate_succ _ e1 8 h'
  rw [h8 h]
  decide

private lemma digits_ofDigits_fam3K (e1 w w' : ℕ) :
    Nat.digits 10 (Nat.ofDigits 10 (fam3K e1 w w')) = fam3K e1 w w' :=
  digits_ofDigits_ten (fam3K_lt_ten e1 w w') (fam3K_getLast_ne_zero e1 w w')

private lemma nine_mul_fam3S_sub (e1 w w' : ℕ) :
    (9 : ℤ) * ((Nat.ofDigits 10 (fam3S e1 w w') : ℕ) : ℤ) -
      9 * ((Nat.ofDigits 10 (fam3S e1 w w').reverse : ℕ) : ℤ) =
      9 * ((Nat.ofDigits 10 (fam3K e1 w w') : ℕ) : ℤ) := by
  simp only [fam3S, fam3K, List.reverse_append, List.reverse_replicate,
    nine_mul_ofDigits_append, nine_mul_ofDigits_replicate, nine_mul_ofDigits_singleton,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    pow_add, pow_succ, pow_zero, two_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma ofDigits_fam3S_sub (e1 w w' : ℕ) :
    Nat.ofDigits 10 (fam3S e1 w w') - Nat.ofDigits 10 (fam3S e1 w w').reverse =
      Nat.ofDigits 10 (fam3K e1 w w') :=
  nat_sub_eq_of_nine_mul (nine_mul_fam3S_sub e1 w w')

private lemma kap_ofDigits_fam3K (e1 w w' : ℕ) :
    kap (Nat.ofDigits 10 (fam3K e1 w w')) = Nat.ofDigits 10 (fam3K e1 w' w) := by
  rw [kap_ofDigits_eq (fam3K_lt_ten e1 w w') (fam3K_getLast_ne_zero e1 w w')
    (fam3S_pairwise e1 w' w) (fam3K_perm_fam3S e1 w w')]
  exact ofDigits_fam3S_sub e1 w' w

private lemma nine_mul_fam3K_sub_swap (e1 u v : ℕ) :
    (9 : ℤ) * ((Nat.ofDigits 10 (fam3K e1 v u) : ℕ) : ℤ) -
      9 * ((Nat.ofDigits 10 (fam3K e1 u v) : ℕ) : ℤ) =
    ((10 : ℤ) ^ v - (10 : ℤ) ^ u) *
      (100 * ((10 : ℤ) ^ e1) ^ 2 * (10 : ℤ) ^ u * (10 : ℤ) ^ v) *
      (1 + 10 * (10 : ℤ) ^ e1 * (10 : ℤ) ^ u * (10 : ℤ) ^ v) *
      (10000 * (((10 : ℤ) ^ e1) ^ 4 * ((10 : ℤ) ^ u) ^ 3 * ((10 : ℤ) ^ v) ^ 3) - 1) := by
  simp only [fam3K, nine_mul_ofDigits_append, nine_mul_ofDigits_replicate,
    nine_mul_ofDigits_singleton, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, pow_add, pow_succ, pow_zero,
    Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma ofDigits_fam3K_lt_swap (e1 u v : ℕ) (huv : u < v) :
    Nat.ofDigits 10 (fam3K e1 u v) < Nat.ofDigits 10 (fam3K e1 v u) := by
  have hdiff := nine_mul_fam3K_sub_swap e1 u v
  have hUV : (10 : ℤ) ^ u < (10 : ℤ) ^ v := pow_lt_pow_right₀ (by norm_num) huv
  have h1 : (0 : ℤ) < (10 : ℤ) ^ v - (10 : ℤ) ^ u := by linarith
  have h2 : (0 : ℤ) < 100 * ((10 : ℤ) ^ e1) ^ 2 * (10 : ℤ) ^ u * (10 : ℤ) ^ v := by positivity
  have h3 : (0 : ℤ) < 1 + 10 * (10 : ℤ) ^ e1 * (10 : ℤ) ^ u * (10 : ℤ) ^ v := by positivity
  have hpow : (0 : ℤ) < ((10 : ℤ) ^ e1) ^ 4 * ((10 : ℤ) ^ u) ^ 3 * ((10 : ℤ) ^ v) ^ 3 := by
    positivity
  have h4 : (0 : ℤ) <
      10000 * (((10 : ℤ) ^ e1) ^ 4 * ((10 : ℤ) ^ u) ^ 3 * ((10 : ℤ) ^ v) ^ 3) - 1 := by
    omega
  have hpos : (0 : ℤ) <
      (9 : ℤ) * ((Nat.ofDigits 10 (fam3K e1 v u) : ℕ) : ℤ) -
        9 * ((Nat.ofDigits 10 (fam3K e1 u v) : ℕ) : ℤ) := by
    rw [hdiff]
    exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  omega

/-- Little-endian base-10 digit list of the smaller element of Family 3 for `(a, b, c)`. -/
def fam3_le (a b c : ℕ) : List ℕ :=
  fam3K b c (c + a + 1)

/-- Little-endian base-10 digit list of the larger element of Family 3 for `(a, b, c)`. -/
def fam3Hi_le (a b c : ℕ) : List ℕ :=
  fam3K b (c + a + 1) c

/-- Smaller element of the Family 3 Kaprekar 2-cycle for parameters `(a, b, c)`. -/
def fam3 (a b c : ℕ) : ℕ :=
  Nat.ofDigits 10 (fam3_le a b c)

/-- Larger element of the Family 3 Kaprekar 2-cycle for parameters `(a, b, c)`. -/
def fam3Hi (a b c : ℕ) : ℕ :=
  Nat.ofDigits 10 (fam3Hi_le a b c)

lemma digits_fam3 (a b c : ℕ) :
    Nat.digits 10 (fam3 a b c) = fam3_le a b c :=
  digits_ofDigits_fam3K b c (c + a + 1)

lemma digits_fam3Hi (a b c : ℕ) :
    Nat.digits 10 (fam3Hi a b c) = fam3Hi_le a b c :=
  digits_ofDigits_fam3K b (c + a + 1) c

lemma fam3_mem_Ico (a b c : ℕ) :
    fam3 a b c ∈ Finset.Ico (10 ^ (16 + 7 * a + 9 * b + 14 * c - 1))
      (10 ^ (16 + 7 * a + 9 * b + 14 * c)) :=
  mem_Ico_of_digits_length (digits_fam3 a b c)
    (by rw [fam3_le, fam3K_length]; omega) (by omega)

lemma fam3Hi_mem_Ico (a b c : ℕ) :
    fam3Hi a b c ∈ Finset.Ico (10 ^ (16 + 7 * a + 9 * b + 14 * c - 1))
      (10 ^ (16 + 7 * a + 9 * b + 14 * c)) :=
  mem_Ico_of_digits_length (digits_fam3Hi a b c)
    (by rw [fam3Hi_le, fam3K_length]; omega) (by omega)

lemma fam3_lt_fam3Hi (a b c : ℕ) :
    fam3 a b c < fam3Hi a b c :=
  ofDigits_fam3K_lt_swap b c (c + a + 1) (by omega)

lemma kap_fam3 (a b c : ℕ) :
    kap (fam3 a b c) = fam3Hi a b c :=
  kap_ofDigits_fam3K b c (c + a + 1)

lemma kap_fam3Hi (a b c : ℕ) :
    kap (fam3Hi a b c) = fam3 a b c :=
  kap_ofDigits_fam3K b (c + a + 1) c

lemma fam3_cycle (a b c : ℕ) :
    let n := 16 + 7 * a + 9 * b + 14 * c
    fam3 a b c ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧
    kap (fam3 a b c) ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧
    fam3 a b c < kap (fam3 a b c) ∧
    kap (kap (fam3 a b c)) = fam3 a b c := by
  refine ⟨fam3_mem_Ico a b c, ?_, ?_, ?_⟩
  · rw [kap_fam3]; exact fam3Hi_mem_Ico a b c
  · rw [kap_fam3]; exact fam3_lt_fam3Hi a b c
  · rw [kap_fam3, kap_fam3Hi]

lemma fam3_count_one (a b c : ℕ) :
    (Nat.digits 10 (fam3 a b c)).count 1 = b + 1 := by
  rw [digits_fam3, fam3_le, (fam3K_perm_fam3S b c (c + a + 1)).count_eq 1]
  simp [fam3S, List.count_replicate]

lemma fam3_count_six (a b c : ℕ) :
    (Nat.digits 10 (fam3 a b c)).count 6 = c + b + 1 := by
  rw [digits_fam3, fam3_le, (fam3K_perm_fam3S b c (c + a + 1)).count_eq 6]
  simp [fam3S, List.count_replicate]
  omega

lemma fam3_count_nine (a b c : ℕ) :
    (Nat.digits 10 (fam3 a b c)).count 9 = 2 * c + a + b + 2 := by
  rw [digits_fam3, fam3_le, (fam3K_perm_fam3S b c (c + a + 1)).count_eq 9]
  simp [fam3S, List.count_replicate]
  omega

end Family3

/-! ## Section 3: Coefficients of Kimura's Generating Function -/

section KimuraCoeff

open PowerSeries

def count3Set (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun t => 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n)

def count3 (n : ℕ) : ℕ :=
  (count3Set n).card

private lemma inv_one_sub_X_pow_eq (k : ℕ) (hk : 0 < k) :
    (1 - (X : ℚ⟦X⟧) ^ k)⁻¹ = PowerSeries.mk (fun n => if k ∣ n then 1 else 0) := by
  have hc : constantCoeff (1 - (X : ℚ⟦X⟧) ^ k) ≠ 0 := by
    simp [map_sub, PowerSeries.constantCoeff_X, zero_pow hk.ne']
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : k ≤ n
  · rw [if_pos hn, if_neg (by omega : n ≠ 0)]
    have hdiv : k ∣ n - k ↔ k ∣ n := by
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨m, hm⟩
        rcases m with _ | m
        · simp at hm; omega
        · exact ⟨m, by rw [Nat.mul_succ] at hm; omega⟩
    by_cases hd : k ∣ n
    · rw [if_pos hd, if_pos (hdiv.mpr hd), sub_self]
    · rw [if_neg hd, if_neg (mt hdiv.mp hd), sub_self]
  · rw [if_neg hn, sub_zero]
    by_cases h0 : n = 0
    · subst h0
      simp
    · have hnd : ¬ k ∣ n := by
        rintro ⟨m, hm⟩
        rcases m with _ | m
        · simp at hm; omega
        · rw [Nat.mul_succ] at hm; omega
      rw [if_neg hnd, if_neg h0]

private lemma coeff_inv_one_sub_X_pow_mul (k : ℕ) (hk : 0 < k) (ψ : ℚ⟦X⟧) (f : ℕ → ℕ)
    (m N : ℕ) (hmN : m ≤ N) (hψ : ∀ j ≤ m, PowerSeries.coeff j ψ = (f j : ℚ)) :
    PowerSeries.coeff m ((1 - (X : ℚ⟦X⟧) ^ k)⁻¹ * ψ) =
    ((∑ a ∈ Finset.range (N + 1), if k * a ≤ m then f (m - k * a) else 0 : ℕ) : ℚ) := by
  rw [inv_one_sub_X_pow_eq k hk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.mk fun n => if k ∣ n then (1 : ℚ) else 0) *
      PowerSeries.coeff j ψ)]
  simp only [Nat.succ_eq_add_one]
  have h1 :
      (∑ i ∈ Finset.range (m + 1),
        PowerSeries.coeff i (PowerSeries.mk fun n => if k ∣ n then (1 : ℚ) else 0) *
          PowerSeries.coeff (m - i) ψ) =
      ((∑ i ∈ Finset.range (m + 1), if k ∣ i then f (m - i) else 0 : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_mk, hψ (m - i) (Nat.sub_le m i)]
    by_cases hd : k ∣ i
    · simp [hd]
    · simp [hd]
  rw [h1]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => k * a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨by omega, dvd_mul_right k a⟩
  · intro a₁ _ a₂ _ h
    exact mul_left_cancel₀ hk.ne' h
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi.2 with ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have ha_le : a ≤ k * a := by nlinarith
    exact ⟨by omega, by omega⟩
  · intro a _
    rfl

private lemma coeff_term2 (n : ℕ) :
    PowerSeries.coeff n ((X : ℚ⟦X⟧) ^ 13 * (1 - X ^ 2)⁻¹) =
    ((if 13 ≤ n ∧ Odd n then 1 else 0 : ℕ) : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul', inv_one_sub_X_pow_eq 2 (by omega), PowerSeries.coeff_mk]
  by_cases h1 : 13 ≤ n
  · rw [if_pos h1]
    have hiff : 2 ∣ n - 13 ↔ Odd n := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 6, by omega⟩
      · rintro ⟨k, hk⟩
        exact ⟨k - 6, by omega⟩
    by_cases h2 : Odd n
    · simp [h1, h2, hiff.mpr h2]
    · simp [h1, h2, mt hiff.mp h2]
  · simp [h1]

private lemma coeff_term3 (n : ℕ) :
    PowerSeries.coeff n ((X : ℚ⟦X⟧) ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹) =
    (count3 n : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hn : 16 ≤ n
  · rw [if_pos hn]
    have hinv : ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ =
        (1 - X ^ 7)⁻¹ * ((1 - X ^ 9)⁻¹ * (1 - X ^ 14)⁻¹) := by
      rw [PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev]
      ring
    rw [hinv]
    have h14 : ∀ j ≤ n, PowerSeries.coeff j (1 - (X : ℚ⟦X⟧) ^ 14)⁻¹ =
        ((∑ c ∈ Finset.range (n + 1), if 14 * c = j then 1 else 0 : ℕ) : ℚ) := by
      intro j hj
      have hmul := coeff_inv_one_sub_X_pow_mul 14 (by omega) 1
        (fun r => if r = 0 then 1 else 0) j n hj
        (fun r _ => by rw [PowerSeries.coeff_one]; split_ifs <;> simp)
      rw [mul_one] at hmul
      rw [hmul]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> omega
    have h914 : ∀ j ≤ n, PowerSeries.coeff j ((1 - (X : ℚ⟦X⟧) ^ 9)⁻¹ * (1 - X ^ 14)⁻¹) =
        ((∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          if 9 * b + 14 * c = j then 1 else 0 : ℕ) : ℚ) := by
      intro j hj
      rw [coeff_inv_one_sub_X_pow_mul 9 (by omega) (1 - (X : ℚ⟦X⟧) ^ 14)⁻¹
        (fun r => ∑ c ∈ Finset.range (n + 1), if 14 * c = r then 1 else 0) j n hj
        (fun r hr => h14 r (by omega))]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h9 : 9 * b ≤ j
      · rw [if_pos h9]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> omega
      · rw [if_neg h9]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs <;> omega
    rw [coeff_inv_one_sub_X_pow_mul 7 (by omega)
      ((1 - (X : ℚ⟦X⟧) ^ 9)⁻¹ * (1 - X ^ 14)⁻¹)
      (fun r => ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        if 9 * b + 14 * c = r then 1 else 0)
      (n - 16) n (by omega)
      (fun r hr => h914 r (by omega))]
    congr 1
    have hcount : count3 n =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          if 16 + 7 * a + 9 * b + 14 * c = n then 1 else 0 := by
      have hboole :
          (∑ t ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
            if 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n then (1 : ℕ) else 0) = count3 n := by
        simp [count3, count3Set]
      rw [← hboole, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_product]
    rw [hcount]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h7 : 7 * a ≤ n - 16
    · rw [if_pos h7]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> omega
    · rw [if_neg h7]
      symm
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      split_ifs <;> omega
  · rw [if_neg hn]
    have hempty : count3Set n = ∅ := by
      rw [count3Set, Finset.filter_eq_empty_iff]
      intro t _
      rcases t with ⟨a, b, c⟩
      omega
    simp [count3, hempty]

lemma kimura_coeff_eq (n : ℕ) :
    PowerSeries.coeff n ((X : ℚ⟦X⟧) ^ 5 + X ^ 13 * (1 - X ^ 2)⁻¹ +
      X ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹) =
    (((if n = 5 then 1 else 0) + (if 13 ≤ n ∧ Odd n then 1 else 0) + count3 n : ℕ) : ℚ) := by
  rw [map_add, map_add, PowerSeries.coeff_X_pow, coeff_term2, coeff_term3]
  split_ifs <;> push_cast <;> ring

end KimuraCoeff

/-! ## Section 4: Injectivity, Disjointness, and Lower-Bound Assembly -/

section Injectivity

open OMA.S_oeis_a164734 OMA.R_oeis_a164734_R1 PowerSeries

lemma fam3_injective (f3 : ℕ → ℕ → ℕ → ℕ)
    (h1 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 1 = b + 1)
    (h6 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 6 = c + b + 1)
    (h9 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 9 = 2 * c + a + b + 2) :
    Function.Injective (fun t : ℕ × ℕ × ℕ => f3 t.1 t.2.1 t.2.2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  dsimp only at h
  have hc1 := congrArg (fun m => (Nat.digits 10 m).count 1) h
  have hc6 := congrArg (fun m => (Nat.digits 10 m).count 6) h
  have hc9 := congrArg (fun m => (Nat.digits 10 m).count 9) h
  rw [h1, h1] at hc1
  rw [h6, h6] at hc6
  rw [h9, h9] at hc9
  have ha : a₁ = a₂ := by omega
  have hb : b₁ = b₂ := by omega
  have hc : c₁ = c₂ := by omega
  subst ha
  subst hb
  subst hc
  rfl

lemma fam1_ne_fam2 (f1 : ℕ) (f2 : ℕ → ℕ)
    (h1_0 : (Nat.digits 10 f1).count 0 = 0)
    (h2_0 : ∀ x, (Nat.digits 10 (f2 x)).count 0 = 1)
    (x : ℕ) : f1 ≠ f2 x := by
  intro h
  have hc := congrArg (fun m => (Nat.digits 10 m).count 0) h
  rw [h1_0, h2_0] at hc
  omega

lemma fam1_ne_fam3 (f1 : ℕ) (f3 : ℕ → ℕ → ℕ → ℕ)
    (h1_1 : (Nat.digits 10 f1).count 1 = 0)
    (h3_1 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 1 = b + 1)
    (a b c : ℕ) : f1 ≠ f3 a b c := by
  intro h
  have hc := congrArg (fun m => (Nat.digits 10 m).count 1) h
  rw [h1_1, h3_1] at hc
  omega

lemma fam2_ne_fam3 (f2 : ℕ → ℕ) (f3 : ℕ → ℕ → ℕ → ℕ)
    (h2_1 : ∀ x, (Nat.digits 10 (f2 x)).count 1 = 0)
    (h3_1 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 1 = b + 1)
    (x a b c : ℕ) : f2 x ≠ f3 a b c := by
  intro h
  have hc := congrArg (fun m => (Nat.digits 10 m).count 1) h
  rw [h2_1, h3_1] at hc
  omega

lemma card_lower_bound_of_families
    (f1 : ℕ) (f2 : ℕ → ℕ) (f3 : ℕ → ℕ → ℕ → ℕ)
    (hf1 : f1 ∈ Finset.Ico (10 ^ 4) (10 ^ 5) ∧
      kap f1 ∈ Finset.Ico (10 ^ 4) (10 ^ 5) ∧
      f1 < kap f1 ∧ kap (kap f1) = f1)
    (hf2 : ∀ x : ℕ, 2 ≤ x →
      f2 x ∈ Finset.Ico (10 ^ (2 * x + 9 - 1)) (10 ^ (2 * x + 9)) ∧
      kap (f2 x) ∈ Finset.Ico (10 ^ (2 * x + 9 - 1)) (10 ^ (2 * x + 9)) ∧
      f2 x < kap (f2 x) ∧ kap (kap (f2 x)) = f2 x)
    (hf3 : ∀ a b c : ℕ,
      f3 a b c ∈ Finset.Ico (10 ^ (16 + 7 * a + 9 * b + 14 * c - 1))
        (10 ^ (16 + 7 * a + 9 * b + 14 * c)) ∧
      kap (f3 a b c) ∈ Finset.Ico (10 ^ (16 + 7 * a + 9 * b + 14 * c - 1))
        (10 ^ (16 + 7 * a + 9 * b + 14 * c)) ∧
      f3 a b c < kap (f3 a b c) ∧ kap (kap (f3 a b c)) = f3 a b c)
    (h1_0 : (Nat.digits 10 f1).count 0 = 0)
    (h1_1 : (Nat.digits 10 f1).count 1 = 0)
    (h2_0 : ∀ x, (Nat.digits 10 (f2 x)).count 0 = 1)
    (h2_1 : ∀ x, (Nat.digits 10 (f2 x)).count 1 = 0)
    (h3_1 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 1 = b + 1)
    (h3_6 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 6 = c + b + 1)
    (h3_9 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 9 = 2 * c + a + b + 2)
    (n : ℕ) :
    (if n = 5 then 1 else 0) + (if 13 ≤ n ∧ Odd n then 1 else 0) +
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun t => 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n)).card ≤ a n := by
  let target : Finset ℕ :=
    (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
      (fun x => kap x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧ x < kap x ∧ kap (kap x) = x)
  let S1 : Finset ℕ := if n = 5 then {f1} else ∅
  let S2 : Finset ℕ := if 13 ≤ n ∧ Odd n then {f2 ((n - 9) / 2)} else ∅
  let T3 : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun t => 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n)
  let S3 : Finset ℕ := T3.image (fun t => f3 t.1 t.2.1 t.2.2)
  have hS1_sub : S1 ⊆ target := by
    intro y hy
    by_cases h5 : n = 5
    · subst h5
      simp only [S1, if_pos rfl, Finset.mem_singleton] at hy
      subst hy
      simp only [target, Finset.mem_filter]
      exact ⟨hf1.1, hf1.2⟩
    · simp [S1, h5] at hy
  have hS2_sub : S2 ⊆ target := by
    intro y hy
    by_cases h2 : 13 ≤ n ∧ Odd n
    · simp only [S2, if_pos h2, Finset.mem_singleton] at hy
      subst hy
      rcases h2 with ⟨h13, k, hk⟩
      have hx : 2 ≤ (n - 9) / 2 := by omega
      have hxn : 2 * ((n - 9) / 2) + 9 = n := by omega
      have hcyc := hf2 ((n - 9) / 2) hx
      rw [hxn] at hcyc
      simp only [target, Finset.mem_filter]
      exact ⟨hcyc.1, hcyc.2⟩
    · simp [S2, h2] at hy
  have hS3_sub : S3 ⊆ target := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨a, b, c⟩, ht, rfl⟩
    have hteq : 16 + 7 * a + 9 * b + 14 * c = n := (Finset.mem_filter.mp ht).2
    have hcyc := hf3 a b c
    rw [hteq] at hcyc
    simp only [target, Finset.mem_filter]
    exact ⟨hcyc.1, hcyc.2⟩
  have hcard1 : S1.card = if n = 5 then 1 else 0 := by
    by_cases h5 : n = 5 <;> simp [S1, h5]
  have hcard2 : S2.card = if 13 ≤ n ∧ Odd n then 1 else 0 := by
    by_cases h2 : 13 ≤ n ∧ Odd n <;> simp [S2, h2]
  have hcard3 : S3.card = T3.card :=
    Finset.card_image_of_injective T3 (fam3_injective f3 h3_1 h3_6 h3_9)
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    by_cases h5 : n = 5
    · simp only [S1, if_pos h5, Finset.mem_singleton] at hy1
      by_cases h2 : 13 ≤ n ∧ Odd n
      · simp only [S2, if_pos h2, Finset.mem_singleton] at hy2
        exact fam1_ne_fam2 f1 f2 h1_0 h2_0 ((n - 9) / 2) (hy1.symm.trans hy2)
      · simp [S2, h2] at hy2
    · simp [S1, h5] at hy1
  have hdisj123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro y hy12 hy3
    rcases Finset.mem_image.mp hy3 with ⟨⟨a, b, c⟩, _, hy3eq⟩
    rcases Finset.mem_union.mp hy12 with hy1 | hy2
    · by_cases h5 : n = 5
      · simp only [S1, if_pos h5, Finset.mem_singleton] at hy1
        exact fam1_ne_fam3 f1 f3 h1_1 h3_1 a b c (hy1.symm.trans hy3eq.symm)
      · simp [S1, h5] at hy1
    · by_cases h2 : 13 ≤ n ∧ Odd n
      · simp only [S2, if_pos h2, Finset.mem_singleton] at hy2
        exact fam2_ne_fam3 f2 f3 h2_1 h3_1 ((n - 9) / 2) a b c (hy2.symm.trans hy3eq.symm)
      · simp [S2, h2] at hy2
  have hsub : (S1 ∪ S2) ∪ S3 ⊆ target :=
    Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub
  calc
    (if n = 5 then 1 else 0) + (if 13 ≤ n ∧ Odd n then 1 else 0) + T3.card
        = S1.card + S2.card + S3.card := by rw [hcard1, hcard2, hcard3]
    _ = (S1 ∪ S2).card + S3.card := by rw [Finset.card_union_of_disjoint hdisj12]
    _ = ((S1 ∪ S2) ∪ S3).card := by rw [Finset.card_union_of_disjoint hdisj123]
    _ ≤ target.card := Finset.card_le_card hsub
    _ = a n := rfl

theorem h1_of_families
    (f1 : ℕ) (f2 : ℕ → ℕ) (f3 : ℕ → ℕ → ℕ → ℕ)
    (hf1 : f1 ∈ Finset.Ico (10 ^ 4) (10 ^ 5) ∧
      kap f1 ∈ Finset.Ico (10 ^ 4) (10 ^ 5) ∧
      f1 < kap f1 ∧ kap (kap f1) = f1)
    (hf2 : ∀ x : ℕ, 2 ≤ x →
      f2 x ∈ Finset.Ico (10 ^ (2 * x + 9 - 1)) (10 ^ (2 * x + 9)) ∧
      kap (f2 x) ∈ Finset.Ico (10 ^ (2 * x + 9 - 1)) (10 ^ (2 * x + 9)) ∧
      f2 x < kap (f2 x) ∧ kap (kap (f2 x)) = f2 x)
    (hf3 : ∀ a b c : ℕ,
      f3 a b c ∈ Finset.Ico (10 ^ (16 + 7 * a + 9 * b + 14 * c - 1))
        (10 ^ (16 + 7 * a + 9 * b + 14 * c)) ∧
      kap (f3 a b c) ∈ Finset.Ico (10 ^ (16 + 7 * a + 9 * b + 14 * c - 1))
        (10 ^ (16 + 7 * a + 9 * b + 14 * c)) ∧
      f3 a b c < kap (f3 a b c) ∧ kap (kap (f3 a b c)) = f3 a b c)
    (h1_0 : (Nat.digits 10 f1).count 0 = 0)
    (h1_1 : (Nat.digits 10 f1).count 1 = 0)
    (h2_0 : ∀ x, (Nat.digits 10 (f2 x)).count 0 = 1)
    (h2_1 : ∀ x, (Nat.digits 10 (f2 x)).count 1 = 0)
    (h3_1 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 1 = b + 1)
    (h3_6 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 6 = c + b + 1)
    (h3_9 : ∀ a b c, (Nat.digits 10 (f3 a b c)).count 9 = 2 * c + a + b + 2)
    (hkimura : ∀ n : ℕ,
      PowerSeries.coeff n ((X : ℚ⟦X⟧) ^ 5 + X ^ 13 * (1 - X ^ 2)⁻¹ +
        X ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹) =
      (((if n = 5 then 1 else 0) + (if 13 ≤ n ∧ Odd n then 1 else 0) +
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun t => 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n)).card : ℕ) : ℚ)) :
    OMA.R_oeis_a164734_R1.H1 := by
  intro n
  rw [hkimura n]
  exact Nat.cast_le.mpr
    (card_lower_bound_of_families f1 f2 f3 hf1 hf2 hf3
      h1_0 h1_1 h2_0 h2_1 h3_1 h3_6 h3_9 n)

end Injectivity

end A164734H1

theorem OMA.solution : OMA.R_oeis_a164734_R1.H1 := by
  exact A164734H1.h1_of_families
    A164734H1.fam1 A164734H1.fam2 A164734H1.fam3
    A164734H1.fam1_cycle A164734H1.fam2_cycle A164734H1.fam3_cycle
    A164734H1.fam1_count_zero A164734H1.fam1_count_one
    A164734H1.fam2_count_zero A164734H1.fam2_count_one
    A164734H1.fam3_count_one A164734H1.fam3_count_six A164734H1.fam3_count_nine
    A164734H1.kimura_coeff_eq
