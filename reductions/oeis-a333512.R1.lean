import OMAStatements.S_oeis_a333512

-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a333512_R1

open OMA.S_oeis_a333512

/-- Exclusion of four consecutive palindromes for a prime when all four
expansions have the same odd length of at least five. -/
def H1 : Prop :=
  ∀ n b d : ℕ, n.Prime → 2 ≤ b → 5 ≤ d → Odd d →
    (∀ i < 4, (Nat.digits (b + i) n).length = d) →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

/-- Exclusion when the four odd lengths are not all equal. The last
representation has lost at least two digits relative to the first. -/
def H2 : Prop :=
  ∀ n b : ℕ, n.Prime → 2 ≤ b → 5 ≤ (Nat.digits b n).length →
    3 ≤ (Nat.digits (b + 3) n).length →
    (Nat.digits (b + 3) n).length + 2 ≤ (Nat.digits b n).length →
    (∀ i < 4, Odd (Nat.digits (b + i) n).length) →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma no_small_triple : ∀ n < 37, ∀ b < 37,
    ¬ (b ∈ palBases n ∧ b + 1 ∈ palBases n ∧ b + 2 ∈ palBases n) := by
  decide

lemma square_shift_digits {r d : ℕ} (hr : 1 < r) (hu : d ^ 2 < r) (ht : 2 * d < r) :
    Nat.digits r ((r + d) ^ 2) = [d ^ 2, 2 * d, 1] := by
  calc
    _ = Nat.digits r (Nat.ofDigits r [d ^ 2, 2 * d, 1]) := by
      congr 1
      simp [Nat.ofDigits]
      ring
    _ = _ := by
      apply Nat.digits_ofDigits r hr
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu
        · exact ht
        · exact hr
      · intro h
        exact Nat.one_ne_zero

lemma square_isolated_palindrome {b : ℕ} (hb : 5 ≤ b) :
    (Nat.digits b ((b + 2) ^ 2)).reverse ≠ Nat.digits b ((b + 2) ^ 2) ∧
    (Nat.digits (b + 1) ((b + 2) ^ 2)).reverse = Nat.digits (b + 1) ((b + 2) ^ 2) ∧
    (Nat.digits (b + 2) ((b + 2) ^ 2)).reverse ≠ Nat.digits (b + 2) ((b + 2) ^ 2) := by
  have h₁ := square_shift_digits (r := b) (d := 2) (by omega) (by norm_num; omega) (by omega)
  have h₂ := square_shift_digits (r := b + 1) (d := 1) (by omega) (by omega) (by omega)
  have h₃ := square_shift_digits (r := b + 2) (d := 0) (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at h₃
  rw [h₁, h₂, h₃]
  decide

lemma no_pal_of_dvd {n b : ℕ} (hn : n ≠ 0) (hb : 1 < b) (hd : b ∣ n) :
    (Nat.digits b n).reverse ≠ Nat.digits b n := by
  intro h
  have he := congrArg List.head? h
  have hlast := Nat.getLast_digit_ne_zero b hn
  have hh : (Nat.digits b n).head? = some 0 := by
    rw [Nat.digits_eq_cons_digits_div hb hn, Nat.mod_eq_zero_of_dvd hd]
    rfl
  rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn), hh] at he
  exact hlast (Option.some.inj he)

lemma two_digit_pal_dvd {b n : ℕ} (hb : 1 < b) (hlo : b ≤ n) (hhi : n < b * b)
    (hpal : (Nat.digits b n).reverse = Nat.digits b n) : b + 1 ∣ n := by
  have hbpos : 0 < b := by omega
  have hqpos := Nat.div_pos hlo hbpos
  have hq : n / b < b := (Nat.div_lt_iff_lt_mul hbpos).mpr hhi
  have hd : Nat.digits b n = [n % b, n / b] := by
    rw [Nat.digits_eq_cons_digits_div hb (by omega), Nat.digits_of_lt b _ (by omega) hq]
  rw [hd] at hpal
  have heq : n / b = n % b := by simpa using congrArg List.head? hpal
  refine ⟨n / b, ?_⟩
  calc
    n = n % b + b * (n / b) := (Nat.mod_add_div _ _).symm
    _ = (b + 1) * (n / b) := by rw [← heq]; ring

lemma product_middle_digits {p q : ℕ} (hp : 2 ≤ p) (hg : p + 2 ≤ q) :
    Nat.digits (q - 1) (p * q) = [p, p] := by
  have heq : p * q = p + (q - 1) * p := by
    have h : q - 1 + 1 = q := by omega
    calc
      p * q = (q - 1 + 1) * p := by rw [h, mul_comm]
      _ = _ := by ring
  rw [heq, Nat.digits_add _ (by omega) _ _ (by omega) (Or.inl (by omega)),
    Nat.digits_of_lt _ _ (by omega) (by omega)]

lemma product_lower_not_pal {p q : ℕ} (hp : 2 ≤ p) (hg : p + 4 ≤ q) :
    (Nat.digits (q - 2) (p * q)).reverse ≠ Nat.digits (q - 2) (p * q) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hg
  let b := p + 4 + s - 2
  have hb : b = p + 2 + s := by dsimp [b]; omega
  intro hpal
  have hlt : p * (p + 4 + s) < b * b := by rw [hb]; nlinarith
  have hlo : b ≤ p * (p + 4 + s) := by
    rw [hb]
    nlinarith [Nat.mul_le_mul_right (p + 4 + s) (show 1 ≤ p by omega)]
  have hd := two_digit_pal_dvd (b := b) (by omega) hlo hlt hpal
  have heq : p * (p + 4 + s) = (b + 1) * p + p := by rw [hb]; ring
  rw [heq, Nat.dvd_add_right (dvd_mul_right _ _)] at hd
  have := Nat.le_of_dvd (by omega : 0 < p) hd
  omega

lemma product_upper_not_pal {p q : ℕ} (hp : 2 ≤ p) (hg : p + 2 ≤ q) :
    (Nat.digits q (p * q)).reverse ≠ Nat.digits q (p * q) :=
  no_pal_of_dvd (Nat.mul_ne_zero (by omega) (by omega)) (by omega) (dvd_mul_left _ _)

lemma product_twin_lower_not_pal {p q : ℕ} (hp : 2 ≤ p) (hg : q = p + 2) :
    (Nat.digits (q - 2) (p * q)).reverse ≠ Nat.digits (q - 2) (p * q) := by
  have h : q - 2 = p := by omega
  rw [h]
  exact no_pal_of_dvd (Nat.mul_ne_zero (by omega) (by omega)) (by omega) (dvd_mul_right _ _)

lemma isolated_from_digits {n d : ℕ} (hlo : 2 ≤ d + 1) (hhi : d + 1 ≤ n - 2)
    (hmid : (Nat.digits (d + 1) n).reverse = Nat.digits (d + 1) n)
    (hleft : (Nat.digits d n).reverse ≠ Nat.digits d n)
    (hright : (Nat.digits (d + 2) n).reverse ≠ Nat.digits (d + 2) n) :
    d + 1 ∈ palBases n ∧ d ∉ palBases n ∧ d + 2 ∉ palBases n :=
  ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hmid⟩,
   fun h => hleft (Finset.mem_filter.mp h).2,
   fun h => hright (Finset.mem_filter.mp h).2⟩

lemma factors_with_gap {n : ℕ} (hn : 37 ≤ n) (hc : ¬ n.Prime) :
    ∃ p q : ℕ, 2 ≤ p ∧ p * q = n ∧ (p = q ∨ q = p + 2 ∨ p + 4 ≤ q) := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ho
  · exact ⟨2, r, by decide, by omega, Or.inr (Or.inr (by omega))⟩
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hc
  rw [← hab] at ho
  obtain ⟨s, hs⟩ := (Nat.odd_mul.mp ho).1
  obtain ⟨t, ht⟩ := (Nat.odd_mul.mp ho).2
  have ha' : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp only [zero_mul, one_mul] at hab <;> omega
  have hb' : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp only [mul_zero, mul_one] at hab <;> omega
  rcases le_total a b with h | h
  · exact ⟨a, b, ha', hab, by omega⟩
  · exact ⟨b, a, hb', (Nat.mul_comm b a).trans hab, by omega⟩

lemma composite_isolated {n : ℕ} (hn : 37 ≤ n) (hc : ¬ n.Prime) :
    ∃ d, d + 1 ∈ palBases n ∧ d ∉ palBases n ∧ d + 2 ∉ palBases n := by
  obtain ⟨p, q, hp, rfl, heq | hgap⟩ := factors_with_gap hn hc
  · subst q
    have hbig : 7 ≤ p := by
      by_contra! h
      have := Nat.mul_self_le_mul_self (show p ≤ 6 by omega)
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by omega)
    rw [Nat.add_comm 2 d] at hd
    subst p
    obtain ⟨hl, hm, hr⟩ := square_isolated_palindrome (b := d) (by omega)
    rw [pow_two] at hl hm hr
    have : d + 3 ≤ (d + 2) * (d + 2) := by nlinarith
    exact ⟨d, isolated_from_digits (by omega) (by omega) hm hl hr⟩
  · have hdist : p + 2 ≤ q := by rcases hgap with h | h <;> omega
    have hmid := product_middle_digits hp hdist
    have hright := product_upper_not_pal hp hdist
    have hleft : (Nat.digits (q - 2) (p * q)).reverse ≠ Nat.digits (q - 2) (p * q) :=
      hgap.elim (product_twin_lower_not_pal hp) (product_lower_not_pal hp)
    have hhi : q - 1 ≤ p * q - 2 := by
      have := Nat.mul_le_mul_right q hp
      omega
    have h := isolated_from_digits (n := p * q) (d := q - 2) (by omega) (by omega)
    rw [show q - 2 + 1 = q - 1 by omega, show q - 2 + 2 = q by omega] at h
    refine ⟨q - 2, ?_⟩
    rw [show q - 2 + 1 = q - 1 by omega, show q - 2 + 2 = q by omega]
    exact h (by simp [hmid]) hleft hright

lemma prime_of_interval {n b t : ℕ} (ht : b + 2 ≤ t)
    (h : palBases n = Finset.Icc b t) : n.Prime := by
  by_contra hn
  by_cases hbig : 37 ≤ n
  · obtain ⟨d, hm, hl, hr⟩ := composite_isolated hbig hn
    rw [h] at hm hl hr
    simp only [Finset.mem_Icc] at hm hl hr
    omega
  · have mem (i : ℕ) (hi : i ≤ 2) : b + i ∈ palBases n := by
      rw [h, Finset.mem_Icc]; omega
    have hb : b ∈ palBases n := by simpa using mem 0 (by decide)
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    exact no_small_triple n (by omega) b (by omega) ⟨hb, mem 1 (by decide), mem 2 (by decide)⟩

-- The adjacent three-digit classification and divisibility argument are
-- adapted from Will Thompson's reduction mo-268590.R1.
private lemma even_palindrome_dvd_succ {b N : ℕ} (h : (Nat.digits b N).reverse = Nat.digits b N)
    (he : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  let dig := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))
  have hp : dig.Palindrome := (List.Palindrome.of_reverse_eq h).map _
  have he' : Even dig.length := by simpa [dig] using he
  have hdiv : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hdiv, Nat.ofDigits_neg_one]
  refine ⟨0, (show dig.alternatingSum = 0 from ?_)⟩
  have hrev := dig.alternatingSum_reverse
  rw [hp.reverse_eq, pow_succ', he'.neg_one_pow, mul_one, neg_one_zsmul] at hrev
  exact eq_zero_of_neg_eq hrev.symm

private lemma digit_length_antitone {b c N : ℕ} (hb : 1 < b) (hbc : b ≤ c) :
    (Nat.digits c N).length ≤ (Nat.digits b N).length := by
  apply (Nat.digits_length_le_iff (hb.trans_le hbc) N).mpr
  exact (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_left hbc _)

private lemma three_digit_description {b N : ℕ} (hb : 2 ≤ b) (hn : N ≠ 0)
    (hp : (Nat.digits b N).reverse = Nat.digits b N)
    (hl : (Nat.digits b N).length = 3) :
    ∃ a c : ℤ, 0 < a ∧ a < b ∧ 0 ≤ c ∧ c < b ∧ (N : ℤ) = a * (b : ℤ)^2 + c * b + a := by
  obtain ⟨a, c, a', hd⟩ := List.length_eq_three.mp hl
  have he : a' = a := by simpa [hd] using congrArg List.head! hp
  subst a'
  have hlast : (Nat.digits b N).getLast! ≠ 0 := by
    rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn))]
    exact Nat.getLast_digit_ne_zero b hn
  have ha0 := Nat.pos_of_ne_zero (show a ≠ 0 by simpa [hd] using hlast)
  have hab : a < b := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hcb : c < b := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hN : N = a * b^2 + c * b + a := by
    rw [← Nat.ofDigits_digits b N, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  exact ⟨a, c, by exact_mod_cast ha0, by exact_mod_cast hab, by positivity,
    by exact_mod_cast hcb, by exact_mod_cast hN⟩

private lemma three_digit_bounds {b a c : ℤ} (hb : 1 < b) (ha0 : 0 < a) (ha : a < b)
    (hc0 : 0 ≤ c) (hc : c < b) :
    a * b^2 ≤ a * b^2 + c * b + a ∧ a * b^2 + c * b + a < (a + 1) * b^2 := by
  constructor
  · nlinarith only [ha0, mul_nonneg hc0 (by omega : 0 ≤ b)]
  · have hcb := mul_le_mul_of_nonneg_right (show c ≤ b - 1 by omega) (by omega : 0 ≤ b)
    nlinarith only [hcb, show a ≤ b - 1 by omega]

/-- The leading digit either drops by one or is the largest digit followed by a zero. -/
private lemma adjacent_three_digit {b a c A C : ℤ} (hb : 1 < b)
    (ha0 : 0 < a) (ha : a < b) (hc0 : 0 ≤ c) (hc : c < b)
    (hA0 : 0 < A) (hA : A < b + 1) (hC0 : 0 ≤ C) (hC : C < b + 1)
    (h : a * b^2 + c * b + a = A * (b + 1)^2 + C * (b + 1) + A) :
    (A + 1 = a ∧ c = a + 1 ∧ C = b + 2 - a) ∨
      (a = b - 1 ∧ c = 0 ∧ A = b - 3 ∧ C = 5) := by
  obtain ⟨hla, hua⟩ := three_digit_bounds hb ha0 ha hc0 hc
  obtain ⟨hlA, huA⟩ := three_digit_bounds (by omega : 1 < b + 1) hA0 hA hC0 hC
  have hle : A ≤ a := by
    by_contra! hlt
    have hmul := mul_le_mul_of_nonneg_right (show a + 1 ≤ A by omega) (sq_nonneg b)
    have hbase : b^2 ≤ (b + 1)^2 := by nlinarith only [hb]
    have hmul' := mul_le_mul_of_nonneg_left hbase hA0.le
    linarith only [hmul, hmul', hua, hlA, h]
  have hle' : a ≤ A + 2 := by
    by_contra! hlt
    have hmul := mul_le_mul_of_nonneg_right (show A + 1 ≤ b - 1 by omega) (by omega : 0 ≤ 2*b+1)
    have hmid : (A + 1) * (b + 1)^2 ≤ (A + 3) * b^2 := by nlinarith only [hmul, hb]
    have hlast := mul_le_mul_of_nonneg_right (show A + 3 ≤ a by omega) (sq_nonneg b)
    linarith only [hmid, hlast, hla, huA, h]
  let q := (A - a) * (b + 1) + C - c + 2*a
  have hq : 2*a - c - A = (b + 1) * q := by
    dsimp [q]
    linear_combination h
  have hq0 : 0 ≤ q := by
    by_contra! hneg
    have hm := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (by omega : 0 ≤ b + 1)
    have hlow : -(b+1) < 2*a - c - A := by omega
    nlinarith only [hq, hm, hlow]
  have hq1 : q ≤ 1 := by
    by_contra! hbig
    have hm := mul_le_mul_of_nonneg_left (show 2 ≤ q by omega) (by omega : 0 ≤ b + 1)
    have hhigh : 2*a - c - A ≤ b+1 := by omega
    nlinarith only [hq, hm, hhigh, hb]
  obtain hz | hz : q = 0 ∨ q = 1 := by omega
  · have hfirst : 2*a - c - A = 0 := by simpa [hz] using hq
    change (A - a) * (b + 1) + C - c + 2*a = 0 at hz
    obtain h₀ | h₁ | h₂ : A - a = 0 ∨ A - a = -1 ∨ A - a = -2 := by omega
    · rw [h₀, zero_mul] at hz
      omega
    · rw [h₁, neg_one_mul] at hz
      left
      omega
    · rw [h₂] at hz
      omega
  · have hfirst : 2*a - c - A = b + 1 := by simpa [hz] using hq
    have hdiff : A - a = -2 := by omega
    change (A - a) * (b + 1) + C - c + 2*a = 1 at hz
    rw [hdiff] at hz
    right
    omega


lemma four_prime_lengths {n b : ℕ} (hn : n.Prime)
    (h : ∀ i < 4, b + i ∈ palBases n) :
    5 ≤ (Nat.digits b n).length ∧ ∀ i < 4, Odd (Nat.digits (b + i) n).length := by
  have facts (i : ℕ) (hi : i < 4) :
      (2 ≤ b + i ∧ b + i ≤ n - 2) ∧
        (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n := by
    simpa [palBases] using h i hi
  have hb : 2 ≤ b := by simpa using (facts 0 (by decide)).1.1
  have firstTwo := hn.two_le
  have hodd (i : ℕ) (hi : i < 4) : Odd (Nat.digits (b + i) n).length := by
    obtain ⟨⟨hlo, hhi⟩, hpal⟩ := facts i hi
    rcases Nat.even_or_odd (Nat.digits (b + i) n).length with he | ho
    · rcases (Nat.dvd_prime hn).mp (even_palindrome_dvd_succ hpal he) with heq | heq <;> omega
    · exact ho
  refine ⟨?_, hodd⟩
  by_contra! hshort
  have hthree (i : ℕ) (hi : i < 4) : (Nat.digits (b + i) n).length = 3 := by
    obtain ⟨⟨hlo, hhi⟩, _⟩ := facts i hi
    have htwo := (Nat.lt_digits_length_iff (k := 1) (by omega : 1 < b + i) n).mpr
      (by simpa using (show b + i ≤ n by omega))
    have hupper := digit_length_antitone (N := n) (by omega : 1 < b) (by omega : b ≤ b+i)
    obtain ⟨t, ht⟩ := hodd i hi
    omega
  have des (i : ℕ) (hi : i < 4) := three_digit_description (by omega : 2 ≤ b + i)
    hn.ne_zero (facts i hi).2 (hthree i hi)
  obtain ⟨a, c, ha0, ha, hc0, hc, e0⟩ := des 0 (by decide)
  obtain ⟨A, C, hA0, hA, hC0, hC, e1⟩ := des 1 (by decide)
  obtain ⟨D, E, hD0, hD, hE0, hE, e2⟩ := des 2 (by decide)
  obtain ⟨F, H, hF0, hF, hH0, hH, e3⟩ := des 3 (by decide)
  simp only [Nat.add_zero] at ha hc e0
  push_cast at hA hC e1 hD hE e2 hF hH e3
  have hbZ : (1 : ℤ) < b := by exact_mod_cast (show 1 < b by omega)
  have first := adjacent_three_digit hbZ ha0 ha hc0 hc hA0 hA hC0 hC (e0.symm.trans e1)
  have second := adjacent_three_digit (b := (b : ℤ) + 1) (by omega) hA0 hA hC0 hC hD0
    (by omega) hE0 (by omega) (by simpa [add_assoc] using e1.symm.trans e2)
  have third := adjacent_three_digit (b := (b : ℤ) + 2) (by omega) hD0 hD hE0 hE hF0
    (by omega) hH0 (by omega) (by simpa [add_assoc] using e2.symm.trans e3)
  rcases first <;> rcases second <;> rcases third <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333512.main := by
  intro hregular hdrop
  constructor
  · intro n k b hk heq
    have hbound : b + 2 ≤ b + k - 1 := by omega
    have hprime := prime_of_interval hbound heq
    have hmem (i : ℕ) (hi : i < 4) : b + i ∈ palBases n := by
      rw [heq, Finset.mem_Icc]; omega
    have hbase (i : ℕ) (hi : i < 4) :=
      Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem i hi)).1
    have hb : 2 ≤ b := by simpa using (hbase 0 (by decide)).1
    have hpal (i : ℕ) (hi : i < 4) :=
      (Finset.mem_filter.mp (hmem i hi)).2
    obtain ⟨h5, hodd⟩ := four_prime_lengths hprime hmem
    have monotone (a c : ℕ) (ha : 2 ≤ a) (hac : a ≤ c) :
        (Nat.digits c n).length ≤ (Nat.digits a n).length := by
      apply (Nat.digits_length_le_iff (by omega : 1 < c) n).mpr
      exact (Nat.lt_base_pow_length_digits (by omega : 1 < a)).trans_le (Nat.pow_le_pow_left hac _)
    by_cases hlast : (Nat.digits (b + 3) n).length = (Nat.digits b n).length
    · apply hregular n b _ hprime hb h5 (by simpa using hodd 0 (by decide)) _ hpal
      intro i hi
      have := monotone b (b + i) hb (by omega)
      have := monotone (b + i) (b + 3) (by omega) (by omega)
      omega
    · have hhi := monotone b (b + 3) hb (by omega)
      obtain ⟨s, hs⟩ := hodd 3 (by decide)
      obtain ⟨t, ht⟩ := hodd 0 (by decide)
      simp only [Nat.add_zero] at ht
      have hlast2 : 1 < (Nat.digits (b + 3) n).length := by
        apply (Nat.lt_digits_length_iff (by omega : 1 < b + 3) n).mpr
        rw [pow_one]
        have := (hbase 3 (by decide)).2
        omega
      exact hdrop n b hprime hb h5 (by omega) (by omega) hodd hpal
  · intro n b heq
    exact prime_of_interval (le_refl _) heq

end OMA.R_oeis_a333512_R1
