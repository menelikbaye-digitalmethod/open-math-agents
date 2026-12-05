import OMAReductions.R_mo_268590_R2

/-!
# Equal-length palindromes in four consecutive bases: lengths 3 and 5 and the even lengths

Target: `OMA.R_mo_268590_R2.H1`, no number is a palindrome with the same number of digits in the
four bases `b, b+1, b+2, b+3`.

Proved here, for every base `b ≥ 2`:

* every even length is impossible (an even-length palindrome in base `B` is divisible by `B + 1`,
  so its last digit in base `B + 1` is zero);
* length three is impossible;
* length five is impossible.

Method for the lengths three and five. Write the number in base `B` (digits `a, c, a` or
`a, c, m, c, a`) and in base `B + 1` (digits `a', c', a'` or `a', c', m', c', a'`). Expand the
second form in powers of `B`. Its coefficients are fixed linear forms in the digits, for example
`2a'+2c'+m'`, `4a'+4c'+2m'`, `6a'+3c'+m'`, `4a'+c'`, `a'` for five digits. Comparing with the
base-`B` digits gives one carry per position, and each carry is bounded by a constant. For a
fixed choice of carries the relation between the two digit strings is linear in the digits and
in `B`. Only 2 carry patterns are possible for three digits and only 12 for five digits. A number
that is a palindrome in four consecutive bases gives three such steps, and every combination of
patterns is contradictory by linear arithmetic (`omega`): for five digits one pair of patterns
out of 144 is consistent for the first two steps, and no third step follows it.

Left open: length seven (`H1`) and odd lengths from nine on (`H2`).

The parity lemmas are the ones of `reductions/mo-268590.R2.lean` (@PanoramicaSystems, adapted there
from @wtho704), which are private in that file. The two transitions for three digits agree with
the ones in `reductions/mo-268590.R1.lean`; the proof here is by carries in `ℕ`.
-/

namespace OMA.R_mo_268590_R2_H1_R1

open OMA.S_mo_268590

private lemma even_palindrome_dvd_succ {b N : ℕ} (h : NontrivPalindrome b N)
    (he : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  let dig := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))
  have hp : dig.Palindrome := (List.Palindrome.of_reverse_eq h.2).map _
  have he' : Even dig.length := by simpa [dig] using he
  have hdiv : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hdiv, Nat.ofDigits_neg_one]
  refine ⟨0, (show dig.alternatingSum = 0 from ?_)⟩
  have hrev := dig.alternatingSum_reverse
  rw [hp.reverse_eq, pow_succ', he'.neg_one_pow, mul_one, neg_one_zsmul] at hrev
  exact eq_zero_of_neg_eq hrev.symm

private lemma palindrome_ne_zero {b N : ℕ} (h : NontrivPalindrome b N) : N ≠ 0 := by
  intro hN
  simpa [hN] using h.1

private lemma odd_length_of_next_palindrome {b N : ℕ} (hb : 2 ≤ b)
    (h : NontrivPalindrome b N) (hnext : NontrivPalindrome (b + 1) N) :
    Odd (Nat.digits b N).length := by
  rcases Nat.even_or_odd (Nat.digits b N).length with he | ho
  · exfalso
    have hdiv := even_palindrome_dvd_succ h he
    have hn := palindrome_ne_zero hnext
    have hhead : (Nat.digits (b + 1) N).head! = 0 := by
      rw [Nat.head!_digits (by omega : b + 1 ≠ 1), Nat.mod_eq_zero_of_dvd hdiv]
    have hlast := congrArg List.head? hnext.2
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn)] at hlast
    exact Nat.getLast_digit_ne_zero (b + 1) hn ((List.head!_of_head? hlast.symm).symm.trans hhead)
  · exact ho

/-- Quotient and remainder are unique. -/
private lemma euclid_unique {B q r q' r' : ℕ} (h : r + B * q = r' + B * q')
    (hr : r < B) (hr' : r' < B) : r = r' ∧ q = q' := by
  have hq : q = q' := by
    rcases Nat.lt_trichotomy q q' with hlt | heq | hgt
    · have h1 : B * (q + 1) ≤ B * q' := Nat.mul_le_mul_left B hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · exact heq
    · have h1 : B * (q' + 1) ≤ B * q := Nat.mul_le_mul_left B hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  subst hq
  exact ⟨by omega, rfl⟩

/-- A three-digit palindrome in base `B` is `a + B (c + B a)` with `1 ≤ a < B` and `c < B`. -/
private lemma three_digit_description {B N : ℕ} (hB : 2 ≤ B)
    (hrev : (Nat.digits B N).reverse = Nat.digits B N)
    (hl : (Nat.digits B N).length = 3) :
    ∃ a c : ℕ, 1 ≤ a ∧ a < B ∧ c < B ∧ N = a + B * (c + B * a) := by
  obtain ⟨hpos, -⟩ := CoffeeMonkey.palindrome_ends (p := 2) hB (by omega) hl hrev
  obtain ⟨a, c, a', hd⟩ := List.length_eq_three.mp hl
  have he : a' = a := by
    have h := hrev
    rw [hd] at h
    simpa using congrArg List.head? h
  rw [he] at hd
  have hab : a < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hcb : c < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hN : N = a + B * (c + B * a) := by
    rw [← Nat.ofDigits_digits B N, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  have hmod : N % B = a := by
    rw [hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab]
  exact ⟨a, c, by omega, hab, hcb, hN⟩

/-- Two three-digit palindromes of the same number in the bases `B` and `B + 1`: comparing the
digits with carries leaves two transitions. -/
private lemma trans3 {B a c a' c' : ℕ} (ha0 : 1 ≤ a) (ha : a < B) (hc : c < B)
    (ha' : a' < B + 1) (hc' : c' < B + 1)
    (h : a + B * (c + B * a) = a' + (B + 1) * (c' + (B + 1) * a')) :
    (a = a' + 1 ∧ c = a + 1 ∧ c' + a = B + 2) ∨
      (a + 1 = B ∧ c = 0 ∧ a' + 3 = B ∧ c' = 5) := by
  obtain ⟨t, r, hr, he⟩ : ∃ t r : ℕ, r < B ∧ 2 * a' + c' = r + B * t :=
    ⟨(2 * a' + c') / B, (2 * a' + c') % B, Nat.mod_lt _ (by omega),
      (Nat.mod_add_div _ _).symm⟩
  have h1 : a + B * (c + B * a) = r + B * (t + (2 * a' + c') + B * a') := by
    have hexp : a' + (B + 1) * (c' + (B + 1) * a') =
        (2 * a' + c') + B * ((2 * a' + c') + B * a') := by ring
    rw [h, hexp, he]
    ring
  obtain ⟨h2, h3⟩ := euclid_unique h1 ha hr
  obtain ⟨s, r2, hr2, he2⟩ : ∃ s r2 : ℕ, r2 < B ∧ t + (2 * a' + c') = r2 + B * s :=
    ⟨(t + (2 * a' + c')) / B, (t + (2 * a' + c')) % B, Nat.mod_lt _ (by omega),
      (Nat.mod_add_div _ _).symm⟩
  have h4 : c + B * a = r2 + B * (s + a') := by
    rw [h3, he2]
    ring
  obtain ⟨h5, h6⟩ := euclid_unique h4 hc hr2
  subst h2
  subst h5
  have ht : t ≤ 3 := by
    by_contra hcon
    have hm : B * 4 ≤ B * t := Nat.mul_le_mul_left B (by omega)
    omega
  have hs : s ≤ 4 := by
    by_contra hcon
    have hm : B * 5 ≤ B * s := Nat.mul_le_mul_left B (by omega)
    omega
  interval_cases t <;> interval_cases s <;> omega

/-- No number is a three-digit palindrome in four consecutive bases. -/
private lemma no_three {N b : ℕ} (hb : 2 ≤ b)
    (hl : ∀ i < 4, (Nat.digits (b + i) N).length = 3)
    (hpal : ∀ i < 4, NontrivPalindrome (b + i) N) : False := by
  obtain ⟨a0, c0, ha0, hab0, hc0, e0⟩ := three_digit_description (B := b) hb
    (by simpa using (hpal 0 (by decide)).2) (by simpa using hl 0 (by decide))
  obtain ⟨a1, c1, ha1, hab1, hc1, e1⟩ := three_digit_description (B := b + 1) (by omega)
    (hpal 1 (by decide)).2 (hl 1 (by decide))
  obtain ⟨a2, c2, ha2, hab2, hc2, e2⟩ := three_digit_description (B := b + 2) (by omega)
    (hpal 2 (by decide)).2 (hl 2 (by decide))
  obtain ⟨a3, c3, -, hab3, hc3, e3⟩ := three_digit_description (B := b + 3) (by omega)
    (hpal 3 (by decide)).2 (hl 3 (by decide))
  have t0 := trans3 (B := b) ha0 hab0 hc0 hab1 hc1 (e0.symm.trans e1)
  have t1 := trans3 (B := b + 1) ha1 hab1 hc1 (by omega) (by omega)
    (show a1 + (b + 1) * (c1 + (b + 1) * a1) = a2 + (b + 1 + 1) * (c2 + (b + 1 + 1) * a2) from
      e1.symm.trans e2)
  have t2 := trans3 (B := b + 2) ha2 hab2 hc2 (by omega) (by omega)
    (show a2 + (b + 2) * (c2 + (b + 2) * a2) = a3 + (b + 2 + 1) * (c3 + (b + 2 + 1) * a3) from
      e2.symm.trans e3)
  rcases t0 with h | h <;> rcases t1 with h' | h' <;> rcases t2 with h'' | h'' <;> omega

/-- A list of length five. -/
private lemma length_five {l : List ℕ} (hl : l.length = 5) :
    ∃ x0 x1 x2 x3 x4 : ℕ, l = [x0, x1, x2, x3, x4] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, l⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, rfl⟩
    | simp at hl

/-- A five-digit palindrome in base `B` is `a + B (c + B (m + B (c + B a)))` with `1 ≤ a < B`
and `c, m < B`. -/
private lemma five_digit_description {B N : ℕ} (hB : 2 ≤ B)
    (hrev : (Nat.digits B N).reverse = Nat.digits B N)
    (hl : (Nat.digits B N).length = 5) :
    ∃ a c m : ℕ, 1 ≤ a ∧ a < B ∧ c < B ∧ m < B ∧
      N = a + B * (c + B * (m + B * (c + B * a))) := by
  obtain ⟨hpos, -⟩ := CoffeeMonkey.palindrome_ends (p := 4) hB (by omega) hl hrev
  obtain ⟨a, c, m, c', a', hd⟩ := length_five hl
  have he : a' = a ∧ c' = c := by
    have h := hrev
    rw [hd] at h
    simp at h
    omega
  rw [he.1, he.2] at hd
  have hab : a < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hcb : c < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hmb : m < B := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hN : N = a + B * (c + B * (m + B * (c + B * a))) := by
    rw [← Nat.ofDigits_digits B N, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  have hmod : N % B = a := by
    rw [hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab]
  exact ⟨a, c, m, by omega, hab, hcb, hmb, hN⟩

set_option maxHeartbeats 8000000 in
/-- Two five-digit palindromes of the same number in the bases `B` and `B + 1`. In powers of `B`
the second one has the coefficients `2a'+2c'+m'`, `4a'+4c'+2m'`, `6a'+3c'+m'`, `4a'+c'`, `a'`.
Comparing with the digits `a, c, m, c, a` gives four carries `t1, t2, t3, t4`, and only twelve
carry patterns are possible. -/
private lemma trans5 {B a c m a' c' m' : ℕ} (ha0 : 1 ≤ a) (ha : a < B) (hc : c < B) (hm : m < B)
    (ha'0 : 1 ≤ a') (ha' : a' < B + 1) (hc' : c' < B + 1) (hm' : m' < B + 1)
    (h : a + B * (c + B * (m + B * (c + B * a))) =
      a' + (B + 1) * (c' + (B + 1) * (m' + (B + 1) * (c' + (B + 1) * a')))) :
    ∃ t1 t2 t3 t4 : ℕ,
      ((t1 = 1 ∧ t2 = 2 ∧ t3 = 3 ∧ t4 = 1) ∨ (t1 = 1 ∧ t2 = 3 ∧ t3 = 3 ∧ t4 = 2) ∨ (t1 = 1 ∧ t2 = 3 ∧ t3 = 4 ∧ t4 = 2) ∨
        (t1 = 2 ∧ t2 = 4 ∧ t3 = 3 ∧ t4 = 1) ∨ (t1 = 2 ∧ t2 = 4 ∧ t3 = 4 ∧ t4 = 1) ∨ (t1 = 2 ∧ t2 = 5 ∧ t3 = 4 ∧ t4 = 2) ∨
        (t1 = 2 ∧ t2 = 5 ∧ t3 = 5 ∧ t4 = 2) ∨ (t1 = 2 ∧ t2 = 5 ∧ t3 = 6 ∧ t4 = 3) ∨ (t1 = 2 ∧ t2 = 6 ∧ t3 = 6 ∧ t4 = 4) ∨
        (t1 = 3 ∧ t2 = 7 ∧ t3 = 6 ∧ t4 = 3) ∨ (t1 = 3 ∧ t2 = 7 ∧ t3 = 7 ∧ t4 = 3) ∨ (t1 = 3 ∧ t2 = 8 ∧ t3 = 8 ∧ t4 = 4)) ∧
      2 * a' + 2 * c' + m' = a + B * t1 ∧
      t1 + (4 * a' + 4 * c' + 2 * m') = c + B * t2 ∧
      t2 + (6 * a' + 3 * c' + m') = m + B * t3 ∧
      t3 + (4 * a' + c') = c + B * t4 ∧
      a = t4 + a' := by
  have hexp : a' + (B + 1) * (c' + (B + 1) * (m' + (B + 1) * (c' + (B + 1) * a'))) =
      (2 * a' + 2 * c' + m') + B * ((4 * a' + 4 * c' + 2 * m') +
        B * ((6 * a' + 3 * c' + m') + B * ((4 * a' + c') + B * a'))) := by ring
  obtain ⟨t1, r1, hr1, he1⟩ : ∃ t r : ℕ, r < B ∧ 2 * a' + 2 * c' + m' = r + B * t :=
    ⟨(2 * a' + 2 * c' + m') / B, (2 * a' + 2 * c' + m') % B, Nat.mod_lt _ (by omega),
      (Nat.mod_add_div _ _).symm⟩
  have h1 : a + B * (c + B * (m + B * (c + B * a))) =
      r1 + B * (t1 + (4 * a' + 4 * c' + 2 * m') +
        B * ((6 * a' + 3 * c' + m') + B * ((4 * a' + c') + B * a'))) := by
    rw [h, hexp, he1]
    ring
  obtain ⟨hq1, h2⟩ := euclid_unique h1 ha hr1
  obtain ⟨t2, r2, hr2, he2⟩ : ∃ t r : ℕ, r < B ∧ t1 + (4 * a' + 4 * c' + 2 * m') = r + B * t :=
    ⟨(t1 + (4 * a' + 4 * c' + 2 * m')) / B, (t1 + (4 * a' + 4 * c' + 2 * m')) % B,
      Nat.mod_lt _ (by omega), (Nat.mod_add_div _ _).symm⟩
  have h3 : c + B * (m + B * (c + B * a)) =
      r2 + B * (t2 + (6 * a' + 3 * c' + m') + B * ((4 * a' + c') + B * a')) := by
    rw [h2, he2]
    ring
  obtain ⟨hq2, h4⟩ := euclid_unique h3 hc hr2
  obtain ⟨t3, r3, hr3, he3⟩ : ∃ t r : ℕ, r < B ∧ t2 + (6 * a' + 3 * c' + m') = r + B * t :=
    ⟨(t2 + (6 * a' + 3 * c' + m')) / B, (t2 + (6 * a' + 3 * c' + m')) % B,
      Nat.mod_lt _ (by omega), (Nat.mod_add_div _ _).symm⟩
  have h5 : m + B * (c + B * a) = r3 + B * (t3 + (4 * a' + c') + B * a') := by
    rw [h4, he3]
    ring
  obtain ⟨hq3, h6⟩ := euclid_unique h5 hm hr3
  obtain ⟨t4, r4, hr4, he4⟩ : ∃ t r : ℕ, r < B ∧ t3 + (4 * a' + c') = r + B * t :=
    ⟨(t3 + (4 * a' + c')) / B, (t3 + (4 * a' + c')) % B,
      Nat.mod_lt _ (by omega), (Nat.mod_add_div _ _).symm⟩
  have h7 : c + B * a = r4 + B * (t4 + a') := by
    rw [h6, he4]
    ring
  obtain ⟨hq4, h9⟩ := euclid_unique h7 hc hr4
  subst hq1
  subst hq2
  subst hq3
  rw [← hq4] at he4
  have ht1 : t1 ≤ 5 := by
    by_contra hcon
    have hmul : B * 6 ≤ B * t1 := Nat.mul_le_mul_left B (by omega)
    omega
  have ht2 : t2 ≤ 12 := by
    by_contra hcon
    have hmul : B * 13 ≤ B * t2 := Nat.mul_le_mul_left B (by omega)
    omega
  have ht3 : t3 ≤ 16 := by
    by_contra hcon
    have hmul : B * 17 ≤ B * t3 := Nat.mul_le_mul_left B (by omega)
    omega
  have ht4 : t4 ≤ 13 := by
    by_contra hcon
    have hmul : B * 14 ≤ B * t4 := Nat.mul_le_mul_left B (by omega)
    omega
  clear hr4 hq4 h1 h2 h3 h4 h5 h6 h7 hexp h
  interval_cases t1 <;> interval_cases t2 <;>
    first
    | (exfalso; clear he3 he4 h9 ht3 ht4 hm; omega)
    | (interval_cases t3 <;>
        first
        | (exfalso; clear he4 h9 ht4; omega)
        | (interval_cases t4 <;>
            first
            | (exfalso; omega)
            | exact ⟨_, _, _, _, by decide, he1, he2, he3, he4, h9⟩))

set_option maxHeartbeats 8000000 in
/-- No number is a five-digit palindrome in four consecutive bases. Of the 144 pairs of carry
patterns for the first two steps only one is consistent, and no third step follows it. -/
private lemma no_five {N b : ℕ} (hb : 2 ≤ b)
    (hl : ∀ i < 4, (Nat.digits (b + i) N).length = 5)
    (hpal : ∀ i < 4, NontrivPalindrome (b + i) N) : False := by
  obtain ⟨a0, c0, m0, ha0, hab0, hc0, hm0, e0⟩ := five_digit_description (B := b) hb
    (by simpa using (hpal 0 (by decide)).2) (by simpa using hl 0 (by decide))
  obtain ⟨a1, c1, m1, ha1, hab1, hc1, hm1, e1⟩ := five_digit_description (B := b + 1) (by omega)
    (hpal 1 (by decide)).2 (hl 1 (by decide))
  obtain ⟨a2, c2, m2, ha2, hab2, hc2, hm2, e2⟩ := five_digit_description (B := b + 2) (by omega)
    (hpal 2 (by decide)).2 (hl 2 (by decide))
  obtain ⟨a3, c3, m3, ha3, hab3, hc3, hm3, e3⟩ := five_digit_description (B := b + 3) (by omega)
    (hpal 3 (by decide)).2 (hl 3 (by decide))
  obtain ⟨s1, s2, s3, s4, hs, f1, f2, f3, f4, f5⟩ :=
    trans5 (B := b) ha0 hab0 hc0 hm0 ha1 hab1 hc1 hm1 (e0.symm.trans e1)
  obtain ⟨u1, u2, u3, u4, hu, g1, g2, g3, g4, g5⟩ :=
    trans5 (B := b + 1) ha1 hab1 hc1 hm1 ha2 (by omega) (by omega) (by omega)
      (show a1 + (b + 1) * (c1 + (b + 1) * (m1 + (b + 1) * (c1 + (b + 1) * a1))) =
        a2 + (b + 1 + 1) * (c2 + (b + 1 + 1) * (m2 + (b + 1 + 1) * (c2 + (b + 1 + 1) * a2))) from e1.symm.trans e2)
  obtain ⟨v1, v2, v3, v4, hv, k1, k2, k3, k4, k5⟩ :=
    trans5 (B := b + 2) ha2 hab2 hc2 hm2 ha3 (by omega) (by omega) (by omega)
      (show a2 + (b + 2) * (c2 + (b + 2) * (m2 + (b + 2) * (c2 + (b + 2) * a2))) =
        a3 + (b + 2 + 1) * (c3 + (b + 2 + 1) * (m3 + (b + 2 + 1) * (c3 + (b + 2 + 1) * a3))) from e2.symm.trans e3)
  clear e0 e1 e2 e3 hl hpal
  rcases hs with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hu with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    first
    | omega
    | (rcases hv with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      omega)

/-- Seven digits: no number is a seven-digit palindrome in four consecutive bases. -/
def H1 : Prop :=
  ∀ N b : ℕ, 2 ≤ b →
    (∀ i < 4, (Nat.digits (b + i) N).length = 7) →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

/-- An odd number of digits, at least nine, the same in the four bases. -/
def H2 : Prop :=
  ∀ N b k : ℕ, 2 ≤ b → 4 ≤ k →
    (∀ i < 4, (Nat.digits (b + i) N).length = 2 * k + 1) →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R2.H1 := by
  intro h7 h9 N b hb hlen hpal
  have hodd : Odd (Nat.digits b N).length :=
    odd_length_of_next_palindrome hb (by simpa using hpal 0 (by decide)) (hpal 1 (by decide))
  obtain ⟨k, hk⟩ := hodd
  have h2 : 2 ≤ (Nat.digits b N).length := by simpa using (hpal 0 (by decide)).1
  have hl (i : ℕ) (hi : i < 4) : (Nat.digits (b + i) N).length = 2 * k + 1 :=
    (hlen i hi).trans hk
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · exact no_three hb (fun i hi => by have := hl i hi; omega) hpal
      · exact no_five hb (fun i hi => by have := hl i hi; omega) hpal
    · exact h7 N b hb (fun i hi => by have := hl i hi; omega) hpal
  · exact h9 N b k hb hk4 hl hpal

end OMA.R_mo_268590_R2_H1_R1
