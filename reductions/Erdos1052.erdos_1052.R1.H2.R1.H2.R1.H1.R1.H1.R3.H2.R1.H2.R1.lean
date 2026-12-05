import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1

/-!
Let e be the exponent of 137089 in the unitary perfect number n. The product
of the shifted prime powers is 2n. This rules out odd multiples of 1, 2, 4,
16 and 128 for e. For instance, an odd multiple of 4 forces the chain
313, 157, 79. The first two primes are too small to repeat and 79 is excluded.

The three surviving low dyadic levels force additional repeated primes.
The fourth case collects all higher levels.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)

/-- An odd multiple of eight forces a second repeated prime along the chain starting at 2794657. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    n.factorization 137089 % 16 = 8 → n.factorization 137089 % 112 ≠ 56 →
    2794657 ∣ n → (2794657 ∈ S ∨ 1397329 ∈ S) →
    padicValNat 2 n ≤ A

/-- An odd multiple of 32 forces two more repeated primes, both with even exponents. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    n.factorization 137089 % 64 = 32 →
    85121 ∈ S → Even (n.factorization 85121) →
    168449 ∈ S → Even (n.factorization 168449) →
    padicValNat 2 n ≤ A

/-- For an odd multiple of 64, the binary and odd prime powers both supply 274177. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    n.factorization 137089 % 128 = 64 → 274177 ∈ S →
    padicValNat 2 n ≤ A

/-- The remaining exponents are multiples of 256. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    256 ∣ n.factorization 137089 →
    padicValNat 2 n ≤ A

lemma dvd_shift_of_class {p e d r : ℕ} (he : e % (2 * d) = d)
    (hr : r ∣ p ^ d + 1) : r ∣ 1 + p ^ e := by
  let k := e / (2 * d)
  have eqn : e = d * (2 * k + 1) := by
    calc
      e = e % (2 * d) + (2 * d) * k := (Nat.mod_add_div ..).symm
      _ = d * (2 * k + 1) := by rw [he]; ring
  have h := Odd.nat_add_dvd_pow_add_pow (p ^ d) 1 (show Odd (2 * k + 1) from ⟨k, rfl⟩)
  rw [one_pow, ← pow_mul, ← eqn, Nat.add_comm (p ^ e) 1] at h
  exact hr.trans h

lemma shift_divisor {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hodd : r.Coprime 2)
    (hr : r ∣ 1 + p ^ n.factorization p) : r ∣ n := by
  apply hodd.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  exact hr.trans (Finset.dvd_prod_of_mem _ hp)

lemma square_of_two_shifts {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : q ≠ p)
    (hodd : (r ^ 2).Coprime 2)
    (hrp : r ∣ 1 + p ^ n.factorization p) (hrq : r ∣ 1 + q ^ n.factorization q) :
    r ^ 2 ∣ n := by
  apply hodd.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ hp, pow_two]
  exact Nat.mul_dvd_mul hrp (hrq.trans (Finset.dvd_prod_of_mem
    (fun t => 1 + t ^ n.factorization t) (Finset.mem_erase.mpr ⟨hne, hq⟩)))

lemma exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization p := fun h => hs ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma even_exponent_of_forbidden_shift {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : r.Coprime 2) (hd : r ∣ p + 1) (hr : ¬ r ∣ n) :
    Even (n.factorization p) := by
  rcases Nat.even_or_odd (n.factorization p) with h | ⟨k, hk⟩
  · exact h
  · exfalso
    apply hr (shift_divisor hn hp hc _)
    exact dvd_shift_of_class (d := 1) (by omega) (by simpa using hd)

lemma double_dvd {e d : ℕ} (hd : d ∣ e) (miss : e % (2 * d) ≠ d) : 2 * d ∣ e := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact ⟨j, by ring⟩
  · exfalso
    apply miss
    rw [show d * (2 * j + 1) = d + 2 * d * j by ring, Nat.add_mul_mod_self_left]
    rcases Nat.eq_zero_or_pos d with rfl | h
    · decide
    · exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩ ⟨A₄, h₄⟩
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn hns S hS hsize hprod _ h3 h5 h7 h19 hres _ _ h31 hsmall h223 ha h137
  have geS := adm_ge_2100 (N := S) (fun p hp => ⟨((hS p).mp hp).1, hsize p hp⟩) hprod
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have absent {p : ℕ} (hp : p.Prime) (hlt : p < 152)
      (hne : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31)) : ¬ p ∣ n :=
    fun hd => hne (hsmall p hp hd hlt)
  have noSquare {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 2100) : ¬ p ^ 2 ∣ n :=
    fun hd => (Nat.not_le_of_lt hlt) (geS p ((hS p).mpr ⟨hp, h2, hd⟩))
  have smallOne {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 2100) (hd : p ∣ n) :
      n.factorization p = 1 := exponent_one hn.2.ne' hp hd (noSquare hp h2 hlt)
  have h137pf := mem ((hS _).mp h137).1
    ((dvd_pow_self 137089 (by decide : 2 ≠ 0)).trans ((hS _).mp h137).2.2)
  let e := n.factorization 137089
  have forced {d r : ℕ} (he : e % (2 * d) = d) (hodd : r.Coprime 2)
      (hcert : r ∣ 137089 ^ d + 1) : r ∣ n :=
    shift_divisor hn h137pf hodd (dvd_shift_of_class he hcert)
  have successor {p r : ℕ} (hp : p.Prime) (hd : p ∣ n) (he : n.factorization p = 1)
      (hc : r.Coprime 2) (hr : r ∣ 1 + p) : r ∣ n :=
    shift_divisor hn (mem hp hd) hc (by simpa only [he, pow_one] using hr)

  have notOdd : e % 2 ≠ 1 := by
    intro h
    apply noSquare (p := 5) (by norm_num) (by decide) (by decide)
    exact square_of_two_shifts hn h137pf (mem (by norm_num) h19) (by decide) (by decide)
      (dvd_shift_of_class (d := 1) h (by decide))
      (by rw [smallOne (by norm_num) (by decide) (by decide) h19]; decide)
  have notTwo : e % 4 ≠ 2 := fun h =>
    absent (p := 109) (by norm_num) (by decide) (by decide) (forced (d := 2) h (by decide) (by decide))
  have notFour : e % 8 ≠ 4 := by
    intro h
    have h313 : 313 ∣ n := forced (d := 4) h (by decide) (by decide)
    have h157 : 157 ∣ n := successor (by norm_num) h313
      (smallOne (by norm_num) (by decide) (by decide) h313) (by decide) (by decide)
    exact absent (p := 79) (by norm_num) (by decide) (by decide)
      (successor (by norm_num) h157 (smallOne (by norm_num) (by decide) (by decide) h157)
        (by decide) (by decide))
  have notSixteen : e % 32 ≠ 16 := fun h =>
    absent (p := 97) (by norm_num) (by decide) (by decide) (forced (d := 16) h (by decide) (by decide))
  have not128 : e % 256 ≠ 128 := by
    intro h
    have h769 : 769 ∣ n := forced (d := 128) h (by decide) (by decide)
    exact absent (p := 11) (by norm_num) (by decide) (by decide)
      (successor (by norm_num) h769 (smallOne (by norm_num) (by decide) (by decide) h769)
        (by decide) (by decide))

  have two : 2 ∣ e := double_dvd (d := 1) (one_dvd _) notOdd
  have eight : 8 ∣ e := double_dvd (double_dvd two notTwo) notFour
  have cases : e % 16 = 8 ∨ e % 64 = 32 ∨ e % 128 = 64 ∨ 256 ∣ e := by
    by_cases h8 : e % 16 = 8
    · exact Or.inl h8
    by_cases h32 : e % 64 = 32
    · exact Or.inr (Or.inl h32)
    by_cases h64 : e % 128 = 64
    · exact Or.inr (Or.inr (Or.inl h64))
    have h32d : 32 ∣ e := double_dvd (double_dvd eight h8) notSixteen
    exact Or.inr (Or.inr (Or.inr (double_dvd (double_dvd (double_dvd h32d h32) h64) not128)))
  rcases cases with h | h | h | h
  · have hq : 2794657 ∣ n := forced (d := 8) h (by decide) (by decide)
    have h56 : e % 112 ≠ 56 := fun h =>
      absent (p := 113) (by norm_num) (by decide) (by decide) (forced (d := 56) h (by decide) (by decide))
    have pair : 2794657 ∈ S ∨ 1397329 ∈ S := by
      by_contra! hx
      have simple {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) (hnS : p ∉ S) :
          n.factorization p = 1 := exponent_one hn.2.ne' hp hd
        (fun sq => hnS ((hS p).mpr ⟨hp, h2, sq⟩))
      have hr : 1397329 ∣ n := successor (by norm_num) hq
        (simple (by norm_num) (by decide) hq hx.1) (by decide) (by decide)
      exact absent (p := 11) (by norm_num) (by decide) (by decide)
        (successor (by norm_num) hr (simple (by norm_num) (by decide) hr hx.2) (by decide) (by decide))
    exact (h₁ n hn hns S hS hsize hprod h3 h5 h7 h19 hres h31 hsmall h223 ha h137 h h56 hq pair).trans
      ((le_max_left A₁ A₂).trans (le_max_left ..))
  · have repeatEven {p r : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) (hr : r.Prime)
        (hr2 : r ≠ 2) (hrlt : r < 2100) (hc : (r ^ 2).Coprime 2) (hsq : r ^ 2 ∣ p + 1) :
        p ∈ S ∧ Even (n.factorization p) := by
      have ev := even_exponent_of_forbidden_shift hn (mem hp hd) hc hsq (noSquare hr hr2 hrlt)
      have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
      have hge : 2 ≤ n.factorization p := by obtain ⟨k, hk⟩ := ev; omega
      exact ⟨(hS p).mpr ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge⟩, ev⟩
    have hx : 85121 ∣ n := forced (d := 32) h (by decide) (by decide)
    have hy : 168449 ∣ n := forced (d := 32) h (by decide) (by decide)
    obtain ⟨hxS, hxe⟩ := repeatEven (p := 85121) (r := 3) (by norm_num) (by decide) hx
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hyS, hye⟩ := repeatEven (p := 168449) (r := 5) (by norm_num) (by decide) hy
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (h₂ n hn hns S hS hsize hprod h3 h5 h7 h19 hres h31 hsmall h223 ha h137 h hxS hxe hyS hye).trans
      ((le_max_right A₁ A₂).trans (le_max_left ..))
  · have ha' : n.factorization 2 % 128 = 64 := by
      simpa only [Nat.factorization_def n Nat.prime_two] using ha
    have hlo := Nat.mod_le (n.factorization 2) 128
    rw [ha'] at hlo
    have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos ((by decide : 0 < 64).trans_le hlo).ne'
    have hsquare : 274177 ^ 2 ∣ n := square_of_two_shifts hn h137pf (mem Nat.prime_two h2n)
      (by decide) (by decide) (dvd_shift_of_class (d := 64) h (by decide))
      (dvd_shift_of_class (p := 2) (d := 64) ha' (by decide))
    have hx := (hS 274177).mpr ⟨by norm_num, by decide, hsquare⟩
    exact (h₃ n hn hns S hS hsize hprod h3 h5 h7 h19 hres h31 hsmall h223 ha h137 h hx).trans
      ((le_max_left A₃ A₄).trans (le_max_right ..))
  · exact (h₄ n hn hns S hS hsize hprod h3 h5 h7 h19 hres h31 hsmall h223 ha h137 h).trans
      ((le_max_right A₃ A₄).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1
