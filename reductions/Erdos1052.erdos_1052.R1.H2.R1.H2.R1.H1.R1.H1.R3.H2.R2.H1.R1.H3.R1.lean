import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H1_R1

/-!
Split the step on which of 274177 and 137089 is repeated and on the dyadic level of its
exponent e. The product of the shifted prime powers 1 + p^(v_p(n)) equals 2n, so when e is
an odd multiple of d every odd prime factor of z^d + 1 divides n. Primes below 2100 are
simple and primes below 152 other than 2, 3, 5, 7, 19 and 31 are absent.
For z = 274177 this rules out e an odd multiple of 2 (5 also divides 1 + 19, so 25 divides n),
16 (97), 32 (193, then 97) and 64 (257, then 43).
For z = 137089 with 274177 simple it rules out odd e (5 again), odd multiples of 2 (109),
4 (313, 157, then 79), 16 (97), 64 (274177 then also divides 1 + 2^a, so it is repeated)
and 128 (257, then 43).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)

/-- 274177 is repeated with odd exponent; then 137089 is repeated too. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    274177 ∈ S → n.factorization 274177 % 2 = 1 → 137089 ∈ S →
    let a := padicValNat 2 n
    ∀ p ∈ a.primeFactors, p%3=2 → p∣2^a+1 →
    (∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p) →
    ∀q∈S, q%3=2 → q∣2^a+1 → ¬q∣a → ¬q∣2^(a/p)+1 → Odd ((2^a+1).factorization q) →
    256*p^(a.factorization p)∣q-1 → 512*p+1≤q →
    (∃r∈n.primeFactors,n.factorization r=1 ∧ r∣2^a+1 ∧ ¬r∣2^(a/p)+1 ∧
      256*p^(a.factorization p)∣r-1 ∧ (256*p^(a.factorization p)+2)*q≤r+1) → p≤A

/-- 274177 is repeated with exponent an odd multiple of 4 or 8, or a multiple of 128. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    274177 ∈ S → (n.factorization 274177 % 8 = 4 ∨ n.factorization 274177 % 16 = 8 ∨ 128 ∣ n.factorization 274177) →
    let a := padicValNat 2 n
    ∀ p ∈ a.primeFactors, p%3=2 → p∣2^a+1 →
    (∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p) →
    ∀q∈S, q%3=2 → q∣2^a+1 → ¬q∣a → ¬q∣2^(a/p)+1 → Odd ((2^a+1).factorization q) →
    256*p^(a.factorization p)∣q-1 → 512*p+1≤q →
    (∃r∈n.primeFactors,n.factorization r=1 ∧ r∣2^a+1 ∧ ¬r∣2^(a/p)+1 ∧
      256*p^(a.factorization p)∣r-1 ∧ (256*p^(a.factorization p)+2)*q≤r+1) → p≤A

/-- Only 137089 is repeated, with exponent an odd multiple of 8 or 32. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S → 274177 ∉ S → (n.factorization 137089 % 16 = 8 ∨ n.factorization 137089 % 64 = 32) →
    let a := padicValNat 2 n
    ∀ p ∈ a.primeFactors, p%3=2 → p∣2^a+1 →
    (∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p) →
    ∀q∈S, q%3=2 → q∣2^a+1 → ¬q∣a → ¬q∣2^(a/p)+1 → Odd ((2^a+1).factorization q) →
    256*p^(a.factorization p)∣q-1 → 512*p+1≤q →
    (∃r∈n.primeFactors,n.factorization r=1 ∧ r∣2^a+1 ∧ ¬r∣2^(a/p)+1 ∧
      256*p^(a.factorization p)∣r-1 ∧ (256*p^(a.factorization p)+2)*q≤r+1) → p≤A

/-- Only 137089 is repeated, with exponent a multiple of 256. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S → 274177 ∉ S → 256 ∣ n.factorization 137089 →
    let a := padicValNat 2 n
    ∀ p ∈ a.primeFactors, p%3=2 → p∣2^a+1 →
    (∀t∈a.primeFactors,t%3=2 → t∣2^a+1 → t≤p) →
    ∀q∈S, q%3=2 → q∣2^a+1 → ¬q∣a → ¬q∣2^(a/p)+1 → Odd ((2^a+1).factorization q) →
    256*p^(a.factorization p)∣q-1 → 512*p+1≤q →
    (∃r∈n.primeFactors,n.factorization r=1 ∧ r∣2^a+1 ∧ ¬r∣2^(a/p)+1 ∧
      256*p^(a.factorization p)∣r-1 ∧ (256*p^(a.factorization p)+2)*q≤r+1) → p≤A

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

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H1_R1.H3 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩ ⟨A₄, h₄⟩
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hor a p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have absent {p : ℕ} (hp : p.Prime) (hlt : p < 152)
      (hne : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31)) :
      ¬ p ∣ n :=
    fun hd => hne (hsmall p hp hd hlt)
  have geS := adm_ge_2100 (N := S) (fun p hp => ⟨((hS p).mp hp).1, hsize p hp⟩) hprod
  have noSquare {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 2100) : ¬ p ^ 2 ∣ n :=
    fun hd => (Nat.not_le_of_lt hlt) (geS p ((hS p).mpr ⟨hp, h2, hd⟩))
  have smallOne {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 2100) (hd : p ∣ n) :
      n.factorization p = 1 := exponent_one hn.2.ne' hp hd (noSquare hp h2 hlt)
  have pfS {z : ℕ} (hz : z ∈ S) : z ∈ n.primeFactors :=
    mem ((hS _).mp hz).1 ((dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hS _).mp hz).2.2)
  have successor {p r : ℕ} (hp : p.Prime) (hd : p ∣ n) (he : n.factorization p = 1)
      (hc : r.Coprime 2) (hr : r ∣ 1 + p) : r ∣ n :=
    shift_divisor hn (mem hp hd) hc (by simpa only [he, pow_one] using hr)
  have five {z : ℕ} (hz : z ∈ n.primeFactors) (hz19 : z ≠ 19)
      (h5z : 5 ∣ 1 + z ^ n.factorization z) : False := by
    apply noSquare (p := 5) (by norm_num) (by decide) (by decide)
    exact square_of_two_shifts hn hz (mem (by norm_num) h19) (Ne.symm hz19) (by decide) h5z
      (by rw [smallOne (by norm_num) (by decide) (by decide) h19]; decide)
  by_cases hP : 274177 ∈ S
  · let e := n.factorization 274177
    have forced {d r : ℕ} (he : e % (2 * d) = d) (hodd : r.Coprime 2)
        (hcert : r ∣ 274177 ^ d + 1) : r ∣ n :=
      shift_divisor hn (pfS hP) hodd (dvd_shift_of_class he hcert)
    by_cases h1 : e % 2 = 1
    · have hq : 137089 ∣ n := forced (d := 1) h1 (by decide) (by decide)
      have hqS : 137089 ∈ S := by
        by_contra hx
        have one : n.factorization 137089 = 1 := exponent_one hn.2.ne' (by norm_num) hq
          (fun sq => hx ((hS _).mpr ⟨by norm_num, by decide, sq⟩))
        exact five (mem (by norm_num) hq) (by decide) (by rw [one]; decide)
      exact (h₁ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP h1 hqS p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8).trans ((le_max_left A₁ A₂).trans (le_max_left ..))
    have two : 2 ∣ e := double_dvd (d := 1) (one_dvd _) h1
    have nTwo : e % 4 ≠ 2 := fun h => five (pfS hP) (by decide) (dvd_shift_of_class (d := 2) h (by decide))
    by_cases h4' : e % 8 = 4
    · exact (h₂ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP (Or.inl h4') p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8).trans ((le_max_right A₁ A₂).trans (le_max_left ..))
    have eight : 8 ∣ e := double_dvd (double_dvd two nTwo) h4'
    by_cases h8 : e % 16 = 8
    · exact (h₂ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP (Or.inr (Or.inl h8)) p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8).trans ((le_max_right A₁ A₂).trans (le_max_left ..))
    have n16 : e % 32 ≠ 16 := fun h =>
      absent (p := 97) (by norm_num) (by decide) (by decide) (forced (d := 16) h (by decide) (by decide))
    have n32 : e % 64 ≠ 32 := fun h => by
      have hx : 193 ∣ n := forced (d := 32) h (by decide) (by decide)
      exact absent (p := 97) (by norm_num) (by decide) (by decide)
        (successor (by norm_num) hx (smallOne (by norm_num) (by decide) (by decide) hx)
          (by decide) (by decide))
    have n64 : e % 128 ≠ 64 := fun h => by
      have hx : 257 ∣ n := forced (d := 64) h (by decide) (by decide)
      exact absent (p := 43) (by norm_num) (by decide) (by decide)
        (successor (by norm_num) hx (smallOne (by norm_num) (by decide) (by decide) hx)
          (by decide) (by decide))
    have big : 128 ∣ e := double_dvd (double_dvd (double_dvd (double_dvd eight h8) n16) n32) n64
    exact (h₂ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP (Or.inr (Or.inr big)) p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8).trans ((le_max_right A₁ A₂).trans (le_max_left ..))
  · have hQ2 : 137089 ∈ S := hor.resolve_left hP
    let e := n.factorization 137089
    have forced {d r : ℕ} (he : e % (2 * d) = d) (hodd : r.Coprime 2)
        (hcert : r ∣ 137089 ^ d + 1) : r ∣ n :=
      shift_divisor hn (pfS hQ2) hodd (dvd_shift_of_class he hcert)
    have n1 : e % 2 ≠ 1 := fun h => five (pfS hQ2) (by decide) (dvd_shift_of_class (d := 1) h (by decide))
    have n2 : e % 4 ≠ 2 := fun h =>
      absent (p := 109) (by norm_num) (by decide) (by decide) (forced (d := 2) h (by decide) (by decide))
    have n4 : e % 8 ≠ 4 := fun h => by
      have hx : 313 ∣ n := forced (d := 4) h (by decide) (by decide)
      have hy : 157 ∣ n := successor (by norm_num) hx (smallOne (by norm_num) (by decide) (by decide) hx)
        (by decide) (by decide)
      exact absent (p := 79) (by norm_num) (by decide) (by decide)
        (successor (by norm_num) hy (smallOne (by norm_num) (by decide) (by decide) hy)
          (by decide) (by decide))
    have eight : 8 ∣ e := double_dvd (double_dvd (double_dvd (d := 1) (one_dvd _) n1) n2) n4
    by_cases h8 : e % 16 = 8
    · exact (h₃ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hQ2 hP (Or.inl h8) p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8).trans ((le_max_left A₃ A₄).trans (le_max_right ..))
    have n16 : e % 32 ≠ 16 := fun h =>
      absent (p := 97) (by norm_num) (by decide) (by decide) (forced (d := 16) h (by decide) (by decide))
    have t32 : 32 ∣ e := double_dvd (double_dvd eight h8) n16
    by_cases h32' : e % 64 = 32
    · exact (h₃ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hQ2 hP (Or.inr h32') p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8).trans ((le_max_left A₃ A₄).trans (le_max_right ..))
    have n64 : e % 128 ≠ 64 := by
      intro h
      have ha' : n.factorization 2 % 128 = 64 := by
        simpa only [Nat.factorization_def n Nat.prime_two] using ha
      have hlo := Nat.mod_le (n.factorization 2) 128
      rw [ha'] at hlo
      have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos ((by decide : 0 < 64).trans_le hlo).ne'
      have hsq : 274177 ^ 2 ∣ n := square_of_two_shifts hn (pfS hQ2) (mem Nat.prime_two h2n)
        (by decide) (by decide) (dvd_shift_of_class (d := 64) h (by decide))
        (dvd_shift_of_class (p := 2) (d := 64) ha' (by decide))
      exact hP ((hS 274177).mpr ⟨by norm_num, by decide, hsq⟩)
    have n128 : e % 256 ≠ 128 := fun h => by
      have hx : 257 ∣ n := forced (d := 128) h (by decide) (by decide)
      exact absent (p := 43) (by norm_num) (by decide) (by decide)
        (successor (by norm_num) hx (smallOne (by norm_num) (by decide) (by decide) hx)
          (by decide) (by decide))
    have big : 256 ∣ e := double_dvd (double_dvd (double_dvd t32 h32') n64) n128
    exact (h₄ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hQ2 hP big p hp t1 t2 t3 qq hqq u1 u2 u3 u4 u5 u6 u7 u8).trans ((le_max_right A₃ A₄).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H1_R1_H3_R1
