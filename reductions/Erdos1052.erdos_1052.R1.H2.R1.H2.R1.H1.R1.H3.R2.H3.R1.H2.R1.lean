import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

/-! Separating prime divisors of the binary component from the remaining odd primes
gives a square-root criterion when the exponent of two is 128 modulo 256. For the
unitary product formula see M. V. Subbarao and L. J. Warren. The nonseed argument for a
different family in board PR #44798 also isolates primes from the binary component.
Here Cauchy–Schwarz controls their complement through a mean-square estimate. The converse below shows the two child bounds preserve the original scope. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul card_primeFactors_le)

/-- The number of simple odd primes outside the binary component may grow at the square-root scale. -/
def H1 : Prop := ∃ X : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    607 ∣ n →
    2 ≤ S.card →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ^ 8 ∣ n ∧ (274177 ^ 4 ∣ n ∨ 137089 ^ 8 ∣ n)) →
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 16 ∣ n ∧
      (5704689200685129054721 ^ 8 ∣ n ∨ 407477800048937789623 ^ 4 ∣ n)) →
    padicValNat 2 n % 42656 ≠ 21328 → padicValNat 2 n % 38272 ≠ 19136 →
    padicValNat 2 n % 26880 ≠ 13440 →
    padicValNat 2 n % 256 = 128 → 3 ≤ S.card →
    let a := padicValNat 2 n
    ((n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2 ^ a + 1 ∧ n.factorization q = 1)).card ^ 2 ≤ a + X

/-- The mean square of the local binary valuations away from the binary component
admits a fixed linear upper bound with slope strictly below one. -/
def H2 : Prop := ∃ k Y : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    607 ∣ n →
    2 ≤ S.card →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ^ 8 ∣ n ∧ (274177 ^ 4 ∣ n ∨ 137089 ^ 8 ∣ n)) →
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 16 ∣ n ∧
      (5704689200685129054721 ^ 8 ∣ n ∨ 407477800048937789623 ^ 4 ∣ n)) →
    padicValNat 2 n % 42656 ≠ 21328 → padicValNat 2 n % 38272 ≠ 19136 →
    padicValNat 2 n % 26880 ≠ 13440 →
    padicValNat 2 n % 256 = 128 → 3 ≤ S.card →
    let a := padicValNat 2 n
    let E := (n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2 ^ a + 1)
    (k + 1) * (∑ q ∈ E, (if q % 4 = 3 ∧ Odd (n.factorization q)
      then (q + 1).factorization 2 else 1) ^ 2) ≤ E.card * (k * a + Y)

/-- Each prime divisor of the binary component is one modulo 256. -/
theorem order_in_seed {a q : ℕ} (ha : a % 256 = 128) (hq : q.Prime) (hq2 : q ≠ 2)
    (hseed : q ∣ 2 ^ a + 1) : 256 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hqgt : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hqgt) hd
  have hm : (-1 : ZMod q) ≠ 1 := by intro he; apply htwo; linear_combination -he
  have he : a = (a / 128) * 128 := by omega
  let x := (2 : ZMod q) ^ (a / 128)
  have hx : x ^ 128 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
    push_cast at hz
    change ((2 : ZMod q) ^ (a / 128)) ^ 128 = -1
    rw [← pow_mul, ← he]
    linear_combination hz
  have h128 : x ^ 2 ^ 7 ≠ 1 := by change x ^ 128 ≠ 1; rw [hx]; exact hm
  have h256 : x ^ 2 ^ (7 + 1) = 1 := by
    change x ^ (128 * 2) = 1
    rw [pow_mul, hx]; norm_num
  have ho : orderOf x = 256 := orderOf_eq_prime_pow h128 h256
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ htwo))

/-- The seed count has arbitrarily small linear slope in the binary exponent. -/
theorem seed_count {a : ℕ} {B : Finset ℕ} (hB : B ⊆ (2 ^ a + 1).primeFactors) (L : ℕ) :
    L * B.card ≤ a + 1 + L * 2 ^ L := by
  let small := B.filter (fun q => q < 2 ^ L)
  let large := B.filter (fun q => ¬q < 2 ^ L)
  have hsmall : small.card ≤ 2 ^ L := by
    have hsub : small ⊆ range (2 ^ L) := fun q hq => mem_range.mpr (mem_filter.mp hq).2
    simpa using card_le_card hsub
  have hlarge : (2 : ℕ) ^ (L * large.card) ≤ 2 ^ (a + 1) := by
    have hsub : large ⊆ (2 ^ a + 1).primeFactors := fun q hq => hB (mem_filter.mp hq).1
    calc
      (2 : ℕ) ^ (L * large.card) = ∏ _q ∈ large, (2 : ℕ) ^ L := by rw [prod_const, pow_mul]
      _ ≤ ∏ q ∈ large, q := prod_le_prod' (fun q hq => Nat.le_of_not_gt (mem_filter.mp hq).2)
      _ ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
      _ ≤ 2 ^ (a + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ a := by positivity
        omega
  have hcount : L * large.card ≤ a + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlarge
  have hc : small.card + large.card = B.card := card_filter_add_card_filter_not _
  rw [← hc, Nat.mul_add]
  linarith [Nat.mul_le_mul_left L hsmall]

private theorem val_one {x : ℕ} (h : x % 4 = 1) : (1 + x).factorization 2 = 1 := by
  have hdiv : 2 ∣ 1 + x := by omega
  have hnot : ¬(2 ^ 2) ∣ 1 + x := by omega
  have h1 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 1+x ≠ 0)).mp hdiv
  have h2 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+x ≠ 0)).mpr hnot
  omega

private theorem pow_mod_four {q e : ℕ} (h : q % 4 = 1) : q ^ e % 4 = 1 := by
  have he := Nat.ModEq.pow e (show q ≡ 1 [MOD 4] from h)
  simpa [Nat.ModEq] using he

private theorem even_power_mod_four {q e : ℕ} (hq : Odd q) (he : Even e) : q ^ e % 4 = 1 := by
  obtain ⟨k, hk⟩ := he
  have hc : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨t, ht⟩ := hq; omega
  have hs : q ^ 2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]; rcases hc with hc | hc <;> rw [hc]
  rw [show e = 2 * k by omega, pow_mul]
  exact pow_mod_four hs

/-- For odd q and an odd exponent the quotient by q+1 is odd. -/
theorem odd_quotient {q e : ℕ} (hq : Odd q) (he : Odd e) :
    ∃ d : ℕ, Odd d ∧ q ^ e + 1 = (q + 1) * d := by
  obtain ⟨k, hk⟩ := he
  subst e
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨d, hd, heq⟩ := ih
    obtain ⟨u, hu⟩ := hq
    refine ⟨d + q ^ (2*k+1) * (2*u), ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hd
      exact ⟨w + q ^ (2*k+1)*u, by rw [hw]; ring⟩
    · have hs : q ^ (2 * (k + 1) + 1) = q ^ (2*k+1) * q ^ 2 := by rw [← pow_add]; congr 1
      have hsquare : q ^ 2 = 1 + (q+1)*(2*u) := by rw [hu]; ring
      rw [hs, hsquare]
      calc
        _ = (q ^ (2*k+1) + 1) + (q+1)*(q^(2*k+1)*(2*u)) := by ring
        _ = _ := by rw [heq]; ring

theorem weight_of_odd {q e : ℕ} (hq : Odd q) (he : Odd e) :
    (1 + q ^ e).factorization 2 = (q + 1).factorization 2 := by
  obtain ⟨d, hd, heq⟩ := odd_quotient hq he
  have hd0 : d ≠ 0 := by obtain ⟨t, ht⟩ := hd; omega
  have hn2 : ¬2 ∣ d := by obtain ⟨t, ht⟩ := hd; omega
  rw [Nat.add_comm, heq, Nat.factorization_mul (by omega) hd0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn2, add_zero]

/-- The charge contributed by a prime power depends only on the successor of its prime
when its exponent is odd. All other odd prime powers contribute one. -/
private theorem local_charge {q e : ℕ} (hq : Odd q) :
    (1 + q ^ e).factorization 2 =
      (if q % 4 = 3 ∧ Odd e then (q + 1).factorization 2 else 1) := by
  by_cases he : Odd e
  · by_cases h3 : q % 4 = 3
    · simp [h3, he, weight_of_odd hq he]
    · have h1 : q % 4 = 1 := by obtain ⟨u, hu⟩ := hq; omega
      simp [h3, val_one (pow_mod_four (e := e) h1)]
  · have hev : Even e := Nat.not_odd_iff_even.mp he
    simp [he, val_one (even_power_mod_four hq hev)]

private theorem charge_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) :
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let B := P.filter (fun q => q ∣ 2 ^ a + 1)
    let E := P.filter (fun q => ¬q ∣ 2 ^ a + 1)
    a+1 = B.card + ∑ q ∈ E, (1 + q ^ n.factorization q).factorization 2 := by
  let a := padicValNat 2 n
  let w := fun q : ℕ => (1 + q ^ n.factorization q).factorization 2
  let P := n.primeFactors.erase 2
  let B := P.filter (fun q => q ∣ 2 ^ a + 1)
  let E := P.filter (fun q => ¬q ∣ 2 ^ a + 1)
  change a+1 = B.card + ∑ q ∈ E, w q
  have hf : n.factorization 2 = a := Nat.factorization_def _ Nat.prime_two
  have ha0 : a ≠ 0 := by change a % 256 = 128 at ha; omega
  have hb : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (hf.trans_ne ha0)
  have hw2 : w 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    show ¬2 ∣ 1 + 2 ^ n.factorization 2
    omega)
  have htot := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization 2 = (2*n).factorization 2 at htot
  rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, hf] at htot
  have hP : ∑ q ∈ P, w q = a+1 := by
    calc
      _ = ∑ q ∈ n.primeFactors, w q := by
        apply sum_subset (erase_subset _ _)
        intro q hq hout
        by_contra hne
        have h2 : q ≠ 2 := by intro he; subst q; exact hne hw2
        exact hout (mem_erase.mpr ⟨h2, hq⟩)
      _ = a+1 := by simpa [w, Nat.add_comm a 1] using htot
  have hone : ∀ q ∈ B, w q = 1 := by
    intro q hq
    obtain ⟨hp,hd⟩ := mem_filter.mp hq
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hc := order_in_seed ha hprime h2 hd
    have hqge := hprime.two_le
    have hq4 : q % 4 = 1 := by obtain ⟨t,ht⟩ := hc; omega
    exact val_one (pow_mod_four hq4)
  have hB : ∑ q ∈ B, w q = B.card := by rw [sum_congr rfl hone]; simp
  have hBE : (∑ q ∈ B, w q) + (∑ q ∈ E, w q) = ∑ q ∈ P, w q :=
    sum_filter_add_sum_filter_not P _ w
  rw [← hP, ← hBE, hB]

private theorem mean_charge (E : Finset ℕ) (w : ℕ → ℕ) (k a Y : ℕ)
    (hm : (k+1)*(∑ q ∈ E, w q ^ 2) ≤ E.card*(k*a+Y)) :
    ∃ v : ℚ, 0 ≤ v ∧ (k+1 : ℚ)*v^2 ≤ k*a+Y ∧
      ((∑ q ∈ E, w q : ℕ) : ℚ) = E.card*v := by
  by_cases hE : E = ∅
  · subst E
    exact ⟨0, le_rfl, by simp; positivity, by simp⟩
  have hpos : 0 < (E.card : ℚ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hE)
  have hCS : (∑ q ∈ E, w q)^2 ≤ E.card * ∑ q ∈ E, w q^2 := sq_sum_le_card_mul_sum_sq
  have hbound : (k+1)*(∑ q ∈ E, w q)^2 ≤ E.card^2*(k*a+Y) := by
    nlinarith only [Nat.mul_le_mul_left (k+1) hCS, Nat.mul_le_mul_left E.card hm]
  refine ⟨((∑ q ∈ E, w q : ℕ) : ℚ)/E.card, by positivity, ?_, ?_⟩
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hpos), mul_comm (k*a+Y : ℚ)]
    exact_mod_cast hbound
  · field_simp

private theorem combine_counts {a s t v k K X Y C : ℚ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hY : 0 ≤ Y)
    (ht : t ^ 2 ≤ a + X) (hv : (k+1)*v^2 ≤ k*a + Y)
    (hs : (8*(k+1))*s ≤ a+1+C) (hb : a+1 ≤ s + (t+K)*v) :
    a ≤ 1 + C + 4*(k+1)*X + 6*Y + 8*((k+1)*K)^2 := by
  have hv' : v^2 ≤ a+Y := by
    by_contra! h
    have hx := mul_le_mul_of_nonneg_left (show a ≤ v^2 by linarith) hk
    nlinarith only [hv,hx,h,ha]
  have htv : 2*t*v ≤ t^2+v^2 := by nlinarith only [sq_nonneg (t-v)]
  have hKv : 4*(k+1)*K*v ≤ v^2+4*((k+1)*K)^2 := by
    nlinarith only [sq_nonneg (v-2*((k+1)*K))]
  nlinarith only [hk, mul_le_mul_of_nonneg_left hb (show 0≤8*(k+1) by linarith), hs,
    mul_le_mul_of_nonneg_left htv (show 0≤4*(k+1) by linarith),
    mul_le_mul_of_nonneg_left ht (show 0≤4*(k+1) by linarith),
    mul_le_mul_of_nonneg_left hv (by decide : (0:ℚ)≤4),
    mul_le_mul_of_nonneg_left hKv (by decide : (0:ℚ)≤2),
    mul_le_mul_of_nonneg_left hv' (by decide : (0:ℚ)≤2)]

/-- Nonseed primes are either simple, or lie in the repeated support. -/
private theorem count_nonseed {n a : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := n.primeFactors.erase 2
    (P.filter (fun q => ¬q ∣ 2^a+1)).card ≤
      (P.filter (fun q => ¬q ∣ 2^a+1 ∧ n.factorization q=1)).card + S.card := by
  let P := n.primeFactors.erase 2
  let E := P.filter (fun q => ¬q ∣ 2^a+1)
  let T := P.filter (fun q => ¬q ∣ 2^a+1 ∧ n.factorization q=1)
  change E.card ≤ T.card + S.card
  have hsimple : E.filter (fun q => n.factorization q=1) = T := by
    ext q
    simp [E, T, and_assoc]
  have hrepeat : E.filter (fun q => ¬ n.factorization q=1) ⊆ S := by
    intro q hq
    obtain ⟨hqE,he⟩ := mem_filter.mp hq
    obtain ⟨h2,hp⟩ := mem_erase.mp (mem_filter.mp hqE).1
    have hqprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    have hpos := (hqprime.dvd_iff_one_le_factorization hn).mp hd
    exact (hS q).mpr ⟨hqprime, h2, (hqprime.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
  have hpartition := E.card_filter_add_card_filter_not (fun q => n.factorization q=1)
  rw [hsimple] at hpartition
  exact hpartition ▸ Nat.add_le_add_left (card_le_card hrepeat) T.card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H2 := by
  rintro ⟨X,hX⟩ ⟨k,Y,hY⟩
  let K : ℕ := 59649589127497217
  let L := 8*(k+1)
  let C := L*2^L
  refine ⟨1+C+4*(k+1)*X+6*Y+8*((k+1)*K)^2, ?_⟩
  intro n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h607 hcard
    h64 h128 h42656 h38272 h26880 hLayer hRich
  let a := padicValNat 2 n
  let P := n.primeFactors.erase 2
  let B := P.filter (fun q => q ∣ 2^a+1)
  let E := P.filter (fun q => ¬ q ∣ 2^a+1)
  let T := P.filter (fun q => ¬ q ∣ 2^a+1 ∧ n.factorization q=1)
  let w := fun q : ℕ => (1 + q^n.factorization q).factorization 2
  have ht : T.card^2 ≤ a+X :=
    hX n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h607 hcard
      h64 h128 h42656 h38272 h26880 hLayer hRich
  have hm := hY n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
    h607 hcard h64 h128 h42656 h38272 h26880 hLayer hRich
  have hlocal : (∑ q ∈ E, w q ^ 2) =
      ∑ q ∈ E, (if q % 4 = 3 ∧ Odd (n.factorization q) then (q+1).factorization 2 else 1)^2 := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨h2,hp⟩ := mem_erase.mp (mem_filter.mp hq).1
    exact congrArg (· ^ 2) (local_charge ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2))
  have hm' : (k+1)*(∑ q ∈ E, w q ^2) ≤ E.card*(k*a+Y) := by rw [hlocal]; exact hm
  obtain ⟨v,hv0,hv,hsum⟩ := mean_charge E w k a Y hm'
  have hKprime : K.Prime :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.prime_59649589127497217
  have hKd : K ^ 2 ∣ n :=
    (pow_dvd_pow K (by decide : 2 ≤ 16)).trans (h128 hLayer).1
  have hK : K ∈ S := (hS K).mpr ⟨hKprime, by decide, hKd⟩
  have hSbound : S.card ≤ K := by have h := (hsize K hK).2; omega
  have hE : E.card ≤ T.card+K :=
    (count_nonseed (a := a) hS).trans (Nat.add_le_add_left hSbound _)
  have hBsub : B ⊆ (2^a+1).primeFactors := by
    intro q hq
    obtain ⟨hp,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2, hd, by positivity⟩
  have hseed : L*B.card ≤ a+1+C := seed_count hBsub L
  have hbudget : a+1 = B.card + ∑ q ∈ E, w q := charge_budget hn hLayer
  have hE' : (E.card : ℚ) ≤ T.card+(K:ℚ) := by exact_mod_cast hE
  have hbudget' : (a:ℚ)+1 = B.card+((∑ q ∈ E, w q : ℕ):ℚ) := by exact_mod_cast hbudget
  rw [hsum] at hbudget'
  have hb : (a:ℚ)+1 ≤ B.card + (T.card+(K:ℚ))*v :=
    hbudget'.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hE' hv0) _)
  have hs : (8*((k:ℚ)+1))*B.card ≤ (a:ℚ)+1+C := by exact_mod_cast hseed
  have ht' : (T.card:ℚ)^2 ≤ (a:ℚ)+X := by exact_mod_cast ht
  have result := combine_counts (by positivity : (0:ℚ)≤a) (by positivity : (0:ℚ)≤k) (by positivity : (0:ℚ)≤Y) ht' hv hs hb
  exact_mod_cast result

/-- A uniform bound for the binary exponent implies both proposed estimates. -/
theorem converse
    (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H2) : H1 ∧ H2 := by
  obtain ⟨A,hA⟩ := h
  constructor
  · refine ⟨(A+2)^2, ?_⟩
    intro n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h607 hcard
      h64 h128 h42656 h38272 h26880 hLayer hRich
    have ha := hA n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
      h607 hcard h64 h128 h42656 h38272 h26880 hLayer hRich
    let T := (n.primeFactors.erase 2).filter
      (fun q => ¬q ∣ 2^(padicValNat 2 n)+1 ∧ n.factorization q=1)
    have hsub : T ⊆ n.primeFactors := (filter_subset _ _).trans (erase_subset _ _)
    have hT : T.card ≤ A+2 :=
      (card_le_card hsub).trans ((card_primeFactors_le hn).trans (by omega))
    change T.card^2 ≤ padicValNat 2 n + (A+2)^2
    exact (Nat.pow_le_pow_left hT 2).trans (by omega)
  · refine ⟨0,(A+1)^2, ?_⟩
    intro n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h607 hcard
      h64 h128 h42656 h38272 h26880 hLayer hRich
    have ha := hA n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
      h607 hcard h64 h128 h42656 h38272 h26880 hLayer hRich
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let B := P.filter (fun q => q ∣ 2^a+1)
    let E := P.filter (fun q => ¬q ∣ 2^a+1)
    let w := fun q : ℕ => (1+q^n.factorization q).factorization 2
    have hb : a+1 = B.card + ∑ q ∈ E, w q := charge_budget hn hLayer
    have hw : ∀ q ∈ E, w q ≤ A+1 := by
      intro q hq
      have hsingle : w q ≤ ∑ r ∈ E, w r := single_le_sum (fun r _ => Nat.zero_le (w r)) hq
      change a ≤ A at ha
      omega
    change (0+1)*(∑ q ∈ E, (if q%4=3 ∧ Odd (n.factorization q) then
      (q+1).factorization 2 else 1)^2) ≤ E.card * (0*a+(A+1)^2)
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul]
    calc
      _ ≤ ∑ _q ∈ E, (A+1)^2 := by
        apply sum_le_sum
        intro q hq
        obtain ⟨h2,hp⟩ := mem_erase.mp (mem_filter.mp hq).1
        rw [← local_charge ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2)]
        exact Nat.pow_le_pow_left (hw q hq) 2
      _ = _ := by simp


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H2_R1
