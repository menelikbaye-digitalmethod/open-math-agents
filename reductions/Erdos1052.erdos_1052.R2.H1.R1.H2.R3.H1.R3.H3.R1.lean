import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3

/-! Removing two distinct simple odd primes gives a finite divisor test for their common
cofactor. The missing odd prime powers in its unitary divisor sum measure exactly what
these two primes together supply to the repeated part. The prime-power product formula
for the unitary divisor sum is given by M. V. Subbarao and L. J. Warren in
Unitary Perfect Numbers (1966), section 1. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2

/-- All sufficiently large repeated odd prime powers of an admissible cofactor are
fully present in its unitary divisor sum. Admissibility is tested on a single finite
list of divisor pairs, entirely in terms of the cofactor. -/
def H1 : Prop := ∃ Q : ℕ, ∀ m : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun q => q ≠ 2 ∧ m.factorization q = 1)).card →
  let U := ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)
  let D := 2 * m - U
  (∃ t ∈ (2 * m * U).divisors, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ 2 ∧ r ≠ 2 ∧ p ≠ r ∧
    ¬p ∣ m ∧ ¬r ∣ m ∧ D * p = U + t ∧ D * r = U + (2 * m * U) / t) →
  ∀ q ∈ m.primeFactors, q ≠ 2 → 2 ≤ m.factorization q → Q < q →
    q ^ m.factorization q ∣ U

/-- At each fixed odd prime the shortfall of the unitary divisor sum has bounded
order. The bound may depend arbitrarily on the prime. -/
def H2 : Prop := ∀ q : ℕ, ∃ L : ℕ, ∀ m : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun s => s ≠ 2 ∧ m.factorization s = 1)).card →
  let U := ∏ s ∈ m.primeFactors, (1 + s ^ m.factorization s)
  let D := 2 * m - U
  (∃ t ∈ (2 * m * U).divisors, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ 2 ∧ r ≠ 2 ∧ p ≠ r ∧
    ¬p ∣ m ∧ ¬r ∣ m ∧ D * p = U + t ∧ D * r = U + (2 * m * U) / t) →
  q ∈ m.primeFactors → q ≠ 2 → 2 ≤ m.factorization q → m.factorization q ≤ U.factorization q + L

/-- A pair of integral factors of a computable positive number records the two
removed primes. All subtractions in the construction are strictly positive. -/
theorem divisor_pair {m U p r : ℕ} (hm : 0 < m) (hu : 0 < U)
    (h : U * (p + 1) * (r + 1) = 2 * m * p * r) :
    let D := 2 * m - U
    ∃ t ∈ (2 * m * U).divisors, D * p = U + t ∧ D * r = U + (2 * m * U) / t := by
  let D := 2 * m - U
  change ∃ t ∈ (2 * m * U).divisors, D * p = U + t ∧ D * r = U + (2 * m * U) / t
  have hlt : U < 2 * m := by
    by_contra! hc
    have hc' := Nat.mul_le_mul_right (p * r) hc
    nlinarith [hc']
  have hd : D + U = 2 * m := Nat.sub_add_cancel hlt.le
  have he : D * p * r = U * (p + r + 1) := by
    nlinarith [congrArg (fun a : ℕ => a * p * r) hd]
  have hxp : U < D * p := by
    by_contra! hc
    nlinarith [Nat.mul_le_mul_right r hc]
  have hyr : U < D * r := by
    by_contra! hc
    nlinarith [Nat.mul_le_mul_right p hc]
  let x := D * p - U
  let y := D * r - U
  have hx : x + U = D * p := Nat.sub_add_cancel hxp.le
  have hy : y + U = D * r := Nat.sub_add_cancel hyr.le
  have hxy : x * y = 2 * m * U := by
    apply Nat.add_right_cancel (m := U * (D * p + D * r))
    calc
      x * y + U * (D * p + D * r) = (x + U) * (y + U) + U ^ 2 := by rw [← hx, ← hy]; ring
      _ = D * (D * p * r) + U ^ 2 := by rw [hx, hy]; ring
      _ = (D + U) * U + U * (D * p + D * r) := by rw [he]; ring
      _ = 2 * m * U + U * (D * p + D * r) := by rw [hd]
  have hxpos : 0 < x := Nat.sub_pos_of_lt hxp
  refine ⟨x, Nat.mem_divisors.mpr ⟨⟨y, hxy.symm⟩, by positivity⟩, ?_, ?_⟩
  · omega
  · rw [← hxy, Nat.mul_div_cancel_left _ hxpos]
    omega

/-- Every admissible divisor pair returns the product identity, so the finite test
also rules out cofactors that admit no two-prime completion. -/
theorem balance_of_pair {m U t p r : ℕ} (hu : 0 < U) (ht : t ∈ (2 * m * U).divisors)
    (hp : (2 * m - U) * p = U + t) (hr : (2 * m - U) * r = U + 2 * m * U / t) :
    U * (p + 1) * (r + 1) = 2 * m * p * r := by
  let D := 2 * m - U
  change D * p = _ at hp
  change D * r = _ at hr
  have hdpos : 0 < D := by
    by_contra! hz
    have hz' : D = 0 := by omega
    rw [hz', zero_mul] at hp
    omega
  have hd : D + U = 2 * m := Nat.sub_add_cancel (by have := Nat.sub_pos_iff_lt.mp hdpos; omega)
  let s := 2 * m * U / t
  have hts : t * s = 2 * m * U := Nat.mul_div_cancel' (Nat.mem_divisors.mp ht).1
  change D * r = U + s at hr
  have he : D * (D * p * r) = D * (U * (p + r + 1)) := by
    apply Nat.add_right_cancel (m := U ^ 2)
    calc
      D * (D * p * r) + U ^ 2 = (U + t) * (U + s) + U ^ 2 := by rw [← hp, ← hr]; ring
      _ = U * (U + t) + U * (U + s) + t * s := by ring
      _ = D * (U * (p + r + 1)) + U ^ 2 := by rw [← hp, ← hr, hts, ← hd]; ring
  have he' := Nat.eq_of_mul_eq_mul_left hdpos he
  nlinarith [he', congrArg (fun a : ℕ => a * p * r) hd]

private theorem adjoin_simple_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬p ∣ m) :
    (∏ q ∈ (m * p).primeFactors, (1 + q ^ (m * p).factorization q)) =
      (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) * (p + 1) := by
  have hpn : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hm.ne' hp.ne_zero, hp.primeFactors, union_comm, singleton_union, prod_insert hpn]
  have hself : (m * p).factorization p = 1 := by
    simp [Nat.factorization_mul hm.ne' hp.ne_zero, hp.factorization, Nat.factorization_eq_zero_of_not_dvd hpm]
  have hkeep : (∏ q ∈ m.primeFactors, (1 + q ^ (m * p).factorization q)) =
      ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q) := by
    apply prod_congr rfl
    intro q hq
    have hne : q ≠ p := fun h => hpn (h ▸ hq)
    simp [Nat.factorization_mul hm.ne' hp.ne_zero, hp.factorization, Finsupp.single_eq_of_ne hne]
  rw [hself, pow_one, hkeep, Nat.add_comm 1 p, mul_comm]

/-- The divisor test produces a genuine unitary perfect number whenever the two
recovered numbers are distinct primes outside the cofactor. -/
theorem perfect_from_pair {m p r t : ℕ} (hm : 0 < m) (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hpm : ¬p ∣ m) (hrm : ¬r ∣ m) :
    let U := ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)
    let D := 2 * m - U
    t ∈ (2 * m * U).divisors → D * p = U + t → D * r = U + 2 * m * U / t →
    Erdos1052.IsUnitaryPerfect (m * p * r) := by
  let U := ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)
  change t ∈ (2 * m * U).divisors → (2 * m - U) * p = U + t →
    (2 * m - U) * r = U + 2 * m * U / t → Erdos1052.IsUnitaryPerfect (m * p * r)
  intro ht htp htr
  have hu : 0 < U := prod_pos (fun q hq => by positivity)
  have hb := balance_of_pair hu ht htp htr
  have hnr : ¬r ∣ m * p := by
    intro hd
    rcases hr.dvd_mul.mp hd with hd | hd
    · exact hrm hd
    · exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm
  have hmp := Nat.mul_pos hm hp.pos
  have hn := Nat.mul_pos hmp hr.pos
  have hs := sum_udiv_eq_prod hn.ne'
  rw [adjoin_simple_prime hmp hr hnr, adjoin_simple_prime hm hp hpm] at hs
  change _ = U * (p + 1) * (r + 1) at hs
  rw [sum_udiv_eq_sum_proper_add hn.ne', hb] at hs
  refine ⟨?_, hn⟩
  rw [show 2 * m * p * r = m * p * r + m * p * r by ring] at hs
  omega

/-- At an odd prime of the cofactor the full difference of the two valuations is
the combined valuation of the two removed primes' shifts. -/
theorem valuation_balance {m U p r q : ℕ} (hm : 0 < m) (hu : 0 < U)
    (hp : p.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) (hqr : q ≠ r)
    (h : U * (p + 1) * (r + 1) = 2 * m * p * r) :
    U.factorization q + (p + 1).factorization q + (r + 1).factorization q = m.factorization q := by
  have he := congrArg (fun a : ℕ => a.factorization q) h
  have hp0 := hp.ne_zero
  have hr0 := hr.ne_zero
  change (U * (p + 1) * (r + 1)).factorization q = (2 * m * p * r).factorization q at he
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply,
    hp.factorization, hr.factorization, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne hqp, Finsupp.single_eq_of_ne hqr,
    Finsupp.single_eq_of_ne hq2, add_zero, zero_add] at he
  exact he

/-- The larger removed prime occurs exactly once in U. After choosing it from U's
prime factors, the smaller one is recovered by a single exact division. -/
theorem recover_smaller {m U p r : ℕ} (hm : 0 < m) (hu : 0 < U)
    (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hlt : p < r)
    (hrm : ¬r ∣ m) (h : U * (p + 1) * (r + 1) = 2 * m * p * r) :
    U.factorization r = 1 ∧ 0 < 2 * m * r - U * (r + 1) ∧
      U * (r + 1) / (2 * m * r - U * (r + 1)) = p := by
  have hgap : p + 1 < r := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hr.odd_of_ne_two hr2
    omega
  have hnp : ¬r ∣ p + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hgap
  have hnr : ¬r ∣ r + 1 := by
    intro hdvd
    exact hr.not_dvd_one (by simpa using Nat.dvd_sub hdvd (dvd_refl r))
  have hp0 := hp.ne_zero
  have hr0 := hr.ne_zero
  have hf := congrArg (fun a : ℕ => a.factorization r) h
  change (U * (p + 1) * (r + 1)).factorization r = (2 * m * p * r).factorization r at hf
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnp, Nat.factorization_eq_zero_of_not_dvd hnr,
    Nat.factorization_eq_zero_of_not_dvd hrm, hp.factorization, hr.factorization,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hlt.ne', Finsupp.single_eq_of_ne hr2,
    Finsupp.single_eq_same, add_zero, zero_add] at hf
  let s := U * (r + 1)
  let K := 2 * m * r
  have hs : 0 < s := Nat.mul_pos hu (Nat.succ_pos _)
  have he : s * (p + 1) = K * p := by dsimp [s, K]; linear_combination h
  have hk : s < K := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_right p hle]
  have he' : (K - s) * p = s := by
    have hadd := Nat.sub_add_cancel hk.le
    nlinarith [congrArg (fun a : ℕ => a * p) hadd]
  refine ⟨hf, Nat.sub_pos_of_lt hk, ?_⟩
  change s / (K - s) = p
  calc
    s / (K - s) = ((K - s) * p) / (K - s) := congrArg (fun t : ℕ => t / (K - s)) he'.symm
    _ = p := Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hk)

private theorem product_remove_two (A : Finset ℕ) (f : ℕ → ℕ) {p r : ℕ}
    (hp : p ∈ A) (hr : r ∈ A) (hne : r ≠ p) :
    (∏ q ∈ (A.erase p).erase r, f q) * f r * f p = ∏ q ∈ A, f q := by
  rw [prod_erase_mul _ _ (mem_erase.mpr ⟨hne, hr⟩), prod_erase_mul _ _ hp]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3.H3 := by
  classical
  rintro ⟨Q, cut⟩ localBound _ _
  unfold H2 at localBound
  choose L hL using localBound
  -- The index zero is omitted so the common multiple is positive for every choice of bounds.
  let B := ∏ q ∈ Icc 1 Q, q ^ L q
  refine ⟨B, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
  let c := ∏ q ∈ R, q ^ n.factorization q
  change 4 ≤ S.card → ∀ p ∈ S, c.gcd (p + 1) ≤ B
  intro hs p hpS
  obtain ⟨r, hrS, hrp⟩ := S.exists_mem_ne (by omega) p
  obtain ⟨hpn, hp2, hpe⟩ := mem_filter.mp hpS
  obtain ⟨hrn, hr2, hre⟩ := mem_filter.mp hrS
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hr := Nat.prime_of_mem_primeFactors hrn
  let F := (n.primeFactors.erase p).erase r
  let m := ∏ q ∈ F, q ^ n.factorization q
  let U := ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)
  have hF : F ⊆ n.primeFactors := fun q hq => (mem_erase.mp (mem_erase.mp hq).2).2
  have hm : 0 < m := Nat.pos_of_ne_zero (ppart_ne_zero hF)
  have hu : 0 < U := prod_pos (fun q hq => by positivity)
  have hms : m.primeFactors = F := primeFactors_ppart hF
  have hmf (q : ℕ) : m.factorization q = if q ∈ F then n.factorization q else 0 :=
    factorization_ppart hF q
  have hpm : ¬p ∣ m := by
    intro h
    have hmem := (Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp, h⟩
    rw [hms] at hmem
    exact (mem_erase.mp (mem_erase.mp hmem).2).1 rfl
  have hrm : ¬r ∣ m := by
    intro h
    have hmem := (Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hr, h⟩
    rw [hms] at hmem
    exact (mem_erase.mp hmem).1 rfl
  have hsmall : 2 ≤ (m.primeFactors.filter (fun s => s ≠ 2 ∧ m.factorization s = 1)).card := by
    have hh : (S.erase p).erase r ⊆ m.primeFactors.filter (fun s => s ≠ 2 ∧ m.factorization s = 1) := by
      intro q hq
      obtain ⟨hqr, hq'⟩ := mem_erase.mp hq
      obtain ⟨hqp, hqs⟩ := mem_erase.mp hq'
      obtain ⟨hqn, hq2, hqe⟩ := mem_filter.mp hqs
      have hqF : q ∈ F := mem_erase.mpr ⟨hqr, mem_erase.mpr ⟨hqp, hqn⟩⟩
      exact mem_filter.mpr ⟨hms.symm ▸ hqF, hq2, by rw [hmf, if_pos hqF, hqe]⟩
    have hl := card_le_card hh
    rw [card_erase_of_mem (mem_erase.mpr ⟨hrp, hrS⟩), card_erase_of_mem hpS] at hl
    omega
  have hnprod : m * r * p = n := by
    have he := product_remove_two n.primeFactors (fun q => q ^ n.factorization q) hpn hrn hrp
    simpa [m, F, hre, hpe, prod_primeFactors_pow_self hn.2.ne'] using he
  have hUprod : U * (r + 1) * (p + 1) = 2 * n := by
    have he := product_remove_two n.primeFactors (fun q => 1 + q ^ n.factorization q) hpn hrn hrp
    have huF : U = ∏ q ∈ F, (1 + q ^ n.factorization q) := by
      change (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = _
      rw [hms]
      exact prod_congr rfl (fun q hq => by rw [hmf, if_pos hq])
    have htot := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
    rw [huF]
    simpa [F, hre, hpe, Nat.add_comm] using he.trans htot
  have hbal : U * (p + 1) * (r + 1) = 2 * m * p * r := by
    rw [← hnprod] at hUprod
    linear_combination hUprod
  obtain ⟨t, ht, htp, htr⟩ := divisor_pair hm hu hbal
  have htest : ∃ t ∈ (2 * m * U).divisors, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ 2 ∧ r ≠ 2 ∧ p ≠ r ∧
      ¬p ∣ m ∧ ¬r ∣ m ∧ (2 * m - U) * p = U + t ∧ (2 * m - U) * r = U + (2 * m * U) / t :=
    ⟨t, ht, p, r, hp, hr, hp2, hr2, Ne.symm hrp, hpm, hrm, htp, htr⟩
  have hB : 0 < B := prod_pos fun q hq => pow_pos (by have := (mem_Icc.mp hq).1; omega) _
  have hgpos := Nat.gcd_pos_of_pos_right c (Nat.succ_pos p)
  apply Nat.le_of_dvd hB
  apply (Nat.factorization_le_iff_dvd hgpos.ne' hB.ne').mp
  intro q
  have hgc := ((Nat.factorization_le_iff_dvd hgpos.ne' (ppart_ne_zero (filter_subset _ _))).mpr
    (Nat.gcd_dvd_left c (p + 1))) q
  have hc (q : ℕ) : c.factorization q = if q ∈ R then n.factorization q else 0 :=
    factorization_ppart (filter_subset _ _) q
  by_cases hqR : q ∈ R
  · obtain ⟨hqn, hq2, hqe⟩ := mem_filter.mp hqR
    have hq := Nat.prime_of_mem_primeFactors hqn
    have hqp : q ≠ p := by rintro rfl; exact hqe hpe
    have hqr : q ≠ r := by rintro rfl; exact hqe hre
    have hqF : q ∈ F := mem_erase.mpr ⟨hqr, mem_erase.mpr ⟨hqp, hqn⟩⟩
    have hqm : q ∈ m.primeFactors := hms.symm ▸ hqF
    have hqv : 2 ≤ m.factorization q := by
      have hnq : 0 < n.factorization q := (hq.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hqn)
      rw [hmf, if_pos hqF]
      omega
    have hv := valuation_balance hm hu hp hr hq2 hqp hqr hbal
    have hgp := ((Nat.factorization_le_iff_dvd hgpos.ne' (Nat.succ_ne_zero p)).mpr (Nat.gcd_dvd_right c (p + 1))) q
    change (c.gcd (p + 1)).factorization q ≤ (p + 1).factorization q at hgp
    by_cases hQ : q ≤ Q
    · have hcap := hL q m hm hsmall htest hqm hq2 hqv
      change m.factorization q ≤ U.factorization q + L q at hcap
      have hb : q ^ L q ∣ B := dvd_prod_of_mem (fun q => q ^ L q) (mem_Icc.mpr ⟨hq.one_le, hQ⟩)
      have he := (hq.pow_dvd_iff_le_factorization hB.ne').mp hb
      exact hgp.trans ((show (p + 1).factorization q ≤ L q by omega).trans he)
    · have hdvd := cut m hm hsmall htest q hqm hq2 hqv (by omega)
      have he := (hq.pow_dvd_iff_le_factorization hu.ne').mp hdvd
      exact hgp.trans ((show (p + 1).factorization q ≤ 0 by omega).trans (Nat.zero_le _))
  · rw [hc, if_neg hqR] at hgc
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1
