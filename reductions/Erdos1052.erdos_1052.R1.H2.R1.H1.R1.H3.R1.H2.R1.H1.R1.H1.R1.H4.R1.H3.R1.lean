import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @UlteriorAI

/-!
# The binary budget beyond a Wagstaff prime and its successor

Write a for the binary exponent, p for its prime divisor, and r=(2^p+1)/3.
In all three single-prime cases in #77407, the odd primes dividing neither
2^a+1 nor r+1 supply at least (a-1)/2 units of the exact binary budget.
In the assigned case z^2 divides (r+1)/4. Removing one copy of z preserves
the prime support of that quotient and gains floor(log₂ z) in the estimate.

The two open estimates concern different quantities per unit of a/p. The
first counts odd primes outside both factors. The second sums the shift
valuations in excess of two among those exterior primes of residue 7
modulo 24 with odd exponent and another odd-exponent supplier. The proved
inequality gives p ≤ 4C+2K from bounds C and K. Conversely the two
statistics are each at most a+1, so a bound on p implies bounds of this
form even when the cofactor a/p is unbounded.

The seed-only estimate in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R2
charges powers of two against distinct primes. Here a simple Wagstaff prime
can be removed from the binary factor while its entire odd successor is
included. A redundant factor of that successor gives an additional saving.
The residue restriction is the lemma of @Denyven in #45717.
-/

namespace WagstaffSuccessorBudget

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (odd_seed_residues)

private theorem small_cost {q : ℕ} (res : q % 8 = 1 ∨ q % 8 = 3) (e : ℕ) :
    (1 + q ^ e).factorization 2 ≤ 2 := by
  have residues (j : ℕ) : q ^ j % 8 = 1 ∨ q ^ j % 8 = 3 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rcases res with h' | h' <;> rw [h, h'] <;> decide
  by_contra! h
  have dvd := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show 1 + q ^ e ≠ 0 by omega)).mpr (show 3 ≤ (1 + q ^ e).factorization 2 by omega)
  change 8 ∣ 1 + q ^ e at dvd
  rcases residues e with hq | hq <;> omega

private theorem weight_le_prime {q e : ℕ} (prime : q.Prime) (three : q ≠ 3)
    (res : q % 8 = 1 ∨ q % 8 = 3) (eleven : q = 11 → Even e) :
    2 ^ (2 * (1 + q ^ e).factorization 2) ≤ q := by
  by_cases large : 16 ≤ q
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left 2 (small_cost res e))).trans large
  have nine : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ prime)
  have two := prime.two_le
  have eq : q = 11 := by omega
  obtain ⟨k, hk⟩ := eleven eq
  subst q
  have hp : 11 ^ e % 4 = 1 := by
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have b : (1 + 11 ^ e).factorization 2 ≤ 1 := by
    by_contra! h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization
      (show 1 + 11 ^ e ≠ 0 by omega)).mpr (show 2 ≤ (1 + 11 ^ e).factorization 2 by omega)
    change 4 ∣ 1 + 11 ^ e at hd
    omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 b)).trans (by decide)

private theorem sum_erase_le_with_term (V : Finset ℕ) (b : ℕ → ℕ) (x : ℕ) :
    ∑ q ∈ V, b q ≤ b x + ∑ q ∈ V.erase x, b q := by
  by_cases hx : x ∈ V
  · exact (Finset.add_sum_erase V b hx).symm.le
  · rw [Finset.erase_eq_of_notMem hx]
    omega

/-- The odd primes outside both the binary factor and the successor of r must
provide at least half the binary budget, with additional credit for any d
that can be removed from the odd successor without changing its support. -/
theorem outside_both {n a h r d v : ℕ} (oddA : Odd a) (oddH : Odd h) (rPrime : r.Prime)
    (seed : 3 * r ∣ 2 ^ a + 1) (rmod : r % 24 = 19)
    (succ : r + 1 = 4 * (d * v)) (shift : 2 ^ h + 1 = 3 * (d * v))
    (keep : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ v)
    (eleven : Even (n.factorization 11))
    (budget : a + 1 = ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) :
    let outside := (n.primeFactors.erase 2).filter (fun q => ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1))
    a + Nat.log 2 d ≤ 2 * (∑ q ∈ outside, (1 + q ^ n.factorization q).factorization 2) + 2 := by
  let b := fun q : ℕ => (1 + q ^ n.factorization q).factorization 2
  let T := n.primeFactors.erase 2
  let U := T.filter fun q => q ∣ 2 ^ a + 1 ∨ q ∣ r + 1
  let F := (U.erase 3).erase r
  obtain ⟨m, hm⟩ := seed
  have mpos : 0 < m := by by_contra! t; simp [show m = 0 by omega] at hm
  have vpos : 0 < v := by by_contra! t; simp [show v = 0 by omega] at succ
  have dpos : 0 < d := by by_contra! t; simp [show d = 0 by omega] at succ
  have product_gap : 8 * m * (d * v) < 2 ^ a := by
    have size := Nat.mul_le_mul_right m (show 4 ≤ r by omega)
    nlinarith [congrArg (fun t : ℕ => 2 * m * t) succ]
  have info {q : ℕ} (hq : q ∈ F) : q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ r ∧
      (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1) := by
    obtain ⟨hr, hq⟩ := mem_erase.mp hq
    obtain ⟨h3, hq⟩ := mem_erase.mp hq
    obtain ⟨hq, hdiv⟩ := mem_filter.mp hq
    obtain ⟨h2, hq⟩ := mem_erase.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, h2, h3, hr, hdiv⟩
  have from_succ {q : ℕ} (prime : q.Prime) (two : q ≠ 2) (hd : q ∣ r + 1) :
      q ∣ d * v := by
    have nf : ¬ q ∣ 4 := fun hh => two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      (prime.dvd_of_dvd_pow (n := 2) hh))
    exact (prime.dvd_mul.mp (succ ▸ hd)).resolve_left nf
  have sub : F ⊆ (m * v).primeFactors := by
    intro q hq
    obtain ⟨prime, two, three, nr, hd⟩ := info hq
    refine Nat.mem_primeFactors.mpr ⟨prime, ?_, Nat.mul_ne_zero mpos.ne' vpos.ne'⟩
    apply prime.dvd_mul.mpr
    rcases hd with hs | hs
    · left
      apply (prime.dvd_mul.mp (hm ▸ hs)).resolve_left
      intro dd
      rcases prime.dvd_mul.mp dd with h3 | hr
      · exact three ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp h3)
      · exact nr ((Nat.prime_dvd_prime_iff_eq prime rPrime).mp hr)
    · right
      exact (prime.dvd_mul.mp (from_succ prime two hs)).elim (keep q prime) id
  have weight (q : ℕ) (hq : q ∈ F) : 2 ^ (2 * b q) ≤ q := by
    obtain ⟨prime, two, three, _, hd⟩ := info hq
    apply weight_le_prime prime three _ (fun eq => eq ▸ eleven)
    rcases hd with hs | hs
    · exact odd_seed_residues prime oddA hs
    · apply odd_seed_residues prime oddH
      rw [shift]
      exact dvd_mul_of_dvd_right (from_succ prime two hs) 3
  have charged : 2 ^ (2 * ∑ q ∈ F, b q) ≤ m * v := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_le_prod' weight).trans (Nat.le_of_dvd (Nat.mul_pos mpos vpos)
      ((Finset.prod_dvd_prod_of_subset F _ id sub).trans (Nat.prod_primeFactors_dvd _)))
  have strict : 2 ^ (2 * (∑ q ∈ F, b q) + Nat.log 2 d + 3) < 2 ^ a := by
    rw [pow_add, pow_add]
    calc
      _ ≤ (m * v * d) * 8 := Nat.mul_le_mul_right 8
        (Nat.mul_le_mul charged (Nat.pow_log_le_self 2 dpos.ne'))
      _ = 8 * m * (d * v) := by ring
      _ < _ := product_gap
  have exponent := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp strict
  have bound3 : b 3 ≤ 2 := small_cost (by decide) _
  have boundR : b r ≤ 2 := small_cost (Or.inr (by omega)) _
  have first := sum_erase_le_with_term U b 3
  have second := sum_erase_le_with_term (U.erase 3) b r
  change _ ≤ _ + ∑ q ∈ F, b q at second
  have split : (∑ q ∈ U, b q) + (∑ q ∈ T with ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1), b q) = a + 1 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).trans budget.symm
  change a + Nat.log 2 d ≤ 2 * (∑ q ∈ T with ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1), b q) + 2
  omega

/- Odd and even shift valuations follow UnitaryParity by @rodolfoquint,
   as used in OffSeed in R1.H2.R1.H1.R1.H3.R3.H1.R2. -/
private theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

private theorem even_power_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

/- The exact budget is from R1.H2.R1.H1.R1.H3.R3.two_adic_budget. -/
private lemma two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  have hlhs := congrArg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, h2fac] at hlhs
  rw [← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem]
    at hlhs
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h2
    have := (Nat.dvd_add_iff_left hd).mpr h2
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add] at hlhs
  omega

open Erdos1052ReceiverParity (odd_component_residue_one exponent_odd_of_supplier_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1 (odd_ledger)

/-- This applies to all three single-prime cases of the parent, by taking
d = 1, and to the squared successor by taking d = z and v = w. -/
theorem saturated {n p r d v : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (par : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (p3 : p % 3 = 1) (pa : p ∣ padicValNat 2 n)
    (rp : r.Prime) (rmod : r % 24 = 19) (first : 2 ^ p + 1 = 3 * r)
    (succ : r + 1 = 4 * (d * v)) (shift : 2 ^ (p-2) + 1 = 3 * (d * v))
    (keep : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ v) :
    let a := padicValNat 2 n
    let outside := (n.primeFactors.erase 2).filter (fun q => ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1))
    a + Nat.log 2 d ≤ 2 * (∑ q ∈ outside, (1 + q ^ n.factorization q).factorization 2) + 2 := by
  let a := padicValNat 2 n
  have oa : Odd a := Nat.odd_iff.mpr par
  have op := hp.odd_of_ne_two (by omega : p ≠ 2)
  have oh := Nat.Odd.sub_even hp.two_le op (by decide : Even 2)
  obtain ⟨t, ht⟩ := pa
  have seed : 3 * r ∣ 2 ^ a + 1 := by
    have hat : a = p * t := ht
    have ot := (Nat.odd_mul.mp (hat ▸ oa)).2
    rw [← first, hat, pow_mul]
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (2 ^ p) 1
  have eleven : Even (n.factorization 11) := by
    apply Nat.not_odd_iff_even.mp
    intro odd
    have mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11),
      Nat.dvd_of_factorization_pos odd.pos.ne', hn.2.ne'⟩
    have bad := odd_component_residue_one hn hS h3 par mem (by decide) (by decide) odd
    omega
  exact outside_both oa oh rp seed rmod succ shift keep eleven (two_adic_budget hn oa.pos)

open scoped Classical

/-- Every term above two in the exterior budget comes from an odd-exponent
prime 7 modulo 24. Its supplier is an odd-exponent component other than
3, r, or the even-exponent receiver z. -/
theorem exterior_cost {n r z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (par : padicValNat 2 n % 2 = 1)
    (re : n.factorization r = 1) (ze : n.factorization z % 2 = 0) :
    let a := padicValNat 2 n
    let E := (n.primeFactors.erase 2).filter (fun q => ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1))
    let H := E.filter (fun q => q % 24 = 7 ∧ Odd (n.factorization q) ∧
      ∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ≠ z ∧ s % 3 = 1 ∧
        Odd (n.factorization s) ∧ q ∣ 1 + s ^ n.factorization s)
    (∑ q ∈ E, (1 + q ^ n.factorization q).factorization 2) ≤
      2 * E.card + ∑ q ∈ H, ((q+1).factorization 2 - 2) := by
  classical
  let a := padicValNat 2 n
  let E := (n.primeFactors.erase 2).filter (fun q => ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1))
  let b := fun q : ℕ => (1 + q ^ n.factorization q).factorization 2
  let high := fun q : ℕ => q % 24 = 7 ∧ Odd (n.factorization q) ∧
    ∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ≠ z ∧ s % 3 = 1 ∧
      Odd (n.factorization s) ∧ q ∣ 1 + s ^ n.factorization s
  have cost (q : ℕ) (hq : q ∈ E) :
      b q ≤ 2 + (if high q then (q+1).factorization 2 - 2 else 0) := by
    by_cases lo : b q ≤ 2
    · omega
    obtain ⟨mq, off⟩ := mem_filter.mp hq
    obtain ⟨q2, qm⟩ := mem_erase.mp mq
    have prime := Nat.prime_of_mem_primeFactors qm
    have po := prime.odd_of_ne_two q2
    have val : b q = padicValNat 2 (q ^ n.factorization q + 1) := by
      simp only [b, Nat.factorization_def _ Nat.prime_two, Nat.add_comm]
    have eodd : Odd (n.factorization q) := by
      by_contra no
      have small := even_power_valuation po (Nat.not_odd_iff_even.mp no)
      omega
    have same : b q = (q+1).factorization 2 := by
      rw [val, odd_power_valuation po eodd, Nat.factorization_def _ Nat.prime_two]
    have eight : 8 ∣ q + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr
      (show 3 ≤ (q+1).factorization 2 by omega)
    have residue := odd_component_residue_one hn hS h3 par qm q2 (by omega : q ≠ 3) eodd
    have absent : ¬ q ∣ 2 ^ padicValNat 2 n + 1 := fun hd => off (Or.inl hd)
    have ledger := odd_ledger hn prime q2
    rw [Nat.factorization_eq_zero_of_not_dvd absent, zero_add] at ledger
    have pay := eodd.pos
    rw [ledger] at pay
    obtain ⟨s, sm, positive⟩ := Finset.sum_pos_iff.mp pay
    obtain ⟨s2, sn⟩ := mem_erase.mp sm
    have dvd := (prime.dvd_iff_one_le_factorization
      (show 1 + s ^ n.factorization s ≠ 0 by omega)).mpr positive
    have so := exponent_odd_of_supplier_mod_four prime (by omega) dvd
    have s3 : s ≠ 3 := by
      rintro rfl
      have h4 : q ∣ 4 := by simpa [h3] using dvd
      have bound := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    have sr : s ≠ r := by
      rintro rfl
      exact off (Or.inr (by simpa [re, Nat.add_comm] using dvd))
    have sz : s ≠ z := by
      rintro rfl
      have := Nat.odd_iff.mp so
      omega
    have qual : high q := ⟨by omega, eodd, s, sn, s2, s3, sr, sz,
      odd_component_residue_one hn hS h3 par sn s2 s3 so, so, dvd⟩
    rw [if_pos qual]
    omega
  change (∑ q ∈ E, b q) ≤ 2 * E.card + ∑ q ∈ E.filter high, ((q+1).factorization 2 - 2)
  calc
    _ ≤ ∑ q ∈ E, (2 + if high q then (q+1).factorization 2 - 2 else 0) := sum_le_sum cost
    _ = _ := by
      rw [sum_add_distrib, Finset.sum_filter (s := E) high (fun q => (q+1).factorization 2 - 2)]
      simp [Nat.mul_comm]

/-- Both statistics are at most the entire budget. Consequently bounding the
index p also bounds each statistic divided by its cofactor a/p. -/
theorem statistics_le_total {n a : ℕ} {E H : Finset ℕ}
    (sub : E ⊆ n.primeFactors.erase 2) (high : H ⊆ E)
    (odd : ∀ q ∈ H, Odd (n.factorization q))
    (budget : a + 1 = ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) :
    E.card ≤ a + 1 ∧ (∑ q ∈ H, ((q+1).factorization 2 - 2)) ≤ a + 1 := by
  let b := fun q : ℕ => (1 + q ^ n.factorization q).factorization 2
  have upper {F : Finset ℕ} (hf : F ⊆ n.primeFactors.erase 2) : ∑ q ∈ F, b q ≤ a + 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hf (by intros; exact Nat.zero_le _)).trans_eq budget.symm
  constructor
  · calc
      E.card = ∑ _ ∈ E, 1 := by simp
      _ ≤ ∑ q ∈ E, b q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨q2, qm⟩ := mem_erase.mp (sub hq)
        have oq := (Nat.prime_of_mem_primeFactors qm).odd_of_ne_two q2
        apply (Nat.prime_two.dvd_iff_one_le_factorization (by dsimp [b]; positivity)).mp
        simpa only [Nat.add_comm] using (oq.pow (n := n.factorization q)).add_one.two_dvd
      _ ≤ _ := upper sub
  · refine (Finset.sum_le_sum (g := b) (fun q hq => ?_)).trans (upper (high.trans sub))
    obtain ⟨q2, qm⟩ := mem_erase.mp (sub (high hq))
    have oq := (Nat.prime_of_mem_primeFactors qm).odd_of_ne_two q2
    have eq : b q = (q+1).factorization 2 := by
      simp only [b, Nat.factorization_def _ Nat.prime_two, Nat.add_comm 1,
        odd_power_valuation oq (odd q hq)]
    omega

end WagstaffSuccessorBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1

open scoped Classical

/-- Bound the number of exterior prime components per unit of the cofactor. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∉S ∧ e=1 ∧ T=0 ∧ c=1 ∧ ¬r∣a ∧ r%24=19) →
    ∀ z∈S, z%3=2 → n.factorization z%2=0 → ∀ w k : ℕ, w%6=1 → Odd k →
    r+1=4*z*w → r-1=6*m*k → j=0 → 2^p+1=3*r → 2^(p-2)+1=3*z*w →
    let u := orderOf (-2:ZMod z)
    (z%24=11 ∨ z%24=17) → 5≤u → u∣p-2 →
    ¬z∣2^a+1 → ¬u∣a → z∣w → z^2∣2^(p-2)+1 →
    ((z*u∣p-2 ∧ 5*z≤p-2) ∨ (65536≤z ∧ z^2∣2^(z-1)-1)) → 
    let E := (n.primeFactors.erase 2).filter (fun q => ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1))
    E.card ≤ A * (a/p)

/-- Bound the total excess shift valuation of odd-exponent exterior primes supplied by other odd components, at the same scale. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∉S ∧ e=1 ∧ T=0 ∧ c=1 ∧ ¬r∣a ∧ r%24=19) →
    ∀ z∈S, z%3=2 → n.factorization z%2=0 → ∀ w k : ℕ, w%6=1 → Odd k →
    r+1=4*z*w → r-1=6*m*k → j=0 → 2^p+1=3*r → 2^(p-2)+1=3*z*w →
    let u := orderOf (-2:ZMod z)
    (z%24=11 ∨ z%24=17) → 5≤u → u∣p-2 →
    ¬z∣2^a+1 → ¬u∣a → z∣w → z^2∣2^(p-2)+1 →
    ((z*u∣p-2 ∧ 5*z≤p-2) ∨ (65536≤z ∧ z^2∣2^(z-1)-1)) → 
    let E := (n.primeFactors.erase 2).filter (fun q => ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1))
    let H := E.filter (fun q => q % 24 = 7 ∧ Odd (n.factorization q) ∧
      ∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ≠ z ∧ s % 3 = 1 ∧
        Odd (n.factorization s) ∧ q ∣ 1 + s ^ n.factorization s)
    (∑ q ∈ H, ((q+1).factorization 2 - 2)) ≤ A * (a/p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  rintro ⟨C, count⟩ ⟨K, excess⟩
  refine ⟨4 * C + 2 * K, ?_⟩
  intro n hn S hS sc bad h3 par r hseed p j hp p3 order a m e c T ma mr rd ledger lift ro
    shape z zS z3 ze w k w6 ko next prev j0 first shift u res u5 ud notSeed miss zw square alternatives
  have countBound := count n hn S hS sc bad h3 par r hseed p j hp p3 order ma mr rd ledger lift ro
    shape z zS z3 ze w k w6 ko next prev j0 first shift res u5 ud notSeed miss zw square alternatives
  have excessBound := excess n hn S hS sc bad h3 par r hseed p j hp p3 order ma mr rd ledger lift ro
    shape z zS z3 ze w k w6 ko next prev j0 first shift res u5 ud notSeed miss zw square alternatives
  have mp : m = p := by simp [m, j0]
  have pa : p ∣ a := mp ▸ ma
  have rer : n.factorization r = 1 := shape.2.1
  have rmod : r % 24 = 19 := shape.2.2.2.2.2
  have outer := WagstaffSuccessorBudget.saturated hn hS h3 par hp p3 pa
    (Nat.prime_of_mem_primeFactors hseed) rmod first (by simpa [Nat.mul_assoc] using next)
    (by simpa [Nat.mul_assoc] using shift) (fun q _ hq => hq.trans zw)
  have spent := WagstaffSuccessorBudget.exterior_cost hn hS h3 par rer ze
  let E := (n.primeFactors.erase 2).filter (fun q => ¬ (q ∣ 2 ^ a + 1 ∨ q ∣ r + 1))
  let H := E.filter (fun q => q % 24 = 7 ∧ Odd (n.factorization q) ∧
    ∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ≠ z ∧ s % 3 = 1 ∧
      Odd (n.factorization s) ∧ q ∣ 1 + s ^ n.factorization s)
  let B := ∑ q ∈ E, (1 + q ^ n.factorization q).factorization 2
  let X := ∑ q ∈ H, ((q+1).factorization 2 - 2)
  change E.card ≤ C * (a/p) at countBound
  change X ≤ K * (a/p) at excessBound
  change a + Nat.log 2 z ≤ 2 * B + 2 at outer
  change B ≤ 2 * E.card + X at spent
  have zbig : 4 ≤ z := by omega
  have credit : 2 ≤ Nat.log 2 z := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr zbig
  have tpos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd (Nat.odd_iff.mpr par).pos pa) hp.pos
  rw [mp]
  apply Nat.le_of_mul_le_mul_right _ tpos
  calc
    p * (a/p) = a := Nat.mul_div_cancel' pa
    _ ≤ 4 * (C * (a/p)) + 2 * (K * (a/p)) := by omega
    _ = (4 * C + 2 * K) * (a/p) := by ring

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
