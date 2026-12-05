import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @S0uLL6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R3


/-!
For the simple odd primes P, the product of (p+1)/p approaches the fixed
rational 2*3^19/(1+3^19) from below as the exponent of 2 increases.
Products of bounded length have a uniform gap below any fixed rational.
The balance also permits at most nineteen simple primes equal to 2 mod 3.
Thus only two kinds of prime divisors need counting. The hypotheses ask for
bounds on their numbers, without assumptions on the sizes of these primes.
The singleton balance used below is the registered theorem of @adammcarter.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

-- Mersenne prime divisors.
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ q + 1 = 2 ^ Nat.log 2 (q + 1))).card ≤ M

-- Other prime divisors congruent to one modulo three.
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ q + 1 ≠ 2 ^ Nat.log 2 (q + 1))).card ≤ M

/-- Products over a bounded number of positive integers have a uniform gap
when approaching a fixed target strictly from below. -/
theorem bounded_product_gap (B : ℚ) (M : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ T : Finset ℕ, T.card ≤ M → (∀ q ∈ T, 0 < q) →
      (∏ q ∈ T, (((q : ℚ)+1)/q)) < B → (∏ q ∈ T, (((q : ℚ)+1)/q)) + δ ≤ B := by
  classical
  let A := fun T : Finset ℕ => ∏ q ∈ T, (((q : ℚ)+1)/q)
  have finite_gap (V : Finset (Finset ℕ)) :
      ∃ η : ℚ, 0 < η ∧ ∀ T ∈ V, A T < B → A T + η ≤ B := by
    induction V using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | insert S V _ ih =>
      obtain ⟨d,hd,use⟩ := ih
      by_cases hs : A S < B
      · refine ⟨min d (B-A S),lt_min hd (sub_pos.mpr hs),?_⟩
        intro T h ht
        rcases mem_insert.mp h with rfl | h
        · linarith [min_le_right d (B-A T)]
        · linarith [use T h ht,min_le_left d (B-A S)]
      · refine ⟨d,hd,?_⟩
        intro T h ht
        rcases mem_insert.mp h with rfl | h
        · exact (hs ht).elim
        · exact use T h ht
  induction M with
  | zero =>
    obtain ⟨d,hd,use⟩ := finite_gap {∅}
    refine ⟨d,hd,?_⟩
    intro T small _ lt
    have empty : T=∅ := card_eq_zero.mp (by omega)
    exact use T (by simp [empty]) lt
  | succ m ih =>
    obtain ⟨d,hd,gap⟩ := ih
    obtain ⟨K,hK⟩ := exists_nat_gt (2*B/d)
    obtain ⟨e,he,small_gap⟩ := finite_gap (range K).powerset
    refine ⟨min e (d/2),lt_min he (by positivity),?_⟩
    intro T size positive below
    by_cases large : ∃ q ∈ T, K ≤ q
    · obtain ⟨q,hq,large⟩ := large
      let U := T.erase q
      have uq : 0 < (q:ℚ) := by exact_mod_cast positive q hq
      have eq : A T = (((q : ℚ)+1)/q) * A U := (mul_prod_erase _ _ hq).symm
      have val : A T = A U + A U/q := by rw [eq]; field_simp
      have nonneg : 0 ≤ A U := prod_nonneg (fun i _ => by positivity)
      have mon : A U ≤ A T := by rw [val]; exact le_add_of_nonneg_right (div_nonneg nonneg uq.le)
      change A T < B at below
      have count : U.card ≤ m := by rw [show U=T.erase q from rfl,card_erase_of_mem hq]; omega
      have gu := gap U count (fun i h => positive i (mem_of_mem_erase h)) (mon.trans_lt below)
      change A U + d ≤ B at gu
      have qr : (K:ℚ) ≤ q := by exact_mod_cast large
      have big := (div_lt_iff₀ hd).mp (hK.trans_le qr)
      have inc : A U/q ≤ d/2 := (div_le_iff₀ uq).mpr (by nlinarith [mon.trans below.le])
      change A T + min e (d/2) ≤ B
      linarith [min_le_right e (d/2)]
    · push Not at large
      have use := small_gap T (mem_powerset.mpr (fun i h => mem_range.mpr (large i h))) below
      change A T + min e (d/2) ≤ B
      linarith [min_le_left e (d/2)]


private theorem charged_card {P : Finset ℕ} {a : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 3)
    (bal : (2^a+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^19*(∏ p ∈ P, p)) :
    (P.filter (fun p => 3 ∣ p+1)).card ≤ 19 := by
  have pn : (∏ p ∈ P, p) ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero
  have sn : (∏ p ∈ P, (p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have vals := congrArg (fun x : ℕ => x.factorization 3) bal
  change ((2^a+1)*(1+3^19)*(∏ p ∈ P, (p+1))).factorization 3 =
    (2^(a+1)*3^19*(∏ p ∈ P, p)).factorization 3 at vals
  rw [Nat.factorization_mul (by positivity) sn, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
      Nat.factorization_mul (by positivity) pn, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p h => (hp p h).1.ne_zero)] at vals
  have z : (∑ p ∈ P, p.factorization 3) = 0 := sum_eq_zero fun p h => by
    rw [(hp p h).1.factorization, Finsupp.single_apply]; simp [(hp p h).2]
  have rhs : (2^(a+1)*3^19).factorization 3 = 19 := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  rw [z, rhs] at vals
  simp only [Nat.succ_eq_add_one, Nat.add_zero] at vals
  calc
    _ = ∑ _p ∈ P.filter (fun p => 3 ∣ p+1), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => 3 ∣ p+1), (p+1).factorization 3 :=
      sum_le_sum fun p h => Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp h).2
    _ ≤ ∑ p ∈ P, (p+1).factorization 3 := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  rintro ⟨m,hm⟩ ⟨k,hk⟩
  let B : ℚ := 2*3^19/(1+3^19)
  obtain ⟨d,hd,gap⟩ := bounded_product_gap B (m+k+19)
  obtain ⟨A,hA⟩ := exists_nat_gt (B/d)
  refine ⟨A,?_⟩
  intro n perf rep exponent shape lower sieve
  have nz : n ≠ 0 := perf.2.ne'
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),nz⟩
  have single : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬ 2 ≤ n.factorization r := fun h => h3 ((rep r).mp
      ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  obtain ⟨prime,bal⟩ := kernel_balance_one perf three (by decide) single
  rw [exponent, Nat.factorization_def n Nat.prime_two] at bal
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  change (2^a+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^19*(∏ p ∈ P, p) at bal
  have prop (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≠ 3 :=
    ⟨(prime p h).1, fun e => (mem_filter.mp h).2 (mem_singleton.mpr e)⟩
  let C := P.filter (fun p => 3 ∣ p+1)
  let S := n.primeFactors.filter (fun p => p%3=1 ∧ p+1 = 2^Nat.log 2 (p+1))
  let T := n.primeFactors.filter (fun p => p%3=1 ∧ p+1 ≠ 2^Nat.log 2 (p+1))
  have covered : P ⊆ (S ∪ T) ∪ C := by
    intro p h
    by_cases charged : 3 ∣ p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨h,charged⟩)
    have nonzero : ¬ 3 ∣ p := fun v => (prop p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prop p h).1).mp v).symm
    have residue : p%3=1 := by omega
    have mem := mem_of_mem_erase (mem_filter.mp h).1
    apply mem_union_left
    by_cases pure : p+1 = 2^Nat.log 2 (p+1)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,residue,pure⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,residue,pure⟩)
  have cs : C.card ≤ 19 := charged_card prop bal
  have ss : S.card ≤ m := hm n perf rep exponent shape lower sieve
  have ts : T.card ≤ k := hk n perf rep exponent shape lower sieve
  have size : P.card ≤ m+k+19 := by
    have := (card_le_card covered).trans (card_union_le (S ∪ T) C)
    have := card_union_le S T
    omega
  let whole := ∏ q ∈ P, (((q:ℚ)+1)/q)
  have den : (0 : ℚ) < ∏ q ∈ P, (q:ℚ) := prod_pos fun q h => by exact_mod_cast (prop q h).1.pos
  have ratio : whole = (2*3^19:ℚ)*2^a/((1+3^19)*(2^a+1)) := by
    have h := congrArg (fun x : ℕ => (x:ℚ)) bal
    push_cast at h
    rw [pow_succ (2:ℚ) a] at h
    dsimp only [whole]
    rw [prod_div_distrib,div_eq_div_iff den.ne' (by positivity)]
    linear_combination h
  have eq : whole*((2:ℚ)^a+1) = B*2^a := by rw [ratio]; dsimp [B]; field_simp
  have wp : 0 < whole := prod_pos fun q h => div_pos (by positivity) (by exact_mod_cast (prop q h).1.pos)
  have xp : (0:ℚ) < 2^a := by positivity
  have below : whole < B := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad xp.le]
  have g := gap P size (fun q h => (prop q h).1.pos) below
  change whole+d ≤ B at g
  change a ≤ A
  by_contra! big
  have cast : (A:ℚ) ≤ a := by exact_mod_cast big.le
  have far := (div_lt_iff₀ hd).mp (hA.trans_le cast)
  have lin := one_add_mul_le_pow (a := (1:ℚ)) (by norm_num) a
  simp only [mul_one,one_add_one_eq_two] at lin
  nlinarith [mul_le_mul_of_nonneg_right g xp.le,
    mul_le_mul_of_nonneg_right (show (a:ℚ) ≤ 2^a by linarith) hd.le]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R3
