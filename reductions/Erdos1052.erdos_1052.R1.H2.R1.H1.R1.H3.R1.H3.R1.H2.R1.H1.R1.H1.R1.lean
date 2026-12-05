import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.IntervalCases

/-! Split the fixed-five cutoff by the number of copies from the binary factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Finset

/- Exact valuations in the factors supplying a prime to a unitary perfect number. -/


theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e + 1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem subtraction_lift {p x k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : 1 < x) (hd : p ∣ x-1) (hNo : ¬ p ∣ x) (hk : k ≠ 0) :
    (x^k-1).factorization p = (x-1).factorization p + k.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [one_pow, Nat.factorization_def _ hp] using
    padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hx hd hNo hk

/-- The contribution of a source (q^e+1) is its Fermat valuation
modulo powers of (p), plus the valuation of the exponent. -/
theorem source_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = (q^(p-1)-1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have hpNoTwo : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hpNoSub : ¬ p ∣ p-1 := fun h =>
    (Nat.not_le_of_gt (by omega : p-1 < p)) (Nat.le_of_dvd (by omega) h)
  have hNoPow : ¬ p ∣ q^e := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right h).mp hSource)
  have hNoQ : ¬ p ∣ q := fun h => hNoPow (dvd_pow h he)
  have hqCast : (q : ZMod p) ≠ 0 := fun h =>
    hNoQ ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hSmall : ¬ p ∣ q^e-1 := by
    intro h
    have hZero := (ZMod.natCast_eq_zero_iff (q^e-1) p).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one, hSign] at hZero
    exact ZMod.neg_one_ne_one (sub_eq_zero.mp hZero)
  have hTwoFactor : (2*e).factorization p = e.factorization p := by
    rw [Nat.factorization_mul (by decide) he, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpNoTwo, zero_add]
  have hSquared : (q^(2*e)-1).factorization p = (q^e+1).factorization p := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two,
      Nat.factorization_mul (by omega)
        (Nat.sub_ne_zero_of_lt (one_lt_pow' hq he)),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hSmall, add_zero, one_pow]
  have hDoubled : p ∣ q^(2*e)-1 := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two]
    exact hSource.mul_right _
  have hSubDvd : p ∣ q^(p-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hLeft := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : 2*e ≠ 0))
    hDoubled (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : p-1 ≠ 0)
  have hRight := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : p-1 ≠ 0))
    hSubDvd (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : 2*e ≠ 0)
  rw [← pow_mul, hSquared, Nat.factorization_eq_zero_of_not_dvd hpNoSub, add_zero] at hLeft
  rw [← pow_mul, hTwoFactor] at hRight
  rw [Nat.mul_comm (p-1) (2*e)] at hRight
  exact hLeft.symm.trans hRight

theorem source_single_iff {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = 1 ↔
      ¬ p^2 ∣ q^(p-1)-1 ∧ ¬ p ∣ e := by
  have hVal := source_valuation hp hp2 hq he hSource
  have hFermatPos : q^(p-1)-1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow' hq (by omega))
  have : Fact p.Prime := ⟨hp⟩
  have hFermat : p ∣ q^(p-1)-1 := by
    have hqCast : (q : ZMod p) ≠ 0 := by
      intro h
      have hd := dvd_pow ((ZMod.natCast_eq_zero_iff q p).mp h) he
      exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp hSource)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hPos := hp.factorization_pos_of_dvd hFermatPos hFermat
  rw [hp.pow_dvd_iff_le_factorization hFermatPos, hp.dvd_iff_one_le_factorization he, hVal]
  omega

theorem binary_source_single_iff {p a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : a ≠ 0) (hSource : p ∣ 2^a+1) :
    (2^a+1).factorization p = 1 ↔
      ¬ p^2 ∣ 2^(p-1)-1 ∧ ¬ p ∣ a :=
  source_single_iff hp hp2 (by decide) ha hSource

/- Moving from source divisibility to an exact half-order and reciprocity. -/


private theorem source_base_nonzero {p q e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (h : p ∣ q^e+1) : (q : ZMod p) ≠ 0 := by
  intro hZero
  have hq := (ZMod.natCast_eq_zero_iff q p).mp hZero
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow hq he)).mp h)

/-- A minus-one power is an odd multiple of the exact half-order. -/
theorem source_order {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : e ≠ 0)
    (hSource : p ∣ q^e+1) :
    ∃ d : ℕ, 0 < d ∧ orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧
      p ∣ q^d+1 ∧ ∃ k : ℕ, Odd k ∧ e=d*k := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hOrdNeg : orderOf (-1 : ZMod p) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg (by omega)]
  have hOrdEven := orderOf_pow_dvd (x := (q : ZMod p)) e
  rw [hSign,hOrdNeg] at hOrdEven
  obtain ⟨d,hOrd⟩ := hOrdEven
  have hPeriod := ZMod.orderOf_dvd_card_sub_one (source_base_nonzero hp he hSource)
  have hOrdPos := Nat.pos_of_dvd_of_pos hPeriod (by omega : 0 < p-1)
  have hd : 0 < d := by omega
  have hSq : ((q : ZMod p)^d)^2 = (1 : ZMod p)^2 := by
    rw [one_pow, ← pow_mul, Nat.mul_comm d 2, ←hOrd, pow_orderOf_eq_one]
  have hRoot : (q : ZMod p)^d = -1 := by
    apply (eq_or_eq_neg_of_sq_eq_sq _ _ hSq).resolve_left
    intro hOne
    have hDiv := orderOf_dvd_of_pow_eq_one hOne
    have hLe := Nat.le_of_dvd hd hDiv
    omega
  have hReduced : (q : ZMod p)^(e%orderOf (q : ZMod p)) = (q : ZMod p)^d := by
    rw [pow_mod_orderOf, hSign, hRoot]
  have hMod : e%orderOf (q : ZMod p)=d := pow_injOn_Iio_orderOf
    (show _ ∈ Set.Iio _ from Nat.mod_lt _ hOrdPos)
    (show d ∈ Set.Iio _ from by show d < orderOf (q : ZMod p); omega)
    hReduced
  refine ⟨d,hd,hOrd,hOrd ▸ hPeriod,dvd_pow_add_one_iff.mpr hRoot,2*(e/(2*d))+1,?_,?_⟩
  · exact ⟨e/(2*d), rfl⟩
  · have hDecomp := Nat.mod_add_div e (orderOf (q : ZMod p))
    rw [hMod,hOrd] at hDecomp
    calc
      e = d+(2*d)*(e/(2*d)) := hDecomp.symm
      _ = d*(2*(e/(2*d))+1) := by ring

/-- The (2)-source primes lie in cyclotomic layers of order (4d). -/
theorem binary_order {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hu : Odd u) (hSource : p ∣ 2^(2*u)+1) :
    ∃ d : ℕ, Odd d ∧ d ∣ u ∧ orderOf (2 : ZMod p)=4*d ∧
      4*d ∣ p-1 ∧ p ∣ 2^(2*d)+1 := by
  obtain ⟨v,_,hOrd,hPeriod,hRoot,k,hk,hExp⟩ :=
    source_order hp hp2 (show 2*u ≠ 0 by have := hu.pos; omega) hSource
  have hkMod := Nat.odd_iff.mp hk
  have hEvenV : 2 ∣ v := by
    have hMod := congrArg (fun a : ℕ => a%2) hExp
    rw [Nat.mul_mod v k 2,hkMod,Nat.mul_one,Nat.mod_mod] at hMod
    omega
  obtain ⟨d,hd⟩ := hEvenV
  have hProduct : u=d*k := by
    rw [hd, Nat.mul_assoc] at hExp
    omega
  have hOdd := Nat.Odd.of_mul_left (hProduct ▸ hu)
  have hOrd' : orderOf (2 : ZMod p)=4*d := by
    norm_cast at hOrd
    rw [hOrd, hd]
    ring
  have hPeriod' : 4*d ∣ p-1 := by
    rw [hd,← Nat.mul_assoc] at hPeriod
    exact hPeriod
  exact ⟨d,hOdd,⟨k,hProduct⟩,hOrd',hPeriod',hd ▸ hRoot⟩

theorem binary_prime_one_mod_four {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hu : Odd u) (hSource : p ∣ 2^(2*u)+1) : p%4=1 := by
  obtain ⟨d,_,_,_,hDvd,_⟩ := binary_order hp hp2 hu hSource
  have hFour := (dvd_mul_right 4 d).trans hDvd
  omega

/-- An odd source exponent can only use a quadratic residue when
the target prime is 1 modulo 4. -/
theorem odd_source_square {p q e : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he : Odd e) (hSource : p ∣ q^e+1) : IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq := source_base_nonzero hp he.pos.ne' hSource
  have hSign := dvd_pow_add_one_iff.mp hSource
  obtain ⟨k,rfl⟩ := he
  have hSquare : IsSquare (((q : ZMod p)^k)^2) :=
    (isSquare_iff_exists_sq _).mpr ⟨(q : ZMod p)^k,rfl⟩
  have hMinus : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hMul : (q : ZMod p)*((q : ZMod p)^k)^2 = -1 := by
    rw [← pow_mul, ← pow_succ', Nat.mul_comm k 2]
    exact hSign
  have hRatio := (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hq))).mpr hMul
  exact hRatio ▸ hMinus.div hSquare

/-- At primes 5 modulo 8, every even source exponent is 2 modulo 4,
and its base is a quadratic nonresidue. -/
theorem even_source_nonsquare {p q e : ℕ} (hp : p.Prime) (hp8 : p%8=5)
    (he : Even e) (he0 : e ≠ 0) (hSource : p ∣ q^e+1) :
    e%4=2 ∧ ¬ IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by omega⟩
  let m := p/4
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hpSize : p-1=4*m := by dsimp [m]; omega
  have hpHalf : p/2=2*m := by dsimp [m]; omega
  have hq := source_base_nonzero hp he0 hSource
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hPeriod := ZMod.pow_card_sub_one_eq_one hq
  have hReject {r : ℕ} (hE : e*m=(p-1)*r) : False := by
    have hP := congrArg (fun x : ZMod p => x^m) hSign
    change ((q : ZMod p)^e)^m = (-1 : ZMod p)^m at hP
    rw [hm.neg_one_pow, ← pow_mul, hE, pow_mul, hPeriod, one_pow] at hP
    exact ZMod.neg_one_ne_one hP.symm
  have hNotFour : ¬ 4 ∣ e := by
    rintro ⟨r,hr⟩
    apply hReject (r := r)
    rw [hr,hpSize]
    ring
  obtain ⟨r,hr⟩ := even_iff_two_dvd.mp he
  refine ⟨by omega,?_⟩
  intro hSquare
  have hHalf := (ZMod.euler_criterion p hq).mp hSquare
  have hEq : e*m=(p/2)*r := by rw [hr,hpHalf]; ring
  have hP := congrArg (fun x : ZMod p => x^m) hSign
  change ((q : ZMod p)^e)^m = (-1 : ZMod p)^m at hP
  rw [hm.neg_one_pow, ← pow_mul, hEq, pow_mul, hHalf, one_pow] at hP
  exact ZMod.neg_one_ne_one hP.symm

/-- An odd power of 5 can supply a different prime from a (2mod4)
binary exponent only at residues 1 and 4 modulo 5. -/
theorem five_odd_source_residue {p e : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he : Odd e) (hSource : p ∣ 5^e+1) : p%5=1 ∨ p%5=4 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 := source_base_nonzero hp he.pos.ne' hSource
  have hp5 : p ≠ 5 := by
    intro h
    subst p
    exact h5 (by decide)
  have hLeg := (legendreSym.eq_one_iff' (p := p) h5).mpr (odd_source_square hp hp4 he hSource)
  have hReciprocity := legendreSym.quadratic_reciprocity_one_mod_four (q := 5) hp4 (by decide)
  have hCast : (p : ZMod 5) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p 5).mp h) with h1 | h2
    · omega
    · exact hp5 h2.symm
  obtain ⟨r,hr⟩ := (legendreSym.eq_one_iff' (p := 5) hCast).mp
    (hReciprocity.trans hLeg)
  have hv := congrArg ZMod.val hr
  rw [ZMod.val_natCast, ZMod.val_mul] at hv
  have hrLt := ZMod.val_lt r
  have hpMod : p%5 ≠ 0 := by
    intro h
    exact hCast ((ZMod.natCast_eq_zero_iff p 5).mpr (Nat.dvd_of_mod_eq_zero h))
  interval_cases h : r.val <;> norm_num [h] at hv ⊢ <;> omega

/- The exact incoming supply equation for a unitary perfect number. -/



private theorem exponent_ne_zero {n q : ℕ} (h : q ∈ n.primeFactors) :
    n.factorization q ≠ 0 := by
  have hMem : q ∈ n.factorization.support := by simpa only [Nat.support_factorization] using h
  exact Finsupp.mem_support_iff.mp hMem

private theorem factorization_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp2 : 2 < p) :
    n.factorization p = ∑ q ∈ (n.primeFactors.filter (fun q => p ∣ q^(n.factorization q)+1)), (q^(n.factorization q)+1).factorization p := by
  have hProd := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpNoTwo : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hVal := congrArg (fun x : ℕ => x.factorization p) hProd
  rw [Nat.factorization_prod_apply (fun q _ => show 1 + q^n.factorization q ≠ 0 by omega),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpNoTwo, zero_add] at hVal
  rw [← hVal, sum_filter]
  apply sum_congr rfl
  intro q hq
  simp only [Nat.add_comm 1]
  split_ifs with hs
  · rfl
  · exact Nat.factorization_eq_zero_of_not_dvd hs

/-- Every incoming edge contributes a Fermat valuation and an exponent valuation. -/
theorem supplier_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : 2 < p) :
    n.factorization p = ∑ q ∈ (n.primeFactors.filter (fun q => p ∣ q^(n.factorization q)+1)),
      ((q^(p-1)-1).factorization p + (n.factorization q).factorization p) := by
  rw [factorization_balance hn hp2]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hqN,hqD⟩ := mem_filter.mp hq
  exact source_valuation hp hp2 (Nat.prime_of_mem_primeFactors hqN).one_lt
    (exponent_ne_zero hqN) hqD

/-- When the binary factor contributes once, every other copy is counted
among the odd sources. -/
theorem single_binary_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : 2 < p) (hTwo : 2 ∈ (n.primeFactors.filter (fun q => p ∣ q^(n.factorization q)+1)))
    (hOne : (2^(n.factorization 2)+1).factorization p = 1) :
    n.factorization p = 1 + ∑ q ∈ ((n.primeFactors.filter (fun q => p ∣ q^(n.factorization q)+1))).erase 2,
      ((q^(p-1)-1).factorization p + (n.factorization q).factorization p) := by
  have hTerm := source_valuation hp hp2 (by decide : 1 < (2:ℕ))
    (exponent_ne_zero (mem_filter.mp hTwo).1) (mem_filter.mp hTwo).2
  rw [hOne] at hTerm
  have hErased := (sum_erase_add _ (fun q => (q^(p-1)-1).factorization p +
    (n.factorization q).factorization p) hTwo).symm
  rw [←hTerm] at hErased
  exact (supplier_balance hn hp hp2).trans (hErased.trans (Nat.add_comm _ _))

/-- The cutoff for repeated primes receiving at least two copies from the binary factor.
A second copy requires either the exponent to be divisible by the target prime
or that prime to be base-2 Wieferich. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 4 = 2 → 2 ≤ padicValNat 2 n →
    5 ∈ S → 5 ≤ n.factorization 5 → n.factorization 5 % 2 = 1 → n.factorization 5 % 3 ≠ 0 →
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = 5) →
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = 5 ∨ c ∈ S) →
    (padicValNat 2 n % 12 = 6 → 13 ∣ n) → (padicValNat 2 n % 20 = 10 → 41 ∈ S) →
    (padicValNat 2 n % 28 = 14 → 29 ∈ S ∧ 113 ∈ S) →
    (n.primeFactors.card % 2 = 0 ↔ (1 + 5 ^ n.factorization 5) % 9 = 3) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 →
      (p ∣ padicValNat 2 n ∨ p^2 ∣ 2^(p-1)-1) → p ≤ B

/-- The cutoff when the binary factor supplies one copy. Each remaining copy
is charged to an odd source, and the source has the character constraints below. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 4 = 2 → 2 ≤ padicValNat 2 n →
    5 ∈ S → 5 ≤ n.factorization 5 → n.factorization 5 % 2 = 1 → n.factorization 5 % 3 ≠ 0 →
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = 5) →
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = 5 ∨ c ∈ S) →
    (padicValNat 2 n % 12 = 6 → 13 ∣ n) → (padicValNat 2 n % 20 = 10 → 41 ∈ S) →
    (padicValNat 2 n % 28 = 14 → 29 ∈ S ∧ 113 ∈ S) →
    (n.primeFactors.card % 2 = 0 ↔ (1 + 5 ^ n.factorization 5) % 9 = 3) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 →
      ¬ p ∣ padicValNat 2 n → ¬ p^2 ∣ 2^(p-1)-1 →
      (∃ d : ℕ, Odd d ∧ d ∣ padicValNat 2 n / 2 ∧ orderOf (2 : ZMod p)=4*d ∧
        4*d ∣ p-1 ∧ p ∣ 2^(2*d)+1) →
      (n.factorization p = 1 + ∑ q ∈ ((n.primeFactors.filter (fun q => p ∣ q^(n.factorization q)+1))).erase 2,
        ((q^(p-1)-1).factorization p + (n.factorization q).factorization p)) →
      (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ q^(n.factorization q)+1 ∧
        (n.factorization q % 2 = 1 → IsSquare (q : ZMod p)) ∧
        (p % 8 = 5 → n.factorization q % 2 = 0 →
          n.factorization q % 4 = 2 ∧ ¬ IsSquare (q : ZMod p)) ∧
        (q = 5 → p % 5 = 1 ∨ p % 5 = 4) ∧
        (q ≠ 5 → q % 3 = 2 → n.factorization q % 2 = 0)) →
      p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro hSquareCase hSingleCase
  obtain ⟨B₁,hB₁⟩ := hSquareCase
  obtain ⟨B₂,hB₂⟩ := hSingleCase
  refine ⟨max B₁ B₂,?_⟩
  intro n hn S hS hSize hSmall hThree hResidue hSizeTwo hFive hSizeFive hOddFive
    hFiveMod hUnique hBinarySupport hThirteen hFortyOne hPair hParity hExternal p hpS hpBinary
  by_cases hSpecial : p ∣ padicValNat 2 n ∨ p^2 ∣ 2^(p-1)-1
  · exact (hB₁ n hn S hS hSize hSmall hThree hResidue hSizeTwo hFive hSizeFive hOddFive hFiveMod
      hUnique hBinarySupport hThirteen hFortyOne hPair hParity hExternal p hpS hpBinary hSpecial).trans (le_max_left _ _)
  have hAvoidExp : ¬ p ∣ padicValNat 2 n := fun h => hSpecial (Or.inl h)
  have hAvoidLift : ¬ p^2 ∣ 2^(p-1)-1 := fun h => hSpecial (Or.inr h)
  obtain ⟨hp,hpNe,_⟩ := (hS p).mp hpS
  have hp2 : 2 < p := hp.two_le.lt_of_ne hpNe.symm
  have hBinarySingle : (2 ^ padicValNat 2 n + 1).factorization p = 1 :=
    (binary_source_single_iff hp hp2 (by omega) hpBinary).mpr ⟨hAvoidLift,hAvoidExp⟩
  have hNoSquare : ¬ p^2 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hPositive : 2 ^ padicValNat 2 n + 1 ≠ 0 := Nat.succ_ne_zero _
    rw [hp.pow_dvd_iff_le_factorization hPositive,hBinarySingle]
    decide
  obtain ⟨q,hq,hq2,hqp,hSupply⟩ := (hExternal p hpS).resolve_left hNoSquare
  have hqSupply : p ∣ q^(n.factorization q)+1 := by simpa [Nat.add_comm] using hSupply
  have hExp : padicValNat 2 n = 2 * (padicValNat 2 n / 2) := by omega
  have hOdd : Odd (padicValNat 2 n / 2) := Nat.odd_iff.mpr (by omega)
  have hBinaryD : p ∣ 2^(2*(padicValNat 2 n / 2))+1 := by rwa [←hExp]
  have hOrder := binary_order hp hp2 hOdd hBinaryD
  have hp4 := binary_prime_one_mod_four hp hp2 hOdd hBinaryD
  have hFactorization := Nat.factorization_def n Nat.prime_two
  have hTwoMem : 2 ∈ n.primeFactors := Nat.prime_two.mem_primeFactors
    ((Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)) hn.2.ne'
  have hBinaryMem : 2 ∈ (n.primeFactors.filter (fun q => p ∣ q^(n.factorization q)+1)) := mem_filter.mpr
    ⟨hTwoMem,by rwa [hFactorization]⟩
  have hOne : (2^(n.factorization 2)+1).factorization p = 1 := by rwa [hFactorization]
  have hBalance := single_binary_balance hn hp hp2 hBinaryMem hOne
  refine (hB₂ n hn S hS hSize hSmall hThree hResidue hSizeTwo hFive hSizeFive hOddFive hFiveMod
      hUnique hBinarySupport hThirteen hFortyOne hPair hParity hExternal p hpS hpBinary hAvoidExp hAvoidLift hOrder hBalance ?_).trans
    (le_max_right _ _)
  refine ⟨q,hq,hq2,hqp,hqSupply,?_,?_,?_,?_⟩
  · intro h
    exact odd_source_square hp hp4 (Nat.odd_iff.mpr h) hqSupply
  · intro hp8 he
    exact even_source_nonsquare hp hp8 (Nat.even_iff.mpr he) (exponent_ne_zero hq) hqSupply
  · intro h
    subst q
    exact five_odd_source_residue hp hp4 (Nat.odd_iff.mpr hOddFive) hqSupply
  · intro hNe hMod
    by_contra h
    exact hNe (hUnique q hq hMod (by omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
