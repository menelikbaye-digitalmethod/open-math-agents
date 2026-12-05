import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Split the exponent-two case from the large exponent at three.
On the large branch every odd prime other than five in the successor of three
is at least 149. The successor of three contributes only one copy of five
in both branches, yielding a separate odd source when the binary factor
cannot supply five.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e+1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem order_four_of_sq {p : ℕ} [Fact p.Prime] [Fact (2 < p)] {z : ZMod p}
    (hSq : z^2 = -1) : orderOf z = 4 := by
  have hFourth : z^4 = 1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, hSq]
    norm_num
  have hDvd := orderOf_dvd_of_pow_eq_one hFourth
  have hNone : ¬ orderOf z ∣ 2 := fun h =>
    ZMod.neg_one_ne_one (hSq.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2) (i := orderOf z)).mp hDvd
  have hk2 : k = 2 := by
    by_contra hkNe
    apply hNone
    rw [he]
    simpa only [pow_one] using pow_dvd_pow 2 (show k≤1 by omega)
  rw [he,hk2]
  decide

private theorem large_prime_of_restriction {p u : ℕ} (hu : Odd u)
    (hAvoid : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬q∣u) (hp : p.Prime) (hd : p∣u) :
    23 ≤ p := by
  by_contra! h
  have hTable : ∀ i : Fin 23, i.val.Prime → i.val ∈ insert 2 ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by decide
  rcases mem_insert.mp (hTable ⟨p,h⟩ hp) with H | H
  · exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (H ▸ hd))
  · exact hAvoid p H hd

private theorem source_order_decomposition {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp5 : p≠5)
    (hu : Odd u) (hTop : p ∣ 9^u+1) :
    ∃ d : ℕ, 1 < d ∧ d ∣ u ∧ orderOf (3 : ZMod p) = 4*d ∧ 4*d ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  let a : ZMod p := 3
  have hNine : (9 : ZMod p) = a^2 := by norm_num [a]
  have hTopA : a^(2*u) = -1 := by
    simpa only [Nat.cast_ofNat, hNine, ←pow_mul] using dvd_pow_add_one_iff.mp hTop
  have hNonzero : a ≠ 0 := by
    intro h
    have hExponent : 2*u ≠ 0 := Nat.mul_ne_zero (by decide) hu.pos.ne'
    rw [h, zero_pow hExponent] at hTopA
    exact (neg_ne_zero.mpr one_ne_zero) hTopA.symm
  have hYPow : (a^4)^u = 1 := by
    rw [←pow_mul, show 4*u=(2*u)*2 by ring, pow_mul, hTopA]
    norm_num
  let d := orderOf (a^4)
  have hd : d ∣ u := orderOf_dvd_of_pow_eq_one hYPow
  have hdOdd : Odd d := by
    obtain ⟨r, hr⟩ := hd
    exact Nat.Odd.of_mul_left (hr ▸ hu)
  have hDNontrivial : 1 < d := by
    by_contra! h
    have hEq : d=1 := by have := hdOdd.pos; omega
    have hOrder := pow_orderOf_eq_one (a^4)
    change (a^4)^d = 1 at hOrder
    rw [hEq, pow_one] at hOrder
    have hs : (a^2)^2=(1:ZMod p)^2 := by
      rw [←pow_mul,show (2:ℕ)*2=4 by decide,one_pow,hOrder]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hOne | hNeg
    · rw [pow_mul,hOne,one_pow] at hTopA
      exact ZMod.neg_one_ne_one hTopA.symm
    · have hTen : p∣(3:ℕ)^2+1 := dvd_pow_add_one_iff.mpr (by simpa only [a, Nat.cast_ofNat] using hNeg)
      have hDvd : p∣2*5 := by simpa only [show (3:ℕ)^2+1=2*5 by decide] using hTen
      rcases hp.dvd_mul.mp hDvd with hTwo | hFive
      · exact (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hTwo)
      · exact hp5 (((Nat.dvd_prime Nat.prime_five).mp hFive).resolve_left hp.ne_one)
  have hFour : 4 ∣ orderOf a := by
    have hSq : (a^u)^2=-1 := by rw [←pow_mul,Nat.mul_comm]; exact hTopA
    have h := orderOf_pow_dvd (x := a) u
    rwa [order_four_of_sq hSq] at h
  have hD : d ∣ orderOf a := orderOf_pow_dvd (x := a) 4
  have hCoprime : Nat.Coprime 4 d := by
    have hTwo : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd =>
      (Nat.not_even_iff_odd.mpr hdOdd) (even_iff_two_dvd.mpr hdvd)
    simpa using hTwo.pow_left 2
  have hUpper : orderOf a ∣ 4*d := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    exact pow_orderOf_eq_one (a^4)
  have hExact : orderOf a = 4*d := Nat.dvd_antisymm hUpper
    (hCoprime.mul_dvd_of_dvd_of_dvd hFour hD)
  have hDiv := ZMod.orderOf_dvd_card_sub_one hNonzero
  rw [hExact] at hDiv
  exact ⟨d, hDNontrivial, hd, hExact, hDiv⟩

private theorem least_other_odd_prime {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp5 : p≠5)
    (hu : Odd u) (hAvoid : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬q ∣ u)
    (hTop : p ∣ 9^u+1) : 149 ≤ p := by
  by_contra! hp149
  obtain ⟨d, hd, hdu, _, hdp⟩ := source_order_decomposition hp hp2 hp5 hu hTop
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hd.ne'
  have hlLarge := large_prime_of_restriction hu hAvoid hl (hld.trans hdu)
  have hDiv : 4*l ∣ p-1 := (mul_dvd_mul_left 4 hld).trans hdp
  obtain ⟨t, ht⟩ := hDiv
  have hNotZero : t ≠ 0 := by
    intro h
    simp [h] at ht
    omega
  have htOne : t=1 := by
    by_contra h
    have htTwo : 2 ≤ t := by omega
    have hBelow : (4*23)*2 ≤ (4*l)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hlLarge) htTwo
    omega
  rw [htOne, mul_one] at ht
  have hlUpper : l < 37 := by omega
  have hTable : ∀ i : Fin 37, 23 ≤ i.val → i.val.Prime →
      i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide
  rcases hTable ⟨l,hlUpper⟩ hlLarge hl with h | h | h
  · change l=23 at h
    have hEq : p=93 := by omega
    exact (by decide : ¬Nat.Prime 93) (hEq ▸ hp)
  · change l=29 at h
    have hEq : p=117 := by omega
    exact (by decide : ¬Nat.Prime 117) (hEq ▸ hp)
  · change l=31 at h
    have hEq : p=125 := by omega
    exact (by decide : ¬Nat.Prime 125) (hEq ▸ hp)

private theorem five_single_copy {u : ℕ} (hu : Odd u) (hAvoid : ¬5∣u) :
    (9^u+1).factorization 5=1 := by
  have hp := Nat.prime_five
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have hLTE : (9^u+1).factorization 5 = (10:ℕ).factorization 5+u.factorization 5 := by
    simpa only [one_pow, Nat.factorization_def _ hp] using
      padicValNat.pow_add_pow (p := 5) (x := 9) (y := 1)
        (by decide) (by decide) (by decide) hu
  rw [Nat.factorization_eq_zero_of_not_dvd hAvoid, add_zero] at hLTE
  have hPos : 1 ≤ (10:ℕ).factorization 5 :=
    (hp.dvd_iff_one_le_factorization (by decide)).mp (by decide)
  have hNo : ¬2 ≤ (10:ℕ).factorization 5 := fun h =>
    (by decide : ¬(5:ℕ)^2∣10) ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
  omega

private theorem binary_five_source_iff (a : ℕ) :
    5 ∣ 2^a+1 ↔ a%4=2 := by
  have hSq : (2 : ZMod 5)^2 = -1 := by decide
  have hTable : ∀ i : Fin 4, (2 : ZMod 5)^i.val = -1 ↔ i.val=2 := by decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (2 < (5:ℕ)) := ⟨by decide⟩
  have hOrder : orderOf (2 : ZMod 5) = 4 := order_four_of_sq hSq
  have hReduce := pow_mod_orderOf (x := (2 : ZMod 5)) a
  rw [hOrder] at hReduce
  rw [dvd_pow_add_one_iff, Nat.cast_ofNat, ← hReduce]
  exact hTable ⟨a%4, Nat.mod_lt _ (by decide)⟩

private theorem successor_valuation_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (p : ℕ) :
    (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization p) =
      (2 : ℕ).factorization p + n.factorization p := by
  have hNZ (q : ℕ) (_ : q ∈ n.primeFactors) : 1+q^n.factorization q ≠ 0 := by omega
  rw [← Nat.factorization_prod_apply hNZ, prod_eq_two_mul h,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) h.2.ne', Finsupp.add_apply]

private theorem three_prime_mem {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : 0 < u) (hE : n.factorization 3 = 2*u) : 3 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ?_, hn.2.ne'⟩
  exact (Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)

private theorem three_successor {u n : ℕ} (hE : n.factorization 3 = 2*u) :
    1+3^n.factorization 3 = 9^u+1 := by
  rw [hE,pow_mul,show (3:ℕ)^2=9 by decide,Nat.add_comm]

private theorem five_needs_second_source {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : Odd u) (hE : n.factorization 3 = 2*u) (hFive : 2 ≤ n.factorization 5)
    (hAvoid : ¬5 ∣ u) :
    ∃ q ∈ n.primeFactors, q≠3 ∧ q≠5 ∧ 5 ∣ 1+q^n.factorization q := by
  let f (q : ℕ) := (1+q^n.factorization q).factorization 5
  have hThree := three_prime_mem hn hu.pos hE
  have hAtThree : f 3 = 1 := by
    dsimp only [f]
    rw [three_successor hE]
    exact five_single_copy hu hAvoid
  have hAtTwo : (2:ℕ).factorization 5=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hAll : (∑ q ∈ n.primeFactors, f q) = n.factorization 5 := by
    simpa only [f, hAtTwo, zero_add] using successor_valuation_balance hn 5
  by_contra! hNone
  have hZero : ∑ q ∈ n.primeFactors.erase 3, f q = 0 := by
    apply sum_eq_zero
    intro q hq
    obtain ⟨hq₃,hqQ⟩ := mem_erase.mp hq
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases hq₅ : q=5
    · subst q
      rw [Nat.add_comm]
      have hPow : 5 ∣ 5^n.factorization 5 := dvd_pow_self _ (by omega)
      exact fun h => Nat.prime_five.not_dvd_one ((Nat.dvd_add_right hPow).mp h)
    · exact hNone q hqQ hq₃ hq₅
  have hSplit := sum_erase_add n.primeFactors f hThree
  rw [hZero,hAtThree,zero_add,hAll] at hSplit
  omega

private theorem five_needs_second_odd_source {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : Odd u) (hE : n.factorization 3 = 2*u) (hFive : 2 ≤ n.factorization 5)
    (hAvoid : ¬5 ∣ u) (hBinary : padicValNat 2 n % 4 ≠ 2) :
    ∃ q ∈ n.primeFactors.erase 2, q≠3 ∧ q≠5 ∧ 5 ∣ 1+q^n.factorization q := by
  obtain ⟨q,hq,hq₃,hq₅,hDiv⟩ := five_needs_second_source hn hu hE hFive hAvoid
  have hq₂ : q≠2 := by
    rintro rfl
    apply hBinary
    apply (binary_five_source_iff _).mp
    simpa only [Nat.factorization_def _ Nat.prime_two, Nat.add_comm 1] using hDiv
  exact ⟨q,mem_erase.mpr ⟨hq₂,hq⟩,hq₃,hq₅,hDiv⟩

/-- The fixed exponent-two branch with its separate source for repeated five. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S → 5 ∈ S →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    n.factorization 3 = 2 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (n.factorization 5 % 12 = 6 → 601 ∣ n) → (n.factorization 5 % 20 = 10 → 41 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (padicValNat 2 n % 4 = 2 ∨
      ∃ q ∈ n.primeFactors.erase 2, q ≠ 3 ∧ q ≠ 5 ∧ 5 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

/-- The higher exponent branch with a prime cutoff on the successor of three. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S → 5 ∈ S →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ∀ u : ℕ, Odd u → n.factorization 3 = 2 * u → 23 ≤ u →
    (∀ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ¬ q ∣ u) →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (n.factorization 5 % 12 = 6 → 601 ∣ n) → (n.factorization 5 % 20 = 10 → 41 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 9 ^ u + 1 → 149 ≤ p) →
    (padicValNat 2 n % 4 = 2 ∨
      ∃ q ∈ n.primeFactors.erase 2, q ≠ 3 ∧ q ≠ 5 ∧ 5 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hFixed hVariable
  obtain ⟨A₁, hA₁⟩ := hFixed
  obtain ⟨A₂, hA₂⟩ := hVariable
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn S hS hSize hThree hFive _hVeto hFiveTable hSevenTable hU
    hThirteen h313 h601 h41 hCross
  obtain ⟨u,hOdd,hExp,hCases,hAvoid⟩ := hU
  have hRepeated : 2 ≤ n.factorization 5 :=
    (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 5).mp hFive).2.2
  have hNoFive : ¬5∣u := hAvoid 5 (by decide)
  have hSupply : padicValNat 2 n % 4 = 2 ∨
      ∃ q ∈ n.primeFactors.erase 2, q ≠ 3 ∧ q ≠ 5 ∧ 5 ∣ 1 + q ^ n.factorization q := by
    by_cases hBinary : padicValNat 2 n % 4 = 2
    · exact Or.inl hBinary
    · exact Or.inr (five_needs_second_odd_source hn hOdd hExp hRepeated hNoFive hBinary)
  rcases hCases with hOne | hLarge
  · have hExpTwo : n.factorization 3 = 2 := by simpa only [hOne,mul_one] using hExp
    exact (hA₁ n hn S hS hSize hThree hFive hFiveTable hSevenTable hExpTwo
      hThirteen h313 h601 h41 hCross hSupply).trans (le_max_left _ _)
  · have hCutoff (p : ℕ) (hp : p.Prime) (hP₂ : p ≠ 2) (hP₅ : p ≠ 5) (hDiv : p ∣ 9^u+1) :
        149 ≤ p :=
      least_other_odd_prime hp (hp.two_le.lt_of_ne hP₂.symm) hP₅ hOdd hAvoid hDiv
    exact (hA₂ n hn S hS hSize hThree hFive hFiveTable hSevenTable u hOdd hExp hLarge
      hAvoid hThirteen h313 h601 h41 hCross hCutoff hSupply).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
