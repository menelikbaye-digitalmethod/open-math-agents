import OMAStatements.S_oeis_a342833
import Mathlib

namespace LastDigitRecords
open Finset
open OMA.S_oeis_a342833

private instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem cofactor_one {m d : ℕ} (hm : ¬ 5 ∣ m) (hd : d ∣ m)
    (he : d % 10 = m % 10) : ((m / d : ℕ) : ZMod 5) = 1 := by
  have hdc : (d : ZMod 5) ≠ 0 := by
    intro h
    exact hm (((ZMod.natCast_eq_zero_iff d 5).1 h).trans hd)
  have hcast : (d : ZMod 5) = m :=
    (ZMod.natCast_eq_natCast_iff' d m 5).2 (by omega)
  have hmuld : ((m / d : ℕ) : ZMod 5) * (d : ZMod 5) = m := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
  apply mul_right_cancel₀ hdc
  rw [hmuld, one_mul, hcast]

private theorem exponent_window {p r s width : ℕ} (hw : 0 < width)
    (hp : (p : ZMod 5) ≠ 0)
    (horder : ∀ j : ℕ, 0 < j → j < width → (p : ZMod 5) ^ j ≠ 1)
    (hblock : r / width = s / width) (hpow : (p : ZMod 5)^r = (p : ZMod 5)^s) :
    r = s := by
  have oneWay : ∀ a b : ℕ, a / width = b / width →
      (p : ZMod 5)^a = (p : ZMod 5)^b → a ≤ b → a = b := by
    intro a b hab hpow hab'
    by_contra hne
    have hsub : 0 < b-a := by omega
    have ha := Nat.mod_add_div a width
    have hb := Nat.mod_add_div b width
    have hma := Nat.mod_lt a hw
    have hmb := Nat.mod_lt b hw
    rw [← hab] at hb
    have hsmall : b-a < width := by omega
    have hsum : b = a + (b-a) := by omega
    have heq : (p : ZMod 5)^a * (p : ZMod 5)^(b-a) = (p : ZMod 5)^a * 1 := by
      rw [← pow_add, ← hsum, mul_one, hpow]
    exact horder _ hsub hsmall (mul_left_cancel₀ (pow_ne_zero _ hp) heq)
  rcases le_total r s with h | h
  · exact oneWay r s hblock hpow h
  · exact (oneWay s r hblock.symm hpow.symm h).symm

private theorem compression_count {m p width cap : ℕ} (hm0 : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (hp5 : (p : ZMod 5) ≠ 0) (hw : 0 < width)
    (horder : ∀ j : ℕ, 0 < j → j < width → (p : ZMod 5)^j ≠ 1)
    (hcap : ∀ d : ℕ, d ∣ m → d % 10 = m % 10 → (m/d).factorization p ≤ cap) :
    lastDigitDivisors m ≤ (cap/width+1) * (ordCompl[p] m).divisors.card := by
  let f (d : ℕ) : ℕ × ℕ := ((m/d).factorization p / width, ordCompl[p] (m/d))
  rw [← Finset.card_range (cap/width+1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro d hd
    obtain ⟨hd', he⟩ := Finset.mem_filter.mp hd
    have hdiv := (Nat.mem_divisors.mp hd').1
    have hqd : m/d ∣ m := ⟨d, (Nat.div_mul_cancel hdiv).symm⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hcap d hdiv he))),
      Nat.mem_divisors.mpr ⟨Nat.ordCompl_dvd_ordCompl_of_dvd hqd p,
        (Nat.ordCompl_pos p hm0).ne'⟩⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have had := (Nat.mem_divisors.mp ha'.1).1
    have hbd := (Nat.mem_divisors.mp hb'.1).1
    have hqa := cofactor_one hm5 had ha'.2
    have hqb := cofactor_one hm5 hbd hb'.2
    have hrem : ordCompl[p] (m/a) = ordCompl[p] (m/b) := congrArg Prod.snd hab
    have hfullA : p ^ (m/a).factorization p * ordCompl[p] (m/a) = m/a :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    have hfullB : p ^ (m/b).factorization p * ordCompl[p] (m/b) = m/b :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    have hpa : (p : ZMod 5) ^ (m/a).factorization p * (ordCompl[p] (m/a) : ℕ) = 1 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hfullA, hqa]
    have hpb : (p : ZMod 5) ^ (m/b).factorization p * (ordCompl[p] (m/b) : ℕ) = 1 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hfullB, hqb]
    have hnon : ((ordCompl[p] (m/a) : ℕ) : ZMod 5) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hpa
      exact (zero_ne_one : (0 : ZMod 5) ≠ 1) hpa
    rw [← hrem] at hpb
    have he := exponent_window hw hp5 horder (congrArg Prod.fst hab)
      (mul_right_cancel₀ hnon (hpa.trans hpb.symm))
    have hdivEq : m/a = m/b := hfullA.symm.trans (by rw [hrem, he, hfullB])
    have hpos : 0 < m/a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) had)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm0 had))
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [Nat.div_mul_cancel had, hdivEq, Nat.div_mul_cancel hbd]

private theorem power_divisor_count {p a u : ℕ} (hp : p.Prime) (hc : p.Coprime u) :
    (p^a * u).divisors.card = (a+1) * u.divisors.card := by
  rw [Nat.Coprime.card_divisors_mul (hc.pow_left a), Nat.divisors_prime_pow hp]
  simp

private theorem standard_cap {m p d : ℕ} (hm : m ≠ 0) (hd : d ∣ m) :
    (m/d).factorization p ≤ m.factorization p :=
  (Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero hm (show m/d ∣ m from ⟨d, (Nat.div_mul_cancel hd).symm⟩))
    hm).2 ⟨d, (Nat.div_mul_cancel hd).symm⟩ p

private theorem even_cap {m d : ℕ} (hm : m ≠ 0) (hm2 : 2 ∣ m)
    (hd : d ∣ m) (he : d % 10 = m % 10) :
    (m/d).factorization 2 ≤ m.factorization 2 - 1 := by
  have hd0 := ne_zero_of_dvd_ne_zero hm hd
  have hd2 : 2 ∣ d := by
    have hmEven := Nat.dvd_iff_mod_eq_zero.mp hm2
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hfact := ((by decide : Nat.Prime 2).dvd_iff_one_le_factorization hd0).mp hd2
  rw [Nat.factorization_div hd, Finsupp.tsub_apply]
  omega

private theorem compress_small {m p width cap : ℕ}
    (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m) (hp : p.Prime) (hp5 : (p : ZMod 5) ≠ 0)
    (hw : 0 < width) (horder : ∀ j : ℕ, 0 < j → j < width → (p : ZMod 5)^j ≠ 1)
    (hcap : ∀ d : ℕ, d ∣ m → d % 10 = m % 10 → (m/d).factorization p ≤ cap)
    (hle : cap/width ≤ m.factorization p) (hgain : 10 < p^(m.factorization p-cap/width)) :
    ∃ t : ℕ, 0 < t ∧ 10*t < m ∧ lastDigitDivisors m ≤ t.divisors.card := by
  set u := ordCompl[p] m
  let t := p^(cap/width)*u
  have hu := Nat.ordCompl_pos p hm
  have ht : 0 < t := Nat.mul_pos (pow_pos hp.pos _) hu
  have hmul : t * p^(m.factorization p-cap/width) = m := by
    calc
      _ = p^(cap/width + (m.factorization p-cap/width))*u := by
        rw [pow_add]; simp [t, mul_right_comm]
      _ = m := by
        rw [Nat.add_sub_of_le hle]
        exact Nat.ordProj_mul_ordCompl_eq_self _ _
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← hmul, mul_comm 10 t]
    exact Nat.mul_lt_mul_of_pos_left hgain ht
  · rw [power_divisor_count hp (Nat.coprime_ordCompl hp hm)]
    exact compression_count hm hm5 hp5 hw horder hcap

private theorem replace_prime {m p q cutoff factor : ℕ}
    (hm : m ≠ 0) (hp : p.Prime) (hq : q.Prime) (hqnd : ¬ q ∣ m)
    (hqp : q ≤ p) (hcut : cutoff ≤ m.factorization p) (hsmall : factor*q^cutoff < p^cutoff) :
    ∃ t : ℕ, 0 < t ∧ factor*t < m ∧ m.divisors.card ≤ t.divisors.card := by
  set u := ordCompl[p] m
  set e := m.factorization p
  have hfac : p^e * u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hu := Nat.ordCompl_pos p hm
  have hqcop : q.Coprime u := hq.coprime_iff_not_dvd.mpr
    (fun h => hqnd (h.trans (Nat.ordCompl_dvd _ _)))
  have hpow : factor*q^e < p^e := by
    have hre : e = cutoff + (e-cutoff) := by omega
    nth_rw 1 [hre]
    rw [pow_add, ← mul_assoc]
    calc
      _ < p^cutoff * q^(e-cutoff) := Nat.mul_lt_mul_of_pos_right hsmall (pow_pos hq.pos _)
      _ ≤ p^e := by
        conv_rhs => rw [hre, pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqp _)
  refine ⟨q^e*u, Nat.mul_pos (pow_pos hq.pos _) hu, ?_, ?_⟩
  · rw [← mul_assoc, ← hfac]
    exact Nat.mul_lt_mul_of_pos_right hpow hu
  · rw [power_divisor_count hq hqcop, ← hfac,
      power_divisor_count hp (Nat.coprime_ordCompl hp hm)]

open scoped Pointwise

private def divPowers (p e : ℕ) : List ℕ :=
  (List.range (e+1)).map fun j => p^j

private theorem divPowers_eq (p e : ℕ) (hp : p.Prime) :
    (p^e).divisors = (divPowers p e).toFinset := by
  ext d
  simp only [Nat.mem_divisors_prime_pow hp, divPowers, List.mem_toFinset,
    List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor <;> rintro ⟨j,hj,he⟩ <;> exact ⟨j,hj,he.symm⟩

private def productList (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun x => ys.map (fun y => x*y)

private theorem productList_toFinset (xs ys : List ℕ) :
    (productList xs ys).toFinset = xs.toFinset * ys.toFinset := by
  ext i
  simp [productList, Finset.mem_mul]

private def smoothProduct (a b c d e f : ℕ) : ℕ :=
  2^a * (3^b * (7^c * (11^d * (31^e * 41^f))))

private def smoothDivisors (a b c d e f : ℕ) : List ℕ :=
  productList (divPowers 2 a) (productList (divPowers 3 b) (productList (divPowers 7 c)
    (productList (divPowers 11 d) (productList (divPowers 31 e) (divPowers 41 f)))))

private theorem smoothDivisors_eq (a b c d e f : ℕ) :
    (smoothProduct a b c d e f).divisors = (smoothDivisors a b c d e f).toFinset := by
  simp only [smoothProduct, smoothDivisors, Nat.divisors_mul, productList_toFinset,
    divPowers_eq 2 a (by decide), divPowers_eq 3 b (by decide),
    divPowers_eq 7 c (by decide), divPowers_eq 11 d (by decide),
    divPowers_eq 31 e (by decide), divPowers_eq 41 f (by decide)]

private def smoothCount (a b c d e f : ℕ) : ℕ :=
  (smoothDivisors a b c d e f).countP (fun k => k%10 == smoothProduct a b c d e f %10)

private theorem smoothCount_bound (a b c d e f : ℕ) :
    lastDigitDivisors (smoothProduct a b c d e f) ≤ smoothCount a b c d e f := by
  let xs := smoothDivisors a b c d e f
  let pred := fun k : ℕ => k%10 == smoothProduct a b c d e f %10
  have he : ((xs.toFinset).filter
      fun k => k%10 = smoothProduct a b c d e f %10) = (xs.filter pred).toFinset := by
    ext k
    simp [pred]
  rw [lastDigitDivisors, smoothDivisors_eq, he]
  simpa [smoothCount, xs, pred, List.countP_eq_length_filter] using
    (List.toFinset_card_le (xs.filter pred))

private def witnessExponents : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,0,0), (1,0,0,0), (2,0,0,0), (1,1,0,0), (2,1,0,0), (3,1,0,0),
   (2,2,0,0), (4,1,0,0), (2,1,1,0), (3,1,1,0), (2,2,1,0), (4,1,1,0),
   (3,2,1,0), (4,2,1,0), (3,1,1,1), (2,2,1,1), (4,1,1,1), (3,2,1,1),
   (4,2,1,1)]

private def witnessValue (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let (a,b,c,d) := x
  (2^a * (3^b * (5^c * 7^d)), (a+1) * ((b+1) * ((c+1) * (d+1))))

private def witnesses : List (ℕ × ℕ) :=
  witnessExponents.map witnessValue

private theorem witnesses_valid (x : ℕ × ℕ) (hx : x ∈ witnesses) :
    x.2 ≤ x.1.divisors.card ∧ 0 < x.1 := by
  rcases List.mem_map.mp hx with ⟨⟨a,b,c,d⟩, _, rfl⟩
  have hc5 : (5 : ℕ).Coprime (7^d) := (by decide : (5 : ℕ).Coprime 7).pow_right d
  have hc3 : (3 : ℕ).Coprime (5^c*7^d) :=
    ((by decide : (3 : ℕ).Coprime 5).pow_right c).mul_right
      ((by decide : (3 : ℕ).Coprime 7).pow_right d)
  have hc2 : (2 : ℕ).Coprime (3^b*(5^c*7^d)) :=
    ((by decide : (2 : ℕ).Coprime 3).pow_right b).mul_right
      (((by decide : (2 : ℕ).Coprime 5).pow_right c).mul_right
        ((by decide : (2 : ℕ).Coprime 7).pow_right d))
  refine ⟨?_, by simp only [witnessValue]; positivity⟩
  simp [witnessValue, power_divisor_count (by decide : Nat.Prime 2) hc2,
    power_divisor_count (by decide : Nat.Prime 3) hc3,
    power_divisor_count (by decide : Nat.Prime 5) hc5,
    Nat.divisors_prime_pow (by decide : Nat.Prime 7)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem finite_test :
    ∀ (a : Fin 4) (b : Fin 3) (c : Fin 2) (d : Fin 3) (e f : Fin 2),
      let m := smoothProduct a b c d e f
      let count := smoothCount a b c d e f
      count ≤ 2 ∨ witnesses.any (fun x => decide (10*x.1 < m ∧ count ≤ x.2)) = true := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem finite_witness (a : Fin 4) (b : Fin 3) (c : Fin 2) (d : Fin 3) (e f : Fin 2) :
    let m := smoothProduct a b c d e f
    lastDigitDivisors m ≤ 2 ∨
      ∃ t : ℕ, 0 < t ∧ 10*t < m ∧ lastDigitDivisors m ≤ t.divisors.card := by
  let m := smoothProduct a b c d e f
  change lastDigitDivisors m ≤ 2 ∨ _
  have h := finite_test a b c d e f
  have hUpper := smoothCount_bound a b c d e f
  change smoothCount a b c d e f ≤ 2 ∨
    witnesses.any (fun x => decide (10*x.1 < m ∧ smoothCount a b c d e f ≤ x.2)) = true at h
  rcases h with h | h
  · exact Or.inl (hUpper.trans h)
  · rcases List.any_eq_true.mp h with ⟨x, hx, hb⟩
    have hb' := of_decide_eq_true hb
    have hv := witnesses_valid x hx
    exact Or.inr ⟨x.1, hv.2, hb'.1, hUpper.trans (hb'.2.trans hv.1)⟩

private def HasSmaller (m : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ 10*t < m ∧ lastDigitDivisors m ≤ t.divisors.card

private theorem scaled_divisor_count {b t : ℕ} (hb : 0 < b) (ht : t ≠ 0) :
    (((b*t).divisors).filter fun d => b ∣ d).card = t.divisors.card := by
  have hInjective : Function.Injective (fun i : ℕ => b*i) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hb h
  rw [← Finset.card_image_of_injective t.divisors hInjective]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hdiv, _⟩, j, rfl⟩
    obtain ⟨k, hk⟩ := hdiv
    exact ⟨j, ⟨⟨k, hInjective (by simpa [mul_assoc] using hk)⟩, ht⟩, rfl⟩
  · rintro ⟨j, ⟨hd, _⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left _ hd, Nat.mul_ne_zero hb.ne' ht⟩, dvd_mul_right _ _⟩

private theorem score_ten (t : ℕ) (ht : t ≠ 0) :
    lastDigitDivisors (10*t) = t.divisors.card := by
  simpa [lastDigitDivisors, Nat.dvd_iff_mod_eq_zero] using
    (scaled_divisor_count (b:=10) (by decide) ht)

private theorem score_five (t : ℕ) (ht : t ≠ 0) (ht2 : ¬ 2 ∣ t) :
    lastDigitDivisors (5*t) = t.divisors.card := by
  rw [← scaled_divisor_count (b:=5) (by decide) ht]
  unfold lastDigitDivisors
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, he⟩
    exact ⟨hd, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · rintro ⟨hd, h5⟩
    have htmod := Nat.dvd_iff_mod_eq_zero.not.mp ht2
    have hd2 : ¬ 2 ∣ d := by
      intro hh
      rcases ((by decide : Nat.Prime 2).dvd_mul).mp (hh.trans (Nat.mem_divisors.mp hd).1) with bad | bad
      · norm_num at bad
      · exact ht2 bad
    have hdmod := Nat.dvd_iff_mod_eq_zero.not.mp hd2
    have hd5 := Nat.dvd_iff_mod_eq_zero.mp h5
    exact ⟨hd, by omega⟩

private theorem score_le_divisors (m : ℕ) : lastDigitDivisors m ≤ m.divisors.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem cast_ne_zero_mod_five {m p : ℕ} (hm : ¬ 5 ∣ m) (hp : p ∣ m) :
    (p : ZMod 5) ≠ 0 := fun h => hm (((ZMod.natCast_eq_zero_iff p 5).1 h).trans hp)

private theorem order_four {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 7)
    (j : ℕ) (hj : 0 < j) (hj' : j < 4) : (p : ZMod 5)^j ≠ 1 := by
  rcases hp with rfl | rfl | rfl <;> interval_cases j <;> decide

private theorem compressed_two {m : ℕ} (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (he : 4 ≤ m.factorization 2) : HasSmaller m := by
  have hp : Nat.Prime 2 := by decide
  have hd := (hp.dvd_iff_one_le_factorization hm).2 (by omega : 1 ≤ m.factorization 2)
  apply compress_small hm hm5 hp (by decide) (width:=4) (cap:=m.factorization 2-1)
    (by decide) (order_four (Or.inl rfl)) (fun d h hd' => even_cap hm hd h hd')
  · omega
  · exact (by decide : 10 < 2^4).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem compressed_three {m : ℕ} (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (he : 3 ≤ m.factorization 3) : HasSmaller m := by
  apply compress_small hm hm5 (by decide : Nat.Prime 3) (by decide) (width:=4)
    (cap:=m.factorization 3) (by decide) (order_four (Or.inr (Or.inl rfl)))
    (fun d hd _ => standard_cap hm hd)
  · omega
  · exact (by decide : 10 < 3^3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem compressed_seven {m : ℕ} (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (he : 2 ≤ m.factorization 7) : HasSmaller m := by
  apply compress_small hm hm5 (by decide : Nat.Prime 7) (by decide) (width:=4)
    (cap:=m.factorization 7) (by decide) (order_four (Or.inr (Or.inr rfl)))
    (fun d hd _ => standard_cap hm hd)
  · omega
  · exact (by decide : 10 < 7^2).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem compressed_general {m p : ℕ} (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (hp11 : 11 ≤ p) (hmod : p%5 ≠ 1) :
    HasSmaller m := by
  have he := (hp.dvd_iff_one_le_factorization hm).1 hd
  have horder : ∀ j : ℕ, 0 < j → j < 2 → (p : ZMod 5)^j ≠ 1 := by
    intro j hj hj'
    have hj1 : j = 1 := by omega
    rw [hj1, pow_one]
    intro h
    exact hmod ((ZMod.natCast_eq_natCast_iff' p 1 5).1 h)
  apply compress_small hm hm5 hp (cast_ne_zero_mod_five hm5 hd) (width:=2)
    (cap:=m.factorization p) (by decide) horder (fun d hd' _ => standard_cap hm hd')
  · omega
  · have hpow : 10 < p^1 := by simpa using (show 10 < p by omega)
    exact hpow.trans_le (Nat.pow_le_pow_right hp.pos (by omega))

private theorem replaced_by_five {m p cutoff : ℕ} (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (hp : p.Prime) (hle : 5 ≤ p) (hcut : cutoff ≤ m.factorization p)
    (hgain : 10*5^cutoff < p^cutoff) : HasSmaller m := by
  obtain ⟨t, h₁, h₂, h₃⟩ := replace_prime hm hp (by decide : Nat.Prime 5) hm5 hle hcut hgain
  exact ⟨t, h₁, h₂, (score_le_divisors m).trans h₃⟩

private theorem supported {m : ℕ} (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (hno : ¬ HasSmaller m) {p : ℕ} (hp : p ∈ m.primeFactors) :
    p ∈ ({2,3,7,11,31,41} : Finset ℕ) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have he := (hpr.dvd_iff_one_le_factorization hm).1 hd
  have hlt : p < 51 := by
    by_contra h
    have hp51 : 51 ≤ p := by omega
    apply hno (replaced_by_five hm hm5 hpr (by omega) (cutoff:=1) he ?_)
    simpa using (show 50 < p by omega)
  have hmod : 11 ≤ p → p%5 = 1 := by
    intro hp11
    by_contra h
    exact hno (compressed_general hm hm5 hpr hd hp11 h)
  have h₂ := hpr.two_le
  have hn5 : p ≠ 5 := fun h => hm5 (h ▸ hd)
  clear hm hm5 hno he hd hp
  interval_cases p <;> norm_num at *

private theorem score_without_five {m : ℕ} (hm : m ≠ 0) (hm5 : ¬ 5 ∣ m) :
    lastDigitDivisors m ≤ 2 ∨ HasSmaller m := by
  by_cases h : HasSmaller m
  · exact Or.inr h
  have e2 : m.factorization 2 < 4 :=
    Nat.lt_of_not_ge fun he => h (compressed_two hm hm5 he)
  have e3 : m.factorization 3 < 3 :=
    Nat.lt_of_not_ge fun he => h (compressed_three hm hm5 he)
  have e7 : m.factorization 7 < 2 :=
    Nat.lt_of_not_ge fun he => h (compressed_seven hm hm5 he)
  have e11 : m.factorization 11 < 3 := Nat.lt_of_not_ge fun he =>
    h (replaced_by_five hm hm5 (by decide : Nat.Prime 11) (by decide) he (by decide))
  have e31 : m.factorization 31 < 2 := Nat.lt_of_not_ge fun he =>
    h (replaced_by_five hm hm5 (by decide : Nat.Prime 31) (by decide) he (by decide))
  have e41 : m.factorization 41 < 2 := Nat.lt_of_not_ge fun he =>
    h (replaced_by_five hm hm5 (by decide : Nat.Prime 41) (by decide) he (by decide))
  let a : Fin 4 := ⟨_, e2⟩
  let b : Fin 3 := ⟨_, e3⟩
  let c : Fin 2 := ⟨_, e7⟩
  let d : Fin 3 := ⟨_, e11⟩
  let e : Fin 2 := ⟨_, e31⟩
  let f : Fin 2 := ⟨_, e41⟩
  have hprod : (∏ p ∈ ({2,3,7,11,31,41} : Finset ℕ), p^m.factorization p) = m := by
    calc
      _ = ∏ p ∈ m.primeFactors, p^m.factorization p := by
        symm
        apply Finset.prod_subset (fun _ hp => supported hm hm5 h hp)
        intro p _ hp
        have he : m.factorization p = 0 := Finsupp.notMem_support_iff.mp
          (by simpa [Nat.support_factorization] using hp)
        simp [he]
      _ = m := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hm
  have heq : smoothProduct a b c d e f = m := by
    simpa [a,b,c,d,e,f,smoothProduct, Finset.prod_insert, Finset.prod_singleton] using hprod
  rw [← heq]
  exact finite_witness a b c d e f

private theorem score_odd_multiple_of_five {m : ℕ} (hm : m ≠ 0) (hm5 : 5 ∣ m)
    (hm2 : ¬ 2 ∣ m) : lastDigitDivisors m ≤ 2 ∨ HasSmaller m := by
  obtain ⟨t,rfl⟩ := hm5
  have ht : t ≠ 0 := by simpa using hm
  have ht2 : ¬ 2 ∣ t := fun hd => hm2 (hd.trans (dvd_mul_left t 5))
  rw [score_five t ht ht2]
  by_cases his : ∃ p : ℕ, p ∈ t.primeFactors ∧ 5 ≤ p
  · obtain ⟨p,hp,hle⟩ := his
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have he := (hp'.dvd_iff_one_le_factorization ht).1 hd
    have hcut : 2*2^1 < p^1 := by
      simpa using (show 4 < p by omega)
    obtain ⟨r, hr, hlt, hdv⟩ := replace_prime ht hp' (by decide : Nat.Prime 2) ht2
      (by omega) he hcut
    refine Or.inr ⟨r,hr,by omega,?_⟩
    rwa [score_five t ht ht2]
  have hsub : t.primeFactors ⊆ ({3} : Finset ℕ) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hlt : p < 5 := by
      by_contra h
      exact his ⟨p,hp,by omega⟩
    have hnot2 : p ≠ 2 := fun eq => ht2 (eq ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp2 := hp'.two_le
    interval_cases p <;> norm_num at *
  have hpow : 3^t.factorization 3 = t := by
    have h := (Finset.prod_subset hsub (f:=fun p => p^t.factorization p) (by
      intro p _ hp
      have he : t.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
      simp [he])).symm
    rw [Finset.prod_singleton] at h
    exact h.trans (by simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self ht)
  by_cases hbig : 2 ≤ t.factorization 3
  · obtain ⟨r, hr, hlt, hdv⟩ := replace_prime ht (by decide : Nat.Prime 3)
      (by decide : Nat.Prime 2) ht2 (by decide) hbig (by decide : 2*2^2 < 3^2)
    refine Or.inr ⟨r,hr,by omega,?_⟩
    rwa [score_five t ht ht2]
  · refine Or.inl ?_
    generalize t.factorization 3 = e at hpow hbig
    interval_cases e <;> (rw [← hpow]; decide)

private theorem score_nonzero_last_digit {m : ℕ} (hm : 0 < m) (h10 : ¬ 10 ∣ m) :
    lastDigitDivisors m ≤ 2 ∨ HasSmaller m := by
  by_cases h5 : 5 ∣ m
  · have h₂ : ¬ 2 ∣ m := by
      intro hd
      apply h10
      exact (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd hd h5
    exact score_odd_multiple_of_five hm.ne' h5 h₂
  · exact score_without_five hm.ne' h5

private theorem score_eleven : lastDigitDivisors 11 = 2 := by decide
private theorem score_one : lastDigitDivisors 1 = 1 := by decide
private theorem divisors_two : (2 : ℕ).divisors.card = 2 := by decide

private theorem records_through_eleven :
    ∀ x : Fin 12, IsRecord (x : ℕ) ↔ (x : ℕ) = 1 ∨ (x : ℕ) = 11 := by
  intro x
  have hdec : ∀ x : Fin 12,
      (0 < (x : ℕ) ∧
        ∀ j : Fin 12, 0 < (j : ℕ) → (j : ℕ) < (x : ℕ) →
          lastDigitDivisors j < lastDigitDivisors x) ↔ (x : ℕ) = 1 ∨ (x : ℕ) = 11 := by
    decide
  rw [← hdec x]
  constructor
  · intro h
    exact ⟨h.1, fun j => h.2 j⟩
  · rintro ⟨hx,hj⟩
    refine ⟨hx, fun j hj0 hjx => ?_⟩
    exact hj ⟨j,hjx.trans x.isLt⟩ hj0 hjx

private theorem highly_composite_one : IsHighlyComposite 1 := by
  refine ⟨by decide, ?_⟩
  intro k hk hk'
  omega

private theorem highly_composite_two : IsHighlyComposite 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk hk'
  have hk1 : k=1 := by omega
  subst k
  decide

private theorem no_record_ten : ¬ IsRecord 10 := by
  intro h
  have hlt := h.2 1 (by decide) (by decide)
  rw [score_one, (by decide : lastDigitDivisors 10 = 1)] at hlt
  omega

private theorem no_record_twenty : ¬ IsRecord 20 := by
  intro h
  have hlt := h.2 11 (by decide) (by decide)
  rw [score_eleven, (by decide : lastDigitDivisors 20 = 2)] at hlt
  omega

private theorem record_requires_ten {m : ℕ} (hm : 11 < m) (hr : IsRecord m) : 10 ∣ m := by
  by_contra h
  rcases score_nonzero_last_digit hr.1 h with hle | ⟨t,ht,hlt,hscore⟩
  · have hstrict := hr.2 11 (by decide) hm
    rw [score_eleven] at hstrict
    omega
  · have hstrict := hr.2 (10*t) (by omega) hlt
    rw [score_ten t ht.ne'] at hstrict
    omega

private theorem record_ten_iff {m : ℕ} (hm : 3 ≤ m) :
    IsRecord (10*m) ↔ IsHighlyComposite m := by
  have hm0 : 0 < m := by omega
  constructor
  · intro hr
    refine ⟨hm0,fun k hk hkm => ?_⟩
    simpa [score_ten k hk.ne', score_ten m hm0.ne'] using
      hr.2 (10*k) (by omega) (by omega)
  · intro hc
    have htau := hc.2 2 (by decide) (by omega : 2 < m)
    rw [divisors_two] at htau
    refine ⟨by omega,fun k hk hklt => ?_⟩
    rw [score_ten m hm0.ne']
    by_cases hd : 10 ∣ k
    · obtain ⟨t,rfl⟩ := hd
      have ht : 0 < t := by omega
      rw [score_ten t ht.ne']
      exact hc.2 t ht (by omega)
    · rcases score_nonzero_last_digit hk hd with hle | ⟨t,ht,hlt,hscore⟩
      · exact hle.trans_lt htau
      · exact hscore.trans_lt (hc.2 t ht (by omega))

private def position (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 11 else 10*n

private theorem position_increases : StrictMono position := by
  intro a b h
  unfold position
  split_ifs <;> omega

private theorem record_position (n : ℕ) : IsRecord (position n) ↔ IsHighlyComposite n := by
  by_cases hn : n < 3
  · interval_cases n
    · simp [position, IsRecord, IsHighlyComposite]
    · have hr := (records_through_eleven ⟨1,by decide⟩).2 (Or.inl rfl)
      simp [position,hr,highly_composite_one]
    · have hr := (records_through_eleven ⟨11,by decide⟩).2 (Or.inr rfl)
      simp [position,hr,highly_composite_two]
  · simpa [position, show n ≠ 1 by omega, show n ≠ 2 by omega] using
      record_ten_iff (m:=n) (by omega)

private theorem record_in_range (m : ℕ) (h : IsRecord m) : m ∈ Set.range position := by
  by_cases hm : m ≤ 11
  · rcases (records_through_eleven ⟨m,by omega⟩).1 h with rfl | rfl
    · exact ⟨1,by decide⟩
    · exact ⟨2,by decide⟩
  obtain ⟨j,rfl⟩ := record_requires_ten (by omega) h
  by_cases hj : j < 3
  · interval_cases j
    · exact False.elim (by simpa using h.1)
    · exact False.elim (no_record_ten (by simpa using h))
    · exact False.elim (no_record_twenty (by simpa using h))
  exact ⟨j,by simp [position,show j ≠ 1 by omega,show j ≠ 2 by omega]⟩

private theorem highly_composite_infinite : (Set.ofPred IsHighlyComposite).Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  have hExists : ∃ m : ℕ, 0 < m ∧ B < m.divisors.card := by
    refine ⟨2^B,by positivity,?_⟩
    rw [Nat.divisors_prime_pow (by decide : Nat.Prime 2)]
    simp
  let m := Nat.find hExists
  have hm := Nat.find_spec hExists
  have hc : IsHighlyComposite m := by
    refine ⟨hm.1,fun k hk hkm => ?_⟩
    have hNo := Nat.find_min hExists hkm
    exact (le_of_not_gt fun h => hNo ⟨hk,h⟩).trans_lt hm.2
  exact (not_lt_of_ge (hB hc)) (hm.2.trans_le (Nat.card_divisors_le_self _))

private theorem record_infinite : (Set.ofPred IsRecord).Infinite := by
  have hi := highly_composite_infinite.image position_increases.injective.injOn
  exact hi.mono (by rintro _ ⟨x,hx,rfl⟩; exact (record_position x).2 hx)

private theorem ordinal_match (n : ℕ) (hn : 3 ≤ n) :
    Nat.nth IsRecord (n-1) = 10*Nat.nth IsHighlyComposite (n-1) := by
  have hfun : (fun n => IsRecord (position n)) = IsHighlyComposite := by
    funext n
    exact propext (record_position n)
  have hcomp := (Nat.nth_comp_of_strictMono (n:=n-1)
    position_increases record_in_range (fun h => (record_infinite h).elim)).symm
  rw [hfun] at hcomp
  have h₂ : Nat.nth IsHighlyComposite 1 = 2 := by
    classical
    have hc : Nat.count IsHighlyComposite 2 = 1 := by
      rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
      simp [IsHighlyComposite]
    rw [← hc]
    exact Nat.nth_count highly_composite_two
  have hgt : 2 < Nat.nth IsHighlyComposite (n-1) := by
    rw [← h₂]
    exact Nat.nth_strictMono highly_composite_infinite (by omega)
  simp [position,show Nat.nth IsHighlyComposite (n-1) ≠ 1 by omega,
    show Nat.nth IsHighlyComposite (n-1) ≠ 2 by omega] at hcomp
  exact hcomp

end LastDigitRecords

theorem OMA.solution : type_of% @OMA.S_oeis_a342833.main := by
  exact LastDigitRecords.ordinal_match
