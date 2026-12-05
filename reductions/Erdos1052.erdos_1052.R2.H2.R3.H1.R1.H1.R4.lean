import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-!
Partition the simple prime factors of the seed 2^a+1 by the multiplicative
order of 2 modulo each prime. The number of possible orders is exactly the
divisor count of the odd part of a. The reverse implication uses the
cyclotomic multiplicity argument of @Masselorc (desk notes 197849 and 197852).

Two unconditional estimates accompany the equivalence. A class with common
order 2d and size k satisfies (2d)^k k! ≤ 2^d+1. For any integer cutoff X,
the seed count is at most Ω(c)+π(X)+(a+1)/(X+1). Here Ω counts prime factors
with multiplicity. The second bound follows by charging distinct prime
exponents of Mersenne leaves to the two-adic budget. Chebyshev's estimate then
gives y² log y ≤ 16(a+1) for sufficiently large y, where y is the seed count
in excess of Ω(c). The size threshold is independent of the core.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R4 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1
-- Credit: @CBaquero

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4

open Finset ArithmeticFunction

/-- Uniformly bound the number of divisors of the odd part of the exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (ordCompl[2] a).divisors.card ≤ K

/-- Uniformly bound a single admissible multiplicative-order class. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ o ∈ (2*a).divisors \ a.divisors,
        (S.filter (fun p => orderOf (2 : ZMod p) = o)).card ≤ K

namespace SeedLayers
open Polynomial
lemma omega_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, f i ≠ 0) :
    cardFactors (∏ i ∈ S, f i) = ∑ i ∈ S, cardFactors (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    have hn : ∀ i ∈ S, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [prod_insert hb, sum_insert hb, cardFactors_mul (hf b (mem_insert_self b S))
      (prod_ne_zero_iff.mpr hn), ih hn]

lemma layers_le_omega {a : ℕ} (ha : 0 < a) :
    ((2*a).divisors \ a.divisors).card ≤ cardFactors (2^a+1) := by
  classical
  let B := (2*a).divisors \ a.divisors
  let f (d : ℕ) := ((cyclotomic d ℤ).eval 2).natAbs
  have hd : ∀ d ∈ B, 1 < d := by
    intro d hd
    have hpos := Nat.pos_of_mem_divisors (mem_sdiff.mp hd).1
    by_contra! hn
    have he : d = 1 := by omega
    exact (mem_sdiff.mp hd).2 (he ▸ (Nat.mem_divisors.mpr ⟨one_dvd _, ha.ne'⟩))
  have hf : ∀ d ∈ B, 1 < f d := by
    intro d h
    exact sub_one_lt_natAbs_cyclotomic_eval (hd d h) (by decide : (2 : ℕ) ≠ 1)
  have hp := congrArg (Polynomial.eval (2 : ℤ))
    (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (d:=a) (n:=2*a) ⟨2, by ring⟩ (by positivity))
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_prod] at hp
  have hz : (2 : ℤ)^a - 1 ≠ 0 := sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num : (1 : ℤ) < 2) ha.ne').ne'
  have hc : (∏ d ∈ B, (cyclotomic d ℤ).eval 2) = (2:ℤ)^a+1 := by
    apply mul_left_cancel₀ hz
    calc _ = (2:ℤ)^(2*a)-1 := hp
         _ = _ := by rw [show 2*a = a*2 by ring, pow_mul]; ring
  have hAbs (U : Finset ℕ) (g : ℕ → ℤ) :
      (∏ i ∈ U, g i).natAbs = ∏ i ∈ U, (g i).natAbs := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert z V hz IH => simp [prod_insert hz, Int.natAbs_mul, IH]
  have hfprod : ∏ d ∈ B, f d = 2^a+1 := by
    change (∏ d ∈ B, ((cyclotomic d ℤ).eval 2).natAbs) = 2^a+1
    rw [← hAbs B (fun d => (cyclotomic d ℤ).eval 2), hc]
    simpa using Int.natAbs_natCast (2^a+1)
  rw [← hfprod, omega_finset_prod B f (fun i hi => (lt_trans zero_lt_one (hf i hi)).ne')]
  calc B.card = ∑ _i ∈ B, (1:ℕ) := by simp
       _ ≤ _ := Finset.sum_le_sum (fun i hi => cardFactors_pos_iff_one_lt.mpr (hf i hi))

theorem odd_divisor_count_le {t m : ℕ} (hm : Odd m) :
    m.divisors.card ≤ cardFactors (2^((2:ℕ)^t*m)+1) := by
  let a := (2:ℕ)^t*m
  have ha : 0 < a := Nat.mul_pos (by positivity) hm.pos
  apply le_trans ?_ (layers_le_omega ha)
  let e (d : ℕ) := (2:ℕ)^(t+1)*d
  apply Finset.card_le_card_of_injOn e
  · intro d hd
    simp only [e, Finset.mem_coe, Finset.mem_sdiff, Nat.mem_divisors]
    have hm' := (Nat.mem_divisors.mp hd).1
    refine ⟨⟨?_, by positivity⟩, ?_⟩
    · calc (2:ℕ)^(t+1)*d ∣ (2:ℕ)^(t+1)*m := Nat.mul_dvd_mul_left _ hm'
           _ = 2*a := by dsimp [a]; rw [pow_succ]; ring
    · rintro ⟨hda, _⟩
      have hb : (2:ℕ)^(t+1) ∣ a := (dvd_mul_right _ d).trans hda
      rw [pow_succ] at hb
      have hm2 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (2:ℕ)^t) hb
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hm2)
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he

theorem odd_divisor_count_le_core_add_seed {t m c : ℕ} {S : Finset ℕ}
    (hm : Odd m) (hc : 0 < c) (hS : ∀ p ∈ S, p.Prime)
    (hD : 2^((2:ℕ)^t*m)+1 ∣ c * ∏ p ∈ S, p) :
    m.divisors.card ≤ cardFactors c +
      (S.filter (fun p => p ∣ 2^((2:ℕ)^t*m)+1)).card := by
  classical
  let D : ℕ := 2^((2:ℕ)^t*m)+1
  let T := S.filter (fun p => p ∣ D)
  have hDn : D ≠ 0 := by dsimp [D]; positivity
  have hT : ∀ p ∈ T, p.Prime :=
    fun p hp => hS p (Finset.mem_filter.mp hp).1
  have hprodS : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have hprodT : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hT p hp).ne_zero)
  have hmulS := mul_ne_zero hc.ne' hprodS
  have hmulT := mul_ne_zero hc.ne' hprodT
  have hFac {U : Finset ℕ} (hp : ∀ p ∈ U, p.Prime) (q : ℕ) :
      (∏ p ∈ U, p).factorization q = if q ∈ U then 1 else 0 := by
    rw [Nat.factorization_prod (fun p h => (hp p h).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p h => by rw [(hp p h).factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' U q _
  have hDT : D ∣ c * ∏ p ∈ T, p := by
    apply (Nat.factorization_le_iff_dvd hDn hmulT).mp
    intro q
    by_cases hq : q ∣ D
    · have hle := (Nat.factorization_le_iff_dvd hDn hmulS).mpr hD q
      rw [Nat.factorization_mul hc.ne' hprodS, Finsupp.add_apply, hFac hS] at hle
      simpa only [Nat.factorization_mul hc.ne' hprodT, Finsupp.add_apply, hFac hT,
        T, Finset.mem_filter, hq, and_true] using hle
    · simp [Nat.factorization_eq_zero_of_not_dvd hq]
  have hC : cardFactors (c * ∏ p ∈ T, p) = cardFactors c + T.card := by
    rw [cardFactors_mul hc.ne' hprodT, omega_finset_prod T _ (fun p hp => (hT p hp).ne_zero)]
    congr 1
    rw [Finset.sum_congr rfl (fun p hp => cardFactors_apply_prime (hT p hp))]
    simp
  rw [← hC]
  apply le_trans (odd_divisor_count_le (t:=t) hm)
  obtain ⟨k, hk⟩ := hDT
  have hkn : k ≠ 0 := by intro his; simp [his, hmulT] at hk
  rw [hk, cardFactors_mul hDn hkn]
  exact Nat.le_add_right _ _


end SeedLayers

namespace SeedPartition

theorem layer_count {a : ℕ} (ha : 0 < a) :
    ((2*a).divisors \ a.divisors).card = (ordCompl[2] a).divisors.card := by
  let t := a.factorization 2
  let m := ordCompl[2] a
  have am : 2^t*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have ac : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_two ha.ne')
  have hU := Nat.divisors_subset_of_dvd (show 2*a≠0 by positivity) (dvd_mul_left a 2)
  rw [Finset.card_sdiff_of_subset hU]
  have powd (k : ℕ) : (2^k).divisors.card = k+1 := by simp [Nat.divisors_prime_pow Nat.prime_two]
  have ed : 2*a=2^(t+1)*m := by rw [←am,pow_succ]; ring
  conv_lhs => rw [ed,(ac.pow_left _).card_divisors_mul,powd,←am,(ac.pow_left _).card_divisors_mul,powd]
  change (t+1+1)*m.divisors.card - (t+1)*m.divisors.card = m.divisors.card
  rw [Nat.add_mul]; omega

theorem order_in_layers {a p : ℕ} (ha : 0 < a) (pp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ 2^a+1) :
    orderOf (2 : ZMod p) ∈ (2*a).divisors \ a.divisors := by
  have hn : (2 : ZMod p)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hz2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
  refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ?_,by positivity⟩,?_⟩
  · rw [Nat.mul_comm,pow_mul,hn]; norm_num
  · intro bad
    have hw := orderOf_dvd_iff_pow_eq_one.mp (Nat.mem_divisors.mp bad).1
    rw [hn] at hw
    apply hz2
    linear_combination -hw

theorem seed_of_layer {a p : ℕ} (pp : p.Prime)
    (ho : orderOf (2 : ZMod p) ∈ (2*a).divisors \ a.divisors) : p ∣ 2^a+1 := by
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨d2,d1⟩ := Finset.mem_sdiff.mp ho
  have ha : a ≠ 0 := fun h => (Nat.mem_divisors.mp d2).2 (by rw [h,Nat.mul_zero])
  have hsq : ((2 : ZMod p)^a)^2 = 1 := by
    rw [←pow_mul,Nat.mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.mem_divisors.mp d2).1
  have hne : (2 : ZMod p)^a ≠ 1 := fun h => d1 (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one h,ha⟩)
  have he := (sq_eq_one_iff.mp hsq).resolve_left hne
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [he]; ring

theorem seed_count_le {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2) {F : ℕ}
    (hf : ∀ d ∈ (2*a).divisors \ a.divisors,
      (S.filter (fun p => p ∣ 2^a+1 ∧ orderOf (2 : ZMod p) = d)).card ≤ F) :
    (S.filter (fun p => p ∣ 2^a+1)).card ≤ (ordCompl[2] a).divisors.card*F := by
  classical
  let T := S.filter (fun p => p ∣ 2^a+1)
  let D := (2*a).divisors \ a.divisors
  have hm : (T : Set ℕ).MapsTo (fun p => orderOf (2 : ZMod p)) D := by
    intro p h
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp h
    exact order_in_layers ha (hp p hs).1 (hp p hs).2 hd
  calc T.card = ∑ d ∈ D, (T.filter (fun p => orderOf (2 : ZMod p) = d)).card :=
         Finset.card_eq_sum_card_fiberwise hm
       _ ≤ ∑ _d ∈ D, F := Finset.sum_le_sum fun d hd => by
         simpa only [T,Finset.filter_filter] using hf d hd
       _ = (ordCompl[2] a).divisors.card*F := by simp [D,layer_count ha]

end SeedPartition

namespace SeedBudget
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (omega_conservation)

theorem two_budget {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*(∏ p ∈ S, (1+p))
      = (2*(2^a*c))*(∏ p ∈ S, p)) :
    (∑ p ∈ S, (1+p).factorization 2) ≤ a+1 := by
  let U := ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)
  change U*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p) at E
  have u0 : U ≠ 0 := (Finset.prod_pos fun p _ => by positivity).ne'
  have p0 : (∏ p ∈ S, p) ≠ 0 := (Finset.prod_pos fun p h => (hp p h).1.pos).ne'
  have y0 : (∏ p ∈ S, (1+p)) ≠ 0 := (Finset.prod_pos fun p _ => by omega).ne'
  have hodd : Odd (∏ p ∈ S, p) := S.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide) fun p h =>
    (hp p h).1.odd_of_ne_two (hp p h).2
  have hz {x : ℕ} (hx : Odd x) : x.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr hd)
  have e := congrArg (fun x : ℕ => x.factorization 2) E
  rw [show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ]; ring] at e
  simp only [Nat.factorization_mul u0 y0,
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hc.pos.ne') p0,
    Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hc.pos.ne',
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,hz hc,hz hodd,
    Nat.factorization_prod (fun p (_ : p ∈ S) => (by omega : 1+p ≠ 0)),Finsupp.finsetSum_apply] at e
  omega

theorem threshold {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*(∏ p ∈ S, (1+p))
      = (2*(2^a*c))*(∏ p ∈ S, p)) (X : ℕ) :
    (S.filter (fun p => p ∣ 2^a+1)).card ≤ cardFactors c + Nat.primeCounting X + (a+1)/(X+1) := by
  classical
  let M := S.filter (fun q => ordCompl[2] (1+q)=1)
  let v := fun q : ℕ => (1+q).factorization 2
  let T := S.filter (fun p => p ∣ 2^a+1)
  have seedLe : T.card ≤ M.card+cardFactors c := by
    have hsub : T ⊆ (2^a+1).primeFactors := by
      intro p h
      obtain ⟨hS,hd⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(hp p hS).1,hd,by positivity⟩
    have hh := Finset.card_le_card hsub
    have hcF : (2^a+1).primeFactors.card ≤ cardFactors (2^a+1) := by
      exact List.toFinset_card_le _
    have con := omega_conservation ha hc hp E
    change M.card+cardFactors c = _ at con
    omega
  let small := M.filter (fun q => v q ≤ X)
  let large := M.filter (fun q => ¬ v q ≤ X)
  have form {q : ℕ} (hq : q ∈ M) : 2^(v q) = 1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    simpa only [(Finset.mem_filter.mp hq).2,Nat.mul_one] using h
  have smallLe : small.card ≤ Nat.primeCounting X := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn v
    · intro q hq
      obtain ⟨hM,hb⟩ := Finset.mem_filter.mp hq
      have eqm : q = mersenne (v q) := by unfold mersenne; have := form hM; omega
      have qp := (hp q (Finset.mem_filter.mp hM).1).1
      exact Nat.mem_primesLE.mpr ⟨hb,Nat.Prime.of_mersenne (eqm ▸ qp)⟩
    · intro q hq p hp' eqv
      have qform := form (Finset.mem_filter.mp hq).1
      have pform := form (Finset.mem_filter.mp hp').1
      rw [eqv] at qform
      omega
  have largeSum : large.card*(X+1) ≤ a+1 := by
    calc large.card*(X+1) = ∑ _q ∈ large, (X+1) := by simp
         _ ≤ ∑ q ∈ large, v q := Finset.sum_le_sum (fun q hq => by
           have h := (Finset.mem_filter.mp hq).2
           change ¬v q ≤ X at h
           omega)
         _ ≤ ∑ q ∈ S, v q := Finset.sum_le_sum_of_subset_of_nonneg
           (fun q h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) (fun _ _ _ => Nat.zero_le _)
         _ ≤ a+1 := two_budget hc hp E
  have hl := (Nat.le_div_iff_mul_le (by omega : 0<X+1)).mpr largeSum
  have split : small.card+large.card=M.card := Finset.card_filter_add_card_filter_not _
  change T.card ≤ _
  omega



/-- An explicit logarithmic improvement of the quadratic bound, uniformly in the core. -/
theorem logarithmic : ∃ K : ℕ, ∀ {a c : ℕ} {S : Finset ℕ},
    0 < a → Odd c → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*(∏ p ∈ S, (1+p))
      = (2*(2^a*c))*(∏ p ∈ S, p) →
    let y := (S.filter (fun p => p ∣ 2^a+1)).card - cardFactors c
    K ≤ y → (y:ℝ)^2*Real.log y ≤ 16*(a+1:ℕ) := by
  obtain ⟨u,hu⟩ := Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨v,hv⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (8:ℝ))
  refine ⟨max 2 ⌈max u v⌉₊,?_⟩
  intro a c S ha hc hp E y hy
  have y2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hr : max u v ≤ (y:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hy)
  have ly : 8 ≤ Real.log y := hv _ ((le_max_right _ _).trans hr)
  let z := (y:ℝ)*Real.log y/8
  let X := ⌊z⌋₊
  have yz : (y:ℝ) ≤ z := by dsimp [z]; nlinarith [mul_nonneg (Nat.cast_nonneg y) (sub_nonneg.mpr ly)]
  have yX : y ≤ X := Nat.le_floor yz
  have xlo : (y:ℝ) ≤ X := by exact_mod_cast yX
  have xhi : (X:ℝ) ≤ z := Nat.floor_le ((Nat.cast_nonneg y).trans yz)
  have zhi : z ≤ (X:ℝ)+1 := (Nat.lt_floor_add_one z).le
  have lx := Real.log_le_log (show 0 < (y:ℝ) by exact_mod_cast (show 0<y by omega)) xlo
  have h := hu (X:ℝ) (((le_max_left _ _).trans hr).trans xlo)
  rw [Nat.floor_natCast] at h
  have h' := (le_div_iff₀ (by linarith : 0 < Real.log X)).mp h
  have C : Real.log 4+1 ≤ 3 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pcount : 2*X.primeCounting ≤ y := by
    have ub : (X.primeCounting:ℝ)*Real.log y ≤ 3*X :=
      (mul_le_mul_of_nonneg_left lx (by positivity)).trans (h'.trans (mul_le_mul_of_nonneg_right C (by positivity)))
    have rh : (2:ℝ)*X.primeCounting ≤ y := by
      by_contra! bad
      dsimp [z] at xhi
      nlinarith [mul_pos (sub_pos.mpr bad) (show 0<Real.log y by linarith)]
    exact_mod_cast rh
  have th := threshold ha hc hp E X
  have gap : y - X.primeCounting ≤ (a+1)/(X+1) := by dsimp [y]; omega
  have mass := (Nat.le_div_iff_mul_le (by omega : 0<X+1)).mp gap
  have hyhalf : y ≤ 2*(y-X.primeCounting) := by omega
  have halfReal : (y:ℝ) ≤ 2*((y-X.primeCounting : ℕ):ℝ) := by exact_mod_cast hyhalf
  have massReal : ((y-X.primeCounting : ℕ):ℝ)*((X:ℝ)+1) ≤ ((a+1 : ℕ):ℝ) := by exact_mod_cast mass
  calc (y:ℝ)^2*Real.log y = 8*((y:ℝ)*z) := by dsimp [z]; ring
       _ ≤ 8*((2*((y-X.primeCounting : ℕ):ℝ))*((X:ℝ)+1)) := by
         gcongr
       _ ≤ 16*((a+1 : ℕ):ℝ) := by linarith

/-- Equivalently, the exponent dominates every fixed quadratic in the excess seed count. -/
theorem superquadratic (B : ℕ) : ∃ K : ℕ, ∀ {a c : ℕ} {S : Finset ℕ},
    0 < a → Odd c → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*(∏ p ∈ S, (1+p))
      = (2*(2^a*c))*(∏ p ∈ S, p) →
    let y := (S.filter (fun p => p ∣ 2^a+1)).card - cardFactors c
    K ≤ y → B*y^2 ≤ a+1 := by
  obtain ⟨N,hN⟩ := logarithmic
  obtain ⟨v,hv⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (16*(B:ℝ)))
  refine ⟨max N ⌈v⌉₊,?_⟩
  intro a c S ha hc hp E y hy
  have hlog := hv (y:ℝ) ((Nat.le_ceil v).trans (by exact_mod_cast (le_max_right _ _).trans hy))
  have hb := hN ha hc hp E ((le_max_left _ _).trans hy)
  change (y:ℝ)^2*Real.log y ≤ 16*((a+1:ℕ):ℝ) at hb
  have hbr : (B:ℝ)*y^2 ≤ ((a+1:ℕ):ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (y:ℝ))]
  exact_mod_cast hbr

end SeedBudget

namespace SeedFiber

theorem factorial_le (S : Finset ℕ) (hs : ∀ p ∈ S, 0 < p) : S.card.factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have hnew : a ∉ S := fun h => (hmax a h).false
    have hsub : insert a S ⊆ Finset.Icc 1 a := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hs x hx, by rcases Finset.mem_insert.mp hx with rfl | h; rfl; exact (hmax x h).le⟩
    have hlen := Finset.card_le_card hsub
    simp [hnew,Nat.card_Icc] at hlen
    rw [Finset.card_insert_of_notMem hnew,Nat.factorial_succ,Finset.prod_insert hnew]
    exact Nat.mul_le_mul hlen (ih (fun p h => hs p (Finset.mem_insert_of_mem h)))

theorem same_order {p d : ℕ} (dp : 0 < d) (pp : p.Prime) (p2 : p≠2)
    (eqord : orderOf (2 : ZMod p) = 2*d) :
    p ∣ 2^d+1 ∧ 2*d ∣ p-1 := by
  have : Fact p.Prime := ⟨pp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
  have hs : ((2 : ZMod p)^d)^2 = 1 := by
    rw [←pow_mul,Nat.mul_comm,←eqord,pow_orderOf_eq_one]
  have hn : (2 : ZMod p)^d ≠ 1 := by
    intro h
    have hdiv := orderOf_dvd_of_pow_eq_one h
    rw [eqord] at hdiv
    have := Nat.le_of_dvd dp hdiv
    omega
  have hneg := (sq_eq_one_iff.mp hs).resolve_left hn
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp ?_,eqord ▸ ZMod.orderOf_dvd_card_sub_one htwo⟩
  push_cast
  rw [hneg]; ring

theorem packing {F : Finset ℕ} {d : ℕ} (dp : 0 < d)
    (hp : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ orderOf (2 : ZMod p) = 2*d) :
    (2*d)^F.card * F.card.factorial ≤ 2^d+1 := by
  let j := fun p : ℕ => (p-1)/(2*d)
  have repr {p : ℕ} (h : p ∈ F) : 2*d*j p + 1 = p := by
    obtain ⟨pp,p2,po⟩ := hp p h
    have hd := (same_order dp pp p2 po).2
    have hem := Nat.div_mul_cancel hd
    have hp2 := pp.two_le
    dsimp [j]; rw [Nat.mul_comm (2*d)]; omega
  have inj : Set.InjOn j F := by
    intro p h q g eqj
    have hu := repr h
    have hv := repr g
    rw [eqj] at hu
    omega
  have posj {p : ℕ} (h : p ∈ F) : 0 < j p := by
    have he := repr h
    have hp2 := (hp p h).1.two_le
    by_contra! hz
    rw [show j p=0 by omega] at he
    omega
  have hfac := factorial_le (F.image j) (fun q h => by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact posj hp)
  rw [Finset.card_image_of_injOn inj,Finset.prod_image inj] at hfac
  have hdsub : F ⊆ (2^d+1).primeFactors := by
    intro p h
    obtain ⟨pp,p2,po⟩ := hp p h
    exact Nat.mem_primeFactors.mpr ⟨pp,(same_order dp pp p2 po).1,by positivity⟩
  have hdiv : (∏ p ∈ F,p) ∣ 2^d+1 :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hdsub).trans (Nat.prod_primeFactors_dvd _)
  calc (2*d)^F.card * F.card.factorial ≤ (2*d)^F.card * ∏ p ∈ F,j p := Nat.mul_le_mul_left _ hfac
       _ = ∏ p ∈ F, (2*d*j p) := by rw [Finset.prod_mul_distrib,Finset.prod_const]
       _ ≤ ∏ p ∈ F, p := Finset.prod_le_prod' fun p h => by have := repr h; omega
       _ ≤ 2^d+1 := Nat.le_of_dvd (by positivity) hdiv

end SeedFiber

/-- Both component estimates are also necessary for the original statement. -/
theorem necessary (H : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro c hc hpower
    obtain ⟨K,hK⟩ := H c hc hpower
    refine ⟨cardFactors c+K,?_⟩
    intro a S b u ha hcard hsub hp E
    have apos : 0<a := by omega
    have hpo : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
      ⟨(hp p h).1,by have := (Finset.mem_Icc.mp (hsub h)).1; omega⟩
    have oddEq := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.odd_balance_eq apos hc hpo E
    have hd : 2^a+1 ∣ c * ∏ p ∈ S, p := by
      rw [←oddEq]
      exact ((dvd_mul_right _ _).mul_right _)
    let t := a.factorization 2
    let m := ordCompl[2] a
    have ham : 2^t*m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
    have hm : Odd m := Nat.not_even_iff_odd.mp (fun he => Nat.not_dvd_ordCompl Nat.prime_two apos.ne'
      (even_iff_two_dvd.mp he))
    have hd' := SeedLayers.odd_divisor_count_le_core_add_seed (t := t) hm hc.pos
      (fun p h => (hp p h).1) (ham.symm ▸ hd)
    rw [ham] at hd'
    exact hd'.trans (Nat.add_le_add_left (hK a S ha hcard hsub hp E) _)
  · intro c hc hpower
    obtain ⟨K,hK⟩ := H c hc hpower
    refine ⟨K,?_⟩
    intro a S b u ha hcard hsub hp E o ho
    apply le_trans _ (hK a S ha hcard hsub hp E)
    apply Finset.card_le_card
    intro p h
    obtain ⟨hS,hord⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hS,SeedPartition.seed_of_layer (hp p hS).1 (hord.symm ▸ ho)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H1 := by
  intro hD hF c hc hpower
  obtain ⟨D,hd⟩ := hD c hc hpower
  obtain ⟨F,hf⟩ := hF c hc hpower
  refine ⟨D*F,?_⟩
  intro a S b u ha hcard hsub hp E
  have hpo : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1,by have := (Finset.mem_Icc.mp (hsub h)).1; omega⟩
  apply (SeedPartition.seed_count_le (F := F) (by omega : 0 < a) hpo ?_).trans
    (Nat.mul_le_mul_right F (hd a S ha hcard hsub hp E))
  intro o ho
  apply le_trans _ (hf a S ha hcard hsub hp E o ho)
  apply Finset.card_le_card
  intro p h
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4
