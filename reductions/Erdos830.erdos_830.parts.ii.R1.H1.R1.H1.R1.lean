import OMAReductions.R_Erdos830_erdos_830_parts_ii_R1_H1_R1
import Mathlib.Data.Nat.Choose.Bounds

/-!
Products of distinct primes have divisor sums given by products of their
shifts by one. Many primes with smooth shifts give many products but few
possible divisor sums. An elementary exponent count bounds the number of
sums, and consecutive scales suffice to cover all large real arguments.
-/

open scoped ArithmeticFunction.sigma
open Filter Finset

namespace OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1_H1_R1

/-- For arbitrarily large a, there are many primes whose shift by one is
at most y^a and has no prime factor exceeding y. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ a ≥ A, ∀ᶠ y : ℕ in atTop,
    ∃ P : Finset ℕ, y^(a-1) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p+1 ≤ y^a ∧ ∀ q ∈ (p+1).primeFactors, q ≤ y

/-- An upper bound for the number of smooth integers at the product scale. -/
def H2 : Prop :=
  ∀ a y : ℕ, 5 ≤ y → a ≤ y →
    ((Icc 1 (y^(a*y^2))).filter fun n => ∀ p ∈ n.primeFactors, p ≤ y).card ≤ y^(y^2)

section Proof

private theorem bounded_factorizations (S P : Finset ℕ) (B : ℕ)
    (nonzero : ∀ n ∈ S, n ≠ 0) (supported : ∀ n ∈ S, n.primeFactors ⊆ P)
    (exponents : ∀ n ∈ S, ∀ p ∈ P, n.factorization p ≤ B) :
    S.card ≤ (B+1)^P.card := by
  classical
  let f (n : S) (p : P) : Fin (B+1) :=
    ⟨n.val.factorization p.val, Nat.lt_succ_of_le (exponents _ n.property _ p.property)⟩
  have inj : Function.Injective f := by
    intro n m eq
    have facts : n.val.factorization = m.val.factorization := by
      ext p
      by_cases h : p ∈ P
      · exact congrArg Fin.val (congrFun eq (⟨p,h⟩ : P))
      · have hn : p ∉ n.val.factorization.support :=
          fun hp => h (supported _ n.property hp)
        have hm : p ∉ m.val.factorization.support :=
          fun hp => h (supported _ m.property hp)
        rw [Finsupp.notMem_support_iff.mp hn,Finsupp.notMem_support_iff.mp hm]
    apply Subtype.ext
    have hn := Nat.prod_factorization_pow_eq_self (nonzero _ n.property)
    have hm := Nat.prod_factorization_pow_eq_self (nonzero _ m.property)
    rw [facts] at hn
    exact hn.symm.trans hm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

/-- An exponent encoding proves the smooth-number bound in H2. -/
theorem smooth_count : H2 := by
  intro a y hy hay
  let S := (Icc 1 (y^(a*y^2))).filter fun n => ∀ p ∈ n.primeFactors, p ≤ y
  let P := Icc 1 y
  have nonzero (n : ℕ) (hn : n ∈ S) : n ≠ 0 := by
    have h := (mem_Icc.mp (mem_filter.mp hn).1).1
    omega
  have subset (n : ℕ) (hn : n ∈ S) : n.primeFactors ⊆ P := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨prime.pos, (mem_filter.mp hn).2 p hp⟩
  have two (n : ℕ) : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hp : 0 < 2^n := by positivity
      rw [pow_succ]
      omega
  have scale : y^(a*y^2) ≤ 2^(y^4) := by
    calc
      _ ≤ (2^y)^(a*y^2) := Nat.pow_le_pow_left (two y) _
      _ = 2^(y*(a*y^2)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by
        calc
          y*(a*y^2) ≤ y*(y*y^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hay)
          _ = y^4 := by ring)
  have he (n : ℕ) (hn : n ∈ S) (p : ℕ) (_ : p ∈ P) :
      n.factorization p ≤ y^4 := by
    by_cases hp : p.Prime
    · have hpow := (hp.pow_dvd_iff_le_factorization (nonzero n hn)).mpr
        (le_rfl : n.factorization p ≤ n.factorization p)
      have h : 2^(n.factorization p) ≤ 2^(y^4) :=
        (Nat.pow_le_pow_left hp.two_le _).trans
          ((Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero n hn)) hpow).trans
            ((mem_Icc.mp (mem_filter.mp hn).1).2.trans scale))
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    · simp [Nat.factorization_eq_zero_of_not_prime n hp]
  have bound := bounded_factorizations S P (y^4) nonzero subset he
  have hc : P.card = y := by simp [P]
  rw [hc] at bound
  have base : y^4+1 ≤ y^5 := by
    have hy4 : 1 ≤ y^4 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    rw [show (5:ℕ) = 4+1 by decide, pow_succ]
    calc
      y^4+1 ≤ y^4*2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  change S.card ≤ _
  calc
    _ ≤ (y^4+1)^y := bound
    _ ≤ (y^5)^y := Nat.pow_le_pow_left base _
    _ = y^(5*y) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by simpa [pow_two] using Nat.mul_le_mul_right y hy)

private theorem sigma_prime_product (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    σ 1 (∏ p ∈ S,p) = ∏ p ∈ S,(p+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have pp := hp p (mem_insert_self _ _)
    have pS (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ S,q) := by
      apply pp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
      exact hpS ((Nat.prime_dvd_prime_iff_eq pp (pS q hq)).mp hpq ▸ hq)
    have hσ : σ 1 p = p+1 := by
      rw [ArithmeticFunction.sigma_one_apply, ← pow_one p, Nat.sum_divisors_prime_pow pp]
      simp [Finset.sum_range_succ,add_comm]
    rw [prod_insert hpS, prod_insert hpS, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
      hσ, ih pS]

private theorem subset_count {a y M : ℕ} (ha : 6 ≤ a) (hy : 5 ≤ y)
    (hM : y^(a-1) ≤ M) : y^((a-4)*y^2) ≤ M.choose (y^2) := by
  let k := y^2
  have hp : k ≤ y^(a-2) := Nat.pow_le_pow_right (by omega) (by omega)
  have step : y^(a-1) = y^(a-2)*y := by
    rw [← pow_succ, show a-2+1 = a-1 by omega]
  have base : y^(a-2) ≤ M+1-k := by
    have hm := hM
    rw [step] at hm
    have hmul := Nat.mul_le_mul_left (y^(a-2)) (show 2 ≤ y by omega)
    omega
  have hb : y^((a-4)*k)*k.factorial ≤ (M+1-k)^k := by
    calc
      _ ≤ y^((a-4)*k)*k^k := Nat.mul_le_mul_left _ k.factorial_le_pow
      _ = (y^(a-2))^k := by
        change y^((a-4)*k)*(y^2)^k = (y^(a-2))^k
        rw [← pow_mul, ← pow_add, ← pow_mul]
        congr 1
        have e : a-4+2 = a-2 := by omega
        rw [← add_mul,e]
      _ ≤ _ := Nat.pow_le_pow_left base _
  have h := hb.trans (Nat.pow_sub_le_descFactorial M k)
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial] at h
  exact Nat.le_of_mul_le_mul_right h k.factorial_pos

private theorem finite_fiber (h₂ : H2) {a y : ℕ} (ha : 6 ≤ a) (hy : 5 ≤ y)
    (hay : a ≤ y)
    (P : Finset ℕ) (hP : y^(a-1) ≤ P.card)
    (primes : ∀ p ∈ P, p.Prime ∧ p+1 ≤ y^a ∧ ∀ q ∈ (p+1).primeFactors, q ≤ y) :
    ∃ (s : ℕ) (F : Finset ℕ), s ≤ y^(a*y^2) ∧ y^((a-5)*y^2) ≤ F.card ∧
      ∀ n ∈ F, 0 < n ∧ σ 1 n = s := by
  classical
  let k := y^2
  let T := P.powersetCard k
  let f (S : Finset ℕ) := ∏ p ∈ S,p
  let g (S : Finset ℕ) := ∏ p ∈ S,(p+1)
  let G := T.image g
  let buckets (s : ℕ) := T.filter fun S => g S = s
  have kt : k ≤ P.card := (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ a-1)).trans hP
  have hpS (S : Finset ℕ) (hs : S ∈ T) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (primes p ((mem_powersetCard.mp hs).1 hp)).1
  have powers : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    simpa [T] using not_lt_of_ge kt
  have props (S : Finset ℕ) (hs : S ∈ T) : 0 < g S ∧ g S ≤ y^(a*k) ∧
      ∀ q ∈ (g S).primeFactors, q ≤ y := by
    have hcard := (mem_powersetCard.mp hs).2
    refine ⟨by dsimp [g]; positivity, ?_, ?_⟩
    · calc
        g S ≤ ∏ _ ∈ S,y^a := prod_le_prod' fun p hp => (primes p ((mem_powersetCard.mp hs).1 hp)).2.1
        _ = _ := by rw [prod_const, hcard, pow_mul]
    · intro q hq
      obtain ⟨hqr,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨p,hp,hit⟩ := (hqr.prime.dvd_finsetProd_iff (fun p : ℕ => p+1)).mp hqd
      exact (primes p ((mem_powersetCard.mp hs).1 hp)).2.2 q
        (Nat.mem_primeFactors.mpr ⟨hqr,hit,by omega⟩)
  have hG : G.card ≤ y^k := by
    apply le_trans (card_le_card ?_) (h₂ a y hy hay)
    rintro s hs
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨pos,range,smooth⟩ := props S hS
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,range⟩,smooth⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image G (fun z => (buckets z).card) (powers.image g)
  let F := (buckets s).image f
  have size : F.card = (buckets s).card := by
    apply card_image_of_injOn
    intro S hS U hU eq
    have efS : (f S).primeFactors = S := Nat.primeFactors_prod (hpS S (mem_filter.mp hS).1)
    have efU : (f U).primeFactors = U := Nat.primeFactors_prod (hpS U (mem_filter.mp hU).1)
    rw [← efS, ← efU,eq]
  have total : y^((a-4)*k) ≤ G.card*F.card := by
    calc
      _ ≤ P.card.choose k := subset_count ha hy hP
      _ = T.card := (card_powersetCard _ _).symm
      _ = ∑ z ∈ G, (buckets z).card := card_eq_sum_card_image g T
      _ ≤ ∑ _ ∈ G, (buckets s).card := sum_le_sum fun z hz => hmax z hz
      _ = _ := by simp [size,mul_comm]
  have lower : y^((a-5)*k) ≤ F.card := by
    have upper := total.trans (Nat.mul_le_mul_right F.card hG)
    have exp : (a-4)*k = k+(a-5)*k := by
      calc
        _ = (1+(a-5))*k := by congr 1; omega
        _ = _ := by rw [add_mul,one_mul]
    rw [exp, pow_add] at upper
    exact Nat.le_of_mul_le_mul_left upper (pow_pos (by omega) _)
  refine ⟨s,F,?_,lower,?_⟩
  · obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    exact (props S hS).2.1
  · intro n hn
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hn
    obtain ⟨ht,eq⟩ := mem_filter.mp hS
    refine ⟨prod_pos fun p hp => (hpS S ht p hp).pos,?_⟩
    exact (sigma_prime_product S (hpS S ht)).trans eq

private theorem scale_self {a y : ℕ} (ha : 0 < a) (hy : 0 < y) :
    y ≤ y^(a*y^2) := by
  nth_rw 1 [← pow_one y]
  exact Nat.pow_le_pow_right hy (Nat.succ_le_of_lt (Nat.mul_pos ha (pow_pos hy _)))

private theorem scale_gap {a y : ℕ} (hy : 1 ≤ y) (h₂ : 2^a ≤ y) (h₃ : 3*(a+1) ≤ y) :
    (y+1)^(a*(y+1)^2) ≤ y^((a+2)*y^2) := by
  have base : (y+1)^a ≤ y^(a+1) := by
    calc
      _ ≤ (y*2)^a := Nat.pow_le_pow_left (by omega) _
      _ = y^a*2^a := mul_pow _ _ _
      _ ≤ y^a*y := Nat.mul_le_mul_left _ h₂
      _ = _ := (pow_succ _ _).symm
  rw [pow_mul]
  refine (Nat.pow_le_pow_left base _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have hs : (y+1)^2 ≤ y^2+3*y := by nlinarith
  calc
    _ ≤ (a+1)*(y^2+3*y) := Nat.mul_le_mul_left _ hs
    _ = (a+1)*y^2+(3*(a+1))*y := by ring
    _ ≤ (a+1)*y^2+y*y := Nat.add_le_add_left (Nat.mul_le_mul_right _ h₃) _
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂ ε hε
  let δ := min ε (1/2 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1/2 := min_le_right _ _
  obtain ⟨A,hA⟩ := exists_nat_gt (max 6 (7/δ))
  obtain ⟨a,haA,shifts⟩ := h₁ A
  have haa : max 6 (7/δ) < (a : ℝ) := hA.trans_le (by exact_mod_cast haA)
  have ha : 6 ≤ a := by
    have h := (le_max_left (6:ℝ) (7/δ)).trans_lt haa
    exact_mod_cast h.le
  have loss : (7 : ℝ) < ((a : ℝ)+2)*δ := by
    apply (div_lt_iff₀ hδ).mp
    linarith only [(le_max_right (6:ℝ) (7/δ)).trans_lt haa]
  obtain ⟨Y,hY⟩ := eventually_atTop.mp shifts
  let y₀ := max (max Y (max a 5)) (max (2^a) (3*(a+1)))
  have h0 : 5 ≤ y₀ := (le_max_right a 5).trans ((le_max_right Y (max a 5)).trans (le_max_left _ _))
  have hp0 : 0 < y₀ := by omega
  filter_upwards [eventually_ge_atTop (((y₀^(a*y₀^2) : ℕ)) : ℝ)] with x hx
  let U := ⌊x⌋₊
  have y0U : y₀^(a*y₀^2) ≤ U :=
    (Nat.le_floor_iff' (pow_ne_zero _ hp0.ne')).mpr hx
  have hyU := (scale_self (show 0 < a by omega) hp0).trans y0U
  let S := (range (U+1)).filter fun y => y^(a*y^2) ≤ U
  have yS : y₀ ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),y0U⟩
  let y := S.max' ⟨y₀,yS⟩
  have hy1 : y₀ ≤ y := le_max' _ _ yS
  have hy : 5 ≤ y := h0.trans hy1
  have yM : y ∈ S := max'_mem S ⟨y₀,yS⟩
  have yscale : y^(a*y^2) ≤ U := (mem_filter.mp yM).2
  have next : U < (y+1)^(a*(y+1)^2) := by
    by_contra! h
    have hy' := (scale_self (show 0 < a by omega) (show 0 < y+1 by omega)).trans h
    have ht : y+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    have hy'' : y+1 ≤ y := le_max' _ _ ht
    omega
  have hay : a ≤ y := (le_max_left a 5).trans
    ((le_max_right Y (max a 5)).trans ((le_max_left _ _).trans hy1))
  have h2y : 2^a ≤ y := (le_max_left _ _).trans ((le_max_right _ _).trans hy1)
  have h3y : 3*(a+1) ≤ y := (le_max_right _ _).trans ((le_max_right _ _).trans hy1)
  have hYy : Y ≤ y := (le_max_left Y (max a 5)).trans ((le_max_left _ _).trans hy1)
  obtain ⟨P,hP,primes⟩ := hY y hYy
  obtain ⟨s,F,hs,hF,hpos⟩ := finite_fiber h₂ ha hy hay P hP primes
  refine ⟨s,F,hs.trans yscale,?_,hpos⟩
  have hxlt : x < ((y^((a+2)*y^2) : ℕ) : ℝ) :=
    (Nat.lt_of_floor_lt next).trans_le (by exact_mod_cast scale_gap (by omega) h2y h3y)
  have hx1 : 1 ≤ x := by
    calc
      _ ≤ (y₀ : ℝ) := by exact_mod_cast (show 1 ≤ y₀ by omega)
      _ ≤ ((y₀^(a*y₀^2) : ℕ) : ℝ) := by
        exact_mod_cast (scale_self (show 0 < a by omega) hp0)
      _ ≤ x := hx
  have hyR : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hpow : ((y^((a+2)*y^2):ℕ):ℝ) = (y:ℝ)^((a+2)*y^2 : ℕ) := by norm_cast
  have exp : (((a+2)*y^2 : ℕ) : ℝ)*(1-δ) < (((a-5)*y^2 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (show 5 ≤ a by omega)]
    have ht : ((a:ℝ)+2)*(1-δ) < (a:ℝ)-5 := by nlinarith only [loss]
    calc
      _ = (((a:ℝ)+2)*(1-δ))*(y:ℝ)^2 := by ring
      _ < ((a:ℝ)-5)*(y:ℝ)^2 := mul_lt_mul_of_pos_right ht (by positivity)
      _ = _ := by ring
  calc
    x^(1-ε) ≤ x^(1-δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ ≤ (((y^((a+2)*y^2) : ℕ) : ℝ))^(1-δ) :=
      Real.rpow_le_rpow (by linarith) hxlt.le (by linarith)
    _ = (y:ℝ)^((((a+2)*y^2 : ℕ) : ℝ)*(1-δ)) := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast,hpow]
    _ < (y:ℝ)^((((a-5)*y^2 : ℕ) : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hyR exp
    _ ≤ (F.card : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hF

/-- The supply of primes with smooth shifts is the only remaining assumption. -/
theorem of_smooth_shifts (h : H1) :
    OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1.H1 :=
  main h smooth_count

end Proof

end OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1_H1_R1
