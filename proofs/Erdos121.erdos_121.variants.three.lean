import FormalConjectures.ErdosProblems.«121»
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
The three-factor case of Erdős Problem 121. The original solution is credited to @skhakim.

One fixed finite set of large primes controls the prime divisor counts of integers and
their balanced factors. A square triple would force one such factorization.
-/

namespace Erdos121Three

open Filter Finset

private noncomputable def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

private lemma exists_primes (T : ℕ) (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ T < p) ∧ B ≤ mass P := by
  let f := Set.indicator {p : ℕ | p.Prime ∧ T < p} (fun p : ℕ => (1 : ℝ) / p)
  have h : ¬ Summable f := by
    intro hf
    apply not_summable_one_div_on_primes
    apply hf.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop T] with p hp
    simp [f, Set.indicator_apply, hp]
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun p => Set.indicator_nonneg (fun _ _ => by positivity) p)).mp h
  obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp ht B
  refine ⟨(range L).filter (fun p => p.Prime ∧ T < p), fun p hp => (mem_filter.mp hp).2, ?_⟩
  simpa only [mass, sum_filter, Set.indicator_apply, Set.mem_ofPred_eq] using hL L le_rfl

private noncomputable def flag (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private noncomputable def primeCount (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, flag p n

private lemma sum_flags (X d : ℕ) :
    ∑ n ∈ Ioc 0 X, flag d n = ((X / d : ℕ) : ℝ) := by
  simp only [flag, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Nat.Ioc_filter_dvd_card_eq_div]

private lemma div_sub_one_le (X : ℕ) {p : ℕ} (hp : 0 < p) :
    (X : ℝ) / p - 1 ≤ ((X / p : ℕ) : ℝ) := by
  have h : X < (X / p + 1) * p := by simpa [Nat.add_mul] using Nat.lt_div_mul_add hp (a := X)
  rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p)]
  exact_mod_cast h.le

private lemma flag_mul {p q n : ℕ} (h : p.Coprime q) :
    flag p n * flag q n = flag (p * q) n := by
  have hd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun hn => ⟨dvd_trans (dvd_mul_right p q) hn, dvd_trans (dvd_mul_left q p) hn⟩,
      fun hn => h.mul_dvd_of_dvd_of_dvd hn.1 hn.2⟩
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [flag, hd, hp, hq]

-- The first two moments reduce to counts of multiples of primes and pairs of primes.
private lemma variance (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) (hX : P.card ≤ X) :
    ∑ n ∈ Ioc 0 X, (primeCount P n - mass P) ^ 2 ≤ 3 * (X : ℝ) * mass P := by
  have first : (X : ℝ) * mass P - X ≤ ∑ n ∈ Ioc 0 X, primeCount P n := by
    simp only [primeCount, mass, mul_sum]
    rw [sum_comm (s := Ioc 0 X), sub_le_iff_le_add]
    calc
      _ ≤ (∑ p ∈ P, ∑ n ∈ Ioc 0 X, flag p n) + (P.card : ℝ) := by
        rw [← mul_one (P.card : ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        exact sum_le_sum fun p hp => by
          rw [sum_flags, mul_one_div, ← sub_le_iff_le_add]
          exact div_sub_one_le X (hP p hp).pos
      _ ≤ _ := add_le_add le_rfl (by exact_mod_cast hX)
  have second : ∑ n ∈ Ioc 0 X, primeCount P n ^ 2 ≤ (X : ℝ) * mass P + (X : ℝ) * mass P ^ 2 := by
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc 0 X, flag p n * flag q n := by
        simp_rw [primeCount, pow_two, sum_mul_sum]
        exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
      _ ≤ ∑ p ∈ P, ∑ q ∈ P,
          ((if p = q then (X : ℝ) / p else 0) + (X : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
        refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
        by_cases hpq : p = q
        · subst q
          have heq (n : ℕ) : flag p n * flag p n = flag p n := by
            by_cases hd : p ∣ n <;> simp [flag, hd]
          simp only [heq, sum_flags]
          exact Nat.cast_div_le.trans (le_add_of_nonneg_right (by positivity))
        · simp only [flag_mul ((Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq),
            sum_flags, hpq, if_false, zero_add]
          convert (Nat.cast_div_le : ((X / (p * q) : ℕ) : ℝ) ≤ _) using 1
          push_cast
          ring
      _ = _ := by
        simp_rw [sum_add_distrib]
        congr 1
        · rw [mass, mul_sum]
          exact sum_congr rfl fun p hp => by rw [sum_ite_eq _ _ _, if_pos hp, mul_one_div]
        · simp only [← sum_mul, ← mul_sum, mass, pow_two, mul_assoc]
  have hmass : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  nlinarith only [second, mul_le_mul_of_nonneg_left first (show 0 ≤ 2 * mass P by positivity)]

private noncomputable def atypical (P : Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 X).filter fun n => mass P / 4 ≤ |primeCount P n - mass P|

private lemma atypical_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {X : ℕ}
    (hX : P.card ≤ X) (h : 0 < mass P) :
    ((atypical P X).card : ℝ) ≤ 48 * (X : ℝ) / mass P := by
  classical
  have hvar := variance P hP X hX
  have hcount : ((atypical P X).card : ℝ) * (mass P / 4) ^ 2 ≤
      ∑ n ∈ Ioc 0 X, (primeCount P n - mass P) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun n hn => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
    rw [← sq_abs (primeCount P n - mass P)]
    exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 (mem_filter.mp hn).2
  rw [le_div_iff₀ h]
  apply le_of_mul_le_mul_right _ h
  nlinarith only [hcount.trans hvar]

private def largeSquares (T N : ℕ) : Finset ℕ :=
  (Ico T N).biUnion fun j => (Ioc 0 N).filter fun n => (j + 1) ^ 2 ∣ n

private lemma largeSquares_bound {T N : ℕ} (hT : 0 < T) :
    ((largeSquares T N).card : ℝ) ≤ (N : ℝ) / T := by
  rcases le_or_gt T N with hTN | hTN
  · calc
      _ ≤ ∑ j ∈ Ico T N, ((N / (j + 1) ^ 2 : ℕ) : ℝ) := by
        have hcard : (largeSquares T N).card ≤ ∑ j ∈ Ico T N, N / (j + 1) ^ 2 :=
          (card_biUnion_le (s := Ico T N)
            (t := fun j => (Ioc 0 N).filter fun n => (j + 1) ^ 2 ∣ n)).trans
            (sum_le_sum fun j _ => (Nat.Ioc_filter_dvd_card_eq_div N ((j + 1) ^ 2)).le)
        exact_mod_cast hcard
      _ ≤ ∑ j ∈ Ico T N, (N : ℝ) * ((-(1 / ((j + 1 : ℕ) : ℝ))) - -(1 / (j : ℝ))) := by
        refine sum_le_sum fun j hj => Nat.cast_div_le.trans ?_
        push_cast
        have hj₀ : (0 : ℝ) < j := by exact_mod_cast hT.trans_le (mem_Ico.mp hj).1
        have he : -(1 / ((j : ℝ) + 1)) - -(1 / (j : ℝ)) = 1 / ((j : ℝ) * (j + 1)) := by
          field_simp
          ring
        rw [he, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum, sum_Ico_sub (fun j : ℕ => -(1 / (j : ℝ))) hTN]
        calc
          _ ≤ (N : ℝ) * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left
            (by linarith only [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]) (by positivity)
          _ = _ := mul_one_div _ _
  · simp [largeSquares, Finset.Ico_eq_empty_of_le hTN.le, div_nonneg]

private lemma not_large_square {T N n j : ℕ} (hn : n ∈ Ioc 0 N)
    (h : n ∉ largeSquares T N) (hj : T < j) : ¬ j ^ 2 ∣ n := by
  intro hd
  have hjN := (Nat.le_self_pow (by decide) j).trans
    ((Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2)
  exact h (mem_biUnion.mpr ⟨j - 1, mem_Ico.mpr (by omega),
    mem_filter.mpr ⟨hn, by simpa only [show j - 1 + 1 = j by omega] using hd⟩⟩)

private lemma squarefree_part (n : ℕ) (hn : 0 < n) :
    ∃ a r : ℕ, Squarefree a ∧ n = a * r ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · exact ⟨n, 1, hs, by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p, hp, m, hm⟩ := hs
      have hm₀ : 0 < m := by
        by_contra! h
        have : m = 0 := by omega
        simp_all
      have hle : 2 * m ≤ n := by
        rw [hm]
        exact Nat.mul_le_mul_right _ (by nlinarith [hp.two_le])
      obtain ⟨a, r, ha, hr⟩ := ih m (by omega) hm₀
      exact ⟨a, p * r, ha, by rw [hm, hr]; ring⟩

-- Each prime in a square product of three squarefree parts occurs in zero or two parts.
private lemma split_squarefree {a b c r s t : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hc : Squarefree c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hq : IsSquare ((a * r ^ 2) * (b * s ^ 2) * (c * t ^ 2))) :
    ∃ d e : ℕ, a = d * e ∧ d ^ 2 * c = a * b ∧ e ^ 2 * b = a * c := by
  have ha₀ := ha.ne_zero
  have hb₀ := hb.ne_zero
  have hc₀ := hc.ne_zero
  let d := a.gcd b
  let e := a.gcd c
  have hd₀ : d ≠ 0 := Nat.gcd_ne_zero_left ha₀
  have he₀ : e ≠ 0 := Nat.gcd_ne_zero_left ha₀
  obtain ⟨w, hw⟩ := hq
  have hw₀ : w ≠ 0 := by
    rintro rfl
    exact (by positivity : (a * r ^ 2) * (b * s ^ 2) * (c * t ^ 2) ≠ 0) (by simpa using hw)
  refine ⟨d, e, ?_, ?_, ?_⟩
  all_goals
    apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
    intro p
    have hf := congrArg (fun x : ℕ => x.factorization p) hw
    simp (disch := positivity) only [Nat.factorization_mul, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf ⊢
    simp only [d, e, Nat.factorization_gcd ha₀ hb₀, Nat.factorization_gcd ha₀ hc₀,
      Finsupp.inf_apply]
    have := ha.natFactorization_le_one p
    have := hb.natFactorization_le_one p
    have := hc.natFactorization_le_one p
    omega

private lemma core_bounds {T N n : ℕ} (hn : n ∈ Ioc 0 N) (hlo : N ≤ T * n)
    (hb : n ∉ largeSquares T N) :
    ∃ a r : ℕ, Squarefree a ∧ 0 < r ∧ n = a * r ^ 2 ∧ a ≤ N ∧ N ≤ (T * T ^ 2) * a := by
  obtain ⟨hn₀, hnN⟩ := mem_Ioc.mp hn
  obtain ⟨a, r, ha, h⟩ := squarefree_part n hn₀
  have hr : 0 < r := by
    by_contra! hr
    have : r = 0 := by omega
    simp_all
  have hrT : r ≤ T := le_of_not_gt fun hgt =>
    not_large_square hn hb hgt ⟨a, h.trans (mul_comm _ _)⟩
  refine ⟨a, r, ha, hr, h, (Nat.le_of_dvd hn₀ ⟨_, h⟩).trans hnN, hlo.trans ?_⟩
  rw [h, show T * T ^ 2 * a = T * (a * T ^ 2) by ring]
  gcongr

private lemma balanced_of_square {T N x y z : ℕ}
    (h : ∀ n ∈ ({x, y, z} : Finset ℕ), n ∈ Ioc 0 N ∧ N ≤ T * n ∧ n ∉ largeSquares T N)
    (hsq : IsSquare (x * y * z)) :
    let U := (T * T ^ 2 * N).sqrt
    ∃ d ∈ Ioc 0 U, ∃ e ∈ Ioc 0 U, d * e = x := by
  let U := (T * T ^ 2 * N).sqrt
  have hx := h x (by simp)
  have hy := h y (by simp)
  have hz := h z (by simp)
  obtain ⟨a, r, ha, hr, hxa, _, _⟩ := core_bounds hx.1 hx.2.1 hx.2.2
  obtain ⟨b, s, hb, hs, hyb, hbN, hbL⟩ := core_bounds hy.1 hy.2.1 hy.2.2
  obtain ⟨c, t, hc, ht, hzc, hcN, hcL⟩ := core_bounds hz.1 hz.2.1 hz.2.2
  rw [hxa, hyb, hzc] at hsq
  obtain ⟨d, e, hde, hd, he⟩ := split_squarefree ha hb hc hr hs ht hsq
  have hxprod : x = (d * r) * (e * r) := by rw [hxa, hde]; ring
  obtain ⟨hx₀, hxN⟩ := mem_Ioc.mp hx.1
  have hmem {f g a b : ℕ} (hxfg : x = f * g) (hbL : N ≤ T * T ^ 2 * b)
      (haN : a ≤ N) (hf : f ^ 2 * b = x * a) : f ∈ Ioc 0 U := by
    refine mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos ⟨g, hxfg⟩ hx₀, Nat.le_sqrt.mpr ?_⟩
    rw [← sq]
    apply Nat.le_of_mul_le_mul_right _ (hx₀.trans_le hxN)
    calc
      _ ≤ f ^ 2 * (T * T ^ 2 * b) := Nat.mul_le_mul_left _ hbL
      _ = T * T ^ 2 * (x * a) := by rw [← hf]; ring
      _ ≤ (T * T ^ 2) * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hxN haN)
      _ = _ := by ring
  refine ⟨d * r, hmem hxprod hcL hbN ?_,
    e * r, hmem (hxprod.trans (mul_comm _ _)) hbL hcN ?_, hxprod.symm⟩
  · calc
      _ = (d ^ 2 * c) * r ^ 2 := by ring
      _ = _ := by rw [hd, hxa]; ring
  · calc
      _ = (e ^ 2 * b) * r ^ 2 := by ring
      _ = _ := by rw [he, hxa]; ring

private noncomputable def products (P : Finset ℕ) (U : ℕ) : Finset ℕ :=
  image₂ (· * ·) (atypical P U) (Ioc 0 U)

private lemma products_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {U : ℕ}
    (hU : P.card ≤ U) (h : 0 < mass P) :
    ((products P U).card : ℝ) ≤ 48 * (U : ℝ) ^ 2 / mass P := by
  calc
    _ ≤ ((atypical P U).card : ℝ) * U := by
      exact_mod_cast (show (products P U).card ≤ (atypical P U).card * U from by
        simpa [products, Nat.card_Ioc] using card_image₂_le (· * ·) (atypical P U) (Ioc 0 U))
    _ ≤ (48 * (U : ℝ) / mass P) * U :=
      mul_le_mul_of_nonneg_right (atypical_bound hP hU h) (by positivity)
    _ = _ := by ring

-- Avoiding large square divisors makes the count exactly additive on this product.
private lemma mem_products {P : Finset ℕ} {T N U d e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ T < p) (hm : 0 < mass P)
    (hd : d ∈ Ioc 0 U) (he : e ∈ Ioc 0 U) (hn : d * e ∈ Ioc 0 N)
    (hs : d * e ∉ largeSquares T N) (ha : d * e ∉ atypical P N) :
    d * e ∈ products P U := by
  classical
  by_cases h₁ : d ∈ atypical P U
  · exact mem_image₂_of_mem h₁ he
  by_cases h₂ : e ∈ atypical P U
  · rw [mul_comm]
    exact mem_image₂_of_mem h₂ hd
  have add_count : primeCount P (d * e) = primeCount P d + primeCount P e := by
    simp only [primeCount, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp' := hP p hp
    by_cases hpd : p ∣ d <;> by_cases hpe : p ∣ e
    · exact (not_large_square hn hs hp'.2 (by simpa only [sq] using mul_dvd_mul hpd hpe)).elim
    all_goals simp [flag, hp'.1.dvd_mul, hpd, hpe]
  have typical {X n : ℕ} (hn : n ∈ Ioc 0 X) (hn' : n ∉ atypical P X) :
      -(mass P / 4) < primeCount P n - mass P ∧ primeCount P n - mass P < mass P / 4 :=
    abs_lt.mp (lt_of_not_ge fun h => hn' (mem_filter.mpr ⟨hn, h⟩))
  linarith only [hm, add_count, (typical hd h₁).1, (typical he h₂).1, (typical hn ha).2]

private lemma bounds_F {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Ioc 0 N)
    (hf : ∀ S ⊆ A, S.card = 3 → ¬ IsSquare (∏ n ∈ S, n)) :
    A.card ≤ Erdos121.F 3 N ∧ Erdos121.F 3 N ≤ N := by
  let C := {m : ℕ | ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
    (∀ S ⊆ B, S.card = 3 → ¬ IsSquare (∏ n ∈ S, n)) ∧ B.card = m}
  change A.card ≤ sSup C ∧ sSup C ≤ N
  have hI : Icc 1 N = Ioc 0 N := Icc_succ_left_eq_Ioc 0 N
  have hAC : A.card ∈ C := ⟨A, hI ▸ hA, hf, rfl⟩
  have hbound : ∀ m ∈ C, m ≤ N := by
    rintro m ⟨B, hB, _, rfl⟩
    simpa [hI, Nat.card_Ioc] using card_le_card hB
  exact ⟨le_csSup ⟨N, fun m hm => hbound m hm⟩ hAC, csSup_le ⟨_, hAC⟩ hbound⟩

end Erdos121Three

open Erdos121Three Filter Finset

theorem OMA.solution : type_of% @Erdos121.erdos_121.variants.three := by
  classical
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact_mod_cast hn.ne')]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (4 / ε)
  have hT' : (0 : ℝ) < T := (by positivity : 0 < 4 / ε).trans hT
  have hT₀ : 0 < T := by exact_mod_cast hT'
  have hsmall : (1 : ℝ) / T < ε / 4 := by
    rw [div_lt_iff₀ hε] at hT
    rw [div_lt_iff₀ hT']
    nlinarith only [hT]
  set K := T * T ^ 2
  have hK : 0 < K := by positivity
  set C : ℝ := 48 * (1 + (K : ℝ))
  obtain ⟨P, hP, hPH⟩ := exists_primes T (1 + 2 * C / ε)
  have hH : 0 < mass P := lt_of_lt_of_le (by positivity) hPH
  have hcoef : C / mass P ≤ ε / 2 := by
    have h : 2 * C / ε ≤ mass P := by linarith only [hPH]
    rw [div_le_iff₀ hε] at h
    rw [div_le_iff₀ hH]
    nlinarith only [h]
  have hprime (p : ℕ) (hp : p ∈ P) := (hP p hp).1
  refine ⟨max 1 (P.card ^ 2), fun N hN => ?_⟩
  have hN₀ : 0 < N := (le_max_left 1 _).trans hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN₂ : P.card ^ 2 ≤ N := (le_max_right 1 _).trans hN
  have hPN : P.card ≤ N := (Nat.le_self_pow (by decide) _).trans hN₂
  set U := (K * N).sqrt
  have hPU : P.card ≤ U := Nat.le_sqrt.mpr (by
    simpa only [← sq] using hN₂.trans (Nat.le_mul_of_pos_left _ hK))
  -- Remove the small integers, large square divisors, and the two concentration exceptions.
  let B₁ := Ioc 0 (N / T)
  let B₂ := largeSquares T N
  let B₃ := atypical P N
  let B₄ := products P U
  let B := B₁ ∪ B₂ ∪ B₃ ∪ B₄
  let A := Ioc 0 N \ B
  have good (n : ℕ) (hn : n ∈ A) :
      n ∈ Ioc 0 N ∧ N ≤ T * n ∧ n ∉ B₂ ∧ n ∉ B₃ ∧ n ∉ B₄ := by
    obtain ⟨hn, hb⟩ := mem_sdiff.mp hn
    simp only [B, mem_union, not_or] at hb
    have hlo : N / T < n := lt_of_not_ge fun h => hb.1.1.1 (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, h⟩)
    have hmul := (Nat.div_lt_iff_lt_mul hT₀).mp hlo
    exact ⟨hn, by simpa only [mul_comm] using hmul.le, hb.1.1.2, hb.1.2, hb.2⟩
  have hfree : ∀ S ⊆ A, S.card = 3 → ¬ IsSquare (∏ n ∈ S, n) := by
    intro S hSA hS hsq
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS
    rw [prod_insert (by simp [hab, hac]), prod_insert (by simpa using hbc),
      prod_singleton, ← mul_assoc] at hsq
    obtain ⟨d, hd, e, he, hde⟩ := balanced_of_square (fun n hn => by
      obtain ⟨hn, hlo, hs, _, _⟩ := good n (hSA hn)
      exact ⟨hn, hlo, hs⟩) hsq
    have ga := good a (hSA (by simp))
    have hmem : a ∈ B₄ := by
      rw [← hde] at ga ⊢
      exact mem_products hP hH hd he ga.1 ga.2.2.1 ga.2.2.2.1
    exact ga.2.2.2.2 hmem
  obtain ⟨hA, hF⟩ := bounds_F (sdiff_subset (s := Ioc 0 N) (t := B)) hfree
  have hcover : Ioc 0 N ⊆ A ∪ B := by
    intro n hn
    simp [A, hn]
  have hcard : (N : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (by simpa [Nat.card_Ioc] using (card_le_card hcover).trans (card_union_le A B) :
      N ≤ A.card + B.card)
  have hB : (B.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) + (B₄.card : ℝ) := by
    exact_mod_cast (show B.card ≤ B₁.card + B₂.card + B₃.card + B₄.card from by
      dsimp only [B]
      have := card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
      have := card_union_le (B₁ ∪ B₂) B₃
      have := card_union_le B₁ B₂
      omega)
  have h₁ : (B₁.card : ℝ) ≤ (N : ℝ) / T := by
    simpa only [B₁, Nat.card_Ioc, Nat.sub_zero] using (Nat.cast_div_le (m := N) (n := T))
  have h₂ : (B₂.card : ℝ) ≤ (N : ℝ) / T := largeSquares_bound hT₀
  have h₃ : (B₃.card : ℝ) ≤ 48 * (N : ℝ) / mass P := atypical_bound hprime hPN hH
  have hU₂ : (U : ℝ) ^ 2 ≤ (K : ℝ) * N := by
    exact_mod_cast (by simpa only [sq] using Nat.sqrt_le (K * N) : U ^ 2 ≤ K * N)
  have h₄ : (B₄.card : ℝ) ≤ 48 * (K : ℝ) * N / mass P := calc
    _ ≤ 48 * (U : ℝ) ^ 2 / mass P := products_bound hprime hPU hH
    _ ≤ _ := by rw [mul_assoc (48 : ℝ)]; gcongr
  have hfail : (B.card : ℝ) < ε * N := by
    have hs : (N : ℝ) / T < (ε / 4) * N := by
      rw [div_eq_mul_one_div, mul_comm (N : ℝ)]
      exact mul_lt_mul_of_pos_right hsmall hN'
    have hl : 48 * (N : ℝ) / mass P + 48 * (K : ℝ) * N / mass P ≤ (ε / 2) * N := by
      calc
        _ = C / mass P * N := by dsimp only [C]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hN'.le
    linarith only [hB, h₁, h₂, h₃, h₄, hs, hl]
  have hFlo : (1 - ε) * N < (Erdos121.F 3 N : ℝ) := by
    linarith only [hcard, hfail, show (A.card : ℝ) ≤ (Erdos121.F 3 N : ℝ) by exact_mod_cast hA]
  rw [Real.dist_eq, abs_lt]
  change -ε < (Erdos121.F 3 N : ℝ) / N - 1 ∧ (Erdos121.F 3 N : ℝ) / N - 1 < ε
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hN']
    linarith only [hFlo]
  · have hu := (div_le_one hN').mpr (show (Erdos121.F 3 N : ℝ) ≤ N by exact_mod_cast hF)
    linarith only [hε, hu]
