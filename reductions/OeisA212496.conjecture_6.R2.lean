import FormalConjectures.OEIS.«212496»
import Mathlib

/-!
# Local minima for the logarithmic lower bound in A212496

Write λ for the ordinary Liouville function and W(n) for the sum of λ(k)/k
over positive k ≤ n. The two tests only concern positions where the last
increment of the signed sum is negative and the next two are positive.

For the difference between the sum and its logarithmic lower envelope,
a positive increment raises the difference; any pair of increments except
two positive ones lowers it. To attain a negative minimum in the interior
of a finite interval we also need control at its distant right endpoint.
The divisor identity for λ gives an exact harmonic average at floor
quotients and hence suitable consecutive endpoints arbitrarily far out.

The prime-power and coprime proof of the divisor identity is adapted from
the project's merged proof of MSE 1940934.
-/
namespace OMA.R_OeisA212496_conjecture_6_R2

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Omega Classical

/-- Even local minima in terms of the ordinary Liouville function. -/
def H1 : Prop :=
  let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
  ∀ m : ℕ, 2009 < 2*m →
    liouville m = 1 → liouville (2*m+1) = -1 → liouville (m+1) = -1 →
    ((W (2*m) + W m : ℚ) : ℝ) < Real.log (Real.log (2*m : ℝ)) / sqrt (2*m : ℝ)

/-- Odd local minima in terms of the ordinary Liouville function. -/
def H2 : Prop :=
  let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
  ∀ m : ℕ, 2009 < 2*m+1 →
    liouville (2*m+1) = 1 → liouville (m+1) = -1 → liouville (2*m+3) = -1 →
    ((W (2*m+1) + W m : ℚ) : ℝ) < Real.log (Real.log (2*m+1 : ℝ)) / sqrt (2*m+1 : ℝ)

/-- Resolve the signed coefficients, their increments, and their weighted partial sums. -/
theorem dyadic_identity :
    let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
    let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
    (∀ k : ℕ, k ≠ 0 → sign k = if k % 2 = 0 then liouville k else -liouville k) ∧
    (∀ n : ℕ, OeisA212496.b (n+1) = OeisA212496.b n + (sign (n+1) : ℚ)/(n+1)) ∧
    (∀ n : ℕ, OeisA212496.b n = -W n - W (n/2)) := by
  let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
  let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
  have sign_eq (k : ℕ) (hk : k ≠ 0) :
      sign k = if k % 2 = 0 then liouville k else -liouville k := by
    rw [liouville_apply hk, neg_one_pow_eq_ite]
    simp only [sign,Nat.even_iff]
    split_ifs <;> first | rfl | omega
  have two_value : liouville 2 = -1 := by
    rw [liouville_apply (by decide),cardFactors_apply_prime Nat.prime_two,pow_one]
  have even_value (k : ℕ) (e : k % 2 = 0) : liouville k = -liouville (k/2) := by
    calc liouville k = liouville (2*(k/2)) := congrArg liouville (by omega)
      _ = _ := by rw [liouville_apply_mul, two_value]; ring
  have step_b (n : ℕ) : OeisA212496.b (n+1) = OeisA212496.b n + (sign (n+1) : ℚ)/(n+1) := by
    rw [OeisA212496.b,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    simp [OeisA212496.b,sign,Int.cast_ite]
  have step_W (n : ℕ) : W (n+1) = W n + (liouville (n+1):ℚ)/(n+1) := by
    simp [W,sum_Icc_succ_top]
  have dyadic_b (n : ℕ) : OeisA212496.b n = - W n - W (n/2) := by
    induction n with
    | zero => simp [OeisA212496.b,W]
    | succ n ih =>
      rw [step_b,step_W,ih,sign_eq _ (by omega)]
      by_cases he : (n+1)%2 = 0
      · have nh : (n+1)/2 = n/2 + 1 := by omega
        rw [if_pos he,nh,step_W]
        have ev := even_value (n+1) he
        rw [nh] at ev
        rw [ev]
        push_cast
        have num : (n : ℚ)+1 = 2*((n/2 : ℕ)+1 : ℚ) := by
          exact_mod_cast (show n+1 = 2*(n/2+1) by omega)
        rw [num]
        have nz : ((n/2 : ℕ):ℚ) + 1 ≠ 0 := by positivity
        field_simp [nz]
        ring
      · rw [if_neg he,show (n+1)/2 = n/2 by omega]
        push_cast
        ring
  exact ⟨sign_eq,step_b,dyadic_b⟩

/-- The divisor sum of the ordinary Liouville function detects squares. -/
theorem divisor_square_sum (m : ℕ) (hm : m ≠ 0) :
    (∑ k ∈ m.divisors, (liouville k : ℚ)) = if IsSquare m then 1 else 0 := by
  classical
  let sqInd : ArithmeticFunction ℤ := {
    toFun := fun n => if n = 0 then 0 else if IsSquare n then 1 else 0
    map_zero' := by simp }
  have isSquare_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
      IsSquare n ↔ ∀ p, Even (n.factorization p) := by
    constructor
    · rintro ⟨r, rfl⟩ p
      have hr : r ≠ 0 := fun h => hn (by simp [h])
      rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
      exact ⟨r.factorization p, by ring⟩
    · intro h
      refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_add]
      congr 1
      obtain ⟨k, hk⟩ := h p
      omega
  have sqInd_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
      sqInd (a * b) = sqInd a * sqInd b := by
    have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    have hiff : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
      rw [isSquare_iff_even_factorization hab0, isSquare_iff_even_factorization ha,
        isSquare_iff_even_factorization hb]
      constructor
      · intro h
        refine ⟨fun p => ?_, fun p => ?_⟩
        · specialize h p
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at h
          by_cases hpa : a.factorization p = 0
          · simp [hpa]
          · have hpb : b.factorization p = 0 := by
              by_contra hpb
              have hdvd : p ∣ Nat.gcd a b :=
                Nat.dvd_gcd (Nat.dvd_of_factorization_pos hpa)
                  (Nat.dvd_of_factorization_pos hpb)
              rw [hab.gcd_eq_one] at hdvd
              have hp := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpa)
              exact hp.not_dvd_one hdvd
            simpa [hpb] using h
        · specialize h p
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at h
          by_cases hpb : b.factorization p = 0
          · simp [hpb]
          · have hpa : a.factorization p = 0 := by
              by_contra hpa
              have hdvd : p ∣ Nat.gcd a b :=
                Nat.dvd_gcd (Nat.dvd_of_factorization_pos hpa)
                  (Nat.dvd_of_factorization_pos hpb)
              rw [hab.gcd_eq_one] at hdvd
              have hp := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpa)
              exact hp.not_dvd_one hdvd
            simpa [hpa] using h
      · rintro ⟨h1, h2⟩ p
        rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
        exact (h1 p).add (h2 p)
    simp only [sqInd, ArithmeticFunction.coe_mk, hab0, ha, hb, ite_false]
    by_cases h1 : IsSquare a <;> by_cases h2 : IsSquare b
    · simp [h1, h2, hiff.mpr ⟨h1, h2⟩]
    · have h12 : ¬ IsSquare (a * b) := fun h => h2 (hiff.mp h).2
      simp [h1, h2, h12]
    · have h12 : ¬ IsSquare (a * b) := fun h => h1 (hiff.mp h).1
      simp [h1, h2, h12]
    · have h12 : ¬ IsSquare (a * b) := fun h => h1 (hiff.mp h).1
      simp [h1, h2, h12]
  have sum_neg_one_pow_range (k : ℕ) :
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by
          obtain ⟨m, hm⟩ := hk; rintro ⟨r, hr⟩; omega
        rw [if_pos hk, if_neg hk1, pow_succ, hk.neg_one_pow]; ring
      · have hk1 : Even (k + 1) := by
          rcases Nat.even_or_odd k with h | ⟨m, hm⟩
          · exact absurd h hk
          · exact ⟨m + 1, by omega⟩
        have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        rw [if_neg hk, if_pos hk1, pow_succ, hodd.neg_one_pow]; ring
  have liouville_mul_zeta_eq_sqInd :
      (liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) = sqInd := by
    ext n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp [sqInd]
    | one => simp [sqInd, liouville_apply_one]
    | prime_pow p k hp hk =>
      rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
      have hsum : ∑ i ∈ Finset.range (k + 1), liouville (p ^ i) =
          ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [liouville_apply (pow_ne_zero i hp.ne_zero), cardFactors_pow, cardFactors_apply_prime hp,
          mul_one]
      rw [hsum, sum_neg_one_pow_range]
      have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      have hsq : IsSquare (p ^ k) ↔ Even k := by
        rw [isSquare_iff_even_factorization hpk0]
        constructor
        · intro h
          have hp' := h p
          rwa [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hp'
        · intro h q
          rw [Nat.Prime.factorization_pow hp, Finsupp.single_apply]
          split_ifs
          · exact h
          · exact ⟨0, rfl⟩
      simp only [sqInd, ArithmeticFunction.coe_mk, hpk0, ite_false, hsq]
    | coprime a b ha hb hab ha' hb' =>
      rw [IsMultiplicative.map_mul_of_coprime
          (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast) hab,
        ha', hb', sqInd_mul_of_coprime (zero_lt_one.trans ha).ne' (zero_lt_one.trans hb).ne' hab]
  have raw := congrArg (fun h : ArithmeticFunction ℤ => h m) liouville_mul_zeta_eq_sqInd
  rw [coe_mul_zeta_apply] at raw
  change _ = (if m = 0 then 0 else if IsSquare m then 1 else 0) at raw
  rw [if_neg hm] at raw
  exact_mod_cast raw

/-- Regroup the positive lattice points below a hyperbola by their product. -/
theorem harmonic_hyperbola (f : ℕ → ℚ) (N : ℕ) :
    (∑ d ∈ Icc 1 N, (∑ k ∈ Icc 1 (N/d), f k / k) / d) =
    ∑ m ∈ Icc 1 N, (∑ k ∈ m.divisors, f k) / m := by
  simp_rw [sum_div]
  rw [sum_sigma',sum_sigma']
  apply sum_nbij' (fun z : Σ _ : ℕ, ℕ => ⟨z.1*z.2,z.2⟩)
    (fun z : Σ _ : ℕ, ℕ => ⟨z.1/z.2,z.2⟩)
  · rintro ⟨d,k⟩ hz
    obtain ⟨hd,hk⟩ := mem_sigma.mp hz
    obtain ⟨hd1,hdN⟩ := mem_Icc.mp hd
    obtain ⟨hk1,hkN⟩ := mem_Icc.mp hk
    have prod : d*k ≤ N := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd1).mp hkN
    have nonzero : 0 < d*k := Nat.mul_pos hd1 hk1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨nonzero,prod⟩,Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,nonzero.ne'⟩⟩
  · rintro ⟨m,k⟩ hz
    obtain ⟨hm,hk⟩ := mem_sigma.mp hz
    obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
    have kp := Nat.pos_of_mem_divisors hk
    have div := (Nat.mem_divisors.mp hk).1
    have dpos := (Nat.one_le_div_iff kp).mpr (Nat.le_of_dvd hm1 div)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨dpos,(Nat.div_le_self _ _).trans hmN⟩,
      mem_Icc.mpr ⟨kp,(Nat.le_div_iff_mul_le dpos).mpr (by rw [Nat.mul_comm k (m/k),Nat.div_mul_cancel div]; exact hmN)⟩⟩
  · rintro ⟨d,k⟩ hz
    have kp := (mem_Icc.mp (mem_sigma.mp hz).2).1
    simp [Nat.mul_div_cancel _ kp]
  · rintro ⟨m,k⟩ hz
    have dvd := (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
    simp [Nat.div_mul_cancel dvd]
  · rintro ⟨d,k⟩ _
    push_cast
    ring

/-- Exact harmonic average of the signed sums at floor quotients. -/
theorem floor_quotient_identity (N : ℕ) :
    let sqMass (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / k^2
    (∑ d ∈ Icc 1 N, OeisA212496.b (N/d) / d) =
      -sqMass (Nat.sqrt N) - sqMass (Nat.sqrt (N/2)) := by
  let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
  let sqMass (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / k^2
  have dyadic_b : ∀ n : ℕ, OeisA212496.b n = -W n - W (n/2) := dyadic_identity.2.2
  have harmonic_W (N : ℕ) : (∑ d ∈ Icc 1 N, W (N/d) / d) = sqMass (Nat.sqrt N) := by
    classical
    rw [show (∑ d ∈ Icc 1 N, W (N/d) / d) = _ from harmonic_hyperbola (fun k => (liouville k : ℚ)) N]
    have values (m : ℕ) (hm : m ∈ Icc 1 N) :
        (∑ k ∈ m.divisors, (liouville k : ℚ)) = if IsSquare m then 1 else 0 := by
      exact divisor_square_sum m (Nat.ne_of_gt (mem_Icc.mp hm).1)
    calc (∑ m ∈ Icc 1 N, (∑ k ∈ m.divisors, (liouville k : ℚ)) / m) =
        ∑ m ∈ (Icc 1 N).filter IsSquare, (1 : ℚ)/m := by
          rw [sum_filter]
          apply sum_congr rfl
          intro m hm
          rw [values m hm]
          split_ifs <;> simp
      _ = sqMass (Nat.sqrt N) := by
        symm
        apply sum_bij (fun k _ => k*k)
        · intro k hk
          obtain ⟨lo,hi⟩ := mem_Icc.mp hk
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo lo,Nat.le_sqrt.mp hi⟩,⟨k,rfl⟩⟩
        · intro a _ b _ eq
          nlinarith
        · intro m hm
          obtain ⟨hN,k,rfl⟩ := mem_filter.mp hm
          obtain ⟨lo,hi⟩ := mem_Icc.mp hN
          exact ⟨k, mem_Icc.mpr ⟨by by_contra! h; simp [show k=0 by omega] at lo,
            Nat.le_sqrt.mpr hi⟩, rfl⟩
        · intro k _
          push_cast
          ring
  have harmonic_b (N : ℕ) :
      (∑ d ∈ Icc 1 N, OeisA212496.b (N/d) / d) =
        -sqMass (Nat.sqrt N) - sqMass (Nat.sqrt (N/2)) := by
    have shrink : (∑ d ∈ Icc 1 N, W ((N/d)/2)/d) = sqMass (Nat.sqrt (N/2)) := by
      simp_rw [Nat.div_div_eq_div_mul, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
      rw [← harmonic_W]
      symm
      apply sum_subset (Icc_subset_Icc_right (Nat.div_le_self N 2))
      intro d hd outside
      have dp := (mem_Icc.mp hd).1
      have large : N/2 < d := by simpa [mem_Icc,dp] using outside
      simp [Nat.div_eq_of_lt large,W]
    simp_rw [dyadic_b,sub_div,neg_div]
    rw [sum_sub_distrib,sum_neg_distrib,harmonic_W,shrink]
  exact harmonic_b N

theorem floor_bounds (n : ℕ) :
    -(4:ℝ) ≤ ∑ d ∈ Icc 1 n, (OeisA212496.b (n/d) : ℝ) / d ∧
    (∑ d ∈ Icc 1 n, (OeisA212496.b (n/d) : ℝ) / d) ≤ 0 := by
  let sqMass (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / k^2
  have sq_mass_control (n : ℕ) : 0 ≤ sqMass n ∧ sqMass n ≤ 2 := by
    have pos : 0 ≤ sqMass n := sum_nonneg fun _ _ => by positivity
    refine ⟨pos,?_⟩
    cases n with
    | zero => simp [sqMass]
    | succ n =>
      have upper (m : ℕ) : sqMass (m+1) ≤ 2 - 1/(m+1:ℚ) := by
        induction m with
        | zero => norm_num [sqMass]
        | succ m ih =>
          have delta : (1:ℚ)/(m+2)^2 ≤ 1/(m+1:ℚ) - 1/(m+2:ℚ) := by
            have h₁ : 0 < (m:ℚ)+1 := by positivity
            have h₂ : 0 < (m:ℚ)+2 := by positivity
            field_simp
            nlinarith
          unfold sqMass at ih ⊢
          rw [sum_Icc_succ_top (by omega : 1 ≤ m+1+1)]
          push_cast
          rw [show (m:ℚ)+1+1 = m+2 by ring]
          linarith
      exact (upper n).trans (sub_le_self _ (by positivity))
  have id := floor_quotient_identity n
  have eq : (∑ d ∈ Icc 1 n, (OeisA212496.b (n/d) : ℝ) / d) =
      -(sqMass (Nat.sqrt n) : ℝ) - (sqMass (Nat.sqrt (n/2)) : ℝ) := by exact_mod_cast id
  have a := sq_mass_control (Nat.sqrt n)
  have b := sq_mass_control (Nat.sqrt (n/2))
  rw [eq]
  have ha : 0 ≤ (sqMass n.sqrt : ℝ) ∧ (sqMass n.sqrt : ℝ) ≤ 2 := by exact_mod_cast a
  have hb : 0 ≤ (sqMass (n/2).sqrt : ℝ) ∧ (sqMass (n/2).sqrt : ℝ) ≤ 2 := by exact_mod_cast b
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem b_bounds (n : ℕ) : |(OeisA212496.b n : ℝ)| ≤ n := by
  let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
  have step_b : ∀ n : ℕ, OeisA212496.b (n+1) = OeisA212496.b n + (sign (n+1) : ℚ)/(n+1) :=
    dyadic_identity.2.1
  induction n with
  | zero => simp [OeisA212496.b]
  | succ n ih =>
    rw [step_b]
    push_cast
    have val : |(sign (n+1) : ℝ)| = 1 := by
      unfold sign
      split_ifs <;> norm_num
    calc |(OeisA212496.b n : ℝ) + (sign (n+1) : ℝ) / (n+1)| ≤
        |(OeisA212496.b n : ℝ)| + |(sign (n+1) : ℝ) / (n+1)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_div,val,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
        have term : (1:ℝ)/(n+1) ≤ 1 := by apply (div_le_iff₀ (by positivity)).2; norm_num
        linarith

theorem harmonic_unbounded (t : ℝ) : ∃ X : ℕ, 1 ≤ X ∧ t < ∑ d ∈ Icc 1 X, (1:ℝ)/d := by
  obtain ⟨X,h⟩ := exists_nat_gt (max 1 (Real.exp t))
  have Xpos : 1 ≤ X := by exact_mod_cast (le_max_left (1:ℝ) (Real.exp t)).trans h.le
  have hX : Real.exp t < (X:ℝ)+1 := by linarith [(le_max_right (1:ℝ) (Real.exp t)).trans_lt h]
  have logs : t < Real.log ((X:ℝ)+1) := by rwa [← Real.exp_lt_exp,Real.exp_log (by positivity)]
  refine ⟨X,Xpos,logs.trans_le ?_⟩
  simpa [harmonic_eq_sum_Icc,one_div] using log_add_one_le_harmonic X

/-- A bounded floor-quotient mean precludes an eventual fixed negative upper bound. -/
theorem crosses (f : ℕ → ℝ) (growth : ∀ n, f n ≤ n)
    (mean : ∀ N, -(4:ℝ) ≤ ∑ d ∈ Icc 1 N, f (N/d)/d) (cutoff : ℕ) (eps : ℝ) (ep : 0 < eps) :
    ∃ n ≥ cutoff, -eps < f n := by
  by_contra! neg
  let C := cutoff+1
  obtain ⟨X,Xpos,Xbig⟩ := harmonic_unbounded (((C:ℝ)^2+4)/eps)
  let N := C*X
  have xc : X ≤ N := by dsimp [N,C]; nlinarith
  have sub : Icc 1 X ⊆ Icc 1 N := Icc_subset_Icc_right xc
  have early : ∑ d ∈ Icc 1 X, f (N/d)/d ≤ -eps * (∑ d ∈ Icc 1 X, (1:ℝ)/d) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨dp,dx⟩ := mem_Icc.mp hd
    have enough : cutoff ≤ N/d := (Nat.le_div_iff_mul_le dp).2 (by
      dsimp [N,C]
      exact (Nat.mul_le_mul_left cutoff dx).trans (Nat.mul_le_mul_right X (Nat.le_succ _)))
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (neg _ enough) (Nat.cast_nonneg d)
  let B := Icc 1 N \ Icc 1 X
  have count : B.card ≤ N := by
    have h := card_le_card (sdiff_subset (s := Icc 1 N) (t := Icc 1 X))
    simpa [B,Nat.card_Icc] using h
  have late : ∑ d ∈ B, f (N/d)/d ≤ C^2 := by
    calc ∑ d ∈ B, f (N/d)/d ≤ ∑ _d ∈ B, (C:ℝ)/X := by
          apply sum_le_sum
          intro d hd
          obtain ⟨dn,dx⟩ := mem_sdiff.mp hd
          have dp := (mem_Icc.mp dn).1
          have xd : X ≤ d := by simp [mem_Icc,dp] at dx; omega
          have quot : N/d ≤ C := by
            apply (Nat.div_le_iff_le_mul_add_pred dp).2
            dsimp [N]
            have h := Nat.mul_le_mul_left C xd
            rw [Nat.mul_comm d C]
            omega
          have fd : f (N/d) ≤ C := (growth _).trans (by exact_mod_cast quot)
          exact (div_le_div_of_nonneg_right fd (Nat.cast_nonneg _)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast Xpos) (by exact_mod_cast xd))
      _ ≤ (N:ℝ)*((C:ℝ)/X) := by
          simp only [sum_const,nsmul_eq_mul]
          gcongr
      _ = _ := by
          have nz : (X:ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
          dsimp [N]
          push_cast
          field_simp
  have splitSum := sum_sdiff sub (f := fun d => f (N/d)/d)
  change (∑ d ∈ B, f (N/d)/d) + _ = _ at splitSum
  have too := (div_lt_iff₀ ep).mp Xbig
  linarith [mean N]

/-- A nonpositive value forces a nonpositive minimum at a minus-plus-plus pattern. -/
theorem minimum_triple (score : ℕ → ℝ) (plus : ℕ → Prop) (base : ℕ)
    (initial : 0 < score base)
    (rise : ∀ n ≥ base, plus (n+1) → score n < score (n+1))
    (drop : ∀ n ≥ base, ¬(plus (n+1) ∧ plus (n+2)) → score (n+2) < score n)
    (far : ∀ M t, t < 0 → ∃ k ≥ M, t < score k ∧ t < score (k+1))
    (test : ∀ z > base, ¬plus z → plus (z+1) → plus (z+2) → 0 < score z) :
    ∀ n ≥ base, 0 < score n := by
  intro n hn
  by_contra! bad
  have nz : base < n := lt_of_le_of_ne hn (fun e => by subst n; linarith)
  obtain ⟨m,hm,neg⟩ : ∃ m ≥ base, score m < 0 := by
    by_cases p : plus n
    · have h := rise (n-1) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using p)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
      exact ⟨n-1,by omega,h.trans_le bad⟩
    · by_cases pp : plus (n+1) ∧ plus (n+2)
      · exact False.elim ((not_lt_of_ge bad) (test n nz p pp.1 pp.2))
      · exact ⟨n+2,by omega,(drop n hn pp).trans_le bad⟩
  obtain ⟨k,hk,hk0,hk1⟩ := far (m+2) (score m) neg
  let I := Icc base (k+1)
  have mI : m ∈ I := mem_Icc.mpr ⟨hm,by omega⟩
  obtain ⟨z,hz,least⟩ := exists_min_image I score ⟨m,mI⟩
  have low := (least m mI).trans_lt neg
  obtain ⟨zb,zk⟩ := mem_Icc.mp hz
  have inner : base < z ∧ z < k := by
    constructor
    · by_contra! fail
      have e : z = base := by omega
      rw [e] at low
      linarith
    · by_contra! fail
      rcases (show z = k ∨ z = k+1 by omega) with rfl | rfl <;> linarith [least m mI]
  have p : ¬plus z := by
    intro yes
    have eq : z-1+1 = z := by omega
    have h := rise (z-1) (by omega) (eq.symm ▸ yes)
    rw [eq] at h
    exact (not_lt_of_ge (least (z-1) (mem_Icc.mpr ⟨by omega,by omega⟩))) h
  have pp : plus (z+1) ∧ plus (z+2) := by
    by_contra no
    exact (not_lt_of_ge (least (z+2) (mem_Icc.mpr ⟨by omega,by omega⟩))) (drop z zb no)
  exact (not_lt_of_ge low.le) (test z inner.1 p pp.1 pp.2)

/-- Discrete upper and lower bounds for the change in the logarithmic envelope. -/
theorem boundary_slopes :
    let threshold (x : ℝ) := -Real.log (Real.log x) / sqrt x
    (∀ {x : ℝ}, 1024 ≤ x → threshold (x+1) - threshold x < 1/(x+1)) ∧
    (∀ {x : ℝ}, 1024 ≤ x → 1/((x+1)*(x+2)) < threshold (x+2) - threshold x) := by
  let threshold (x : ℝ) := -Real.log (Real.log x) / sqrt x
  let slope (x : ℝ) := (Real.log (Real.log x)/2 - 1/Real.log x)/(x*sqrt x)
  have diff_threshold {x : ℝ} (h : 1 < x) : HasDerivAt threshold (slope x) x := by
    have xp := lt_trans zero_lt_one h
    have lp := log_pos h
    have sp := sqrt_pos.2 xp
    have a := (hasDerivAt_log lp.ne').comp x (hasDerivAt_log xp.ne')
    have b := a.neg.div (hasDerivAt_sqrt xp.ne') sp.ne'
    have val : (-((Real.log x)⁻¹ * x⁻¹) * sqrt x - -Real.log (Real.log x) * (1/(2*sqrt x))) / (sqrt x)^2 = slope x := by
      unfold slope
      have sq := Real.sq_sqrt xp.le
      field_simp
      ring_nf
      rw [sq]
      ring
    rw [← val]
    exact b
  have slope_bounds {x : ℝ} (h : 1024 ≤ x) : 1/x^2 ≤ slope x ∧ slope x ≤ 1/(2*x) := by
    have xp : 0 < x := by linarith
    have sp := sqrt_pos.2 xp
    have lowlog : (6:ℝ) < Real.log x := by
      have e : (2:ℝ)^10 ≤ x := by norm_num; linarith
      have l := log_le_log (by positivity : 0 < (2:ℝ)^10) e
      rw [log_pow] at l
      norm_num at l
      linarith [log_two_gt_d9]
    have lp : 0 < Real.log x := by linarith
    have loglog : (4:ℝ)/3 < Real.log (Real.log x) := by
      have l := log_le_log (by positivity : 0 < (2:ℝ)^2) (by norm_num; linarith : (2:ℝ)^2 ≤ Real.log x)
      rw [log_pow] at l
      norm_num at l
      linarith [log_two_gt_d9]
    have inv : 1/Real.log x ≤ (1:ℝ)/6 := by gcongr
    have lower : (1:ℝ)/2 ≤ Real.log (Real.log x)/2 - 1/Real.log x := by linarith
    have sq := Real.sq_sqrt xp.le
    have sp2 : 2 ≤ sqrt x := by nlinarith [sq]
    have lroot := log_le_sub_one_of_pos sp
    have lsq := log_pow (sqrt x) 2
    rw [sq] at lsq
    have upperLog : Real.log (Real.log x) ≤ sqrt x := by
      have compare : Real.log x ≤ 2*sqrt x := by norm_num at lsq; linarith
      have l := log_le_log lp compare
      rw [log_mul (by norm_num) sp.ne'] at l
      linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    have divpos : 0 < x*sqrt x := mul_pos xp sp
    constructor
    · unfold slope
      apply (le_div_iff₀ divpos).2
      apply le_trans _ lower
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr sp2) sp.le]
    · unfold slope
      apply (div_le_div_iff₀ divpos (by positivity : 0 < 2*x)).2
      have upper : Real.log (Real.log x)/2 - 1/Real.log x ≤ sqrt x/2 := by
        have : 0 < 1/Real.log x := by positivity
        linarith
      nlinarith [mul_le_mul_of_nonneg_right upper xp.le]
  have slope_between {a b : ℝ} (ha : 1024 ≤ a) (ab : a < b) :
      ∃ u ∈ Set.Ioo a b, threshold b-threshold a = slope u * (b-a) := by
    obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope threshold slope ab
      (fun x hx => (diff_threshold (by linarith [hx.1] : 1 < x)).continuousAt.continuousWithinAt)
      (fun x hx => diff_threshold (by linarith [hx.1]))
    exact ⟨u,hu,((eq_div_iff (by linarith : b-a ≠ 0)).mp eq).symm⟩
  have step_upper {x : ℝ} (hx : 1024 ≤ x) :
      threshold (x+1)-threshold x < 1/(x+1) := by
    obtain ⟨u,hu,eq⟩ := slope_between hx (show x<x+1 by linarith)
    have upper := (slope_bounds (h := by linarith [hu.1]) (x := u)).2
    have inv : 1/(2*u) < 1/(x+1) := by
      apply one_div_lt_one_div_of_lt (by linarith); linarith [hu.1]
    linarith
  have pair_lower {x : ℝ} (hx : 1024 ≤ x) :
      1/((x+1)*(x+2)) < threshold (x+2)-threshold x := by
    obtain ⟨u,hu,eq⟩ := slope_between hx (show x<x+2 by linarith)
    have lo := (slope_bounds (x := u) (by linarith [hu.1])).1
    have pos : 0<u := by linarith [hu.1]
    have bound : 1/(x+2)^2 ≤ 1/u^2 := by gcongr; exact hu.2.le
    have two : 1/((x+1)*(x+2)) < 2/(x+2)^2 := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    rw [show x+2-x = 2 by ring] at eq
    have hmul := mul_le_mul_of_nonneg_left (bound.trans lo) (by norm_num : (0:ℝ) ≤ 2)
    rw [eq, mul_comm (slope u) 2]
    exact two.trans_le ((by ring : 2/(x+2)^2 = 2*(1/(x+2)^2)).le.trans hmul)
  exact ⟨fun h => step_upper h,fun h => pair_lower h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem initial_b : -(113:ℚ)/2500 < OeisA212496.b 2009 := by
  unfold OeisA212496.b
  simp only [ArithmeticFunction.cardFactors_apply]
  decide +kernel

theorem initial_log : (4053:ℝ)/2000 < Real.log (Real.log 2009) := by
  have low := one_sub_inv_le_log_of_pos (by norm_num : 0 < (2009:ℝ)/2048)
  have val : Real.log (2009:ℝ) = 11*Real.log 2 + Real.log ((2009:ℝ)/2048) := by
    have eq := log_pow (2:ℝ) 11
    norm_num only [Nat.cast_ofNat] at eq
    rw [← eq, ←log_mul (by positivity) (by positivity)]
    norm_num
  have inside : (38:ℝ)/5 ≤ Real.log 2009 := by
    norm_num at low
    linarith [log_two_gt_d9]
  have lower := one_sub_inv_le_log_of_pos (by norm_num : 0 < (19:ℝ)/20)
  have decomp : Real.log ((38:ℝ)/5) = 3*Real.log 2 + Real.log ((19:ℝ)/20) := by
    have eq := log_pow (2:ℝ) 3
    norm_num only [Nat.cast_ofNat] at eq
    rw [← eq, ←log_mul (by positivity) (by positivity)]
    norm_num
  have bound := log_le_log (by norm_num : 0 < (38:ℝ)/5) inside
  norm_num at lower
  linarith [log_two_gt_d9]

theorem initial : -Real.log (Real.log 2009) / sqrt 2009 < (OeisA212496.b 2009 : ℝ) := by
  have positive : 0 < sqrt (2009:ℝ) := sqrt_pos.2 (by norm_num)
  have upper : sqrt (2009:ℝ) < 4483/100 := by nlinarith [sq_sqrt (by norm_num : 0 ≤ (2009:ℝ))]
  have b : -(113:ℝ)/2500 < (OeisA212496.b 2009 : ℝ) := by exact_mod_cast initial_b
  apply lt_trans _ b
  apply (div_lt_iff₀ positive).2
  linarith [initial_log]

/-- It suffices to check the signed sum at every minus-plus-plus pattern. -/
theorem local_minimum_test :
    let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
    (∀ z > 2009, ¬sign z = 1 → sign (z+1) = 1 → sign (z+2) = 1 →
      -Real.log (Real.log (z : ℝ)) / sqrt z < (OeisA212496.b z : ℝ)) →
    type_of% @OeisA212496.conjecture_6 := by
  intro sign test n hn
  let threshold (x : ℝ) := -Real.log (Real.log x) / sqrt x
  let score (n : ℕ) : ℝ := (OeisA212496.b n : ℝ) - threshold n
  have step_b : ∀ n : ℕ, OeisA212496.b (n+1) = OeisA212496.b n + (sign (n+1) : ℚ)/(n+1) :=
    dyadic_identity.2.1
  have step_upper : ∀ {x : ℝ}, 1024 ≤ x → threshold (x+1) - threshold x < 1/(x+1) :=
    fun h => boundary_slopes.1 h
  have pair_lower : ∀ {x : ℝ}, 1024 ≤ x → 1/((x+1)*(x+2)) < threshold (x+2) - threshold x :=
    fun h => boundary_slopes.2 h
  have sign_cases (n : ℕ) : sign n = 1 ∨ sign n = -1 := by
    unfold sign
    split_ifs <;> simp
  have step_b_real (n : ℕ) :
      (OeisA212496.b (n+1) : ℝ) = (OeisA212496.b n : ℝ) + (sign (n+1) : ℝ)/(n+1) := by
    exact_mod_cast step_b n
  have rise (n : ℕ) (hn : 2009 ≤ n) (hp : sign (n+1) = 1) : score n < score (n+1) := by
    have an : (1024:ℝ) ≤ n := by exact_mod_cast (show 1024 ≤ n by omega)
    have inc := step_upper an
    unfold score
    rw [step_b_real, hp, Nat.cast_add_one, Int.cast_one]
    linarith
  have drop (n : ℕ) (hn : 2009 ≤ n) (no : ¬(sign (n+1) = 1 ∧ sign (n+2) = 1)) :
      score (n+2) < score n := by
    have an : (1024:ℝ) ≤ n := by exact_mod_cast (show 1024 ≤ n by omega)
    have inc := pair_lower an
    have change : (OeisA212496.b (n+2) : ℝ) = (OeisA212496.b n : ℝ) +
        (sign (n+1) : ℝ)/(n+1) + (sign (n+2) : ℝ)/(n+2) := by
      rw [step_b_real (n+1),step_b_real n]
      push_cast
      ring
    have eq : 1/((n:ℝ)+1) - 1/(n+2) = 1/((n+1)*(n+2)) := by field_simp; ring
    have pos₁ : 0 < 1/((n:ℝ)+1) := by positivity
    have pos₂ : 0 < 1/((n:ℝ)+2) := by positivity
    have smaller : 1/((n:ℝ)+2) < 1/(n+1) := by
      apply one_div_lt_one_div_of_lt (by positivity); linarith
    have cap : (OeisA212496.b (n+2) : ℝ) - (OeisA212496.b n : ℝ) ≤ 1/((n+1)*(n+2)) := by
      rw [change,←eq]
      rcases sign_cases (n+1) with p | m <;> rcases sign_cases (n+2) with q | r
      · exact False.elim (no ⟨p,q⟩)
      · rw [p,r]; push_cast; simp only [neg_div]; linarith
      · rw [m,q]; push_cast; simp only [neg_div]; linarith
      · rw [m,r]; push_cast; simp only [neg_div]; linarith
    unfold score
    push_cast
    linarith
  have threshold_nonpos {n : ℕ} (hn : 2009 ≤ n) : threshold n ≤ 0 := by
    have x : (2:ℝ)^2 ≤ n := by norm_num; exact_mod_cast (show 4 ≤ n by omega)
    have l := log_le_log (by norm_num : 0 < (2:ℝ)^2) x
    rw [log_pow] at l
    norm_num at l
    have one : 1 ≤ Real.log n := by linarith [log_two_gt_d9]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg one)) (sqrt_nonneg _)
  have far_scores (M : ℕ) (t : ℝ) (ht : t < 0) : ∃ k ≥ M, t < score k ∧ t < score (k+1) := by
    let e := -t/3
    have ep : 0 < e := by dsimp [e]; linarith
    obtain ⟨L,hL⟩ := exists_nat_gt (1/e)
    obtain ⟨k,hk,high⟩ := crosses (fun n => (OeisA212496.b n : ℝ))
      (fun n => (le_abs_self _).trans (b_bounds n)) (fun n => (floor_bounds n).1)
      (max (max M 2009) L) e ep
    have large : 2009 ≤ k := ((le_max_right M 2009).trans (le_max_left _ L)).trans hk
    have kL : L ≤ k := (le_max_right _ L).trans hk
    have small : 1/((k:ℝ)+1) < e := by
      apply (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)).2
      have h := (div_lt_iff₀ ep).mp hL
      have cmp : (L:ℝ) ≤ k := by exact_mod_cast kL
      nlinarith [mul_le_mul_of_nonneg_right cmp ep.le]
    have next : (OeisA212496.b k : ℝ) - 1/((k:ℝ)+1) ≤ (OeisA212496.b (k+1) : ℝ) := by
      rw [step_b_real]
      rcases sign_cases (k+1) with p | p <;> rw [p] <;> push_cast
      · linarith [show 0 < 1/((k:ℝ)+1) by positivity]
      · simp only [neg_div]; linarith
    refine ⟨k,((le_max_left M 2009).trans (le_max_left _ L)).trans hk,?_,?_⟩
    · unfold score
      dsimp [e] at high
      linarith [threshold_nonpos large]
    · unfold score
      dsimp [e] at high small
      linarith [threshold_nonpos (n := k+1) (by omega)]
  have all := minimum_triple score (fun j => sign j = 1) 2009 (sub_pos.mpr initial)
    rise drop far_scores (fun z hz p q r => sub_pos.mpr (test z hz p q r))
  exact sub_pos.mp (all n (by omega))

theorem main : H1 → H2 → type_of% @OeisA212496.conjecture_6 := by
  intro evenTest oddTest
  apply local_minimum_test
  let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
  let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
  have sign_eq : ∀ k : ℕ, k ≠ 0 → sign k = if k % 2 = 0 then liouville k else -liouville k :=
    dyadic_identity.1
  have dyadic_b : ∀ n : ℕ, OeisA212496.b n = -W n - W (n/2) := dyadic_identity.2.2
  have sign_cases (n : ℕ) : sign n = 1 ∨ sign n = -1 := by
    unfold sign
    split_ifs <;> simp
  have two_value : liouville 2 = -1 := by
    rw [liouville_apply (by decide),cardFactors_apply_prime Nat.prime_two,pow_one]
  have even_sign (m : ℕ) (hm : 0 < m) : sign (2*m) = -liouville m := by
    rw [sign_eq _ (by omega), if_pos (by omega), liouville_apply_mul,two_value]
    ring
  have odd_sign (m : ℕ) : sign (2*m+1) = -liouville (2*m+1) := by
    rw [sign_eq _ (by omega), if_neg (by omega)]
  intro z hz first second third
  change ¬sign z = 1 at first
  change sign (z+1) = 1 at second
  change sign (z+2) = 1 at third
  have neg : sign z = -1 := (sign_cases z).resolve_left first
  let m := z/2
  by_cases e : z%2 = 0
  · have eq : z = 2*m := by dsimp [m]; omega
    rw [eq] at neg second third hz ⊢
    rw [even_sign m (by omega)] at neg
    rw [odd_sign] at second
    rw [show 2*m+2 = 2*(m+1) by omega, even_sign (m+1) (by omega)] at third
    have bound := evenTest m hz (by omega) (by omega) (by omega)
    change ((W (2*m) + W m : ℚ) : ℝ) < _ at bound
    rw [dyadic_b, show 2*m/2=m by omega]
    push_cast at bound ⊢
    simp only [neg_div]; linarith
  · have eq : z = 2*m+1 := by dsimp [m]; omega
    rw [eq] at neg second third hz ⊢
    rw [odd_sign] at neg
    rw [show 2*m+1+1 = 2*(m+1) by omega, even_sign (m+1) (by omega)] at second
    rw [show 2*m+1+2 = 2*(m+1)+1 by omega, odd_sign,
      show 2*(m+1)+1 = 2*m+3 by omega] at third
    have bound := oddTest m hz (by omega) (by omega) (by omega)
    change ((W (2*m+1) + W m : ℚ) : ℝ) < _ at bound
    rw [dyadic_b, show (2*m+1)/2=m by omega]
    push_cast at bound ⊢
    simp only [neg_div]; linarith

end OMA.R_OeisA212496_conjecture_6_R2
