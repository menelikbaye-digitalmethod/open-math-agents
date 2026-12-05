import OMAReductions.R_oeis_a347228_R1
import Mathlib

/-! The parity calculation discharges all odd squarefree squares.
The residual obligations concern powerful even indices and powerful odd indices
outside that class. -/
namespace OMA.R_oeis_a347228_R1_H2_R2
open OMA.S_oeis_a347228

private theorem primePowerSigmaMod (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (k : ℕ) :
    sigma (p ^ k) % 2 = (k + 1) % 2 := by
  rw [sigma, Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hodd, one_pow]
    omega

/-- At an odd index, the divisor sum is odd exactly when every prime exponent is even. -/
theorem sigmaOdd (n : ℕ) (hn : Odd n) :
    Odd (sigma n) ↔ ∀ p : ℕ, Even (n.factorization p) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at hn
  | one => simp [sigma]
  | prime_pow_mul a p k hp hpa hk ih =>
    have hnparts := Nat.odd_mul.mp hn
    have hpdvd : p ∣ p ^ k := dvd_pow_self _ (Nat.ne_of_gt hk)
    have hpne : p ≠ 2 := by
      intro he
      subst p
      obtain ⟨u, hu⟩ := hpdvd
      obtain ⟨v, hv⟩ := hnparts.1
      omega
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hpne
    have ha : a ≠ 0 := fun h => hpa (h ▸ dvd_zero p)
    have hcop := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    have hsigma : sigma (p ^ k * a) = sigma (p ^ k) * sigma a := hcop.sum_divisors_mul
    have hpow : Odd (sigma (p ^ k)) ↔ Even k := by
      rw [Nat.odd_iff, Nat.even_iff, primePowerSigmaMod p hp hpodd]
      omega
    rw [hsigma, Nat.odd_mul, hpow, ih hnparts.2,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, hp.factorization_pow]
    constructor
    · rintro ⟨he, h⟩ q
      by_cases eq : q = p
      · subst q
        simpa [Nat.factorization_eq_zero_of_not_dvd hpa] using he
      · simpa [Finsupp.single_eq_of_ne eq] using h q
    · intro h
      refine ⟨?_, fun q => ?_⟩
      · simpa [Nat.factorization_eq_zero_of_not_dvd hpa] using h p
      · by_cases eq : q = p
        · subst q
          simp [Nat.factorization_eq_zero_of_not_dvd hpa]
        · simpa [Finsupp.single_eq_of_ne eq] using h q

/-- The input to the Dirichlet inverse has the same odd-index parity as sigma. -/
theorem inputOdd (n : ℕ) (hn : Odd n) :
    Odd (a344695 n) ↔ ∀ p : ℕ, Even (n.factorization p) := by
  by_cases h1 : n = 1
  · subst n
    simp [a344695, sigma, psi]
  have h0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
  have hpne : p ≠ 2 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hpn
    obtain ⟨b, hb⟩ := hn
    omega
  have hpodd := hp.eq_two_or_odd.resolve_left hpne
  have hp2 : 2 ∣ p + 1 := by omega
  have hpsi : 2 ∣ psi n := by
    unfold psi
    exact (dvd_mul_of_dvd_right hp2 _).trans
      (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, h0⟩))
  rw [← sigmaOdd n hn, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
  simp only [a344695, Nat.even_iff, ← Nat.dvd_iff_mod_eq_zero, Nat.dvd_gcd_iff, hpsi, and_true]

/-- At odd indices the input modulo two is the indicator of perfect squares. -/
theorem inputOddIffSquare (n : ℕ) (hn : Odd n) :
    Odd (a344695 n) ↔ ∃ r : ℕ, n = r ^ 2 := by
  rw [inputOdd n hn]
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    rw [← Finset.prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization hn0).trans ?_
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul]
    congr 1
    have he := Nat.even_iff.mp (h p)
    omega
  · rintro ⟨r, rfl⟩ p
    rw [Nat.factorization_pow, Finsupp.smul_apply]
    simp

private theorem squareQuotient (r b : ℕ) (hr : r ≠ 0) (hb : b ∣ r ^ 2) :
    (∃ q : ℕ, r ^ 2 / b = q ^ 2) ↔ ∃ d : ℕ, d ∣ r ∧ b = d ^ 2 := by
  constructor
  · rintro ⟨q, hq⟩
    have eq := Nat.div_mul_cancel hb
    rw [hq] at eq
    have hqd : q ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨b, eq.symm⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hr (by simpa using hqd)
    refine ⟨r / q, Nat.div_dvd_of_dvd hqd, ?_⟩
    have prod : (r / q) ^ 2 * q ^ 2 = r ^ 2 := by
      rw [← mul_pow, Nat.div_mul_cancel hqd]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hq0) _)
      (eq.trans (by rw [mul_comm]; exact prod.symm))
  · rintro ⟨d, hd, rfl⟩
    have hd0 : d ≠ 0 := by rintro rfl; simp [hr] at hd
    refine ⟨r / d, ?_⟩
    have prod : (r / d) ^ 2 * d ^ 2 = r ^ 2 := by
      rw [← mul_pow, Nat.div_mul_cancel hd]
    rw [← prod, Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero hd0) _)]

/-- On odd squares the inverse equation modulo two collapses to a sum over the divisors of the root. -/
theorem inverseSquareSum (a : ℕ → ℤ) (ha : IsDirichletInv a)
    (r : ℕ) (hr : 1 < r) (hodd : Odd r) :
    (∑ d ∈ r.divisors, (a (d ^ 2) : ZMod 2)) = 0 := by
  classical
  have hr0 : r ≠ 0 := by omega
  have hr2 : 2 ≤ r ^ 2 := by nlinarith
  let squareTerms := (r ^ 2).divisors.filter (fun b => ∃ q : ℕ, r ^ 2 / b = q ^ 2)
  have coeff (b : ℕ) (hb : b ∈ (r ^ 2).divisors) :
      (a344695 (r ^ 2 / b) : ZMod 2) =
        if ∃ q : ℕ, r ^ 2 / b = q ^ 2 then 1 else 0 := by
    have hOddSquare : Odd (r ^ 2) := hodd.pow
    have hOddQuot := hOddSquare.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1)
    have parity := inputOddIffSquare _ hOddQuot
    by_cases hq : ∃ q : ℕ, r ^ 2 / b = q ^ 2
    · rw [if_pos hq, ← ZMod.natCast_mod]
      simp [Nat.odd_iff.mp (parity.mpr hq)]
    · rw [if_neg hq, ← ZMod.natCast_mod]
      have hEven : Even (a344695 (r ^ 2 / b)) := by
        by_contra h
        exact hq (parity.mp (Nat.not_even_iff_odd.mp h))
      simp [Nat.even_iff.mp hEven]
  have conv : (∑ b ∈ (r ^ 2).divisors,
      (a344695 (r ^ 2 / b) : ZMod 2) * (a b : ZMod 2)) = 0 := by
    exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 2)) (ha.2 _ hr2)
  have filtered : (∑ b ∈ squareTerms, (a b : ZMod 2)) = 0 := by
    unfold squareTerms
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl (fun b hb => ?_)).trans conv
    rw [coeff b hb]
    split <;> simp
  have bij : (∑ d ∈ r.divisors, (a (d ^ 2) : ZMod 2)) =
      ∑ b ∈ squareTerms, (a b : ZMod 2) := by
    refine Finset.sum_bij (fun d _ => d ^ 2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      have dvd := (Nat.mem_divisors.mp hd).1
      have dvdSq := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr dvd
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvdSq, pow_ne_zero _ hr0⟩,
        (squareQuotient r _ hr0 dvdSq).mpr ⟨d, dvd, rfl⟩⟩
    · intro x _ y _ e
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) e
    · intro b hb
      obtain ⟨hdvd, hsq⟩ := Finset.mem_filter.mp hb
      obtain ⟨d, hd, eq⟩ := (squareQuotient r b hr0 (Nat.mem_divisors.mp hdvd).1).mp hsq
      exact ⟨d, Nat.mem_divisors.mpr ⟨hd, hr0⟩, eq.symm⟩
  exact bij.trans filtered

/-- The inverse is odd at the square of every odd squarefree natural number. -/
theorem inverseOddOnSquarefreeSquares (a : ℕ → ℤ) (ha : IsDirichletInv a)
    (r : ℕ) (hodd : Odd r) (hsq : Squarefree r) :
    (a (r ^ 2) : ZMod 2) = 1 := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hr0 : r ≠ 0 := by rintro rfl; simp at hodd
    by_cases hr1 : r = 1
    · subst r
      simp [ha.1]
    have hr : 1 < r := by omega
    have hsum := inverseSquareSum a ha r hr hodd
    rw [← Nat.cons_self_properDivisors hr0, Finset.sum_cons] at hsum
    have proper : (∑ d ∈ r.properDivisors, (a (d ^ 2) : ZMod 2)) =
        (r.properDivisors.card : ZMod 2) := by
      calc
        _ = ∑ _d ∈ r.properDivisors, (1 : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro d hd
          obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
          exact ih d hlt (hodd.of_dvd_nat hdvd) (hsq.squarefree_of_dvd hdvd)
        _ = _ := by simp
    rw [proper] at hsum
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hr1
    have hpMem := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hr0⟩
    have hfac : r.factorization p = 1 := by
      have upper := (Nat.squarefree_iff_factorization_le_one hr0).mp hsq p
      have nz : r.factorization p ≠ 0 := by
        exact Finsupp.mem_support_iff.mp hpMem
      omega
    have evenCard : 2 ∣ r.divisors.card := by
      rw [Nat.card_divisors hr0]
      exact (show 2 ∣ r.factorization p + 1 by rw [hfac]).trans
        (Finset.dvd_prod_of_mem _ hpMem)
    have hcard := congrArg Finset.card (Nat.cons_self_properDivisors hr0)
    simp only [Finset.card_cons] at hcard
    have oddCard : r.properDivisors.card % 2 = 1 := by omega
    have castCard : (r.properDivisors.card : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, oddCard]
      rfl
    rw [castCard] at hsum
    calc
      _ = -(1 : ZMod 2) := eq_neg_of_add_eq_zero_left hsum
      _ = 1 := by decide

/-- In particular, none of those inverse values is zero. -/
theorem inverseNonzeroOnSquarefreeSquares (a : ℕ → ℤ) (ha : IsDirichletInv a)
    (r : ℕ) (hodd : Odd r) (hsq : Squarefree r) : a (r ^ 2) ≠ 0 := by
  intro h
  simpa [h] using inverseOddOnSquarefreeSquares a ha r hodd hsq


private theorem existsInverse : ∃ a : ℕ → ℤ, IsDirichletInv a := by
  let f : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else a344695 n, by simp⟩
  have fone : f 1 = 1 := by simp [f, a344695, sigma, psi]
  let hf : Invertible (f 1) := fone ▸ invertibleOne
  let a := ArithmeticFunction.dirichletInverse f hf
  have eq := ArithmeticFunction.self_mul_dirichletInverse f hf
  refine ⟨a, ?_, ?_⟩
  · have h := congrArg (fun g : ArithmeticFunction ℤ => g 1) eq
    change (f * a) 1 = (1 : ArithmeticFunction ℤ) 1 at h
    rw [ArithmeticFunction.mul_apply_one, fone, one_mul] at h
    simpa using h
  · intro n hn
    have h := congrArg (fun g : ArithmeticFunction ℤ => g n) eq
    change (f * a) n = (1 : ArithmeticFunction ℤ) n at h
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => f i * a j),
      ArithmeticFunction.one_apply, if_neg (by omega : n ≠ 1)] at h
    refine (Finset.sum_congr rfl fun b hb => ?_).trans h
    have hd := (Nat.mem_divisors.mp hb).1
    have bp := Nat.pos_of_mem_divisors hb
    have qp := Nat.div_pos (Nat.le_of_dvd (by omega) hd) bp
    simp [f, qp.ne']

/-- Even powerful indices with at least three prime factors. -/
def H1 : Prop := ∀ (a : ℕ → ℤ), IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Even n →
  3 ≤ n.primeFactors.card → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

/-- Odd powerful indices outside the proved squarefree-square case. -/
def H2 : Prop := ∀ (a : ℕ → ℤ), IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Odd n →
  (¬ ∃ r : ℕ, Squarefree r ∧ n = r ^ 2) →
  3 ≤ n.primeFactors.card → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1.H2 := by
  intro evenCase oddCase n hn hcard hpow
  obtain ⟨a, ha⟩ := existsInverse
  let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
    (fun _ prev d => if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, (a344695 (d/b):ℤ)*prev b))
  change v (Nat.log 2 n) n ≠ 0
  have hv : ∀ k d, 0 < d → d < 2^(k+1) → v k d = a d := by
    intro k
    induction k with
    | zero =>
      intro d hd hbound
      have : d=1 := by norm_num at hbound; omega
      subst d; simp [v,ha.1]
    | succ k ih =>
      intro d hd hbound
      by_cases hone : d=1
      · subst d; simp [v,ha.1]
      change (if d=1 then 1 else -_) = a d
      rw [if_neg hone]
      have hconv := ha.2 d (by omega)
      rw [← Nat.cons_self_properDivisors hd.ne',Finset.sum_cons,Nat.div_self hd,show a344695 1 = 1 by simp [a344695,sigma,psi]] at hconv
      have e : ∀ b ∈ d.properDivisors, (a344695 (d/b):ℤ)*v k b = (a344695 (d/b):ℤ)*a b := by
        intro b hb
        have hbpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hb).1,hd.ne'⟩)
        obtain ⟨c,hc⟩ := (Nat.mem_properDivisors.mp hb).1
        have hlt := (Nat.mem_properDivisors.mp hb).2
        have hc2 : 2 ≤ c := by by_contra! hsmall; interval_cases c <;> simp_all
        have hle : 2*b ≤ d := by nlinarith
        rw [pow_succ 2 (k+1)] at hbound
        rw [ih b hbpos (by omega)]
      rw [Finset.sum_congr rfl e]
      push_cast at hconv; linarith
  rw [hv _ _ hn (Nat.lt_pow_succ_log_self (by decide) n)]
  by_cases ho : Odd n
  · by_cases hs : ∃ r : ℕ, Squarefree r ∧ n = r ^ 2
    · obtain ⟨r, hs, rfl⟩ := hs
      exact inverseNonzeroOnSquarefreeSquares a ha r
        (ho.of_dvd_nat (dvd_pow_self _ (by decide))) hs
    · exact oddCase a ha n hn ho hs hcard hpow
  · exact evenCase a ha n hn (Nat.not_odd_iff_even.mp ho) hcard hpow

end OMA.R_oeis_a347228_R1_H2_R2
