import OMAStatements.S_oeis_a099118

/-!
# Quantitative sparsity for Tutescu’s conjecture

Tutescu asks whether the least factorial indices of neighboring positive integers always differ.
Using the critical prime powers described by T. D. Noe (2004), we prove that a coincidence
on two coprime inputs u,v forces the common value below the product of their binary logarithms.
A finite Euler product then bounds the number of neighbor coincidences below X by
O(X^(1/2+epsilon)) for every epsilon>0. The residual hypotheses isolate distinct-prime
semiprime values from those with an extra cofactor. If n < 2^k and k ≥ 256, a common factorial index m satisfies
m · floor(log₂(k)/2)² ≤ k². For any fixed C, collisions controlled by a prime
p ≤ C on either side have count O(X^b) for every b > 0. The new count applies to all possible coincidences. For each natural A and all sufficiently
large X, the count times (⌊log₂ X⌋+1)^A is at most √(2X). The proof also gives
an explicit larger saving using a variable exponent in the finite prime Euler product.
With L = log X and l = log L, removing a compulsory prime power gives a bound of
√(2X) exp(−L log(l)/l + 50000 L/l) for all large X. This doubles the leading saving
in the exponent obtained from smoothness alone.
The full conjecture remains open.

Source: https://oeis.org/A099118 ; T. D. Noe’s arithmetic description, September 2004,
https://www.primepuzzles.net/conjectures/conj_037.htm . Catalogue statement by @bear20252026.
-/

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

theorem least_fact {n : ℕ} (hn : 0 < n) :
    n ∣ (kempner n).factorial ∧ ∀ t, n ∣ t.factorial → kempner n ≤ t := by
  classical
  unfold kempner
  rw [dif_neg hn.ne']
  change dividesFactorial n (Nat.find _) ∧ _
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem factorial_pow (p e : ℕ) (hp : 0 < p) : p^e ∣ (p*e).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem value_criterion {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    kempner n=m ↔ n ∣ m.factorial ∧ ¬ n ∣ (m-1).factorial := by
  have F:=least_fact hn
  constructor
  · rintro rfl
    exact ⟨F.1,fun h => (show ¬kempner n ≤ kempner n-1 by omega) (F.2 _ h)⟩
  · rintro ⟨a,b⟩
    have low:=F.2 m a
    by_contra! h
    exact b (F.1.trans (Nat.factorial_dvd_factorial (by omega)))

theorem critical_prime {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hit : kempner n=m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ n ∧
      ∃ e : ℕ, e = (m-1).factorial.factorization p + 1 ∧
        p^e ∣ n ∧ m ≤ p*e := by
  obtain ⟨yes,no⟩ := (value_criterion hn hm).mp hit
  rw [← Nat.factorization_le_iff_dvd hn.ne' (Nat.factorial_ne_zero _), Finsupp.le_def] at no
  push Not at no
  obtain ⟨p,above⟩ := no
  have prime : p.Prime := by
    by_contra bad
    have Z := Nat.factorization_eq_zero_of_not_prime n bad
    omega
  have upper := (Nat.factorization_le_iff_dvd hn.ne' (Nat.factorial_ne_zero _)).mpr yes p
  have step : m.factorial = m*(m-1).factorial := by
    nth_rw 1 [show m=(m-1)+1 by omega];rw [Nat.factorial_succ, Nat.sub_add_cancel hm]
  rw [step,Nat.factorization_mul hm.ne' (Nat.factorial_ne_zero _),Finsupp.add_apply] at upper
  have pm : p ∣ m := prime.dvd_iff_one_le_factorization hm.ne' |>.mpr (by omega)
  let e := (m-1).factorial.factorization p + 1
  have pe : p^e ∣ n := (prime.pow_dvd_iff_le_factorization hn.ne').mpr (by dsimp [e];omega)
  have pn : p ∣ n := prime.dvd_iff_one_le_factorization hn.ne' |>.mpr (by omega)
  refine ⟨p,prime,pm,pn,e,rfl,pe,?_⟩
  by_contra! small
  have pow_before := (factorial_pow p e prime.pos).trans (Nat.factorial_dvd_factorial (by omega : p*e ≤ m-1))
  have le := (prime.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp pow_before
  dsimp [e] at le;omega

/-- Two coprime inputs with a nonzero common Kempner value force two
distinct prime divisors of that value. Each critical exponent is at least the
other prime, and their product bounds the common value. -/
theorem coprime_collision {n v m : ℕ} (hn : 0 < n) (hv : 0 < v) (hm : 0 < m)
    (cop : n.Coprime v) (hit : kempner n=m) (next : kempner v=m) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q ∣ m ∧
      e=(m-1).factorial.factorization p+1 ∧ f=(m-1).factorial.factorization q+1 ∧
      p^e ∣ n ∧ q^f ∣ v ∧ q ≤ e ∧ p ≤ f ∧ m ≤ e*f := by
  obtain ⟨p,P,pm,pn,e,E,pe,M⟩ := critical_prime hn hm hit
  obtain ⟨q,Q,qm,qv,f,F,qf,N⟩ := critical_prime hv hm next
  have diff : p≠q := by
    rintro rfl
    have both := Nat.dvd_gcd pn qv
    rw [cop.gcd_eq_one] at both
    exact P.not_dvd_one both
  have pq := (P.coprime_iff_not_dvd.mpr (fun d => diff ((Nat.prime_dvd_prime_iff_eq P Q).mp d))).mul_dvd_of_dvd_of_dvd pm qm
  have small := Nat.le_of_dvd hm pq
  have a : q≤e := Nat.le_of_mul_le_mul_left (small.trans M) P.pos
  have b : p≤f := Nat.le_of_mul_le_mul_left ((Nat.mul_comm p q ▸ small).trans N) Q.pos
  exact ⟨p,q,e,f,P,Q,diff,pq,E,F,pe,qf,a,b,M.trans (by nlinarith)⟩

theorem common_value_bound {n v m : ℕ} (hn : 0 < n) (hv : 0 < v)
    (cop : n.Coprime v) (hit : kempner n=m) (next : kempner v=m) :
    m ≤ Nat.log 2 n * Nat.log 2 v := by
  by_cases zero : m=0
  · omega
  obtain ⟨p,q,e,f,P,Q,_,_,_,_,pe,qf,_,_,B⟩ := coprime_collision hn hv (by omega) cop hit next
  have E := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left P.two_le e).trans (Nat.le_of_dvd hn pe))
  have F := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left Q.two_le f).trans (Nat.le_of_dvd hv qf))
  exact B.trans (Nat.mul_le_mul E F)

theorem neighbor_value_bound {n m : ℕ} (hn : 0 < n) (hit : kempner n=m)
    (next : kempner (n+1)=m) : m ≤ (Nat.log 2 (n+1))^2 := by
  have B:=common_value_bound hn (Nat.succ_pos n) (by simp [Nat.coprime_self_add_right]) hit next
  have L:=Nat.log_mono_right (b:=2) (Nat.le_succ n)
  rw [pow_two];exact B.trans (Nat.mul_le_mul_right _ L)

theorem critical_smooth {n v m p : ℕ} (hn : 0 < n) (hv : 0 < v) (cop : n.Coprime v)
    (hit : kempner n=m) (next : kempner v=m) (hp : p.Prime) (d : p∣n*v) :
    p ≤ Nat.log 2 n * Nat.log 2 v := by
  apply le_trans _ (common_value_bound hn hv cop hit next)
  apply hp.dvd_factorial.mp
  rcases hp.dvd_mul.mp d with pn|pv
  · exact pn.trans (hit ▸ (least_fact hn).1)
  · exact pv.trans (next ▸ (least_fact hv).1)

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private theorem divisor_product (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 < s) :
    (∑ d ∈ m.divisors, (d:ℝ)^(-s)) =
       ∏ p ∈ m.primeFactors, ∑ j ∈ Finset.range (m.factorization p+1), ((p:ℝ)^(-s))^j := by
  let weight : ArithmeticFunction ℝ :=
    ⟨fun n => (n:ℝ)^(-s), by simp [Real.zero_rpow (neg_ne_zero.mpr hs.ne')]⟩
  have wmul : weight.IsMultiplicative := by
    constructor
    · change ((↑(1:ℕ):ℝ)^(-s))=1; simp
    · intro m n _
      change ((↑(m*n):ℝ)^(-s))=_
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)];rfl
  let g : ArithmeticFunction ℝ := weight * ζ
  have G : g.IsMultiplicative := wmul.mul isMultiplicative_zeta.natCast
  have eval (n : ℕ) : g n = ∑ d ∈ n.divisors, (d:ℝ)^(-s) := coe_mul_zeta_apply
  rw [←eval]
  calc
    g m = g (∏ p ∈ m.primeFactors, p^m.factorization p) := congrArg g (Nat.prod_primeFactors_pow_factorization hm.ne')
    _ = ∏ p ∈ m.primeFactors, g (p^m.factorization p) :=
      G.map_prod _ _ (fun p P q Q diff => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors P)
        (Nat.prime_of_mem_primeFactors Q)).mpr diff).pow _ _)
    _ = _ := by
      apply Finset.prod_congr rfl; intro p P
      rw [eval,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors P)]
      apply Finset.sum_congr rfl; intro j _
      rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity),mul_comm]
      
private theorem geom_exp (p : ℕ) (P : p.Prime) (e : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ j ∈ Finset.range e, ((p:ℝ)^(-s))^j) ≤ Real.exp ((p:ℝ)^(-s)/(1-(2:ℝ)^(-s))) := by
  let x : ℝ := (p:ℝ)^(-s)
  let b : ℝ := (2:ℝ)^(-s)
  have X : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have B : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have xb : x ≤ b := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast P.two_le) (by linarith)
  have A := hasSum_geometric_of_lt_one X (xb.trans_lt B)
  calc
    _ ≤ (1-x)⁻¹ := A.tsum_eq ▸ A.summable.sum_le_tsum _ (fun i _ => pow_nonneg X i)
    _ ≤ x/(1-b)+1 := by
      have D : 0 < 1-x := by linarith
      have E : 0 < 1-b := by linarith
      field_simp [D.ne',E.ne']
      nlinarith [mul_nonneg X (sub_nonneg.mpr xb)]
    _ ≤ _ := Real.add_one_le_exp _

/-- A finite Euler-product bound for the reciprocal-power weight of all divisors. -/
private theorem prime_factorial_envelope (m : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ d ∈ m.factorial.divisors, (d:ℝ)^(-s)) ≤
      Real.exp ((∑ p ∈ Nat.primesLE m, (p:ℝ)^(-s))/(1-(2:ℝ)^(-s))) := by
  rw [divisor_product m.factorial (Nat.factorial_pos _) s hs]
  calc
    _ ≤ ∏ p ∈ m.factorial.primeFactors, Real.exp ((p:ℝ)^(-s)/(1-(2:ℝ)^(-s))) :=
      Finset.prod_le_prod (fun i hi => Finset.sum_nonneg (fun j _ => by positivity))
        (fun p P => geom_exp p (Nat.prime_of_mem_primeFactors P) _ s hs)
    _ = Real.exp ((∑ p ∈ m.factorial.primeFactors, (p:ℝ)^(-s))/(1-(2:ℝ)^(-s))) := by
      rw [←Real.exp_sum,Finset.sum_div]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by have B := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (by linarith : -s < 0);linarith)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      have P := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primesLE.mpr ⟨P.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp),P⟩

/-- A finite Euler-product bound for the reciprocal-power weight of all divisors. -/
theorem ranked_factorial_divisors (m : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ d ∈ m.factorial.divisors, (d:ℝ)^(-s)) ≤
      Real.exp ((∑ i ∈ Finset.range m, ((i+1:ℕ):ℝ)^(-s))/(1-(2:ℝ)^(-s))) := by
  apply (prime_factorial_envelope m s hs).trans
  apply Real.exp_le_exp.mpr
  have den := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr hs)
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr den.le)
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => (i:ℝ)^(-s)) 0 m 1]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by positivity)
  intro p P
  obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp P
  exact Finset.mem_Ico.mpr ⟨prime.pos,by omega⟩

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118
open Filter


private theorem harmonic_bound (m : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (∑ i ∈ Finset.range m, ((i+1:ℕ):ℝ)^(-s)) ≤ 1+(m:ℝ)^(1-s)/(1-s) := by
  cases m with
  | zero => simp [Real.zero_rpow (by linarith : 1-s≠0)]
  | succ m =>
    have A : AntitoneOn (fun x : ℝ => x^(-s)) (Set.Icc 1 (1+(m:ℝ))) := by
      intro x hx y _ xy; exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) xy (by linarith)
    have bound:= A.sum_le_integral
    rw [integral_rpow (Or.inl (by linarith : -1 < -s))] at bound
    rw [Finset.sum_range_succ']
    have B : (∑ i ∈ Finset.range m, (((i+1+1:ℕ):ℝ))^(-s)) ≤
      ((↑m+1:ℝ)^(1-s)-1)/(1-s) := by
      convert bound using 1 <;> first | (apply Finset.sum_congr rfl;intro i _;push_cast;ring_nf) |
        (simp only [Real.one_rpow];ring_nf)
    push_cast at B ⊢
    simp only [Real.one_rpow]
    have hpos : 0 < 1-s := by linarith
    linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hpos.le,sub_div ((↑m+1:ℝ)^(1-s)) 1 (1-s)]

private theorem dyadic_member {k n : ℕ} (h : n ∈ ((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1)))) : n ∣ (k^2).factorial := by
  obtain ⟨bd,eq⟩ := Finset.mem_filter.mp h
  obtain ⟨hn,hN⟩ := Finset.mem_Ico.mp bd
  have B := neighbor_value_bound (n:=n) (m:=kempner n) (by omega) rfl eq.symm
  have L : Nat.log 2 (n+1) ≤ k := by
    simpa using Nat.log_mono_right (b:=2) (show n+1≤2^k by omega)
  exact (least_fact (by omega : 0 < n)).1.trans (Nat.factorial_dvd_factorial (B.trans (Nat.pow_le_pow_left L _)))

private theorem rankin_weight (k M : ℕ) (U : Finset ℕ)
    (bounds : ∀ n ∈ U, 0 < n ∧ n ≤ 2^k) (D : U ⊆ M.factorial.divisors)
    {s : ℝ} (hs : 0 < s) :
    (U.card : ℝ) ≤ (2:ℝ)^((k:ℝ)*s) *
      (∑ n ∈ M.factorial.divisors, (n:ℝ)^(-s)) := by
  let N : ℝ := (2:ℝ)^((k:ℝ)*s)
  have bound (n : ℕ) (h : n ∈ U) : 1 ≤ N*(n:ℝ)^(-s) := by
    obtain ⟨lo,hi⟩ := bounds n h
    have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have nle : (n:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hi
    rw [Real.rpow_neg npos.le]
    rw [←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos npos _),one_mul]
    dsimp [N]
    rw [Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow npos.le nle hs.le
  calc
    _ = ∑ _n ∈ U, (1:ℝ) := by simp
    _ ≤ ∑ n ∈ U, N*(n:ℝ)^(-s) := Finset.sum_le_sum bound
    _ = N*∑ n ∈ U, (n:ℝ)^(-s) := (Finset.mul_sum ..).symm
    _ ≤ N*∑ n ∈ M.factorial.divisors, (n:ℝ)^(-s) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg D (fun _ _ _=>by positivity)) (by dsimp [N];positivity)

private theorem rankin_primes (k M : ℕ) (U : Finset ℕ)
    (bounds : ∀ n ∈ U, 0 < n ∧ n ≤ 2^k) (D : U ⊆ M.factorial.divisors)
    {s : ℝ} (hs : 0 < s) :
    (U.card : ℝ) ≤ (2:ℝ)^((k:ℝ)*s) *
      Real.exp ((∑ p ∈ Nat.primesLE M, (p:ℝ)^(-s))/(1-(2:ℝ)^(-s))) := by
  apply (rankin_weight k M U bounds D hs).trans
  exact mul_le_mul_of_nonneg_left (prime_factorial_envelope M s hs) (by positivity)

private theorem divisor_subset_count (k M : ℕ) (U : Finset ℕ)
    (bounds : ∀ n ∈ U, 0 < n ∧ n ≤ 2^k) (D : U ⊆ M.factorial.divisors)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (U.card : ℝ) ≤ (2:ℝ)^((k:ℝ)*s) *
      Real.exp ((1+((M:ℝ))^(1-s)/(1-s))/(1-(2:ℝ)^(-s))) := by
  let N : ℝ := (2:ℝ)^((k:ℝ)*s)
  have den : 0 ≤ 1-(2:ℝ)^(-s) := sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr hs)).le
  apply (rankin_weight k M U bounds D hs).trans
  calc
    _ ≤ N * Real.exp ((∑ i ∈ Finset.range M, ((i+1:ℕ):ℝ)^(-s))/(1-(2:ℝ)^(-s))) :=
      mul_le_mul_of_nonneg_left (ranked_factorial_divisors M s hs) (by dsimp [N];positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [N];positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ den
      exact harmonic_bound M hs hs1

/-- Rankin's method, here applied to neighbor coincidences below a dyadic
endpoint. Every such input divides (k²)! when the endpoint is 2^k. -/
theorem dyadic_count (k : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ((((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1)))).card : ℝ) ≤ (2:ℝ)^((k:ℝ)*s) *
      Real.exp ((1+((↑(k^2:ℕ):ℝ))^(1-s)/(1-s))/(1-(2:ℝ)^(-s))) := by
  apply divisor_subset_count k (k^2) _ _ _ hs hs1
  · intro n h
    obtain ⟨left,right⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1
    omega
  · intro n h
    exact Nat.mem_divisors.mpr ⟨dyadic_member h,Nat.factorial_ne_zero _⟩

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118 Filter
open scoped Topology

private theorem scaled_cost {s : ℝ} (hlo : 1/2 < s) (_hhi : s < 1) :
    Tendsto (fun k : ℕ => ((1+((k:ℝ)^2)^(1-s)/(1-s))/(1-(2:ℝ)^(-s)))/(k:ℝ)) atTop (𝓝 0) := by
  let t : ℝ := 2*(1-s)
  have hsmall : t<1 := by dsimp [t];linarith
  have R := (tendsto_rpow_neg_atTop (by linarith : 0 < 1-t)).comp tendsto_natCast_atTop_atTop
  have castlim : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have U := (castlim.add (R.div_const (1-s))).div_const (1-(2:ℝ)^(-s))
  simp only [zero_div,zero_add] at U
  apply U.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  change ((↑k)⁻¹+(↑k:ℝ)^(-(1-t))/(1-s))/(1-(2:ℝ)^(-s)) = _
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have rp : ((k:ℝ)^2)^(1-s)=(k:ℝ)^t := by
    dsimp [t];rw [← Real.rpow_natCast_mul K.le 2];norm_num
  rw [rp,show -(1-t)=t-1 by ring,Real.rpow_sub_one K.ne']
  ring

/-- Along dyadic endpoints the counting exponent is at most one half,
with an arbitrarily small positive slack. -/
theorem dyadic_sparsity {b : ℝ} (hb : 1/2 < b) :
    ∀ᶠ k : ℕ in atTop, ((((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1)))).card:ℝ) ≤ (2:ℝ)^((k:ℝ)*b) := by
  let s := (1/2 + min b 1)/2
  have bound_m : (1/2:ℝ) < min b 1 := lt_min hb (by norm_num)
  have sml : 1/2<s := by dsimp [s];linarith
  have sb : s<b := by dsimp [s];linarith [min_le_left b (1:ℝ)]
  have su : s<1 := by dsimp [s];linarith [min_le_right b (1:ℝ)]
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L := (tendsto_order.mp (scaled_cost sml su)).2 ((b-s)*Real.log 2) (by positivity)
  filter_upwards [L,eventually_ge_atTop 1] with k hk hk0
  apply (dyadic_count k (s:=s) (by linarith) su).trans
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have small := (div_lt_iff₀ K).mp hk
  push_cast
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*s),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*b),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [small,show (b-s)*Real.log 2*(k:ℝ)=Real.log 2*((k:ℝ)*b)-Real.log 2*((k:ℝ)*s) by ring]

/-- Below every sufficiently large cutoff N the count is at most
(2N)^b for every real power b>1/2. -/
theorem sparse_neighbors {b : ℝ} (hb : 1/2 < b) :
    ∀ᶠ N : ℕ in atTop, ((((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1)))).card:ℝ) ≤ (2*(N:ℝ))^b := by
  obtain ⟨K,HK⟩ := eventually_atTop.mp (dyadic_sparsity hb)
  filter_upwards [eventually_ge_atTop (2^K), eventually_ge_atTop 2] with N H HN
  let j := Nat.log 2 N
  have lg : K ≤ j := Nat.le_log_of_pow_le (by decide) H
  have B := HK (j+1) (by omega)
  have lo : 2^j ≤ N := Nat.pow_log_le_self _ (by omega)
  have hi : N < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have sub : ((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))) ⊆ ((Finset.Ico 1 (2^(j+1))).filter (fun n => kempner n = kempner (n+1))) := by
    intro x h
    obtain ⟨bd,eq⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp bd).1,
      ((Finset.mem_Ico.mp bd).2.trans hi)⟩,eq⟩
  calc
    _ ≤ ((((Finset.Ico 1 (2^(j+1))).filter (fun n => kempner n = kempner (n+1)))).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
    _ ≤ _ := B
    _ ≤ _ := by
      rw [Real.rpow_natCast_mul (by norm_num)]
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      rw [pow_succ]
      have C : (2:ℝ)^j ≤ N := by exact_mod_cast lo
      linarith

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

theorem two_distinct_primes {u v m : ℕ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (cop : u.Coprime v) (a : kempner u=m) (b : kempner v=m) :
    ∃ p q h : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < h ∧ m=p*q*h ∧
      p^((m-1).factorial.factorization p+1) ∣ u ∧
      q^((m-1).factorial.factorization q+1) ∣ v ∧
      h*m ≤ Nat.log 2 u * Nat.log 2 v := by
  obtain ⟨p,q,e,f,P,Q,diff,pq,E,F,pu,qv,_,_,_⟩ := coprime_collision hu hv hm cop a b
  obtain ⟨h,M⟩ := pq
  have tight (p e : ℕ) (hp : p.Prime) (coef : e=(m-1).factorial.factorization p+1) : m≤p*e := by
    by_contra! small
    have D := (factorial_pow p e hp.pos).trans
      (Nat.factorial_dvd_factorial (by omega : p*e ≤ m-1))
    have bad := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp D
    omega
  have A := tight p e P E
  have B := tight q f Q F
  have H : 0 < h := by
    by_contra! bad
    have Z : h=0 := by omega
    rw [Z,mul_zero] at M;omega
  have L : q*h ≤ e := Nat.le_of_mul_le_mul_left (by simpa [M,mul_assoc] using A) P.pos
  have R : p*h ≤ f := Nat.le_of_mul_le_mul_left (by simpa [M,mul_left_comm,mul_comm,mul_assoc] using B) Q.pos
  have s := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left P.two_le e).trans (Nat.le_of_dvd hu pu))
  have t := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left Q.two_le f).trans (Nat.le_of_dvd hv qv))
  refine ⟨p,q,h,P,Q,diff,H,M,E ▸ pu,F ▸ qv,?_⟩
  calc
    h*m = (q*h)*(p*h) := by rw [M];ring
    _ ≤ _ := Nat.mul_le_mul (L.trans s) (R.trans t)

/-- If both inputs have all prime exponents at most two, they cannot share
a positive Kempner value. -/
theorem cubefree_exclusion {u v m : ℕ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (cop : u.Coprime v) (U : ∀ p : ℕ, p.Prime → ¬p^3∣u) (V : ∀ p : ℕ, p.Prime → ¬p^3∣v)
    (A : kempner u=m) (B : kempner v=m) : False := by
  obtain ⟨p,q,e,f,P,Q,diff,_,_,_,pu,qv,L,R,_⟩ := coprime_collision hu hv hm cop A B
  have E : e≤2 := by by_contra! bad;exact U p P ((pow_dvd_pow p (by omega : 3≤e)).trans pu)
  have F : f≤2 := by by_contra! bad;exact V q Q ((pow_dvd_pow q (by omega : 3≤f)).trans qv)
  have pp:=P.two_le
  have qq:=Q.two_le
  omega

private theorem implication {n m p q : ℕ} (N : 0 < n) (M : 0 < m)
    (P : p.Prime) (Q : q.Prime) (dv : n*(n+1)∣m.factorial)
    (U : p^((m-1).factorial.factorization p+1) ∣ n)
    (V : q^((m-1).factorial.factorization q+1) ∣ n+1) : kempner n=kempner (n+1) := by
  have force (v r : ℕ) (Vpos : 0 < v) (R : r.Prime) (D : v ∣ m.factorial)
      (E : r^((m-1).factorial.factorization r+1) ∣ v) : kempner v=m := by
    apply (value_criterion Vpos M).mpr
    refine ⟨D,?_⟩;intro bad
    have impossible := (R.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp (E.trans bad)
    omega
  exact (force _ _ N P ((dvd_mul_right _ _).trans dv) U).trans
    (force _ _ (by omega) Q ((dvd_mul_left _ _).trans dv) V).symm

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118 Filter
open scoped Topology Classical

/-- The exponential correction for a factorial of index Ck is sublinear
in k for every positive reciprocal-power weight s < 1. -/
private theorem linear_cost (C : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k : ℕ => ((1+((C*k:ℕ):ℝ)^(1-s)/(1-s))/(1-(2:ℝ)^(-s)))/(k:ℝ))
      atTop (𝓝 0) := by
  have rev : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have pw := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have T := (rev.add ((pw.const_mul ((C:ℝ)^(1-s))).div_const (1-s))).div_const (1-(2:ℝ)^(-s))
  simp only [mul_zero,zero_div,zero_add] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  change ((k:ℝ)⁻¹ + (C:ℝ)^(1-s)*(k:ℝ)^(-s)/(1-s))/(1-(2:ℝ)^(-s)) = _
  push_cast
  have pwDiv : (k:ℝ)^(1-s)/(k:ℝ) = (k:ℝ)^(-s) := by
    rw [← Real.rpow_sub_one K.ne',show (1-s)-1= -s by ring]
  rw [← pwDiv,Real.mul_rpow (by positivity : (0:ℝ) ≤ C) K.le]
  ring

/-- Below 2^k the set of positive integers with factorial index at most Ck
has cardinality at most 2^(bk), eventually for every b>0 and fixed C. -/
theorem small_index_dyadic (C : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop,
      (((Finset.Ico 1 (2^k)).filter (fun n => kempner n ≤ C*k)).card : ℝ) ≤
        (2:ℝ)^((k:ℝ)*b) := by
  let s := min b 1 / 2
  have pos : 0 < min b 1 := lt_min hb (by norm_num)
  have hs : 0 < s := by dsimp [s];linarith
  have bs : s < b := by dsimp [s];linarith [min_le_left b (1:ℝ)]
  have su : s < 1 := by dsimp [s];linarith [min_le_right b (1:ℝ)]
  have L := (tendsto_order.mp (linear_cost C hs)).2
    ((b-s)*Real.log 2) (mul_pos (sub_pos.mpr bs) (Real.log_pos (by norm_num)))
  filter_upwards [L,eventually_ge_atTop 1] with k hk hk0
  let U := (Finset.Ico 1 (2^k)).filter (fun n => kempner n ≤ C*k)
  have bounds (n : ℕ) (h : n ∈ U) : 0 < n ∧ n ≤ 2^k := by
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1
    omega
  have divides : U ⊆ (C*k).factorial.divisors := by
    intro n h
    exact Nat.mem_divisors.mpr ⟨(least_fact (bounds n h).1).1.trans
      (Nat.factorial_dvd_factorial (Finset.mem_filter.mp h).2),Nat.factorial_ne_zero _⟩
  apply (divisor_subset_count k (C*k) U bounds divides hs su).trans
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have small := (div_lt_iff₀ K).mp hk
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*s),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*b),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [small,show (b-s)*Real.log 2*(k:ℝ)=Real.log 2*((k:ℝ)*b)-Real.log 2*((k:ℝ)*s) by ring]

/-- A prime power dividing either neighbor controls a collision if its own
least factorial index already equals the common value. -/
private theorem controlled_index {n k C m p e : ℕ} (hn : 0 < n) (bound : n < 2^k)
    (P : p.Prime) (small : p ≤ C) (eq : kempner (p^e) = m)
    (dv : p^e ∣ n ∨ p^e ∣ n+1) : m ≤ C*k := by
  have lower : 2^e ≤ 2^k := by
    apply (Nat.pow_le_pow_left P.two_le e).trans
    rcases dv with l | r
    · exact (Nat.le_of_dvd hn l).trans bound.le
    · exact (Nat.le_of_dvd (Nat.succ_pos _) r).trans bound
  have exp : e ≤ k := by simpa using (Nat.le_log_of_pow_le (by decide : 1<2) lower)
  rw [← eq]
  exact ((least_fact (pow_pos P.pos _)).2 _ (factorial_pow p e P.pos)).trans (Nat.mul_le_mul small exp)

/-- For a fixed bound on the controlling prime, the count of neighbor
collisions below N is eventually smaller than (2N)^b for *every* b>0. -/
theorem bounded_prime_collisions (C : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, (((Finset.Ico 1 N).filter (fun n =>
      kempner n = kempner (n+1) ∧ ∃ p e : ℕ, p.Prime ∧ p ≤ C ∧
        kempner (p^e) = kempner n ∧ (p^e ∣ n ∨ p^e ∣ n+1))).card : ℝ) ≤ (2*(N:ℝ))^b := by
  classical
  obtain ⟨K, all⟩ := eventually_atTop.mp (small_index_dyadic C hb)
  filter_upwards [eventually_ge_atTop (2^K),eventually_ge_atTop 2] with N large pos
  let j := Nat.log 2 N
  have lo : 2^j ≤ N := Nat.pow_log_le_self _ (by omega)
  have hi : N < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have kbound : K ≤ j := Nat.le_log_of_pow_le (by decide) large
  apply le_trans _ ((all (j+1) (by omega)).trans ?_)
  · exact_mod_cast Finset.card_le_card (by
      intro n h
      obtain ⟨bd,_,p,e,P,small,eq,dv⟩ := Finset.mem_filter.mp h
      obtain ⟨left,right⟩ := Finset.mem_Ico.mp bd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨left,right.trans hi⟩,
        controlled_index (by omega) (right.trans hi) P small eq dv⟩)
  · rw [Real.rpow_natCast_mul (by norm_num)]
    apply Real.rpow_le_rpow (by positivity) _ hb.le
    rw [pow_succ]
    have L : (2:ℝ)^j ≤ N := by exact_mod_cast lo
    linarith

/-- A tunable bound for every possible collision. Small critical primes
force m ≤ 2^t k. With two large critical primes, both exponents are ≤ k/t. -/
theorem collision_scale {n k m t : ℕ} (hn : 0 < n) (bound : n < 2^k)
    (room : 2^t*t^2 ≤ k) (one : kempner n=m) (two : kempner (n+1)=m) :
    t^2*m ≤ k^2 := by
  by_cases zero : m=0
  · simp [zero]
  have forPrime {r a : ℕ} (R : r.Prime) (dv : r^a ≤ 2^k)
      (definition : a=(m-1).factorial.factorization r+1) :
      t*a ≤ k ∨ t^2*m ≤ k^2 := by
    by_cases large : 2^t ≤ r
    · left
      have E : 2^(t*a) ≤ 2^k := by
        rw [pow_mul];exact (Nat.pow_le_pow_left large a).trans dv
      simpa using (Nat.le_log_of_pow_le (by decide : 1<2) E)
    · right
      have exp : a ≤ k := by
        have E := (Nat.pow_le_pow_left R.two_le a).trans dv
        simpa using (Nat.le_log_of_pow_le (by decide : 1<2) E)
      have need : m ≤ r*a := by
        by_contra! h
        have dx := (factorial_pow r a R.pos).trans (Nat.factorial_dvd_factorial (by omega : r*a ≤ m-1))
        have impossible := (R.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp dx
        omega
      calc
        t^2*m ≤ t^2*(r*a) := Nat.mul_le_mul_left _ need
        _ = (r*t^2)*a := by ring
        _ ≤ k*k := Nat.mul_le_mul ((Nat.mul_le_mul_right _ (by omega : r≤2^t)).trans room) exp
        _ = _ := by ring
  obtain ⟨p',q',e',f',P',Q',_,_,de,df,powerP,powerQ,_,_,prod⟩ :=
    coprime_collision hn (Nat.succ_pos n) (by omega) (by simp [Nat.coprime_self_add_right]) one two
  rcases forPrime P' ((Nat.le_of_dvd hn powerP).trans bound.le) de with low | result
  · rcases forPrime Q' ((Nat.le_of_dvd (Nat.succ_pos n) powerQ).trans bound) df with small | result
    · calc
        t^2*m ≤ t^2*(e'*f') := Nat.mul_le_mul_left _ prod
        _ = (t*e')*(t*f') := by ring
        _ ≤ k*k := Nat.mul_le_mul low small
        _ = _ := by ring
    · exact result
  · exact result

/-- For n < 2^k, k ≥ 256, the common factorial index is at most
k² / floor(log₂(k)/2)². This improves the earlier k² bound by
an unbounded factor throughout the possible collision set. -/
theorem double_log_bound {n k m : ℕ} (hn : 0 < n) (bound : n < 2^k)
    (large : 256 ≤ k) (one : kempner n=m) (two : kempner (n+1)=m) :
    (Nat.log 2 k / 2)^2*m ≤ k^2 := by
  let t := Nat.log 2 k / 2
  have four : 4 ≤ t := by
    have lg := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^8 ≤ k from large)
    dsimp [t];omega
  have sq (j : ℕ) (hj : 4 ≤ j) : j^2 ≤ 2^j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 4+(i+1)=(4+i)+1 by omega,pow_succ 2 (4+i)]
      calc
        (4+i+1)^2 ≤ (4+i)^2*2 := by
          have identity : (4+i+1)^2 + (i^2+6*i+7) = (4+i)^2*2 := by ring
          exact Nat.le.intro identity
        _ ≤ _ := Nat.mul_le_mul_right 2 (ih (by omega))
  have enough : 2^t*t^2 ≤ k := calc
    2^t*t^2 ≤ 2^t*2^t := Nat.mul_le_mul_left _ (sq t four)
    _ = 2^(t+t) := (pow_add 2 t t).symm
    _ ≤ 2^Nat.log 2 k := Nat.pow_le_pow_right (by decide) (by dsimp [t];omega)
    _ ≤ k := Nat.pow_log_le_self _ (by omega)
  exact collision_scale hn bound enough one two

end OMA.KempnerNeighbors





namespace OMA.KempnerNeighbors.PrimeBands
open Finset

private theorem four_square (j : ℕ) : (4:ℝ)^j = ((2:ℝ)^j)^2 := by
  rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
  norm_num

private theorem prime_count_four (i : ℕ) (hi : 0 < i) :
    ((4^i).primeCounting : ℝ) ≤ 3*(4:ℝ)^i/i := by
  have positive : 0 < (i:ℝ) := by exact_mod_cast hi
  have H := Chebyshev.pi_le_log4_mul_div (x:=(4:ℝ)^i) (one_lt_pow₀ (by norm_num) hi.ne')
  have fl : ⌊(4:ℝ)^i⌋₊ = (4:ℕ)^i := by exact_mod_cast Nat.floor_natCast ((4:ℕ)^i)
  have rt : Real.sqrt ((4:ℝ)^i)=(2:ℝ)^i := by rw [four_square,Real.sqrt_sq (by positivity)]
  have L : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  rw [fl,rt,Real.log_pow,L] at H
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have small : (i:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast (show i < 2^i from Nat.lt_two_pow_self).le
  have one : (2:ℝ)^i ≤ (4:ℝ)^i/i := by
    apply (le_div_iff₀ positive).mpr
    rw [four_square,pow_two]
    exact mul_le_mul_of_nonneg_left small (by positivity)
  calc _ ≤ _ := H
       _ = 2*(4:ℝ)^i/i+(2:ℝ)^i := by field_simp
       _ ≤ 2*(4:ℝ)^i/i+(4:ℝ)^i/i := add_le_add (le_refl _) one
       _ = _ := by ring


private theorem step (j : ℕ) : (∑ p ∈ Nat.primesLE (4^(j+1)), (Real.sqrt p)⁻¹) ≤ (∑ p ∈ Nat.primesLE (4^(j)), (Real.sqrt p)⁻¹) + 12*(2:ℝ)^j/(j+1) := by
  let a := Nat.primesLE (4^j)
  let b := Nat.primesLE (4^(j+1))
  have incl : a ⊆ b := Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have each (p : ℕ) (hp : p ∈ b \ a) : (Real.sqrt p)⁻¹ ≤ ((2:ℝ)^j)⁻¹ := by
    obtain ⟨inside,outside⟩ := Finset.mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primesLE inside
    have gt : 4^j < p := by
      by_contra! h
      exact outside (Nat.mem_primesLE.mpr ⟨h,prime⟩)
    apply inv_anti₀ (by positivity)
    have le := Real.sqrt_le_sqrt (show (4:ℝ)^j ≤ p by exact_mod_cast gt.le)
    rwa [four_square,Real.sqrt_sq (by positivity)] at le
  have count : ((b \ a).card : ℝ) ≤ (4^(j+1):ℕ).primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : b \ a ⊆ b)
  have sum : (∑ p ∈ b \ a, (Real.sqrt p)⁻¹) ≤ 12*(2:ℝ)^j/(j+1) := calc
    _ ≤ ∑ _p ∈ b \ a, ((2:ℝ)^j)⁻¹ := Finset.sum_le_sum each
    _ = ((b \ a).card:ℝ) * ((2:ℝ)^j)⁻¹ := by simp
    _ ≤ (3*(4:ℝ)^(j+1)/(j+1))*((2:ℝ)^j)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact count.trans (by simpa using prime_count_four (j+1) (by omega))
    _ = _ := by rw [pow_succ 4, four_square];field_simp;ring
  have eq := Finset.sum_sdiff incl (f:=fun p : ℕ => (Real.sqrt p)⁻¹)
  change (∑ p∈b, (Real.sqrt p)⁻¹) ≤ (∑ p∈a, (Real.sqrt p)⁻¹)+_
  linarith

/-- Explicit prime half-weight on dyadic square endpoints. -/
theorem half_weight (j : ℕ) :
    (∑ p ∈ Nat.primesLE (4^j), (Real.sqrt p)⁻¹) ≤ 48*(2:ℝ)^j/(j+1) := by
  induction j with
  | zero => norm_num [Nat.primesLE_one]
  | succ j ih =>
    by_cases z : j=0
    · subst j
      apply (step 0).trans
      norm_num [Nat.primesLE_one]
    have H := (step j).trans (add_le_add ih (le_refl _))
    apply H.trans
    push_cast
    rw [pow_succ]
    have J : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1≤j by omega)
    have powpos : 0 < (2:ℝ)^j := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left J powpos.le]

end OMA.KempnerNeighbors.PrimeBands
namespace OMA.KempnerNeighbors.PrimeBands

/-- A power of four just above the largest possible common index. If
u is half the binary length of the cutoff exponent k, the square root
of this endpoint is at most 2k/u and its exponent is comparable to u. -/
theorem covering_grid {k : ℕ} (large : 256 ≤ k) :
    let u := Nat.log 2 k / 2
    ∃ j : ℕ, u ≤ j ∧ j ≤ 2*u+2 ∧ k ≤ u*2^j ∧ u*2^j ≤ 2*k := by
  let u := Nat.log 2 k / 2
  have four : 4 ≤ u := by
    have := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^8≤k from large)
    dsimp [u];omega
  have lower : 2^(2*u) ≤ k := (Nat.pow_le_pow_right (by decide : 0<2)
    (by dsimp [u];omega : 2*u≤Nat.log 2 k)).trans (Nat.pow_log_le_self _ (by omega))
  have upper : k ≤ 2^(2*u+2) := (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [u];omega))
  have existsJ : ∃ j : ℕ, k ≤ u*2^j := ⟨2*u+2,upper.trans (Nat.le_mul_of_pos_left _ (by omega))⟩
  let j := Nat.find existsJ
  have bound : k ≤ u*2^j := Nat.find_spec existsJ
  have maxJ : j ≤ 2*u+2 := Nat.find_min' existsJ (upper.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have minJ : u ≤ j := by
    by_contra! below
    have r := Nat.pow_lt_pow_right (by decide : 1<2) below
    have impossible : u*2^j < 2^(2*u) := calc
      u*2^j ≤ 2^u*2^j := Nat.mul_le_mul_right _ (show u < 2^u from Nat.lt_two_pow_self).le
      _ < 2^u*2^u := Nat.mul_lt_mul_of_pos_left r (by positivity)
      _ = _ := by rw [←pow_add, two_mul]
    omega
  have last : u*2^j ≤ 2*k := by
    have smaller : j-1 < j := by omega
    have prev := Nat.find_min existsJ smaller
    change ¬k≤u*2^(j-1) at prev
    rw [show j=(j-1)+1 by omega,pow_succ 2 (j-1),←mul_assoc]
    omega
  exact ⟨j,minJ,maxJ,bound,last⟩

end OMA.KempnerNeighbors.PrimeBands
namespace OMA.KempnerNeighbors.PrimeBands
open Finset

/-- Lower the Rankin exponent by 1/u. Over the relevant prime range this
changes the half-power weight by at most a fixed factor. -/
theorem tilted_weight {j u : ℕ} (hu : 2 ≤ u) (hj : j ≤ 2*u+2) :
    (∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-(1/2-1/(u:ℝ)))) ≤ 3072*(2:ℝ)^j/(j+1) := by
  have U : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have ratio : (j:ℝ)/(u:ℝ) ≤ 3 := by
    apply (div_le_iff₀ U).mpr
    exact_mod_cast (show j≤3*u by omega)
  have bound (p : ℕ) (mem : p ∈ Nat.primesLE (4^j)) :
      (p:ℝ)^(-(1/2-1/(u:ℝ))) ≤ 64*(Real.sqrt p)⁻¹ := by
    have P : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE mem).pos
    have top := Nat.le_of_mem_primesLE mem
    have pw : (p:ℝ)^(1/(u:ℝ)) ≤ 64 := calc
      _ ≤ ((4:ℝ)^j)^(1/(u:ℝ)) := Real.rpow_le_rpow P.le (by exact_mod_cast top) (by positivity)
      _ = (4:ℝ)^((j:ℝ)/(u:ℝ)) := by rw [←Real.rpow_natCast_mul (by norm_num)];congr 1;ring
      _ ≤ (4:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ratio
      _ = _ := by norm_num
    rw [show -(1/2-1/(u:ℝ))=1/(u:ℝ)+ -(1/2:ℝ) by ring,Real.rpow_add P,
        Real.rpow_neg P.le,← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right pw (by positivity)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE (4^j), 64*(Real.sqrt p)⁻¹ := Finset.sum_le_sum bound
    _ = 64*(∑ p ∈ Nat.primesLE (4^j), (Real.sqrt p)⁻¹) := (Finset.mul_sum ..).symm
    _ ≤ 64*(48*(2:ℝ)^j/(j+1)) := mul_le_mul_of_nonneg_left (half_weight j) (by norm_num)
    _ = _ := by ring
/-- At the band cutoff the variable tilt costs at most u for every prime.
This choice permits a tilt of order log(u)/u. -/
theorem logarithmic_weight {j u h : ℕ} (hj : j ≤ 2*u+2) (hh : 2^h ≤ u) :
    let δ := (h:ℝ)/(4*((u:ℝ)+1))
    (∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-(1/2-δ))) ≤ (u:ℝ)*(48*(2:ℝ)^j/(j+1)) := by
  let δ := (h:ℝ)/(4*((u:ℝ)+1))
  have dp : 0 ≤ δ := by dsimp [δ];positivity
  have ex : (2*(j:ℝ))*δ ≤ h := by
    dsimp [δ];rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have r : (2*(j:ℝ)) ≤ 4*((u:ℝ)+1) := by exact_mod_cast (show 2*j ≤ 4*(u+1) by omega)
    nlinarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) h)]
  have bound (p : ℕ) (mem : p ∈ Nat.primesLE (4^j)) : (p:ℝ)^(-(1/2-δ)) ≤ u*(Real.sqrt p)⁻¹ := by
    have P : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE mem).pos
    have top := Nat.le_of_mem_primesLE mem
    have pw : (p:ℝ)^δ ≤ u := calc
      _ ≤ ((2:ℝ)^(2*j))^δ := Real.rpow_le_rpow P.le (by
        exact_mod_cast (show p ≤ 2^(2*j) by rw [pow_mul];exact top)) dp
      _ = (2:ℝ)^((2*(j:ℝ))*δ) := by rw [← Real.rpow_natCast_mul (by norm_num)];push_cast;rfl
      _ ≤ (2:ℝ)^(h:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ex
      _ ≤ _ := by rw [Real.rpow_natCast];exact_mod_cast hh
    rw [show -(1/2-δ)=δ+ -(1/2:ℝ) by ring,Real.rpow_add P,Real.rpow_neg P.le,←Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right pw (by positivity)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE (4^j), u*(Real.sqrt p)⁻¹ := Finset.sum_le_sum bound
    _ = (u:ℝ)*(∑ p ∈ Nat.primesLE (4^j), (Real.sqrt p)⁻¹) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (half_weight j) (by positivity)

end OMA.KempnerNeighbors.PrimeBands
namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

private theorem collisions_band_rankin {k j : ℕ} (large : 256 ≤ k)
    (kj : k ≤ (Nat.log 2 k / 2)*2^j) {s : ℝ} (hs : 0 < s) :
    (((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))).card : ℝ) ≤
      (2:ℝ)^((k:ℝ)*s) * Real.exp ((∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-s))/(1-(2:ℝ)^(-s))) := by
  let u := Nat.log 2 k / 2
  let U := (Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))
  have four : 4 ≤ u := by
    have := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^8 ≤ k from large)
    dsimp [u];omega
  have bounds (n : ℕ) (h : n∈U) : 0 < n ∧ n ≤ 2^k := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1
    omega
  have dvd : U ⊆ (4^j).factorial.divisors := by
    intro n h
    obtain ⟨bd,hit⟩ := Finset.mem_filter.mp h
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp bd
    have m := double_log_bound (by omega : 0<n) hi large rfl hit.symm
    change u^2*kempner n ≤ k^2 at m
    have high : k^2 ≤ u^2*4^j := calc
      _ ≤ (u*2^j)^2 := Nat.pow_le_pow_left kj _
      _ = _ := by rw [mul_pow,←pow_mul, Nat.mul_comm j 2,pow_mul];norm_num
    have cap := Nat.le_of_mul_le_mul_left (m.trans high) (by positivity : 0<u^2)
    exact Nat.mem_divisors.mpr ⟨(least_fact (by omega : 0<n)).1.trans (Nat.factorial_dvd_factorial cap),
      Nat.factorial_ne_zero _⟩
  exact rankin_primes k (4^j) U bounds dvd hs

/-- A strict saving over the square root at all sufficiently large dyadic
endpoints. The last premise is a fixed lower cutoff on floor(log₂(k)/2). -/
theorem dyadic_square_root_saving (k : ℕ) (large : 256 ≤ k)
    (enough : (12288:ℝ) ≤ (1-(2:ℝ)^(-(1/4:ℝ)))*Real.log 2*((Nat.log 2 k / 2 : ℕ):ℝ)) :
    (((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))).card : ℝ) ≤
      (2:ℝ)^((k:ℝ)/2-(k:ℝ)/(2*((Nat.log 2 k / 2 : ℕ):ℝ))) := by
  let u := Nat.log 2 k / 2
  let U := (Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))
  let s := 1/2-1/(u:ℝ)
  let d := 1-(2:ℝ)^(-(1/4:ℝ))
  have four : 4 ≤ u := by
    have := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^8 ≤ k from large)
    dsimp [u];omega
  have ur : 4 ≤ (u:ℝ) := by exact_mod_cast four
  have up : 0 < (u:ℝ) := by linarith
  have quarter : (1/4:ℝ) ≤ s := by dsimp [s];rw [le_sub_comm,div_le_iff₀ up];linarith
  have dp : 0 < d := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have den : d ≤ 1-(2:ℝ)^(-s) := by
    dsimp [d]
    exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg quarter)) 1
  obtain ⟨j,uj,ju,kj,jk⟩ := PrimeBands.covering_grid large
  change u ≤ j at uj
  change j ≤ 2*u+2 at ju
  change k ≤ u*2^j at kj
  change u*2^j ≤ 2*k at jk
  apply (collisions_band_rankin large kj (s := s) (by linarith)).trans
  have small := PrimeBands.tilted_weight (j:=j) (u:=u) (by omega) ju
  change (∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-s)) ≤ _ at small
  have jr : (u:ℝ) ≤ j+1 := by exact_mod_cast (show u≤j+1 by omega)
  have powR : (u:ℝ)*2^j ≤ 2*k := by exact_mod_cast jk
  have cost : (∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-s))/(1-(2:ℝ)^(-s)) ≤
      Real.log 2*(k:ℝ)/(2*(u:ℝ)) := by
    apply le_trans (div_le_div_of_nonneg_right small (dp.le.trans den))
    apply (div_le_iff₀ (dp.trans_le den)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left den (by positivity))
    apply le_trans (div_le_div_of_nonneg_left (by positivity) up jr)
    change (12288:ℝ) ≤ d*Real.log 2*(u:ℝ) at enough
    have scaled := mul_le_mul_of_nonneg_right enough (show 0 ≤ (k:ℝ) by positivity)
    have power := mul_le_mul_of_nonneg_left powR (by norm_num : (0:ℝ)≤6144)
    field_simp
    apply le_of_mul_le_mul_left (a := (u:ℝ)) _ up
    nlinarith only [scaled,power]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*s),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)/2-(k:ℝ)/(2*(u:ℝ))),←Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (add_le_add (le_refl _) cost).trans
  dsimp [s]
  apply le_of_eq
  ring

/-- An explicit dyadic bound with a third logarithm in the saving. The
Euler product costs at most 3072 k/u in the binary exponent. -/
theorem logarithmic_tilt_dyadic {k : ℕ} (large : 256 ≤ k) :
    let u := Nat.log 2 k / 2
    let h := Nat.log 2 u
    (((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))).card : ℝ) ≤
      (2:ℝ)^((k:ℝ)/2-(k:ℝ)*h/(4*((u:ℝ)+1))+3072*(k:ℝ)/u) := by
  let u := Nat.log 2 k / 2
  let h := Nat.log 2 u
  let δ := (h:ℝ)/(4*((u:ℝ)+1))
  let s := 1/2-δ
  have uh : 4 ≤ u := by
    have := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^8 ≤ k from large)
    dsimp [u];omega
  have up : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have hup : 2^h ≤ u := Nat.pow_log_le_self _ (by omega)
  have hu : h ≤ u := (Nat.lt_two_pow_self (n := h)).le.trans hup
  have quarter : (1/4:ℝ) ≤ s := by
    dsimp [s,δ];rw [le_sub_comm,div_le_iff₀ (by positivity)]
    have : (h:ℝ) ≤ u := by exact_mod_cast hu
    linarith
  obtain ⟨j,uj,ju,kj,jk⟩ := PrimeBands.covering_grid large
  change u ≤ j at uj
  change j ≤ 2*u+2 at ju
  change k ≤ u*2^j at kj
  change u*2^j ≤ 2*k at jk
  have base := collisions_band_rankin large kj (s := s) (by linarith)
  have small := PrimeBands.logarithmic_weight ju hup
  change (∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-s)) ≤ _ at small
  have sum_le : (∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-s)) ≤ 96*(k:ℝ)/u := by
    have root : (u:ℝ)*2^j ≤ 2*k := by exact_mod_cast jk
    have jr : (u:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast (show u≤j+1 by omega)
    apply small.trans
    rw [← mul_div_assoc]
    apply (div_le_div_of_nonneg_left (by positivity) up jr).trans
    apply (div_le_div_iff_of_pos_right up).mpr
    linarith only [show (u:ℝ)*(48*2^j)=48*((u:ℝ)*2^j) by ring,root]
  have pw : ((2:ℝ)^(-(1/4:ℝ)))^4 = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have d : (1/16:ℝ) ≤ 1-(2:ℝ)^(-s) := by
    have hpow : (2:ℝ)^(-(1/4:ℝ)) ≤ 15/16 := by
      by_contra! bad
      have hi := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ)≤15/16) (by decide : (4:ℕ)≠0)
      rw [pw] at hi
      norm_num at hi
    have hs := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg quarter)
    linarith
  have cost : (∑ p ∈ Nat.primesLE (4^j), (p:ℝ)^(-s))/(1-(2:ℝ)^(-s)) ≤ Real.log 2*(3072*(k:ℝ)/u) := by
    apply (div_le_div_of_nonneg_right sum_le (by linarith)).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<1/16) d).trans
    have l : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc
      _ = (1/2:ℝ)*(3072*(k:ℝ)/u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
  apply base.trans
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*s),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)/2-(k:ℝ)*h/(4*((u:ℝ)+1))+3072*(k:ℝ)/u),
      ←Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (add_le_add (le_refl _) cost).trans_eq
  dsimp [s,δ];ring

open Filter

/-- The numerical threshold on the dyadic estimate is satisfied eventually. -/
theorem eventual_dyadic_square_root_saving :
    ∀ᶠ k : ℕ in atTop,
      (((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))).card : ℝ) ≤
        (2:ℝ)^((k:ℝ)/2-(k:ℝ)/(2*((Nat.log 2 k / 2 : ℕ):ℝ))) := by
  let c := (1-(2:ℝ)^(-(1/4:ℝ)))*Real.log 2
  have pos : 0 < c := mul_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by norm_num))) (Real.log_pos (by norm_num))
  obtain ⟨T, hT⟩ := exists_nat_ge (12288/c)
  filter_upwards [eventually_ge_atTop 256, eventually_ge_atTop (2^(2*T))] with k hk h
  apply dyadic_square_root_saving k hk
  have L := Nat.le_log_of_pow_le (by decide : 1<2) h
  have A : (T:ℝ) ≤ ((Nat.log 2 k / 2 : ℕ):ℝ) := by exact_mod_cast (show T ≤ Nat.log 2 k / 2 by omega)
  change 12288 ≤ c*((Nat.log 2 k / 2 : ℕ):ℝ)
  rw [mul_comm c]
  exact (div_le_iff₀ pos).mp (hT.trans A)

/-- All cutoffs, with the square-root normalization and the saving separated. -/
theorem square_root_saving :
    ∀ᶠ N : ℕ in atTop,
      let k := Nat.log 2 N + 1
      let u := Nat.log 2 k / 2
      (((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))).card : ℝ) *
        (2:ℝ)^((k:ℝ)/(2*(u:ℝ))) ≤ Real.sqrt (2*(N:ℝ)) := by
  obtain ⟨K, HK⟩ := eventually_atTop.mp eventual_dyadic_square_root_saving
  filter_upwards [eventually_ge_atTop (2^K), eventually_ge_atTop 2] with N H HN
  let j := Nat.log 2 N
  let k := j+1
  let u := Nat.log 2 k / 2
  have lg : K ≤ j := Nat.le_log_of_pow_le (by decide) H
  have B := HK k (by dsimp [k];omega)
  have lo : 2^j ≤ N := Nat.pow_log_le_self _ (by omega)
  have hi : N < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have sub : ((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))) ⊆
      ((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))) := by
    intro x hx
    obtain ⟨bd,eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp bd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pos,lt.trans hi⟩,eq⟩
  have power : (2:ℝ)^k ≤ 2*(N:ℝ) := by
    dsimp [k];rw [pow_succ]
    have C : (2:ℝ)^j ≤ N := by exact_mod_cast lo
    linarith
  have card := (show (((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))).card:ℝ) ≤ _
    from Nat.cast_le.mpr (Finset.card_le_card sub)).trans B
  apply (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ (2:ℝ)^((k:ℝ)/(2*(u:ℝ))))).trans
  change (2:ℝ)^((k:ℝ)/2-(k:ℝ)/(2*(u:ℝ))) * (2:ℝ)^((k:ℝ)/(2*(u:ℝ))) ≤ _
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), sub_add_cancel,
      show (k:ℝ)/2=(k:ℝ)*(1/2) by ring, Real.rpow_natCast_mul (by norm_num), ←Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt power

end OMA.KempnerNeighbors
namespace OMA.KempnerNeighbors
open Filter OMA.S_oeis_a099118

private theorem cube_le_four_pow (u : ℕ) (hu : 3 ≤ u) : u^3 ≤ 4^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 4]
    have B : 2*(i+1) ≤ 3*i := by omega
    have C := Nat.pow_le_pow_left B 3
    rw [mul_pow,mul_pow] at C
    norm_num only [Nat.reducePow] at C
    change (i+1)^3 ≤ 4^i*4
    omega

/-- Every fixed power of the binary length can be saved over the square root
when counting hypothetical counterexamples below an arbitrary large cutoff. -/
theorem arbitrary_log_power_saving (A : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))).card:ℝ) *
        ((Nat.log 2 N + 1 : ℕ):ℝ)^A ≤ Real.sqrt (2*(N:ℝ)) := by
  let T := max 4 (8*A)
  filter_upwards [square_root_saving, eventually_ge_atTop (2^(2^(2*T)))] with N S big
  let k := Nat.log 2 N + 1
  let u := Nat.log 2 k / 2
  have lg := Nat.le_log_of_pow_le (by decide : 1<2) big
  have kk : 2^(2*T) ≤ k := by dsimp [k];omega
  have lgk := Nat.le_log_of_pow_le (by decide : 1<2) kk
  have UT : T ≤ u := by dsimp [u];omega
  have U : 4 ≤ u := (le_max_left ..).trans UT
  have BigA : 8*A ≤ u := (le_max_right ..).trans UT
  have lo : 4^u ≤ k := by
    rw [show 4=2^2 by decide,←pow_mul]
    apply (Nat.pow_le_pow_right (by decide : 0<2) (show 2*u ≤ Nat.log 2 k by dsimp [u];omega)).trans
    exact Nat.pow_log_le_self _ (by dsimp [k];omega)
  have ku : u^3 ≤ k := (cube_le_four_pow u (by omega)).trans lo
  have upper : k ≤ 2^(2*u+2) := (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [u];omega))
  have budget : (2*u+2)*A*(2*u) ≤ k := calc
    _ ≤ (4*u)*A*(2*u) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = (8*A)*u^2 := by ring
    _ ≤ u*u^2 := Nat.mul_le_mul_right _ BigA
    _ = u^3 := by ring
    _ ≤ k := ku
  have positive : (0:ℝ) < 2*(u:ℝ) := by exact_mod_cast (show 0<2*u by omega)
  have afford : (((2*u+2)*A : ℕ):ℝ) ≤ (k:ℝ)/(2*(u:ℝ)) := by
    apply (le_div_iff₀ positive).mpr
    exact_mod_cast budget
  have power : (k:ℝ)^A ≤ (2:ℝ)^((k:ℝ)/(2*(u:ℝ))) := calc
    _ ≤ ((2:ℝ)^(2*u+2))^A := pow_le_pow_left₀ (by positivity) (by exact_mod_cast upper) _
    _ = (2:ℝ)^(((2*u+2)*A : ℕ):ℝ) := by rw [Real.rpow_natCast, pow_mul]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) afford
  apply le_trans _ S
  exact mul_le_mul_of_nonneg_left power (by positivity)
private theorem cutoff_transfer (N : ℕ) (e : ℝ)
    (B : let k := Nat.log 2 N+1
         (((Finset.Ico 1 (2^k)).filter (fun n => kempner n=kempner (n+1))).card:ℝ) ≤ (2:ℝ)^((k:ℝ)/2-e)) :
    (((Finset.Ico 1 N).filter (fun n => kempner n=kempner (n+1))).card:ℝ)*(2:ℝ)^e ≤ Real.sqrt (2*(N:ℝ)) := by
  by_cases zero : N=0
  · subst N;simp
  let j := Nat.log 2 N
  let k := j+1
  have hi : N < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have lo : 2^j ≤ N := Nat.pow_log_le_self _ (by omega)
  have sub : ((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))) ⊆
      ((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1))) := by
    intro x hx
    obtain ⟨bd,eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp bd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pos,lt.trans hi⟩,eq⟩
  have power : (2:ℝ)^k ≤ 2*(N:ℝ) := by
    dsimp [k];rw [pow_succ];have C : (2:ℝ)^j ≤ N := by exact_mod_cast lo
    linarith
  have card := (show (((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))).card:ℝ) ≤ _
    from Nat.cast_le.mpr (Finset.card_le_card sub)).trans B
  apply (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ (2:ℝ)^e)).trans
  change (2:ℝ)^((k:ℝ)/2-e) * (2:ℝ)^e ≤ _
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),sub_add_cancel,show (k:ℝ)/2=(k:ℝ)*(1/2) by ring,
      Real.rpow_natCast_mul (by norm_num),←Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt power

/-- The finite saving applies to arbitrary cutoffs between consecutive powers of two. -/
theorem logarithmic_tilt_count (N : ℕ) (large : 256 ≤ Nat.log 2 N+1) :
    let k := Nat.log 2 N+1
    let u := Nat.log 2 k/2
    let h := Nat.log 2 u
    (((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))).card : ℝ) *
      (2:ℝ)^((k:ℝ)*h/(4*((u:ℝ)+1))-3072*(k:ℝ)/u) ≤ Real.sqrt (2*(N:ℝ)) := by
  apply cutoff_transfer
  let k := Nat.log 2 N+1
  let u := Nat.log 2 k/2
  let h := Nat.log 2 u
  apply (logarithmic_tilt_dyadic large).trans_eq
  congr 1;ring

private theorem binary_log_bounds {n : ℕ} (hn : 0 < n) :
    Real.log 2*(Nat.log 2 n : ℝ) ≤ Real.log n ∧ Real.log n ≤ Real.log 2*((Nat.log 2 n : ℝ)+1) := by
  have lo : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hi : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have L := Real.log_le_log (by positivity) lo
  have H := Real.log_le_log (by exact_mod_cast hn : 0 < (n:ℝ)) hi
  rw [Real.log_pow] at L H
  push_cast at H
  constructor <;> linarith

private theorem log_fraction_loss {L l H : ℝ} (pos : 0 ≤ L) (lp : 0 < l) (htop : H ≤ l) :
    L*H/(2*l)-4*L/l ≤ L*(H-3)/(2*(l+4)) := by
  have frac : H/(2*l)-4/l ≤ (H-3)/(2*(l+4)) := by
    field_simp;nlinarith
  calc
    _ = L*(H/(2*l)-4/l) := by ring
    _ ≤ L*((H-3)/(2*(l+4))) := mul_le_mul_of_nonneg_left frac pos
    _ = _ := by ring

private theorem natural_saving_comparison : ∀ᶠ N : ℕ in atTop,
    let L := Real.log N
    let l := Real.log L
    let k := Nat.log 2 N+1
    let u := Nat.log 2 k/2
    let h := Nat.log 2 u
    L*Real.log l/(2*l)-25000*L/l ≤ Real.log 2*((k:ℝ)*h/(4*((u:ℝ)+1))-3072*(k:ℝ)/u) := by
  have inf : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2^256),inf.eventually_ge_atTop 16] with N big high
  let L := Real.log N
  let l := Real.log L
  let H := Real.log l
  let b := Real.log 2
  let k := Nat.log 2 N+1
  let u := Nat.log 2 k/2
  let h := Nat.log 2 u
  change (16:ℝ) ≤ l at high
  have lp : 0 < l := by linarith
  have LN : 1 ≤ L := ((Real.log_pos_iff (Real.log_natCast_nonneg N)).mp lp).le
  have bmin : (1/2:ℝ) ≤ b := by dsimp [b];linarith [Real.log_two_gt_d9]
  have bmax : b ≤ 1 := by dsimp [b];linarith [Real.log_two_lt_d9]
  have bp : 0 < b := by linarith
  have kn : 256 ≤ k := by dsimp [k];have := Nat.le_log_of_pow_le (by decide : 1<2) big;omega
  have un : 4 ≤ u := by dsimp [u];have := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^8≤k from kn);omega
  have up : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  obtain ⟨a₁,a₂⟩ := binary_log_bounds (n := N) (by omega)
  have kcast : (k:ℝ)=(Nat.log 2 N:ℝ)+1 := by dsimp [k];push_cast;rfl
  change b*(Nat.log 2 N:ℝ) ≤ L at a₁
  have lower : L ≤ b*k := by rw [kcast];exact a₂
  have upper : b*k ≤ 2*L := by rw [kcast,mul_add];linarith
  have lm : L ≤ k := lower.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right bmax kp.le)
  have km : (k:ℝ) ≤ 4*L := by linarith only [upper,mul_le_mul_of_nonneg_right bmin kp.le]
  have lklo : l ≤ Real.log k := Real.log_le_log (by linarith) lm
  have lkhi : Real.log k ≤ l+2 := by
    have le := Real.log_le_log kp km
    rw [Real.log_mul (by norm_num) (by linarith : L≠0),show (4:ℝ)=2^2 by norm_num,Real.log_pow] at le
    change Real.log k ≤ _ at le
    change Real.log k ≤ ((2:ℕ):ℝ)*b+l at le
    norm_num only [Nat.cast_ofNat] at le
    linarith only [le,bmax]
  obtain ⟨b₁,b₂⟩ := binary_log_bounds (n := k) (by omega)
  have d₁ : (2:ℝ)*u ≤ (Nat.log 2 k:ℝ) := by exact_mod_cast (show 2*u ≤ Nat.log 2 k by dsimp [u];omega)
  have d₂ : (Nat.log 2 k:ℝ)+1 ≤ 2*((u:ℝ)+1) := by
    exact_mod_cast (show Nat.log 2 k+1 ≤ 2*(u+1) by dsimp [u];omega)
  have ul : l/4 ≤ (u:ℝ) := by
    have v := b₂.trans (mul_le_mul_of_nonneg_left d₂ bp.le)
    have v' := mul_le_mul_of_nonneg_right bmax (show 0 ≤ 2*((u:ℝ)+1) by positivity)
    change Real.log k ≤ b*(2*((u:ℝ)+1)) at v
    linarith
  have uu : 2*b*((u:ℝ)+1) ≤ l+4 := by
    have v := (mul_le_mul_of_nonneg_left d₁ bp.le).trans b₁
    linarith
  have hlow : H-3 ≤ b*h := by
    have ll : l ≤ 4*(u:ℝ) := by linarith
    have le := Real.log_le_log lp ll
    rw [Real.log_mul (by norm_num) up.ne',show (4:ℝ)=2^2 by norm_num,Real.log_pow] at le
    have v := (binary_log_bounds (n := u) (by omega)).2
    change Real.log u ≤ b*((h:ℝ)+1) at v
    change H ≤ _ at le
    rw [mul_add] at v
    norm_num at le
    change H ≤ 2*b + Real.log u at le
    linarith
  have htop : H ≤ l := (Real.log_le_sub_one_of_pos lp).trans (by linarith)
  have loss : L*H/(2*l)-4*L/l ≤ L*(H-3)/(2*(l+4)) := by
    exact log_fraction_loss (by linarith) lp htop
  have save : L*(H-3)/(2*(l+4)) ≤ b*((k:ℝ)*h/(4*((u:ℝ)+1))) := by
    have prod : L*(H-3) ≤ (b*k)*(b*h) :=
      (mul_le_mul_of_nonneg_left hlow (by linarith)).trans (mul_le_mul_of_nonneg_right lower (by positivity))
    calc
      _ ≤ (b*k)*(b*h)/(2*(l+4)) := div_le_div_of_nonneg_right prod (by positivity)
      _ ≤ (b*k)*(b*h)/(2*(2*b*((u:ℝ)+1))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp;ring
  have cost : b*(3072*(k:ℝ)/u) ≤ 24576*L/l := calc
    _ = 3072*(b*k)/u := by ring
    _ ≤ 3072*(2*L)/u := div_le_div_of_nonneg_right (by linarith) up.le
    _ ≤ 3072*(2*L)/(l/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) ul
    _ = _ := by ring
  have cmp : L*H/(2*l)-25000*L/l ≤ b*((k:ℝ)*h/(4*((u:ℝ)+1))-3072*(k:ℝ)/u) := by
    rw [mul_sub]
    nlinarith only [loss.trans save,cost,show 0 ≤ L/l by positivity,
      show 25000*L/l=25000*(L/l) by ring,show 24576*L/l=24576*(L/l) by ring,show 4*L/l=4*(L/l) by ring]
  exact cmp

/-- With L=log N and l=log L, the saving in the natural-log exponent is at
least L log(l)/(2l) − 25000 L/l for all sufficiently large cutoffs. -/
theorem iterated_log_count :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log N
      let l := Real.log L
      (((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))).card : ℝ) *
        Real.exp (L*Real.log l/(2*l)-25000*L/l) ≤ Real.sqrt (2*(N:ℝ)) := by
  filter_upwards [natural_saving_comparison,eventually_ge_atTop (2^256)] with N cmp big
  have kn : 256 ≤ Nat.log 2 N+1 := by have := Nat.le_log_of_pow_le (by decide : 1<2) big;omega
  apply le_trans _ (logarithmic_tilt_count N kn)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  exact Real.exp_le_exp.mpr cmp

/-- If 2 ≤ p ≤ sqrt m and p e ≥ m, its critical power is at least
(sqrt m)^(sqrt m). For p=2, use log 2/2 = log 4/4. -/
private theorem critical_power_size {m p e : ℕ} (large : 16 ≤ m)
    (two : 2 ≤ p) (small : p*p ≤ m) (need : m ≤ p*e) :
    Real.sqrt m * Real.log (Real.sqrt m) ≤ (e:ℝ)*Real.log p := by
  let x := Real.sqrt m
  have xx : x^2=(m:ℝ) := Real.sq_sqrt (by positivity)
  have big : 4 ≤ x := by
    have A : (16:ℝ) ≤ m := by exact_mod_cast large
    have B : 0 ≤ x := Real.sqrt_nonneg _
    nlinarith
  have pp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have xp : 0 < x := by linarith
  have psm : (p:ℝ) ≤ x := by
    have a : (p:ℝ)*p ≤ m := by exact_mod_cast small
    nlinarith
  have ratio : Real.log x/x ≤ Real.log p/p := by
    by_cases eq : p=2
    · subst p
      have r := Real.log_div_self_antitoneOn (a := (4:ℝ)) (b := x)
        (by change Real.exp 1 ≤ 4;linarith [Real.exp_one_lt_three])
        (by change Real.exp 1 ≤ x;linarith [Real.exp_one_lt_three]) big
      change Real.log x/x ≤ Real.log 4/4 at r
      norm_num
      convert r using 1
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num;ring
    · have lb : 3 ≤ (p:ℝ) := by exact_mod_cast (show 3≤p by omega)
      exact Real.log_div_self_antitoneOn (by change Real.exp 1 ≤ (p:ℝ);linarith [Real.exp_one_lt_three])
        (by change Real.exp 1 ≤ x;linarith [Real.exp_one_lt_three]) psm
  have a := (div_le_div_iff₀ xp pp).mp ratio
  have prod : (m:ℝ) ≤ p*e := by exact_mod_cast need
  have pos : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  apply le_of_mul_le_mul_right (a := (p:ℝ)) _ pp
  nlinarith only [mul_le_mul_of_nonneg_left a xp.le,mul_le_mul_of_nonneg_right prod pos,
    show x*x*Real.log p = (m:ℝ)*Real.log p by rw [←sq,xx]]

/-- A common factorial index m ≥ 16 on coprime inputs forces a prime
power of size at least (sqrt m)^(sqrt m) on one of the two inputs. The
critical exponent is determined by m and the prime. -/
theorem large_critical_power {x y m : ℕ} (hx : 0 < x) (hy : 0 < y) (cop : x.Coprime y)
    (one : kempner x=m) (two : kempner y=m) (large : 16 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p*p ≤ m ∧
      let e := (m-1).factorial.factorization p + 1
      (p^e ∣ x ∨ p^e ∣ y) ∧ Real.sqrt m*Real.log (Real.sqrt m) ≤ (e:ℝ)*Real.log p := by
  obtain ⟨p,P,pm,px,e,de,powerP,M⟩ := critical_prime hx (by omega) one
  obtain ⟨q,Q,qm,qy,f,df,powerQ,F⟩ := critical_prime hy (by omega) two
  have ne : p≠q := by
    rintro rfl
    have d := Nat.dvd_gcd px qy
    rw [cop.gcd_eq_one] at d
    exact P.not_dvd_one d
  have pq := Nat.le_of_dvd (by omega : 0 < m)
    ((P.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq P Q).mp d))).mul_dvd_of_dvd_of_dvd pm qm)
  rcases le_total p q with le|le
  · have sq := (Nat.mul_le_mul_left p le).trans pq
    refine ⟨p,P,pm,sq,?_⟩
    dsimp only;rw [←de]
    exact ⟨Or.inl powerP,critical_power_size large P.two_le sq M⟩
  · have sq := (Nat.mul_le_mul_right q le).trans pq
    refine ⟨q,Q,qm,sq,?_⟩
    dsimp only;rw [←df]
    exact ⟨Or.inr powerQ,critical_power_size large Q.two_le sq F⟩

/-- A pointwise bound for the common index, before any counting. -/
theorem common_index_log_bound {x y m : ℕ} (hx : 0 < x) (hy : 0 < y) (cop : x.Coprime y)
    (one : kempner x=m) (two : kempner y=m) (large : 16 ≤ m) :
    Real.sqrt m*Real.log (Real.sqrt m) ≤ Real.log (max x y) := by
  obtain ⟨p,P,_,_,side,bound⟩ := large_critical_power hx hy cop one two large
  let e := (m-1).factorial.factorization p+1
  have lim : p^e ≤ max x y := side.elim
    (fun h => (Nat.le_of_dvd hx h).trans (le_max_left ..))
    (fun h => (Nat.le_of_dvd hy h).trans (le_max_right ..))
  have pp : 0 < (p:ℝ) := by exact_mod_cast P.pos
  have r := Real.log_le_log (pow_pos pp e)
    (by exact_mod_cast lim : (p:ℝ)^e ≤ (max x y : ℕ))
  rw [Real.log_pow] at r
  rw [Nat.cast_max] at r
  exact bound.trans r

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

/-- Remove a compulsory critical prime power before applying the Euler product.
The estimate also applies when the critical power is on the larger neighbor. -/
theorem fixed_index_count {m X : ℕ} (large : 16 ≤ m) {s : ℝ} (hs : 0 < s) :
    let W := Real.sqrt m*Real.log (Real.sqrt m)
    let E := (∑ p ∈ Nat.primesLE m, (p:ℝ)^(-s))/(1-(2:ℝ)^(-s))
    (((Finset.Ico 1 X).filter (fun n => kempner n=m ∧ kempner (n+1)=m)).card : ℝ) ≤
      2*(m+1)*(X:ℝ)^s*Real.exp (E-s*W) := by
  classical
  let W := Real.sqrt m*Real.log (Real.sqrt m)
  let E := (∑ p ∈ Nat.primesLE m, (p:ℝ)^(-s))/(1-(2:ℝ)^(-s))
  let A := (Finset.Ico 1 X).filter (fun n => kempner n=m ∧ kempner (n+1)=m)
  let Y := (X:ℝ)/Real.exp W
  let D := m.factorial.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Y)
  let e (p : ℕ) := (m-1).factorial.factorization p+1
  have pack (n : A) : ∃ p : Fin (m+1), ∃ t : Bool, ∃ r : D,
      (if t then n.val+1 else n.val) = p.val^(e p.val)*r.val := by
    obtain ⟨rn,c⟩ := Finset.mem_filter.mp n.property
    obtain ⟨pos,top⟩ := Finset.mem_Ico.mp rn
    obtain ⟨p,P,pm,_,side,power⟩ := large_critical_power (by omega : 0<n.val) (Nat.succ_pos _)
      (by simp [Nat.coprime_self_add_right]) c.1 c.2 large
    have hp : p ≤ m := Nat.le_of_dvd (by omega) pm
    have pp : 0 < (p:ℝ) := by exact_mod_cast P.pos
    have big : Real.exp W ≤ (p:ℝ)^(e p) := by
      apply (Real.le_log_iff_exp_le (pow_pos pp _)).mp
      rw [Real.log_pow];exact power
    refine ⟨⟨p,by omega⟩,?_⟩
    have make {z : ℕ} (zp : 0 < z) (zx : z ≤ X) (hit : kempner z=m) (dv : p^(e p) ∣ z) :
        ∃ r : D, z = p^(e p)*r.val := by
      obtain ⟨r,eq⟩ := dv
      have divides : r ∣ z := ⟨p^(e p),by rw [eq,Nat.mul_comm]⟩
      have zfac : z ∣ m.factorial := hit ▸ (least_fact zp).1
      have size : (r:ℝ) ≤ Y := by
        apply (le_div_iff₀ (Real.exp_pos W)).mpr
        calc
          _ ≤ (r:ℝ)*(p:ℝ)^(e p) := mul_le_mul_of_nonneg_left big (by positivity)
          _ = (z:ℝ) := by exact_mod_cast ((Nat.mul_comm ..).trans eq.symm : r*p^(e p)=z)
          _ ≤ _ := by exact_mod_cast zx
      refine ⟨⟨r,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨divides.trans zfac,Nat.factorial_ne_zero _⟩,size⟩⟩,eq⟩
    rcases side with lo|hi
    · exact ⟨false,make (z := n.val) (by omega) (by omega) c.1 lo⟩
    · exact ⟨true,make (z := n.val+1) (by omega) (by omega) c.2 hi⟩
  choose p t r encoding using pack
  let f (n : A) := (p n,t n,r n)
  have inj : Function.Injective f := by
    intro i j eq
    have ep : p i=p j := congrArg Prod.fst eq
    have et : t i=t j := congrArg (fun v : Fin (m+1) × Bool × D => v.2.1) eq
    have er : r i=r j := congrArg (fun v : Fin (m+1) × Bool × D => v.2.2) eq
    have same := encoding i
    rw [ep,er,et,←encoding j] at same
    apply Subtype.ext
    cases h : t j <;> simp [h] at same <;> exact congrArg Subtype.val same
  have before : A.card ≤ (m+1)*2*D.card := by
    simpa [Fintype.card_prod,Nat.mul_assoc] using Fintype.card_le_of_injective f inj
  have weights : (D.card:ℝ) ≤ Y^s * Real.exp E := by
    have bound (z : ℕ) (h : z ∈ D) : 1 ≤ Y^s*(z:ℝ)^(-s) := by
      obtain ⟨mem,le⟩ := Finset.mem_filter.mp h
      have zp : 0 < (z:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors mem
      rw [Real.rpow_neg zp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos zp _),one_mul]
      exact Real.rpow_le_rpow zp.le le hs.le
    calc
      _ = ∑ _z ∈ D,(1:ℝ) := by simp
      _ ≤ ∑ z ∈ D,Y^s*(z:ℝ)^(-s) := Finset.sum_le_sum bound
      _ = Y^s * ∑ z ∈ D,(z:ℝ)^(-s) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by dsimp [Y];positivity) _)
        apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => by positivity)).trans
        exact prime_factorial_envelope m s hs
  have count : (A.card:ℝ) ≤ ((m:ℝ)+1)*2*D.card := by exact_mod_cast before
  apply count.trans
  apply (mul_le_mul_of_nonneg_left weights (by positivity : 0≤((m:ℝ)+1)*2)).trans_eq
  dsimp only [Y]
  rw [Real.div_rpow (by positivity) (Real.exp_pos W).le,← Real.exp_mul,Real.exp_sub]
  rw [mul_comm s W]
  ring

end OMA.KempnerNeighbors


namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

private theorem prime_band_cost {j m t : ℕ} {δ : ℝ} (dp : 0 ≤ δ)
    (quarter : δ ≤ 1/4) (cap : m ≤ 4^j) (tilt : (2*(j:ℝ))*δ ≤ t) :
    (∑ p ∈ Nat.primesLE m,(p:ℝ)^(-(1/2-δ)))/(1-(2:ℝ)^(-(1/2-δ))) ≤
      768*(2:ℝ)^t*2^j/(j+1) := by
  have d : (1/16:ℝ) ≤ 1-(2:ℝ)^(-(1/2-δ)) := by
    have pw : ((2:ℝ)^(-(1/4:ℝ)))^4=1/2 := by rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)];norm_num
    have small : (2:ℝ)^(-(1/4:ℝ)) ≤ 15/16 := by
      by_contra! bad
      have hi := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ)≤15/16) (by decide : (4:ℕ)≠0)
      rw [pw] at hi;norm_num at hi
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : -(1/2-δ) ≤ -(1/4))
    linarith
  have bound (p : ℕ) (mem : p ∈ Nat.primesLE m) : (p:ℝ)^(-(1/2-δ)) ≤ (2:ℝ)^t*(Real.sqrt p)⁻¹ := by
    have P : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE mem).pos
    have top := (Nat.le_of_mem_primesLE mem).trans cap
    have pw : (p:ℝ)^δ ≤ (2:ℝ)^t := calc
      _ ≤ ((2:ℝ)^(2*j))^δ := Real.rpow_le_rpow P.le (by
        exact_mod_cast (show p ≤ 2^(2*j) by rw [pow_mul];exact top)) dp
      _ = (2:ℝ)^((2*(j:ℝ))*δ) := by rw [←Real.rpow_natCast_mul (by norm_num)];push_cast;rfl
      _ ≤ (2:ℝ)^(t:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) tilt
      _ = _ := Real.rpow_natCast _ _
    rw [show -(1/2-δ)=δ+ -(1/2:ℝ) by ring,Real.rpow_add P,Real.rpow_neg P.le,←Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right pw (by positivity)
  have sum : (∑ p ∈ Nat.primesLE m,(p:ℝ)^(-(1/2-δ))) ≤ (2:ℝ)^t*(48*2^j/(j+1)) := calc
    _ ≤ ∑ p ∈ Nat.primesLE m,(2:ℝ)^t*(Real.sqrt p)⁻¹ := Finset.sum_le_sum bound
    _ = (2:ℝ)^t*∑ p ∈ Nat.primesLE m,(Real.sqrt p)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (PrimeBands.half_weight j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primesLE hp).trans cap,Nat.prime_of_mem_primesLE hp⟩) (fun _ _ _ => by positivity)
  apply (div_le_div_of_nonneg_right sum (by linarith)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<1/16) d).trans_eq
  ring

/-- In the large-index bands, just one of the two compulsory prime powers
already pays for the entire tilted Euler product. -/
private theorem large_band_absorbs {J m u h : ℕ} (lo : 4^J ≤ m) (hi : m ≤ 4^(J+1))
    (ju : u ≤ J) (jhi : J+1 ≤ 2*(u+1)) (jpos : 2 ≤ J) (hh : 1024*2^h ≤ u) :
    let δ := (h:ℝ)/(2*((u:ℝ)+1))
    let s := 1/2-δ
    (∑ p ∈ Nat.primesLE m,(p:ℝ)^(-s))/(1-(2:ℝ)^(-s)) ≤ s*(Real.sqrt m*Real.log (Real.sqrt m)) := by
  let δ := (h:ℝ)/(2*((u:ℝ)+1))
  let s := 1/2-δ
  have dp : 0≤δ := by dsimp [δ];positivity
  have hp := (Nat.lt_two_pow_self (n:=h)).le
  have qtr : δ ≤ 1/4 := by
    dsimp [δ];rw [div_le_iff₀ (by positivity)]
    have le : (2:ℝ)*h ≤ (u:ℝ)+1 := by exact_mod_cast (show 2*h ≤ u+1 by omega)
    linarith
  have ex : 2*((J+1:ℕ):ℝ)*δ ≤ ((2*h:ℕ):ℝ) := by
    dsimp [δ];rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have a : ((J+1:ℕ):ℝ) ≤ 2*((u:ℝ)+1) := by exact_mod_cast jhi
    push_cast at *;nlinarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) h)]
  have cost := prime_band_cost dp qtr hi ex
  have hr : 1024*(2:ℝ)^h ≤ J := by exact_mod_cast hh.trans ju
  have pw : (2:ℝ)^(2*h) ≤ ((J:ℝ)/1024)^2 := by
    rw [Nat.mul_comm 2 h,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have C : 768*(2:ℝ)^(2*h)*2^(J+1)/((J+1:ℕ)+1) ≤ (2:ℝ)^J*(J:ℝ)/8 := by
    rw [pow_succ]
    apply (div_le_iff₀ (by positivity)).mpr
    have eq : 768*(2:ℝ)^(2*h)*(2^J*2) = (1536*(2:ℝ)^(2*h))*2^J := by ring
    rw [eq]
    have hc : 1536*(2:ℝ)^(2*h) ≤ (J:ℝ)/8*((J+1:ℕ)+1) := by
      push_cast
      nlinarith only [pw,sq_nonneg (J:ℝ),Nat.cast_nonneg (α:=ℝ) J]
    convert mul_le_mul_of_nonneg_right hc (show 0≤(2:ℝ)^J by positivity) using 1;push_cast;ring
  have root : (2:ℝ)^J ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [←pow_mul,Nat.mul_comm, pow_mul]
    exact_mod_cast lo
  have logroot := Real.log_le_log (show 0<(2:ℝ)^J by positivity) root
  rw [Real.log_pow] at logroot
  have half : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lb : (J:ℝ)/2 ≤ Real.log (Real.sqrt m) := by
    linarith only [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) J),logroot]
  have W := mul_le_mul root lb (by positivity) (Real.sqrt_nonneg _)
  change _ ≤ s*_
  apply (cost.trans C).trans
  calc
    _ = (1/4:ℝ)*((2:ℝ)^J*((J:ℝ)/2)) := by ring
    _ ≤ (1/4:ℝ)*(Real.sqrt m*Real.log (Real.sqrt m)) := by linarith only [W]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [s];linarith) (le_trans (by positivity) W)

end OMA.KempnerNeighbors


namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

private theorem collision_partition {k u h : ℕ} (large : 256 ≤ k)
    (du : u=Nat.log 2 k/2) (hu : 1024*2^h ≤ u) :
    let δ := (h:ℝ)/(2*((u:ℝ)+1))
    let s := 1/2-δ
    (((Finset.Ico 1 (2^k)).filter (fun n => kempner n=kempner (n+1))).card:ℝ) ≤
      (1+2*((k:ℝ)^2+1)^2)*(2:ℝ)^((k:ℝ)*s+1536*(k:ℝ)/u) := by
  classical
  let δ := (h:ℝ)/(2*((u:ℝ)+1))
  let s := 1/2-δ
  let A := (Finset.Ico 1 (2^k)).filter (fun n => kempner n=kempner (n+1))
  let low := A.filter (fun n => kempner n ≤ 4^u)
  let I := (Finset.range (k^2+1)).filter (fun m => 4^u < m)
  let U (m : ℕ) := (Finset.Ico 1 (2^k)).filter (fun n => kempner n=m ∧ kempner (n+1)=m)
  have four : 4 ≤ u := by have := Nat.one_le_pow h 2 (by decide);omega
  have up : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have dp : 0 ≤ δ := by dsimp [δ];positivity
  have qtr : δ ≤ 1/4 := by
    dsimp [δ];rw [div_le_iff₀ (by positivity)]
    have hh := (Nat.lt_two_pow_self (n:=h)).le
    have le : (2:ℝ)*h ≤ (u:ℝ)+1 := by exact_mod_cast (show 2*h ≤ u+1 by omega)
    linarith
  have sp : 0<s := by dsimp [s];linarith
  have kk : 4^u ≤ k := by
    rw [show 4=2^2 by decide,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show 2*u ≤ Nat.log 2 k by omega)).trans
      (Nat.pow_log_le_self _ (by omega))
  have uk : u*2^u ≤ k := by
    apply le_trans _ kk
    rw [show 4=2*2 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=u)).le
  have km : k ≤ 2^(2*(u+1)) := (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have maxindex : k^2 ≤ 4^(2*(u+1)) := by
    have a := Nat.pow_le_pow_left km 2
    rwa [←pow_mul,Nat.mul_comm (2*(u+1)) 2,pow_mul] at a
  have bounds (n : ℕ) (hn : n ∈ A) : 0<n ∧ n < 2^k := by
    obtain ⟨p,q⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1;omega
  have cap (n : ℕ) (hn : n∈A) : kempner n ≤ k^2 := by
    have low := bounds n hn
    have q := double_log_bound low.1 low.2 large rfl (Finset.mem_filter.mp hn).2.symm
    rw [←du] at q
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0<u^2)).trans q
  have expcost : 768*(2:ℝ)^u ≤ Real.log 2*(1536*(k:ℝ)/u) := by
    have cmp : (2:ℝ)^u ≤ (k:ℝ)/u := (le_div_iff₀ up).mpr (by
      rw [mul_comm];exact_mod_cast uk)
    have l : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc
      _ ≤ 768*((k:ℝ)/u) := by linarith only [cmp]
      _ = (1/2:ℝ)*(1536*(k:ℝ)/u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
  have small : (low.card:ℝ) ≤ (2:ℝ)^((k:ℝ)*s+1536*(k:ℝ)/u) := by
    have valid (n : ℕ) (hn : n∈low) := bounds n (Finset.mem_filter.mp hn).1
    have dvd : low ⊆ (4^u).factorial.divisors := by
      intro n hn
      exact Nat.mem_divisors.mpr ⟨(least_fact (valid n hn).1).1.trans
        (Nat.factorial_dvd_factorial (Finset.mem_filter.mp hn).2),Nat.factorial_ne_zero _⟩
    have turn : 2*(u:ℝ)*δ ≤ (h:ℝ) := by dsimp [δ];rw [←mul_div_assoc,div_le_iff₀ (by positivity)];nlinarith only [Nat.cast_nonneg (α:=ℝ) h]
    have ec := prime_band_cost dp qtr (le_refl (4^u)) turn
    have pw : (2:ℝ)^h ≤ u := by exact_mod_cast (show 2^h ≤ u by omega)
    have le : 768*(2:ℝ)^h*2^u/((u:ℝ)+1) ≤ 768*2^u := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right pw (show 0≤(2:ℝ)^u by positivity),show 0≤(2:ℝ)^u by positivity]
    apply (rankin_primes k (4^u) low (fun n hn => ⟨(valid n hn).1,(valid n hn).2.le⟩) dvd sp).trans
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) (1536*(k:ℝ)/u)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ec.trans (le.trans expcost))) (by positivity)
  have high (m : ℕ) (mem : m∈I) : ((U m).card:ℝ) ≤ 2*((k:ℝ)^2+1)*(2:ℝ)^((k:ℝ)*s+1536*(k:ℝ)/u) := by
    obtain ⟨range,gt⟩ := Finset.mem_filter.mp mem
    have mx := Finset.mem_range.mp range
    have sixteen : 16 ≤ m := by
      have := Nat.pow_le_pow_right (by decide : 0<4) (show 2≤u by omega)
      norm_num only [Nat.reducePow] at this;omega
    let J := Nat.log 4 (m-1)
    have jl : 4^J ≤ m-1 := Nat.pow_log_le_self _ (by omega)
    have ja := Nat.lt_pow_succ_log_self (by decide : 1<4) (m-1)
    have ju : u ≤ J := Nat.le_log_of_pow_le (by decide) (by omega)
    have jj : J+1 ≤ 2*(u+1) := Nat.log_lt_of_lt_pow (by omega : m-1≠0)
      (show m-1 < 4^(2*(u+1)) by omega)
    have ec := large_band_absorbs (jpos := (by omega : 2≤J)) (jl.trans (Nat.sub_le ..))
      (show m≤4^(J+1) by dsimp [J];omega) ju jj hu
    have fix := fixed_index_count (X:=2^k) sixteen sp
    change ((U m).card:ℝ) ≤ 2*(m+1)*((2^k:ℕ):ℝ)^s*Real.exp _ at fix
    have ew := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ec)
    apply fix.trans
    apply (mul_le_of_le_one_right (by positivity) ew).trans
    apply mul_le_mul
    · have bound : (m:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show m ≤ k^2 by omega)
      linarith only [bound]
    · push_cast
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [show 0 ≤ 1536*(k:ℝ)/u by positivity]
    · positivity
    · positivity
  have cover : A ⊆ low ∪ I.biUnion U := by
    intro n hn
    by_cases a : kempner n ≤ 4^u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,a⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨kempner n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := cap n hn;omega),by omega⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,rfl,(Finset.mem_filter.mp hn).2.symm⟩⟩
  have sum : (A.card:ℝ) ≤ low.card + ∑ m ∈ I, ((U m).card:ℝ) := by
    exact_mod_cast ((Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le ..) _)))
  have cnt : (I.card:ℝ) ≤ (k:ℝ)^2+1 := by
    exact_mod_cast (Finset.card_filter_le .. |>.trans_eq (Finset.card_range _) : I.card ≤ k^2+1)
  apply sum.trans
  apply (add_le_add small (Finset.sum_le_sum high)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right cnt (show 0≤2*((k:ℝ)^2+1)*(2:ℝ)^((k:ℝ)*s+1536*(k:ℝ)/u) by positivity)]

end OMA.KempnerNeighbors


namespace OMA.KempnerNeighbors
open Filter OMA.S_oeis_a099118

private theorem exponent_compensation {k u h : ℝ} (kp : 0 ≤ k) (up : 1 ≤ u) :
    20*k/u+k*(1/2-h/(2*(u+1)))+1536*k/u ≤
    k/2-2*(k*(h+10)/(4*(u+1))-3072*k/u) := by
  have pos : 0 < u := by linarith
  field_simp
  nlinarith [mul_nonneg kp pos.le]

/-- The compulsory prime power doubles the saving in the binary exponent. -/
theorem critical_dyadic {k : ℕ} (large : 256 ≤ k) (big : 1024 ≤ Nat.log 2 k/2) :
    let u := Nat.log 2 k/2
    let H := Nat.log 2 u
    (((Finset.Ico 1 (2^k)).filter (fun n => kempner n=kempner (n+1))).card:ℝ) ≤
      (2:ℝ)^((k:ℝ)/2-2*((k:ℝ)*H/(4*((u:ℝ)+1))-3072*(k:ℝ)/u)) := by
  let u := Nat.log 2 k/2
  let H := Nat.log 2 u
  let h := H-10
  have ten : 10 ≤ H := Nat.le_log_of_pow_le (by decide : 1<2) big
  have eq : h+10=H := by dsimp [h];omega
  have eu : 1024*2^h ≤ u := by
    rw [Nat.mul_comm,show 1024=2^10 by decide,←pow_add,eq]
    exact Nat.pow_log_le_self _ (by change 1024≤u at big;omega)
  have up : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by change 1024≤u at big;omega)
  let q := 2*(u+1)
  have kb : k ≤ 2^q := (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [q,u];omega))
  have uk : u^2 ≤ k := by
    have a := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=u)).le 2
    rw [←pow_mul,Nat.mul_comm u 2] at a
    exact a.trans ((Nat.pow_le_pow_right (by decide : 0<2) (show 2*u≤Nat.log 2 k by dsimp [u];omega)).trans
      (Nat.pow_log_le_self _ (by omega)))
  have poly : 1+2*((k:ℝ)^2+1)^2 ≤ (2:ℝ)^(20*(k:ℝ)/u) := by
    have sq : (1:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (Nat.one_le_pow 2 k (by omega))
    have squ := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)^2+1) (by linarith : (k:ℝ)^2+1 ≤ 2*(k:ℝ)^2) 2
    have kr : (k:ℝ)≤(2:ℝ)^q := by exact_mod_cast kb
    have small : q*4+4 ≤ 20*u := by dsimp [q];change 1024≤u at big;omega
    have ex : ((q*4+4:ℕ):ℝ) ≤ 20*(k:ℝ)/u := by
      apply (le_div_iff₀ up).mpr
      exact_mod_cast (show (q*4+4)*u ≤ 20*k from
        (Nat.mul_le_mul_right u small).trans (by rw [Nat.mul_assoc,←pow_two];exact Nat.mul_le_mul_left 20 uk))
    calc
      _ ≤ 16*(k:ℝ)^4 := by nlinarith only [squ,sq,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) sq 2]
      _ ≤ 16*((2:ℝ)^q)^4 := by linarith only [pow_le_pow_left₀ (by positivity : (0:ℝ)≤k) kr 4]
      _ = (2:ℝ)^((q*4+4 : ℕ):ℝ) := by rw [Real.rpow_natCast,pow_add,pow_mul (2:ℝ) q 4];norm_num;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) ex
  have B := collision_partition (k:=k) (u:=u) (h:=h) large rfl eu
  apply B.trans
  apply (mul_le_mul_of_nonneg_right poly (by positivity)).trans
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change _ ≤ (k:ℝ)/2-2*((k:ℝ)*H/(4*((u:ℝ)+1))-3072*(k:ℝ)/u)
  rw [←eq,Nat.cast_add]
  convert exponent_compensation (k:= (k:ℝ)) (u:= (u:ℝ)) (h:= (h:ℝ)) (by positivity)
    (by exact_mod_cast (show 1≤u by change 1024≤u at big;omega)) using 1 <;> push_cast <;> ring

/-- The improved uniform bound at all cutoffs, in natural logarithms. -/
theorem compulsory_prime_sparsity :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log N
      let l := Real.log L
      (((Finset.Ico 1 N).filter (fun n => kempner n=kempner (n+1))).card:ℝ) *
        Real.exp (L*Real.log l/l-50000*L/l) ≤ Real.sqrt (2*(N:ℝ)) := by
  have levels (T : ℕ) : ∀ᶠ N : ℕ in atTop, T ≤ Nat.log 2 (Nat.log 2 N+1)/2 := by
    filter_upwards [eventually_ge_atTop (2^(2^(2*T)))] with N big
    have lb := Nat.le_log_of_pow_le (by decide : 1<2) big
    have kb : 2^(2*T) ≤ Nat.log 2 N+1 := by omega
    have ub := Nat.le_log_of_pow_le (by decide : 1<2) kb
    omega
  filter_upwards [natural_saving_comparison,levels 1024,eventually_ge_atTop (2^256)] with N cmp level big
  let k := Nat.log 2 N+1
  let u := Nat.log 2 k/2
  let H := Nat.log 2 u
  let E := (k:ℝ)*H/(4*((u:ℝ)+1))-3072*(k:ℝ)/u
  let L := Real.log N
  let l := Real.log L
  have lb := Nat.le_log_of_pow_le (by decide : 1<2) big
  have large : 256 ≤ k := by dsimp [k];omega
  have B := critical_dyadic large level
  have pass := cutoff_transfer N (2*E) B
  apply le_trans _ pass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply Real.exp_le_exp.mpr
  change L*Real.log l/(2*l)-25000*L/l ≤ Real.log 2*E at cmp
  change L*Real.log l/l-50000*L/l ≤ Real.log 2*(2*E)
  linarith only [cmp,show L*Real.log l/l-50000*L/l=2*(L*Real.log l/(2*l)-25000*L/l) by ring,
    show Real.log 2*(2*E)=2*(Real.log 2*E) by ring]

end OMA.KempnerNeighbors

namespace OMA.R_oeis_a099118_R2
open OMA.KempnerNeighbors OMA.S_oeis_a099118

/-- Distinct-prime semiprimes as candidate common values. -/
def H1 : Prop := ∀ n m p q : ℕ, 0 < n → p.Prime → q.Prime → p≠q → m=p*q →
  m ≤ Nat.log 2 n * Nat.log 2 (n+1) → n*(n+1)∣m.factorial →
  p^((m-1).factorial.factorization p+1)∣n →
  ¬q^((m-1).factorial.factorization q+1)∣n+1

/-- The extra cofactor h sharpens the logarithmic bound for all other
possible common values. -/
def H2 : Prop := ∀ n m p q h : ℕ, 0 < n → p.Prime → q.Prime → p≠q →
  2 ≤ h → m=p*q*h → h*m ≤ Nat.log 2 n * Nat.log 2 (n+1) → n*(n+1)∣m.factorial →
  p^((m-1).factorial.factorization p+1)∣n →
  ¬q^((m-1).factorial.factorization q+1)∣n+1

theorem necessary (claim : type_of% @OMA.S_oeis_a099118.main) : H1 ∧ H2 := by
  constructor
  · intro n m p q N P Q _ E _ D U V
    exact claim n N (implication N (E ▸ Nat.mul_pos P.pos Q.pos) P Q D U V)
  · intro n m p q h N P Q _ H E _ D U V
    exact claim n N (implication N (E ▸ Nat.mul_pos (Nat.mul_pos P.pos Q.pos) (by omega)) P Q D U V)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099118.main := by
  intro A B n hn hit
  let m := kempner n
  have next : kempner (n+1)=m := hit.symm
  have pos : 0 < m := by
    by_contra! h
    have E : kempner (n+1)=0 := by omega
    have D := (least_fact (Nat.succ_pos n)).1
    rw [E] at D
    change n+1∣1 at D
    have := Nat.le_of_dvd (by decide : 0 < 1) D;omega
  have cop : n.Coprime (n+1) := by simp [Nat.coprime_self_add_right]
  obtain ⟨p,q,h,P,Q,diff,H,E,U,V,small⟩ := two_distinct_primes hn (Nat.succ_pos n) pos cop rfl next
  have sec : n+1 ∣ m.factorial := by rw [←next];exact (least_fact (Nat.succ_pos n)).1
  have D := cop.mul_dvd_of_dvd_of_dvd (least_fact hn).1 sec
  by_cases h1 : h=1
  · subst h; simp only [mul_one,one_mul] at E small; exact A n m p q hn P Q diff E small D U V
  · exact B n m p q h hn P Q diff (by omega) E small D U V

end OMA.R_oeis_a099118_R2
