import OMAStatements.S_oeis_a359945

/-!
# Factorial decompositions and the density of exceptional indices

The maximum index a(N) in OEIS A359945 is one for a set of natural
density one. For N! = A! B!, 2 ≤ A ≤ B < N, write d=N−B and
L=floor(log₂ N). Then d ≤ A, A−d ≤ 2L+1, d ≤ (L+1)(2L+1), and every
prime factor of N is at most (L+2)(2L+1). Indeed, (A−d)! divides
binom(N,d), whose 2-adic valuation is at most L. Combining this gap bound
with the exponential lower bound for the central binomial coefficient
gives the stated upper bound on d.

For a set S of distinct positive integers up to X with all prime divisors
at most Y, the sum of log n over S is at most 2X log(Y)(1+log(Y)).
The product of the members of S divides X! and Legendre's inequality
bounds its p-adic valuation by X/(p−1). With Y quadratic in log X this
makes the fraction of exceptional indices tend to zero.

The density-zero phenomenon for factorial products is known. See
Florian Luca, On factorials which are products of factorials (2007),
https://doi.org/10.1017/S0305004107000308 . The local bounds and density
argument here are proved directly. We also verify the factorial-index
values and a(10)=7. The nontypical, nonfactorial indices still require
the two remaining descending-product assertions. The catalog statement
is due to @vitvomacko.
-/

namespace FactorialProducts
open Nat Finset

theorem lower_central (d : ℕ) : 2^d ≤ Nat.centralBinom d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have step := Nat.succ_mul_centralBinom_succ d
    have up : (d+1)*(2*Nat.centralBinom d) ≤ (d+1)*Nat.centralBinom (d+1) := by
      rw [step]; nlinarith only [Nat.zero_le (d*Nat.centralBinom d)]
    have double := Nat.le_of_mul_le_mul_left up (by omega : 0 < d+1)
    rw [pow_succ]; omega

/-- The gap between the smaller factorial index and the number of terms
in the factorial quotient is controlled by the binary logarithm of N. -/
theorem factorial_gap {N A B : ℕ} (ap : 2 ≤ A) (ab : A ≤ B) (bn : B < N)
    (eqn : N.factorial=A.factorial*B.factorial) :
    let d := N-B
    let L := Nat.log 2 N
    d ≤ A ∧ A-d ≤ 2*L+1 ∧ d ≤ (L+1)*(2*L+1) ∧
      N ∣ A.factorial := by
  let d := N-B
  let L := Nat.log 2 N
  change d ≤ A ∧ A-d ≤ 2*L+1 ∧ d ≤ (L+1)*(2*L+1) ∧ N ∣ A.factorial
  have dn : d ≤ N := Nat.sub_le _ _
  have dnB : N-d=B := by dsimp [d];omega
  have cn := Nat.choose_mul_factorial_mul_factorial dn
  rw [dnB,eqn] at cn
  have c : N.choose d*d.factorial=A.factorial := Nat.eq_of_mul_eq_mul_right B.factorial_pos cn
  have cp := Nat.choose_pos dn
  have da : d ≤ A := by
    by_contra h
    have lt := Nat.factorial_lt_of_lt (by omega : 0 < A) (by omega : A < d)
    have ge := Nat.le_mul_of_pos_left d.factorial cp
    omega
  have ad := Nat.factorial_mul_descFactorial (show A-d ≤ A by omega)
  rw [show A-(A-d)=d by omega] at ad
  have quotient : N.choose d=A.descFactorial (A-d) :=
    Nat.eq_of_mul_eq_mul_left d.factorial_pos (by rw [Nat.mul_comm d.factorial (N.choose d),c,ad])
  have v1 : (A-d)/2 ≤ (A-d).factorial.factorization 2 := by
    rw [Nat.factorization_factorial Nat.prime_two (show Nat.log 2 (A-d) < Nat.log 2 (A-d)+2 by omega)]
    have mem : 1 ∈ Ico 1 (Nat.log 2 (A-d)+2) := by simp
    simpa using single_le_sum (f:=fun j : ℕ => (A-d)/2^j) (fun i _ => Nat.zero_le _) mem
  have dv : (A-d).factorial ∣ N.choose d := by rw [quotient];exact Nat.factorial_dvd_descFactorial _ _
  have v2 := Nat.factorization_le_factorization_of_dvd_right (a:=2) dv (Nat.factorial_ne_zero _) cp.ne'
  have v3 : (N.choose d).factorization 2 ≤ L := Nat.factorization_choose_le_log
  have gap : A-d ≤ 2*L+1 := by omega
  have twod : 2*d ≤ N := by dsimp only [d] at *; omega
  have lower := (lower_central d).trans (Nat.choose_le_choose d twod)
  have small : A ≤ 2^(L+1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    change N < 2^(L+1) at this
    omega
  have logbound : 2^d ≤ 2^((L+1)*(2*L+1)) := calc
    2^d ≤ N.choose d := lower
    _ = A.descFactorial (A-d) := quotient
    _ ≤ A^(A-d) := Nat.descFactorial_le_pow _ _
    _ ≤ (2^(L+1))^(A-d) := Nat.pow_le_pow_left small _
    _ = 2^((L+1)*(A-d)) := (pow_mul _ _ _).symm
    _ ≤ 2^((L+1)*(2*L+1)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ gap)
  have nn : N ∣ A.factorial := by
    have f := Nat.factorial_mul_descFactorial (show d ≤ N by omega)
    rw [dnB,eqn,Nat.mul_comm A.factorial B.factorial] at f
    have asc := Nat.eq_of_mul_eq_mul_left B.factorial_pos f
    have dp : 0 < d := by dsimp [d];omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
    rw [← asc,ht]
    -- The first factor is N, by factoring from the descending product's left end.
    cases N with
    | zero => omega
    | succ n =>
      rw [Nat.succ_descFactorial_succ]
      exact dvd_mul_right _ _
  exact ⟨da,gap,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp logbound,nn⟩

/-- Every possible exceptional index is smooth with an explicit bound
on its largest prime factor. -/
theorem smooth_index {N A B p : ℕ} (ap : 2 ≤ A) (ab : A ≤ B) (bn : B < N)
    (eqn : N.factorial=A.factorial*B.factorial) (prime : p.Prime) (div : p ∣ N) :
    p ≤ (Nat.log 2 N+2)*(2*Nat.log 2 N+1) := by
  obtain ⟨da,gap,upper,dv⟩ := factorial_gap ap ab bn eqn
  have small := prime.dvd_factorial.mp (dvd_trans div dv)
  have exp : (Nat.log 2 N+2)*(2*Nat.log 2 N+1) =
      (Nat.log 2 N+1)*(2*Nat.log 2 N+1)+(2*Nat.log 2 N+1) := by ring
  omega

end FactorialProducts

namespace FactorialProducts
open Nat Finset Real

/-- A first-moment bound for the logarithms of smooth numbers in an interval.
The product of the distinct members divides X!, whose prime valuations
are bounded by X/(p−1). -/
theorem smooth_log_mass {X Y : ℕ} (yp : 1 ≤ Y) (S : Finset ℕ)
    (inside : S ⊆ Icc 1 X)
    (smooth : ∀ n ∈ S, ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y) :
    ∑ n ∈ S, Real.log n ≤ 2*X*Real.log Y*(1+Real.log Y) := by
  classical
  let M := ∏ n ∈ S, n
  have posn (n : ℕ) (hn : n ∈ S) : 0 < n := (mem_Icc.mp (inside hn)).1
  have mp : 0 < M := Finset.prod_pos (fun n hn => posn n hn)
  have allfact (x : ℕ) : (∏ n ∈ Icc 1 x, n)=x.factorial := by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ x+1),prod_insert (by simp),ih,Nat.factorial_succ]
  have dvd : M ∣ X.factorial := by
    rw [← allfact]
    exact Finset.prod_dvd_prod_of_subset S (Icc 1 X) id inside
  have primes : M.primeFactors ⊆ Icc 1 Y := by
    intro p hp
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨n,hn,pn⟩ := (prime.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp div
    exact mem_Icc.mpr ⟨prime.pos,smooth n hn p prime pn⟩
  have ly : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast yp)
  have one_term (p : ℕ) (hp : p ∈ M.primeFactors) :
      ↑(M.factorization p)*Real.log p ≤ (2*(X:ℝ)*Real.log Y)*(p:ℝ)⁻¹ := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have pp := prime.two_le
    have fact := Nat.factorization_le_factorization_of_dvd_right (a:=p) dvd mp.ne' X.factorial_ne_zero
    have v := (Nat.factorization_factorial_le_div_pred prime X)
    have v' : M.factorization p * (p-1) ≤ X :=
      (Nat.mul_le_mul_right _ (fact.trans v)).trans (Nat.div_mul_le_self _ _)
    have vc : (M.factorization p:ℝ)*((p:ℝ)-1) ≤ X := by
      have coe : (M.factorization p:ℝ)*((p-1:ℕ):ℝ) ≤ X := by exact_mod_cast v'
      simpa only [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] using coe
    have pc : 2 ≤ (p:ℝ) := by exact_mod_cast pp
    have pl : Real.log p ≤ Real.log Y := Real.log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp (primes hp)).2)
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (p:ℝ))]
    have e : (M.factorization p:ℝ)*p ≤ 2*X := by
      nlinarith only [vc,mul_nonneg (Nat.cast_nonneg (M.factorization p) : (0:ℝ) ≤ _) (sub_nonneg.mpr pc)]
    calc _ = ((M.factorization p:ℝ)*p)*Real.log p := by ring
         _ ≤ 2*X*Real.log Y := mul_le_mul e pl (Real.log_nonneg (by linarith)) (by positivity)
  have start : ∑ n ∈ S, Real.log n = Real.log M := by
    dsimp only [M];rw [Nat.cast_prod, Real.log_prod (fun n hn => by exact_mod_cast (posn n hn).ne')]
  have expansion : Real.log M = ∑ p ∈ M.primeFactors, (M.factorization p : ℝ)*Real.log p := by
    have val : (M:ℝ) = ∏ p ∈ M.primeFactors, (p:ℝ)^M.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization mp.ne'
    have nzero (p : ℕ) (hp : p ∈ M.primeFactors) : (p:ℝ)^M.factorization p ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    calc Real.log M = Real.log (∏ p ∈ M.primeFactors, (p:ℝ)^M.factorization p) := congrArg Real.log val
         _ = _ := by rw [Real.log_prod nzero];simp only [Real.log_pow]
  have reciprocal : ∑ p ∈ Icc 1 Y, (p:ℝ)⁻¹ ≤ 1+Real.log Y := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log Y
  rw [start,expansion]
  calc _ ≤ ∑ p ∈ M.primeFactors, (2*(X:ℝ)*Real.log Y)*(p:ℝ)⁻¹ := sum_le_sum one_term
       _ ≤ ∑ p ∈ Icc 1 Y, (2*(X:ℝ)*Real.log Y)*(p:ℝ)⁻¹ :=
         sum_le_sum_of_subset_of_nonneg primes fun _ _ _ => by positivity
       _ ≤ _ := by rw [← mul_sum];exact mul_le_mul_of_nonneg_left reciprocal (by positivity)

end FactorialProducts

namespace FactorialProducts
open Nat Finset Real

/-- Bound the proportion of smooth entries by separating the entries below
the square root of X. Above that threshold each has logarithm at least
one half of log X. -/
theorem smooth_proportion {X Y : ℕ} (xp : 1 < X) (yp : 1 ≤ Y)
    (S : Finset ℕ) (inside : S ⊆ Icc 1 X)
    (smooth : ∀ n ∈ S, ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y) :
    (S.card:ℝ)/X ≤ (Real.sqrt X)⁻¹+4*Real.log Y*(1+Real.log Y)/Real.log X := by
  classical
  let T := S.filter (fun n => X.sqrt < n)
  let U := S.filter (fun n => ¬ X.sqrt < n)
  have split : T.card+U.card=S.card := Finset.card_filter_add_card_filter_not _
  have uv : U ⊆ Icc 1 X.sqrt := by
    intro n hn
    obtain ⟨mem,small⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp (inside mem)).1,by omega⟩
  have uc : U.card ≤ X.sqrt := by simpa using Finset.card_le_card uv
  have xc : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have lx : 0 < Real.log X := Real.log_pos (by exact_mod_cast xp)
  have sq : (X.sqrt:ℝ) ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' X
  have logbound (n : ℕ) (hn : n ∈ T) : Real.log X ≤ 2*Real.log n := by
    obtain ⟨mem,big⟩ := mem_filter.mp hn
    have ns : X < n^2 := by
      by_contra neg
      have := Nat.le_sqrt'.mpr (show n^2 ≤ X by omega)
      omega
    have w := Real.log_le_log xc (show (X:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast ns.le)
    simpa only [Real.log_pow,Nat.cast_ofNat] using w
  have Tsub : T ⊆ S := Finset.filter_subset _ _
  have mass := smooth_log_mass yp T (Tsub.trans inside) (fun n hn => smooth n (Tsub hn))
  have terms : (T.card:ℝ)*Real.log X ≤ 2*∑ n ∈ T, Real.log n := by
    simpa only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] using Finset.sum_le_sum logbound
  have tc : (T.card:ℝ)/X ≤ 4*Real.log Y*(1+Real.log Y)/Real.log X := by
    rw [div_le_div_iff₀ xc lx]
    linarith only [terms,mass]
  have sc : (U.card:ℝ)/X ≤ (Real.sqrt X)⁻¹ := by
    have pos := Real.sqrt_pos.mpr xc
    have uc' : (U.card:ℝ) ≤ Real.sqrt X := (show (U.card:ℝ) ≤ X.sqrt by exact_mod_cast uc).trans sq
    rw [← one_div,div_le_div_iff₀ xc pos,one_mul]
    exact (mul_le_mul_of_nonneg_right uc' pos.le).trans (Real.mul_self_sqrt xc.le).le
  rw [← split,Nat.cast_add,add_div]
  linarith only [tc,sc]
end FactorialProducts

namespace FactorialProducts
open Nat Finset Real Filter
open scoped Topology

/-- Every family with the explicit smoothness restriction has natural
density zero. The proof uses only Legendre's bound for prime valuations
of X! and the elementary logarithmic upper bound for harmonic numbers. -/
theorem quadratic_log_smooth_density (S : ℕ → Finset ℕ)
    (inside : ∀ X, S X ⊆ Icc 1 X)
    (smooth : ∀ X, ∀ n ∈ S X, ∀ p : ℕ, p.Prime → p ∣ n →
      p ≤ (Nat.log 2 X+2)*(2*Nat.log 2 X+1)) :
    Tendsto (fun X : ℕ => ((S X).card:ℝ)/X) atTop (𝓝 0) := by
  let L := Nat.log 2
  have logGrowth : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2^k)] with n h
    exact Nat.le_log_of_pow_le (by decide) h
  have realGrowth : Tendsto (fun X => (L X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp logGrowth
  have llGrowth := Real.tendsto_log_atTop.comp realGrowth
  have powLog : Tendsto (fun X => Real.log (L X)^2/(L X:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp realGrowth
  have root : Tendsto (fun X : ℕ => (Real.sqrt X)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim : Tendsto (fun X : ℕ => (Real.sqrt X)⁻¹+
      (80 / Real.log 2)*(Real.log (L X)^2/(L X:ℝ))) atTop (𝓝 0) := by
    simpa using root.add (powLog.const_mul (80/Real.log 2))
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ lim
  filter_upwards [eventually_ge_atTop 2, (tendsto_atTop.1 logGrowth) 4,
     (tendsto_atTop.1 llGrowth) 1] with X xp lp ll
  change 1 ≤ Real.log (L X) at ll
  let Y := (L X+2)*(2*L X+1)
  have yp : 1 ≤ Y := Nat.mul_pos (by omega) (by omega)
  have ly := Real.log_nonneg (show 1 ≤ (Y:ℝ) by exact_mod_cast yp)
  have ybound : Y ≤ (L X)^4 := by
    have prod := Nat.mul_le_mul_left (L X) lp
    have a : L X+2 ≤ (L X)^2 := by nlinarith
    have b : 2*L X+1 ≤ (L X)^2 := by nlinarith
    exact (Nat.mul_le_mul a b).trans_eq (by ring)
  have logY : Real.log Y ≤ 4*Real.log (L X) := by
    have := Real.log_le_log (by positivity : (0:ℝ) < Y)
      (show (Y:ℝ) ≤ (L X:ℝ)^4 by exact_mod_cast ybound)
    simpa only [Real.log_pow,Nat.cast_ofNat] using this
  have top : 4*Real.log Y*(1+Real.log Y) ≤ 80*(Real.log (L X))^2 := by
    calc _ ≤ (4*(4*Real.log (L X)))*(5*Real.log (L X)) :=
           mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
         _ = _ := by ring
  have den : (L X:ℝ)*Real.log 2 ≤ Real.log X := by
    have p := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have h := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(L X))
      (show (2:ℝ)^(L X) ≤ X by exact_mod_cast p)
    simpa only [Real.log_pow] using h
  have lpos : (0:ℝ) < L X := by exact_mod_cast (show 0 < L X by omega)
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have positive := mul_pos lpos logtwo
  have g := smooth_proportion (by omega : 1 < X) yp (S X) (inside X) (smooth X)
  refine g.trans (add_le_add_right ?_ _)
  calc _ ≤ (80*(Real.log (L X))^2)/((L X:ℝ)*Real.log 2) :=
          div_le_div₀ (by positivity) top positive den
       _ = _ := by ring

end FactorialProducts

namespace FactorialProducts
open Nat Finset OMA.S_oeis_a359945 Filter
open scoped Topology

theorem catalog_le {n t : ℕ} (bound : ∀ k < n, ∀ m : ℕ, n.factorial=k.factorial*m.factorial → k ≤ t) :
    a n ≤ t := by
  by_cases empty : {k : ℕ | k < n ∧ ∃ m : ℕ, n.factorial=k.factorial*m.factorial}=∅
  · simp [a,empty]
  · apply csSup_le (Set.nonempty_iff_ne_empty.mpr empty)
    rintro k ⟨lt,m,e⟩
    exact bound k lt m e

theorem catalog_ge {k n m : ℕ} (lt : k < n) (eqn : n.factorial=k.factorial*m.factorial) :
    k ≤ a n :=
  le_csSup (show BddAbove {k : ℕ | k < n ∧ ∃ m : ℕ, n.factorial=k.factorial*m.factorial} from
    ⟨n,fun _ h => h.1.le⟩) ⟨lt,m,eqn⟩

theorem factorial_values {n : ℕ} (np : 0 < n) (fac : ∃ m : ℕ, n=m.factorial) : a n=n-1 := by
  obtain ⟨m,eq⟩ := fac
  refine le_antisymm (catalog_le fun k lt _ _ => by omega) (catalog_ge (by omega) (m:=m) ?_)
  rw [← eq]
  conv_lhs => rw [show n=(n-1)+1 by omega,Nat.factorial_succ]
  rw [show n-1+1=n by omega,Nat.mul_comm]

theorem ten_value : a 10=7 := by
  refine le_antisymm (catalog_le ?_) (catalog_ge (k:=7) (n:=10) (m:=6) (by decide) (by decide))
  intro k lt m eq
  by_contra no
  have ml : m ≤ 10 := by
    by_contra large
    have := Nat.factorial_lt_of_lt (by decide : 0 < 10) (by omega : 10 < m)
    have := Nat.le_mul_of_pos_left m.factorial k.factorial_pos
    omega
  have finiteCheck : ∀ i : Fin 10, 7 < i.val → ∀ j : Fin 11,
      Nat.factorial 10 ≠ i.val.factorial*j.val.factorial := by decide +kernel
  exact finiteCheck ⟨k,lt⟩ (show 7 < k by omega) ⟨m,by omega⟩ eq

/-- The extremum is different from one only if it is witnessed by an
actual factorization into two smaller factorials. The indices are ordered
so that the smoothness and gap estimates apply directly. -/
theorem witnesses {n : ℕ} (np : 1 < n) (bad : a n ≠ 1) :
    ∃ A B : ℕ, 2 ≤ A ∧ A ≤ B ∧ B < n ∧ n.factorial=A.factorial*B.factorial := by
  have lower : 1 ≤ a n := catalog_ge (k:=1) np (m:=n) (by simp)
  have w : ∃ k : ℕ, k < n ∧ 1 < k ∧ ∃ m : ℕ, n.factorial=k.factorial*m.factorial := by
    by_contra none
    push_neg at none
    have bound : a n ≤ 1 := catalog_le fun k lt m eq => by
      by_contra neg
      exact none k lt (by omega) m eq
    omega
  obtain ⟨k,kn,kp,m,eq⟩ := w
  have large : 2 ≤ k.factorial := by simpa using Nat.factorial_le (show 2 ≤ k by omega)
  have mp : 2 ≤ m := by
    by_contra small
    have one : m.factorial=1 := by interval_cases m <;> decide
    have lt := Nat.factorial_lt_of_lt (by omega : 0 < k) kn
    rw [one,Nat.mul_one] at eq
    omega
  have mn : m < n := by
    by_contra big
    have ord := Nat.factorial_le (by omega : n ≤ m)
    have pos := Nat.factorial_pos m
    nlinarith only [eq,ord,Nat.mul_le_mul_right m.factorial large,pos]
  rcases le_total k m with h|h
  · exact ⟨k,m,kp,h,mn,eq⟩
  · exact ⟨m,k,mp,h,kn,by rwa [Nat.mul_comm]⟩

/-- The value of the OEIS sequence equals one on a set of natural density
one. We count its exceptional values from index two, including the
factorial indices and the known exceptional index ten. -/
theorem exceptional_density :
    Tendsto (fun X : ℕ => (((Icc 2 X).filter (fun n => a n ≠ 1)).card:ℝ)/X) atTop (𝓝 0) := by
  apply quadratic_log_smooth_density
  · intro X n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨by omega,hi⟩
  · intro X n hn p prime div
    obtain ⟨mem,bad⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    obtain ⟨A,B,ap,ab,bn,eq⟩ := witnesses lo bad
    have mono := Nat.log_mono_right (b:=2) hi
    exact (smooth_index ap ab bn eq prime div).trans (Nat.mul_le_mul (by omega) (by omega))

end FactorialProducts

namespace FactorialProducts
open Nat

theorem descending {N A B : ℕ} (bn : B ≤ N) :
    N.factorial=A.factorial*B.factorial ↔ N.descFactorial (N-B)=A.factorial := by
  have id := Nat.factorial_mul_descFactorial (Nat.sub_le N B)
  rw [show N-(N-B)=B by omega] at id
  constructor
  · intro eq
    rw [eq,Nat.mul_comm A.factorial B.factorial] at id
    exact Nat.eq_of_mul_eq_mul_left B.factorial_pos id
  · intro eq
    rw [← id,eq,Nat.mul_comm]

theorem descending_two (N : ℕ) : N.descFactorial 2=N*(N-1) := by
  rw [show 2=1+1 by decide,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.mul_comm]

end FactorialProducts

namespace OMA.R_oeis_a359945_R1
open Nat FactorialProducts OMA.S_oeis_a359945

/-- When the two largest factorial indices differ by two, their quotient
is the product of two consecutive integers. -/
def H1 : Prop := ∀ N A : ℕ, 2 ≤ A → A ≤ N-2 →
    N*(N-1)=A.factorial → N=10 ∨ ∃ k : ℕ, N=k.factorial

/-- For longer products only short descending intervals and a logarithmic
window for the smaller index survive. Every prime factor of N must obey
the quadratic-log bound. -/
def H2 : Prop := ∀ N A d : ℕ, 3 ≤ d → d ≤ A → A ≤ N-d →
    d ≤ (Nat.log 2 N+1)*(2*Nat.log 2 N+1) →
    A-d ≤ 2*Nat.log 2 N+1 →
    (∀ p : ℕ, p.Prime → p ∣ N → p ≤ (Nat.log 2 N+2)*(2*Nat.log 2 N+1)) →
    N.descFactorial d=A.factorial → N=10 ∨ ∃ k : ℕ, N=k.factorial

theorem necessary (whole : type_of% @OMA.S_oeis_a359945.main) : H1 ∧ H2 := by
  have result (N A d : ℕ) (dp : 0 < d) (ap : 2 ≤ A) (ab : A ≤ N-d)
      (raw : N.descFactorial d=A.factorial) : N=10 ∨ ∃ k : ℕ, N=k.factorial := by
    by_contra none
    push_neg at none
    have dn : d ≤ N := by omega
    have eq := (descending (A:=A) (Nat.sub_le N d)).mpr (by rwa [show N-(N-d)=d by omega])
    have ge := catalog_ge (k:=A) (by omega : A < N) eq
    have one := (whole.2 N (by omega) none.1).2 (by simpa using none.2)
    omega
  constructor
  · intro N A ap ab eq
    exact result N A 2 (by decide) ap ab (by rwa [descending_two])
  · intro N A d dp da ab _ _ _ eq
    exact result N A d (by omega) (by omega) ab eq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359945.main := by
  intro near far
  refine ⟨ten_value,?_⟩
  intro N np nten
  refine ⟨factorial_values np,?_⟩
  intro nf
  by_contra bad
  have nn : 1 < N := by
    by_contra small
    exact nf ⟨1,by rw [show N=1 by omega]; decide⟩
  obtain ⟨A,B,ap,ab,bn,eq⟩ := witnesses nn bad
  let d := N-B
  have dp : 0 < d := by dsimp [d];omega
  have rest : N-d=B := by dsimp [d];omega
  have quotient : N.descFactorial d=A.factorial := (descending bn.le).mp eq
  have bound := factorial_gap ap ab bn eq
  change d ≤ A ∧ A-d ≤ 2*Nat.log 2 N+1 ∧
    d ≤ (Nat.log 2 N+1)*(2*Nat.log 2 N+1) ∧ N ∣ A.factorial at bound
  have outcome : N=10 ∨ ∃ k : ℕ, N=k.factorial := by
    rcases (show d=1 ∨ d=2 ∨ 3 ≤ d by omega) with one|two|more
    · exact Or.inr ⟨A,by simpa [one] using quotient⟩
    · apply near N A ap (by rwa [← two,rest])
      rwa [two,descending_two] at quotient
    · exact far N A d more bound.1 (by rwa [rest]) bound.2.2.1 bound.2.1
        (fun p prime div => smooth_index ap ab bn eq prime div) quotient
  exact outcome.elim nten nf

end OMA.R_oeis_a359945_R1
