import OMAStatements.S_oeis_a372710
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics



namespace Conjectures.DivisorRows
export OMA.S_oeis_a372710 (mass row square triangle)
end Conjectures.DivisorRows

namespace Conjectures.DivisorRows
open Finset

def factorAllowance : ℕ := 65536^16

private theorem exponent_small (e : ℕ) : (e+1)^4 ≤ 65536*2^e := by
  by_cases h : e < 8
  · interval_cases e <;> decide
  · obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 8 ≤ e)
    clear h
    induction r with
    | zero => decide
    | succ r ih =>
      change (8+r+1+1)^4 ≤ 65536*2^((8+r)+1)
      rw [pow_succ 2]
      have u : (8+r+1+1)^4 ≤ 2*(8+r+1)^4 := by
        calc
          _ ≤ (8+r+1+1)^4+(r^4+32*r^3+372*r^2+1832*r+3122) := Nat.le_add_right _ _
          _ = _ := by ring
      omega

private theorem prime_factor_bound (p e : ℕ) (hp : p.Prime) :
    (e+1)^4 ≤ (if p < 16 then 65536 else 1)*p^e := by
  split
  · exact (exponent_small e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _))
  · rename_i large
    rw [one_mul]
    calc
      _ ≤ (2^e)^4 := Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self)) _
      _ = 16^e := by rw [← pow_mul,Nat.mul_comm, pow_mul];norm_num
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) _

theorem divisor_fourth (m : ℕ) : m.divisors.card^4 ≤ factorAllowance*m := by
  classical
  rcases eq_or_ne m 0 with rfl|pos
  · simp
  have fac : ∏ p∈m.primeFactors,p^m.factorization p=m := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self pos
  have small : (m.primeFactors.filter (· < 16)).card ≤ 16 := by
    apply le_trans (Finset.card_le_card (t:=range 16) ?_) (by simp)
    intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  calc
    _ = ∏ p∈m.primeFactors,(m.factorization p+1)^4 := by rw [Nat.card_divisors pos,prod_pow]
    _ ≤ ∏ p∈m.primeFactors,((if p < 16 then 65536 else 1)*p^m.factorization p) :=
      Finset.prod_le_prod' (fun p hp => prime_factor_bound p _ (Nat.prime_of_mem_primeFactors hp))
    _ = 65536^(m.primeFactors.filter (· < 16)).card*m := by
      rw [prod_mul_distrib,fac,← prod_filter];simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)

theorem box_divisors {m n : ℕ} (h : m ≤ n*n) :
    m.divisors.card ≤ factorAllowance*(n.sqrt+1) := by
  have C : 1 ≤ factorAllowance := by decide
  have one := divisor_fourth m
  have sqr : n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
  have bound : m.divisors.card^4 ≤ (factorAllowance*(n.sqrt+1))^4 := calc
    _ ≤ factorAllowance*m := one
    _ ≤ factorAllowance*(n*n) := Nat.mul_le_mul_left _ h
    _ ≤ factorAllowance*((n.sqrt+1)^2*(n.sqrt+1)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul sqr.le sqr.le)
    _ ≤ _ := by
      have powle : factorAllowance ≤ factorAllowance^4 := Nat.le_self_pow (by decide) _
      calc
        _ = factorAllowance*(n.sqrt+1)^4 := by ring
        _ ≤ factorAllowance^4*(n.sqrt+1)^4 := Nat.mul_le_mul_right _ powle
        _ = _ := (mul_pow ..).symm
  exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp bound

end Conjectures.DivisorRows



namespace Conjectures.DivisorRows
open Finset

def count (m : ℕ) := m.divisors.card
def diagonal (f : ℕ → ℕ) (n : ℕ) := ∑ j∈range n,f ((j+1)*(j+1))

theorem half_identity (f : ℕ → ℕ) (n : ℕ) : 2*triangle f n=square f n+diagonal f n := by
  induction n with
  | zero => simp [triangle,square,diagonal]
  | succ n ih =>
    have box : square f (n+1)=square f n+2*(∑ k∈range n, f ((n+1)*(k+1)))+f ((n+1)*(n+1)) := by
      simp only [square,sum_range_succ,sum_add_distrib]
      rw [show (∑ j∈range n,f ((j+1)*(n+1)))=∑ j∈range n,f ((n+1)*(j+1)) by
        apply sum_congr rfl;intro j _;rw [Nat.mul_comm]]
      omega
    rw [box]
    change 2*(∑ j∈range (n+1),row f (j+1))=square f n+_+_+(∑ j∈range (n+1),f ((j+1)*(j+1)))
    rw [sum_range_succ,sum_range_succ]
    change 2*(triangle f n+row f (n+1))=square f n+_+_+(diagonal f n+_)
    rw [row,sum_range_succ]
    omega

theorem mass_le (m : ℕ) : mass m ≤ m*count m := calc
  _ ≤ ∑ _∈m.divisors,m := sum_le_sum (fun _ h => Nat.divisor_le h)
  _ = _ := by simp [count,Nat.mul_comm]

theorem mass_self {m : ℕ} (h : 0 < m) : m ≤ mass m :=
  single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ h.ne')

theorem square_mass_lower (n : ℕ) : n^4 ≤ 4*square mass n := by
  let s:=∑ i∈range n,(i+1)
  have sum_twice (m : ℕ) : 2*(∑ i∈range m,(i+1))=m*(m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ];nlinarith
  have le : n*n ≤ 2*s := by rw [sum_twice];nlinarith
  have square_le : s*s ≤ square mass n := calc
    _ = ∑ j∈range n,∑ k∈range n,(j+1)*(k+1) := by simp only [s,Finset.sum_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro k _;exact Nat.mul_comm _ _
    _ ≤ _ := sum_le_sum fun j _ => sum_le_sum fun k _ => mass_self (by positivity)
  calc
    _ = (n*n)*(n*n) := by ring
    _ ≤ (2*s)*(2*s) := Nat.mul_le_mul le le
    _ = 4*(s*s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ square_le

def cap (n : ℕ) := factorAllowance*(n.sqrt+1)

theorem count_cap {j k n : ℕ} (hj : j ≤ n) (hk : k ≤ n) : count (j*k) ≤ cap n :=
  box_divisors (Nat.mul_le_mul hj hk)

theorem mass_cap {j k n : ℕ} (hj : j ≤ n) (hk : k ≤ n) : mass (j*k) ≤ n^2*cap n :=
  (mass_le _).trans (Nat.mul_le_mul (by simpa [pow_two] using Nat.mul_le_mul hj hk) (count_cap hj hk))

theorem row_le_cap (f : ℕ → ℕ) (n b : ℕ) (h : ∀ j ≤ n, ∀ k ≤ n, f (j*k) ≤ b) :
    row f n ≤ n*b ∧ diagonal f n ≤ n*b := by
  constructor
  · calc
      _ ≤ ∑ _k∈range n,b := sum_le_sum fun k hk => h n le_rfl _ (mem_range.mp hk)
      _ = _ := by simp
  · calc
      _ ≤ ∑ _k∈range n,b := sum_le_sum fun k hk => h _ (mem_range.mp hk) _ (mem_range.mp hk)
      _ = _ := by simp

end Conjectures.DivisorRows



namespace Conjectures.DivisorRows
open Filter Topology

theorem cap_ratio : Tendsto (fun n : ℕ => (cap n:ℝ)/n) atTop (𝓝 0) := by
  have sq_inf : Tendsto (fun n : ℕ => (n.sqrt:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b^2)] with n hn
    exact Nat.le_sqrt.mpr (by simpa [pow_two] using hn)
  have upper : Tendsto (fun n : ℕ => (2*(factorAllowance:ℝ))*(n.sqrt:ℝ)⁻¹) atTop (𝓝 0) :=
    by simpa using (tendsto_inv_atTop_zero.comp sq_inf).const_mul (2*(factorAllowance:ℝ))
  apply squeeze_zero' _ _ upper
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ns : 0 < n.sqrt := Nat.le_sqrt.mpr (by simpa using hn)
    have nr : (0:ℝ) < n := by exact_mod_cast hn
    have sr : (0:ℝ) < n.sqrt := by exact_mod_cast ns
    rw [← div_eq_mul_inv,div_le_div_iff₀ nr sr]
    have s2 : n.sqrt*n.sqrt ≤ n := Nat.sqrt_le n
    have s1 := Nat.sqrt_le_self n
    have h : cap n*n.sqrt ≤ 2*factorAllowance*n := calc
      _ = factorAllowance*(n.sqrt*n.sqrt+n.sqrt) := by unfold cap;ring
      _ ≤ factorAllowance*(n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add s2 s1)
      _ = _ := by ring
    exact_mod_cast h

theorem negligible (x y : ℕ → ℕ) (c : ℕ)
    (h : ∀ n, x n*n ≤ c*cap n*y n) :
    Tendsto (fun n : ℕ => (x n:ℝ)/y n) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (by simpa using cap_ratio.const_mul (c:ℝ))
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    by_cases hy : y n=0
    · simp [hy];positivity
    · have pos : (0:ℝ)<y n := by exact_mod_cast Nat.pos_of_ne_zero hy
      have nr : (0:ℝ)<n := by exact_mod_cast hn
      rw [← mul_div_assoc,div_le_div_iff₀ pos nr]
      exact_mod_cast h n

theorem weighted_negligible (x : ℕ → ℕ) (h : ∀ n,x n ≤ n*(n^2*cap n))
    (y : ℕ → ℕ) (c : ℕ) (lower : ∀ n,n^4 ≤ c*y n) :
    Tendsto (fun n : ℕ => (x n:ℝ)/y n) atTop (𝓝 0) := by
  apply negligible _ _ c
  intro n
  calc
    _ ≤ (n*(n^2*cap n))*n := Nat.mul_le_mul_right _ (h n)
    _ = cap n*n^4 := by ring
    _ ≤ cap n*(c*y n) := Nat.mul_le_mul_left _ (lower n)
    _ = _ := by ring

theorem cumulative (f : ℕ → ℕ)
    (pos : ∀ n, 0 < n → 0 < square f n)
    (small : Tendsto (fun n : ℕ => (diagonal f n:ℝ)/square f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (triangle f n:ℝ)/square f n) atTop (𝓝 (1/2:ℝ)) := by
  have lim:=((tendsto_const_nhds (x:=(1:ℝ))).add small).div_const 2
  apply (by simpa using lim : Tendsto (fun n : ℕ => (1+(diagonal f n:ℝ)/square f n)/2) atTop (𝓝 (1/2:ℝ))).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (square f n : ℝ)≠0 := by exact_mod_cast (pos n hn).ne'
  have id : 2*(triangle f n:ℝ)=(square f n:ℝ)+(diagonal f n:ℝ) := by exact_mod_cast half_identity f n
  field_simp
  linarith

end Conjectures.DivisorRows



namespace Conjectures.DivisorRows
open Filter Topology

theorem mass_limits :
    Tendsto (fun n : ℕ => (row mass n:ℝ)/square mass n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (row mass n:ℝ)/(n:ℝ)^4) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (triangle mass n:ℝ)/square mass n) atTop (𝓝 (1/2:ℝ)) := by
  have h (n : ℕ) := row_le_cap mass n (n^2*cap n) (fun _ hj _ hk => mass_cap hj hk)
  refine ⟨weighted_negligible _ (fun n => (h n).1) _ 4 square_mass_lower,?_,?_⟩
  · have hz:=weighted_negligible _ (fun n => (h n).1)
      (fun n => n^4) 1 (fun n => by simp)
    change Tendsto (fun n : ℕ => (row mass n:ℝ)/((n^4:ℕ):ℝ)) atTop (𝓝 0) at hz
    simpa only [Nat.cast_pow] using hz
  · apply cumulative _ _ (weighted_negligible _ (fun n => (h n).2) _ 4 square_mass_lower)
    intro n hn
    have pos : 0 < n^4 := by positivity
    have := square_mass_lower n
    omega

end Conjectures.DivisorRows

theorem OMA.solution : type_of% @OMA.S_oeis_a372710.main := Conjectures.DivisorRows.mass_limits
