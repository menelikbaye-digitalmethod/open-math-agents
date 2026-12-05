import OMAStatements.S_oeis_a081885

/-!
# Mean stopping time for approximate squaring

Benoit Cloitre's A081885 conjecture concerns the mean time to reach an integer
from n + 1/2^m under x ↦ x⌈x⌉. Lagarias and Sloane established the denominator-two
stopping time, arithmetic progression descriptions of finite trajectories, and
existence of limiting stopping-time distributions in *Approximate Squaring*,
Experimental Mathematics 13 (2004), Theorems 1–3.
https://arxiv.org/abs/math/0309389

Here a direct calculation with dyadic lifts gives the mean for each finite cutoff
and the lower bound m+1 for the lower limit of the full means. For a live
denominator 2^j the quantity j+1 loses exactly one unit on average per step.
The expected remainder after t steps is at most (m+1)(1−2⁻ᵐ)^t.
For m=1 Legendre's formula gives the exact finite sum as 2N minus the sum of
the binary digits of N. For m≥2 the two remaining questions bound the contributions
of unusually long waits up to the first denominator drop and after that drop.

Source https://oeis.org/A081885. Statement credited to @Dugongue.
Lean reduction by @vick33 (Codex, gpt-6.2-astra).
-/

namespace OMA.R_oeis_a081885_R1
open OMA.S_oeis_a081885 Finset Filter

/-- Long waits before the first strict denominator drop give negligible mean excess. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ, ∀ᶠ N in atTop,
  (∑ n ∈ Icc 1 N, ((min (b n m) (sInf {t : ℕ | (step^[t] ((n:ℚ)+1/(2:ℚ)^m)).den < 2^m}) - cutoff : ℕ):ℝ)) / N ≤ ε

/-- Long waits following the first strict denominator drop give negligible mean excess. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ, ∀ᶠ N in atTop,
  (∑ n ∈ Icc 1 N, ((b n m - min (b n m) (sInf {t : ℕ | (step^[t] ((n:ℚ)+1/(2:ℚ)^m)).den < 2^m}) - cutoff : ℕ):ℝ)) / N ≤ ε

private theorem quad_mod_inj (B C A e : ℕ) (hB : Even B) (hC : Odd C) {x y : ℕ}
    (h : A+C*x+B*x^2 ≡ A+C*y+B*y^2 [MOD 2^e]) : x ≡ y [MOD 2^e] := by
  let z := C+B*(x+y)
  have hz : Odd z := hC.add_even (hB.mul_right _)
  have hc : Nat.gcd (2^e) z = 1 := ((Nat.coprime_two_right.mpr hz).pow_right e).symm
  have h' : A+x*z ≡ A+y*z [MOD 2^e] := by
    convert h.add_right (B*x*y) using 1 <;> dsimp [z] <;> ring
  exact (h'.add_left_cancel' A).cancel_right_of_coprime hc

private theorem quad_permutation_sum (B C A e : ℕ) (hB : Even B) (hC : Odd C)
    (f : ℕ → ℚ) (hf : ∀ n, f (n % 2^e) = f n) :
    ∑ k ∈ range (2^e), f (A+C*k+B*k^2) = ∑ k ∈ range (2^e), f k := by
  let π (k : Fin (2^e)) : Fin (2^e) := ⟨(A+C*k+B*(k:ℕ)^2) % 2^e,Nat.mod_lt _ (by positivity)⟩
  have hπ : Function.Injective π := by
    intro x y hh
    have h := quad_mod_inj B C A e hB hC (congrArg Fin.val hh : (A+C*x+B*(x:ℕ)^2) % 2^e = _)
    exact Fin.ext (h.eq_of_lt_of_lt x.isLt y.isLt)
  let eqv := Equiv.ofBijective π ⟨hπ,Finite.injective_iff_surjective.mp hπ⟩
  rw [← @Fin.sum_univ_eq_sum_range _ _ (fun k => f (A+C*k+B*k^2)),← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ k : Fin (2^e), f (eqv k) := by
      apply sum_congr rfl
      intro k _
      exact (hf _).symm
    _ = _ := Equiv.sum_comp eqv (fun k => f k)

theorem power_factor (r : ℕ) : ∃ u : ℕ, Odd u ∧ r+1=2^(padicValNat 2 (r+1))*u := by
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r+1 ≠ 0)
  have hu0 : u ≠ 0 := by intro hz; simp [hz] at he
  have ho : ¬ 2 ∣ u := by obtain ⟨j,hj⟩ := hu; omega
  refine ⟨u,hu,?_⟩
  rw [he,padicValNat.mul (by positivity) hu0,padicValNat.pow,padicValNat.self (by decide),
    padicValNat.eq_zero_of_not_dvd ho,mul_one,add_zero]

private theorem sum_blocks {R : Type*} [AddCommMonoid R] (D K : ℕ) (f : ℕ → R) :
    ∑ n ∈ range (D*K), f n = ∑ r ∈ range D, ∑ k ∈ range K, f (r+D*k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib,Nat.add_comm (D*K)]

private theorem sum_val_two (m : ℕ) :
    ∑ r ∈ range (2^m), (padicValNat 2 (r+1):ℚ) = (2:ℚ)^m-1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',sum_blocks]
    have ho (k : ℕ) : padicValNat 2 (2*k+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have he (k : ℕ) : padicValNat 2 (1+2*k+1) = 1+padicValNat 2 (k+1) := by
      rw [show 1+2*k+1=2*(k+1) by omega,padicValNat.mul (by decide) (by omega),padicValNat.self (by decide)]
    simp [sum_range_succ,ho,he,ih,sum_add_distrib,pow_succ]
    ring

private theorem step_nat (n : ℕ) : step (n:ℚ) = (↑(n*n):ℚ) := by simp [step]

private theorem iterate_nat (t n : ℕ) : ∃ l : ℕ, step^[t] (n:ℚ) = l := by
  induction t generalizing n with
  | zero => exact ⟨n,rfl⟩
  | succ t ih => rw [Function.iterate_succ_apply,step_nat]; exact ih _

private theorem contract_nonneg (M : ℕ) : 0 ≤ 1-1/(2:ℚ)^M := by
  have h : (1:ℚ) ≤ 2^M := one_le_pow₀ (by decide)
  exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (2:ℚ)^M)).mpr h)

private theorem sum_first {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    ∑ k ∈ Icc 1 N, f k = ∑ j ∈ range N, f (j+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]

private theorem integral_iterate {x : ℚ} (h : x.den=1) (t : ℕ) : (step^[t] x).den=1 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    let q := step^[t] x
    have he : (q.num:ℚ)=q := Rat.coe_int_num_of_den_eq_one ih
    rw [Function.iterate_succ_apply']
    change (step q).den=1
    have hstep (z : ℤ) : step (z:ℚ) = (↑(z*z):ℚ) := by simp [step]
    rw [←he,hstep,Rat.den_intCast]

private theorem squeeze_envelopes (g : ℕ → ℝ) (hg : ∀ N, 0 ≤ g N)
    (G : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (hv : Tendsto v atTop (nhds 0))
    (hG : ∀ s, Tendsto (G s) atTop (nhds (v s)))
    (hb : ∀ s N, g N ≤ G s N) : Tendsto g atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun N => ha.trans_le (hg N))
  · intro a ha
    obtain ⟨s,hs⟩ := (hv.eventually_lt_const ha).exists
    filter_upwards [(hG s).eventually_lt_const hs] with N hN
    exact (hb s N).trans_lt hN

set_option maxHeartbeats 4000000 in
/-- For every positive m, the empirical mean clipped at t tends to m+1−R(t,m).
The remainder is nonnegative and bounded geometrically in t, so the iterated
limit of the clipped means is m+1. This uses the zero convention for nonterminating
orbits in the statement's definition of b. -/
theorem clipped_means :
    ∃ R : ℕ → ℕ → ℚ,
      (∀ m : ℕ, Tendsto (fun t => (R t m:ℝ)) atTop (nhds 0)) ∧
      (∀ m t : ℕ, 0 ≤ R t m ∧ R t m ≤ (1-1/(2:ℚ)^m)^t*(m+1)) ∧
      ∀ m t : ℕ, 0 < m →
        Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ((min t (b n m):ℕ):ℝ))/N)
          atTop (nhds ((m:ℝ)+1-(R t m:ℝ))) := by
  let start (m a n : ℕ) : ℚ := n + a/(2:ℚ)^m

  have start_ceil (m a n : ℕ) (ha : 0 < a) (hb : a < 2^m) :
      ⌈start m a n⌉ = (n:ℤ)+1 := by
    unfold start
    rw [Int.ceil_natCast_add]
    congr 1
    apply Int.ceil_eq_iff.mpr
    constructor
    · simp; positivity
    · apply (div_le_one (by positivity)).mpr
      exact_mod_cast hb.le

  have start_step (m a r k : ℕ) (ha : 0 < a) (hb : a < 2^m) :
      step (start m a (r+2^m*k)) =
        ((2^m*(2*r+1)+a)*k+(2^m)^2*k^2 : ℕ) +
         (((2^m*r+a)*(r+1):ℕ):ℚ)/(2:ℚ)^m := by
    rw [step,start_ceil m a _ ha hb]
    unfold start
    push_cast
    field_simp
    ring

  let child (m r : ℕ) := m-padicValNat 2 (r+1)

  let Valid (m a : ℕ) : Prop := (m=0 ∧ a=0) ∨ (0 < m ∧ 0 < a ∧ a < 2^m ∧ Odd a)

  have lift_data (m a r : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : a < 2^m) (ho : Odd a) (hr : r < 2^m) :
      ∃ a' A : ℕ, Valid (child m r) a' ∧ ∀ k : ℕ,
        step (start m a (r+2^m*k)) =
          start (child m r) a' (A+(2^m*(2*r+1)+a)*k+(2^m)^2*k^2) := by
    let e := padicValNat 2 (r+1)
    let j := child m r
    obtain ⟨u,hu,heu⟩ := power_factor r
    have hpow : 2^e ≤ 2^m := (Nat.le_of_dvd (by omega : 0 < r+1) ⟨u,heu⟩).trans (by omega)
    have hem : e ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hj : j+e=m := by dsimp [j,child,e]; omega
    let t := (2^m*r+a)*u
    have h2 : 2 ∣ (2:ℕ)^m := dvd_pow_self _ (by omega)
    have ht : Odd t := ((Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 r))).add_odd ho).mul hu
    refine ⟨t%2^j,t/2^j,?_,?_⟩
    · by_cases hz : j = 0
      · left; exact ⟨hz,by rw [hz,pow_zero,Nat.mod_one]⟩
      · right
        have ho' : Odd (t%2^j) := by
          rw [Nat.odd_iff,Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hz)]
          exact Nat.odd_iff.mp ht
        exact ⟨by omega,by obtain ⟨l,hl⟩ := ho'; omega,Nat.mod_lt _ (by positivity),ho'⟩
    · intro k
      rw [start_step m a r k ha hb]
      have heq : (2^m*r+a)*(r+1) = 2^e*t := by rw [heu]; dsimp [t,e]; ring
      have hdec := Nat.div_add_mod t (2^j)
      rw [heq]
      change _ = start j (t%2^j) _
      unfold start
      have hx : ((2^e*t:ℕ):ℚ)/(2:ℚ)^m = (t:ℚ)/2^j := by
        push_cast
        rw [←hj,pow_add]
        field_simp
      rw [hx]
      push_cast
      have hdec' : (2:ℚ)^j*(↑(t/2^j):ℚ)+↑(t%2^j) = t := by exact_mod_cast hdec
      field_simp
      nlinarith only [hdec']

  have start_den (m a n : ℕ) (hv : Valid m a) : (start m a n).den = 2^m := by
    rcases hv with ⟨rfl,rfl⟩|⟨hm,_,_,ho⟩
    · simp [start]
    · have he : Odd (2^m*n+a) := by
        have hd : 2 ∣ (2:ℕ)^m := dvd_pow_self _ (by omega)
        exact (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd n))).add_odd ho
      have hc : (2^m*n+a).Coprime (2^m) := (Nat.coprime_two_right.mpr he).pow_right m
      have h := @Rat.den_div_eq_of_coprime ((2^m*n+a:ℕ):ℤ) ((2^m:ℕ):ℤ) (by positivity) (show _ from hc)
      have ha : start m a n = (((2^m*n+a:ℕ):ℚ) / ((2^m:ℕ):ℚ)) := by
        unfold start; push_cast; field_simp
      rw [ha]
      simpa only [Int.cast_natCast,Nat.cast_inj] using h

  let BlockLaw (e : ℕ) (f : ℕ → ℚ) (v : ℚ) : Prop :=
    (∀ n, f (n%2^e)=f n) ∧ ∑ n ∈ range (2^e), f n=(2:ℚ)^e*v

  have blockConstant (e : ℕ) (v : ℚ) : BlockLaw e (fun _ => v) v := by
    refine ⟨fun _ => rfl,?_⟩
    simp

  have blockEnlarge {e E : ℕ} {f : ℕ → ℚ} {v : ℚ} (h : BlockLaw e f v) (he : e≤E) :
      BlockLaw E f v := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
    constructor
    · intro n
      rw [←h.1 (n%2^(e+d)),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : e≤e+d)),h.1]
    · rw [pow_add,sum_blocks]
      calc
        _ = ∑ r ∈ range (2^e), (2:ℚ)^d*f r := by
          apply sum_congr rfl
          intro r hr
          have heq (k : ℕ) : f (r+2^e*k) = f r := by
            rw [←h.1 (r+2^e*k),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hr)]
          simp [heq]
        _ = _ := by rw [←mul_sum,h.2,pow_add]; ring

  let kernel (m : ℕ) (v : ℕ → ℚ) : ℚ :=
    if m=0 then v 0 else (∑ r ∈ range (2^m), v (child m r)) / 2^m

  have one_step_law (m a e : ℕ) (hv : Valid m a) (F : ℚ → ℚ) (v : ℕ → ℚ)
      (hi : ∀ n : ℕ, F n = v 0)
      (hl : ∀ j ≤ m, ∀ a', Valid j a' → BlockLaw e (fun n => F (start j a' n)) (v j)) :
      BlockLaw (m+e) (fun n => F (step (start m a n))) (kernel m v) := by
    rcases hv with ⟨rfl,rfl⟩|⟨hm,ha,hb,ho⟩
    · have he (n : ℕ) : step (start 0 0 n) = (↑(n*n):ℚ) := by simp [step,start]
      simpa only [he,hi,kernel,if_true] using blockConstant (0+e) (v 0)
    let f := fun n => F (step (start m a n))
    have live (r : ℕ) (hr : r < 2^m) :
        (∀ k, f (r+2^m*(k%2^e)) = f (r+2^m*k)) ∧
        ∑ k ∈ range (2^e), f (r+2^m*k) = (2:ℚ)^e*v (child m r) := by
      obtain ⟨a',A,had,hs⟩ := lift_data m a r hm ha hb ho hr
      have hchild := hl (child m r) (Nat.sub_le _ _) a' had
      have hhB : Even ((2^m)^2 : ℕ) := by
        exact (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : m ≠0)))).pow_of_ne_zero (by decide)
      have hhC : Odd (2^m*(2*r+1)+a) := by
        exact (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd
          (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : m ≠0)) _))).add_odd ho
      simp only [f,hs]
      constructor
      · intro k
        have h := Nat.mod_modEq k (2^e)
        let C := 2^m*(2*r+1)+a
        let B := (2^m)^2
        have eq : A+C*(k%2^e)+B*(k%2^e)^2 ≡ A+C*k+B*k^2 [MOD 2^e] :=
          ((h.mul_left C).add_left A).add ((h.pow 2).mul_left B)
        exact (hchild.1 _).symm.trans ((congrArg (fun n => F (start _ a' n)) eq).trans (hchild.1 _))
      · exact (quad_permutation_sum _ _ A e hhB hhC _ hchild.1).trans hchild.2
    constructor
    · intro n
      change f (n%2^(m+e))=f n
      rw [pow_add,Nat.mod_mul]
      exact ((live _ (Nat.mod_lt n (by positivity))).1 _).trans (congrArg f (Nat.mod_add_div n (2^m)))
    · change ∑ n ∈ range (2^(m+e)), f n = _
      rw [pow_add,sum_blocks]
      calc
        _ = ∑ r ∈ range (2^m), (2:ℚ)^e*v (child m r) :=
          sum_congr rfl (fun r hr => (live r (mem_range.mp hr)).2)
        _ = _ := by unfold kernel; rw [←mul_sum,if_neg (by omega),pow_add]; field_simp

  let value (m : ℕ) : ℚ := if m=0 then 0 else m+1

  have child_properties (m r : ℕ) (hr : r < 2^m) :
      padicValNat 2 (r+1) ≤ m ∧ (child m r=0 ↔ r+1=2^m) := by
    obtain ⟨u,_,heu⟩ := power_factor r
    have hpow : 2^(padicValNat 2 (r+1)) ≤ r+1 := Nat.le_of_dvd (by omega) ⟨u,heu⟩
    have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans (by omega : r+1 ≤ 2^m))
    refine ⟨he,?_⟩
    constructor
    · intro hz
      have hh : padicValNat 2 (r+1)=m := by dsimp [child] at hz; omega
      rw [hh] at hpow
      omega
    · intro hh
      simp [child,hh]

  have expected_value_drop {m : ℕ} (hm : 0 < m) : kernel m value = m := by
    have hp : 0 < (2:ℕ)^m := by positivity
    have hi (r : ℕ) : r+1=2^m ↔ r=2^m-1 := by omega
    have hl : 2^m-1 < 2^m := by omega
    have hs : ∑ r ∈ range (2^m), (if r+1=2^m then (1:ℚ) else 0) = 1 := by simp [hi,hl]
    have he (r : ℕ) (hr : r ∈ range (2^m)) :
        value (child m r) = (m:ℚ)+1 - (padicValNat 2 (r+1):ℚ) - (if r+1=2^m then 1 else 0) := by
      obtain ⟨h1,h2⟩ := child_properties m r (mem_range.mp hr)
      by_cases hz : child m r=0
      · have hb : m=padicValNat 2 (r+1) := by dsimp [child] at hz; omega
        rw [hz,if_pos (h2.mp hz),←hb]; simp [value]
      · unfold value
        rw [if_neg hz,if_neg (mt h2.mpr hz)]
        unfold child
        rw [Nat.cast_sub h1]
        ring
    unfold kernel
    rw [if_neg (by omega),sum_congr rfl he]
    simp only [sum_sub_distrib,hs,sum_val_two,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring

  let wealth (x : ℚ) : ℚ := if x.den=1 then 0 else (padicValNat 2 x.den:ℚ)+1

  let liveCost (x : ℚ) : ℚ := if x.den=1 then 0 else 1

  let cap (t : ℕ) : ℚ → ℚ := Nat.rec (motive:=fun _ => ℚ → ℚ) (fun _ => 0) (fun _ f x => liveCost x + f (step x)) t
  have capZero (x : ℚ) : cap 0 x = 0 := rfl
  have capNext (t : ℕ) (x : ℚ) : cap (t+1) x = liveCost x + cap t (step x) := rfl

  let score (t : ℕ) (x : ℚ) : ℚ := cap t x + wealth (step^[t] x)

  let residual (t : ℕ) : ℕ → ℚ := Nat.rec (motive:=fun _ => ℕ → ℚ) value (fun _ f m => kernel m f) t
  have resZero (m : ℕ) : residual 0 m = value m := rfl
  have resNext (t m : ℕ) : residual (t+1) m = kernel m (residual t) := rfl

  have wealth_start {m a : ℕ} (h : Valid m a) (n : ℕ) : wealth (start m a n) = value m := by
    simp [wealth,value,start_den _ _ _ h]

  have cap_nat (t n : ℕ) : cap t n=0 := by
    induction t generalizing n with
    | zero => rfl
    | succ t ih => rw [capNext,step_nat,ih]; simp [liveCost]

  have residual_zero (t : ℕ) : residual t 0=0 := by
    induction t with
    | zero => rfl
    | succ t ih => simpa [resNext,kernel] using ih

  have score_nat (t n : ℕ) : score t n=0 := by
    obtain ⟨l,h⟩ := iterate_nat t n
    simp [score,cap_nat,h,wealth]

  have blockAddConst (C : ℚ) {e : ℕ} {f : ℕ → ℚ} {v : ℚ}
      (hf : BlockLaw e f v) : BlockLaw e (fun n => C+f n) (C+v) := by
    refine ⟨fun n => congrArg (C+·) (hf.1 n),?_⟩
    simp [sum_add_distrib,hf.2,mul_add]

  have score_law (t m a : ℕ) (hv : Valid m a) :
      BlockLaw (m*t) (fun n => score t (start m a n)) (value m) := by
    induction t generalizing m a with
    | zero =>
      simpa [score,capZero,wealth_start hv] using blockConstant (m*0) (value m)
    | succ t ih =>
      have hh := one_step_law m a (m*t) hv (score t) value (by simpa [value] using score_nat t)
        (fun j hj a' hv' => @blockEnlarge (j*t) (m*t) (fun n => score t (start j a' n)) (value j) (ih j a' hv') (Nat.mul_le_mul_right t hj))
      rcases hv with ⟨rfl,rfl⟩|hlive
      · simpa [start,score_nat,value] using blockConstant (0*(t+1)) 0
      · have hm := hlive.1
        have he (n : ℕ) : score (t+1) (start m a n) = 1 + score t (step (start m a n)) := by
          simp [score,capNext,liveCost,start_den m a n (Or.inr hlive),hm.ne',Function.iterate_succ_apply,add_assoc]
        simpa only [he,Nat.mul_succ,Nat.add_comm (m*t) m,expected_value_drop hm,value,if_neg hm.ne',add_comm (1:ℚ)] using
          (@blockAddConst 1 (m+m*t) (fun n => score t (step (start m a n))) (kernel m value) hh)

  have residual_law (t m a : ℕ) (hv : Valid m a) :
      BlockLaw (m*t) (fun n => wealth (step^[t] (start m a n))) (residual t m) := by
    induction t generalizing m a with
    | zero => simpa [resZero,wealth_start hv] using blockConstant (m*0) (value m)
    | succ t ih =>
      have hh := one_step_law m a (m*t) hv (fun x => wealth (step^[t] x)) (residual t)
        (fun n => by obtain ⟨k,hk⟩ := iterate_nat t n; simp [hk,wealth,residual_zero])
        (fun j hj a' hv' => @blockEnlarge (j*t) (m*t) (fun n => wealth (step^[t] (start j a' n))) (residual t j) (ih j a' hv') (Nat.mul_le_mul_right t hj))
      simpa [Nat.mul_succ,Nat.add_comm (m*t) m,resNext,Function.iterate_succ_apply] using hh

  have kernel_nonneg {m : ℕ} {v : ℕ → ℚ} (hv : ∀ j ≤ m, 0 ≤ v j) : 0 ≤ kernel m v := by
    unfold kernel
    split
    · exact hv 0 (Nat.zero_le _)
    · apply div_nonneg _ (by positivity)
      exact sum_nonneg (fun r _ => hv _ (Nat.sub_le _ _))

  have kernel_contract {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M)
      {v : ℕ → ℚ} {B : ℚ} (hB : 0 ≤ B) (hz : v 0=0) (hv : ∀ j ≤ m, v j ≤ B) :
      kernel m v ≤ (1 - 1/(2:ℚ)^M)*B := by
    have hp : 0 < (2:ℕ)^m := by positivity
    have hsum : ∑ r ∈ range (2^m), (if r+1=2^m then B else 0) = B := by
      have hi (r : ℕ) : r+1=2^m ↔ r=2^m-1 := by omega
      simp [hi,show 2^m-1 < (2:ℕ)^m by omega]
    have hin (r : ℕ) (hr : r ∈ range (2^m)) :
        v (child m r) ≤ B-(if r+1=2^m then B else 0) := by
      split
      · rename_i hh
        rw [((child_properties m r (mem_range.mp hr)).2.mpr hh),hz]; simp
      · simpa using hv (child m r) (Nat.sub_le _ _)
    have htot := sum_le_sum hin
    simp only [sum_sub_distrib,hsum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at htot
    calc
      _ ≤ (1-1/(2:ℚ)^m)*B := by
        unfold kernel
        rw [if_neg hm.ne']
        apply (div_le_iff₀ (by positivity)).mpr
        convert htot using 1
        field_simp
      _ ≤ _ := by
        gcongr
        norm_num

  have residual_bounds (M t j : ℕ) (hj : j ≤ M) :
      0 ≤ residual t j ∧ residual t j ≤ (1-1/(2:ℚ)^M)^t*(M+1) := by
    induction t generalizing j with
    | zero =>
      simp only [resZero,value,pow_zero,one_mul]
      split
      · constructor <;> positivity
      · constructor
        · positivity
        · exact_mod_cast Nat.add_le_add_right hj 1
    | succ t ih =>
      have hB : 0 ≤ (1-1/(2:ℚ)^M)^t*(M+1) :=
        mul_nonneg (pow_nonneg (contract_nonneg M) t) (by positivity)
      constructor
      · exact kernel_nonneg (fun l hl => (ih l (hl.trans hj)).1)
      · rcases j.eq_zero_or_pos with rfl|hjp
        · rw [residual_zero (t+1)]; exact mul_nonneg (pow_nonneg (contract_nonneg M) _) (by positivity)
        · rw [resNext,pow_succ',mul_assoc]
          exact kernel_contract hjp hj hB (residual_zero t) (fun l hl => (ih l (hl.trans hj)).2)

  have residual_tends_zero (m : ℕ) : Tendsto (fun t => (residual t m:ℝ)) atTop (nhds 0) := by
    apply squeeze_zero (g:=fun t : ℕ => (1-1/(2:ℝ)^m)^t*(m+1))
      (fun t => by exact_mod_cast (residual_bounds m t m le_rfl).1)
      (fun t => by
        have h : (↑(residual t m):ℝ) ≤ ↑((1-1/(2:ℚ)^m)^t*(m+1)) := by exact_mod_cast (residual_bounds m t m le_rfl).2
        push_cast at h
        exact h)
    have ha : (0:ℝ) ≤ 1-1/2^m := by
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0<(2:ℝ)^m)).mpr (one_le_pow₀ (by norm_num)))
    have hb : 1-1/(2:ℝ)^m < 1 := sub_lt_self _ (by positivity)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).mul_const (m+1:ℝ)

  have blockShift {e : ℕ} {f : ℕ → ℚ} {v : ℚ} (h : BlockLaw e f v) :
      BlockLaw e (fun n => f (n+1)) v := by
    constructor
    · intro n
      have he := (Nat.mod_modEq n (2^e)).add_right 1
      exact (h.1 _).symm.trans ((congrArg f he).trans (h.1 _))
    · have hK := h.1 (2^e)
      rw [Nat.mod_self] at hK
      have hh := sum_range_succ' f (2^e)
      rw [sum_range_succ,←hK] at hh
      exact (add_right_cancel hh).symm.trans h.2

  let avg (f : ℕ → ℚ) (N : ℕ) : ℝ := (∑ k ∈ Icc 1 N, (f k:ℝ)) / N

  have blockTendsto {e : ℕ} {f : ℕ → ℚ} {v : ℚ} (h : BlockLaw e f v) :
      Tendsto (avg f) atTop (nhds (v:ℝ)) := by
    let D := 2^e
    let g (k : ℕ) := (f (k+1):ℝ)-(v:ℝ)
    have hh := blockShift h
    have h0 : ∑ k ∈ range D, g k = 0 := by
      dsimp [g,D]
      rw [sum_sub_distrib]
      have hv := congrArg ((↑):ℚ → ℝ) hh.2
      push_cast at hv
      simp [hv]
    have hp (r k : ℕ) : g (r+D*k)=g r := by
      have p1 := hh.1 (r+D*k)
      have p2 := hh.1 r
      rw [Nat.add_mul_mod_self_left] at p1
      exact congrArg (fun x : ℚ => (x:ℝ)-v) (p1.symm.trans p2)
    have hg (N : ℕ) : ∑ k ∈ range N, g k = ∑ k ∈ range (N%D), g k := by
      calc
        _ = ∑ k ∈ range (D*(N/D)+(N%D)), g k := by rw [Nat.div_add_mod]
        _ = (∑ k ∈ range (D*(N/D)),g k) + ∑ k ∈ range (N%D),g (D*(N/D)+k) := sum_range_add _ _ _
        _ = _ := by
          rw [sum_blocks]
          simp only [hp,sum_const,card_range,nsmul_eq_mul]
          rw [←mul_sum,h0,mul_zero,zero_add]
          exact sum_congr rfl (fun k _ => by rw [Nat.add_comm,hp])
    let B := ∑ k ∈ range D, |g k|
    have hb (N : ℕ) : |∑ k ∈ range N, g k| ≤ B := by
      rw [hg]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.mod_lt _ (by dsimp [D]; positivity)).le) (by intros; positivity))
    have ab : Tendsto (fun N : ℕ => |(∑ k ∈ range N, g k)/(N:ℝ)|) atTop (nhds 0) := by
      apply squeeze_zero (g:=fun N : ℕ => B/N) (fun _ => abs_nonneg _) _ (tendsto_natCast_atTop_atTop.const_div_atTop B)
      intro N
      rw [abs_div,show |(N:ℝ)| = (N:ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]
      exact div_le_div_of_nonneg_right (hb N) (Nat.cast_nonneg _)
    have hz : Tendsto (fun N : ℕ => (∑ k ∈ range N, g k)/(N:ℝ)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr ab
    have hlim := hz.add_const (v:ℝ)
    rw [zero_add] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
    dsimp [avg,g]
    rw [sum_first,sum_sub_distrib]
    simp [div_eq_mul_inv]
    field_simp
    ring

  have wealth_nonneg (x : ℚ) : 0 ≤ wealth x := by
    unfold wealth
    split <;> positivity

  have wealth_live {x : ℚ} (h : x.den ≠ 1) : 1 ≤ wealth x := by
    simp [wealth,h]

  have cap_succ (t : ℕ) (x : ℚ) : cap (t+1) x=cap t x+liveCost (step^[t] x) := by
    induction t generalizing x with
    | zero => simp [capNext,capZero]
    | succ t ih =>
      change liveCost x + cap (t+1) (step x) = (liveCost x+cap t (step x))+_
      rw [ih,Function.iterate_succ_apply]; ring

  have cap_le (t : ℕ) (x : ℚ) : cap t x ≤ t := by
    induction t generalizing x with
    | zero => simp [capZero]
    | succ t ih =>
      have hl : liveCost x ≤ 1 := by unfold liveCost; split <;> norm_num
      rw [capNext,Nat.cast_succ]
      linarith [ih (step x)]

  have cap_nonneg (t : ℕ) (x : ℚ) : 0 ≤ cap t x := by
    induction t generalizing x with
    | zero => rfl
    | succ t ih =>
      have h : 0 ≤ liveCost x := by unfold liveCost; split <;> norm_num
      exact add_nonneg h (ih _)

  let firstTime (x : ℚ) : ℕ := sInf {t : ℕ | (step^[t] x).den=1}

  have cap_of_hitting {x : ℚ} (hit : ∃ t : ℕ, (step^[t] x).den=1) (t : ℕ) :
      cap t x = (min t (firstTime x):ℕ) := by
    have hn : ({s : ℕ | (step^[s] x).den=1} : Set ℕ).Nonempty := hit
    have hr : (step^[firstTime x] x).den=1 := Nat.sInf_mem hn
    induction t with
    | zero => simp [capZero]
    | succ t ih =>
      rw [cap_succ,ih]
      by_cases ht : t < firstTime x
      · have hnt : (step^[t] x).den≠1 := fun hh => (not_le_of_gt ht) (Nat.sInf_le hh)
        simp [liveCost,hnt,min_eq_left (Nat.succ_le_of_lt ht),min_eq_left ht.le]
      · have hle : firstTime x ≤ t := by omega
        obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hle
        have hh : (step^[t] x).den=1 := by
          rw [hu,Nat.add_comm,Function.iterate_add_apply]
          exact integral_iterate hr _
        simp [liveCost,hh,min_eq_right hle,min_eq_right (Nat.le_succ_of_le hle)]

  have cap_gap (t s : ℕ) (x : ℚ) :
      0 ≤ cap t x - (min t (firstTime x):ℕ) ∧
        cap t x - (min t (firstTime x):ℕ) ≤ t * wealth (step^[s] x) := by
    by_cases hit : ∃ k : ℕ, (step^[k] x).den=1
    · rw [cap_of_hitting hit,sub_self]
      exact ⟨le_rfl,mul_nonneg (Nat.cast_nonneg t) (wealth_nonneg _)⟩
    · have he : {k : ℕ | (step^[k] x).den = 1} = ∅ := Set.eq_empty_of_forall_notMem (fun k hk => hit ⟨k,hk⟩)
      have hf : firstTime x=0 := by simp [firstTime,he]
      simp only [hf,Nat.min_zero,Nat.cast_zero,sub_zero]
      exact ⟨cap_nonneg _ _, (cap_le _ _).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (wealth_live (fun h => hit ⟨s,h⟩)))⟩

  have avg_mono {f g : ℕ → ℚ} (h : ∀ k, f k ≤ g k) (N : ℕ) : avg f N ≤ avg g N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact sum_le_sum (fun k _ => by exact_mod_cast h k)

  have avg_nonneg {f : ℕ → ℚ} (h : ∀ k, 0 ≤ f k) (N : ℕ) : 0 ≤ avg f N := by
    exact div_nonneg (sum_nonneg (fun k _ => by exact_mod_cast h k)) (Nat.cast_nonneg _)

  have avg_sub (f g : ℕ → ℚ) (N : ℕ) :
      avg (fun k => f k-g k) N = avg f N-avg g N := by simp [avg,sum_sub_distrib,sub_div]

  have avg_mul (c : ℚ) (f : ℕ → ℚ) (N : ℕ) :
      avg (fun k => c*f k) N = (c:ℝ)*avg f N := by simp only [avg,Rat.cast_mul,←mul_sum,mul_div_assoc]

  let clipped (m t n : ℕ) : ℚ := (min t (b n m):ℕ)

  have valid_one {m : ℕ} (hm : 0 < m) : Valid m 1 :=
    Or.inr ⟨hm,by decide,Nat.one_lt_two_pow_iff.mpr hm.ne',by decide⟩

  have clipped_mean (m t : ℕ) (hm : 0 < m) :
      Tendsto (avg (clipped m t)) atTop (nhds ((value m:ℝ)-(residual t m:ℝ))) := by
    let x := fun n => start m 1 n
    let c := fun n => cap t (x n)
    let w := fun s n => wealth (step^[s] (x n))
    let g := fun n => c n-clipped m t n
    have hs := @blockTendsto (m*t) (fun n => score t (start m 1 n)) (value m) (score_law t m 1 (valid_one hm))
    have hw (s : ℕ) : Tendsto (avg (w s)) atTop (nhds (residual s m:ℝ)) :=
      @blockTendsto (m*s) (fun n => wealth (step^[s] (start m 1 n))) (residual s m) (residual_law s m 1 (valid_one hm))
    have hc : Tendsto (avg c) atTop (nhds ((value m:ℝ)-(residual t m:ℝ))) := by
      apply (hs.sub (hw t)).congr
      intro N
      rw [←avg_sub]
      congr 1
      funext n
      change cap t (x n) + w t n - w t n = _
      ring
    have hgap (s n : ℕ) : 0 ≤ g n ∧ g n ≤ (t:ℚ)*w s n := cap_gap t s (x n)
    have hlim : Tendsto (avg g) atTop (nhds 0) := by
      apply squeeze_envelopes _ (avg_nonneg fun k => (hgap 0 k).1)
        (fun s N => (t:ℝ)*avg (w s) N) (fun s => (t:ℝ)*(residual s m:ℝ))
      · simpa using (residual_tends_zero m).const_mul (t:ℝ)
      · intro s; exact (hw s).const_mul _
      · intro s N
        have hh := avg_mono (fun k => (hgap s k).2) N
        simpa [avg_mul] using hh
    have hh := hc.sub hlim
    rw [sub_zero] at hh
    apply hh.congr
    intro N
    rw [←avg_sub]
    congr 1
    funext n
    dsimp [g]
    ring
  refine ⟨residual,residual_tends_zero,fun m t => residual_bounds m t m le_rfl,?_⟩
  intro m t hm
  simpa [avg,clipped,value,hm.ne'] using clipped_mean m t hm

set_option maxHeartbeats 1000000 in
/-- For each m≥2 the unbounded mean meets its target exactly when both
parts of the stopping time have uniformly negligible excess. -/
private theorem from_phases (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, (b k m:ℝ))/(((m+1:ℕ):ℝ)*(N:ℝ))) atTop (nhds 1) := by
  obtain ⟨residual,residual_tends_zero,hres,hclips⟩ := clipped_means
  let start (m a n : ℕ) : ℚ := n + a/(2:ℚ)^m

  let value (m : ℕ) : ℚ := if m=0 then 0 else m+1

  let avg (f : ℕ → ℚ) (N : ℕ) : ℝ := (∑ k ∈ Icc 1 N, (f k:ℝ)) / N

  have avg_mono {f g : ℕ → ℚ} (h : ∀ k, f k ≤ g k) (N : ℕ) : avg f N ≤ avg g N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact sum_le_sum (fun k _ => by exact_mod_cast h k)

  let clipped (m t n : ℕ) : ℚ := (min t (b n m):ℕ)
  have clipped_mean (l t : ℕ) (hl : 0 < l) :
      Tendsto (avg (clipped l t)) atTop (nhds ((value l:ℝ)-(residual t l:ℝ))) := by
    simpa [avg,clipped,value,hl.ne'] using hclips l t hl
  let excess (m t n : ℕ) : ℚ := (b n m - t : ℕ)

  let TailCondition (m : ℕ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ᶠ N in atTop, avg (excess m t) N ≤ ε

  have mean_split (m t N : ℕ) :
      avg (fun k => (b k m:ℚ)) N = avg (clipped m t) N + avg (excess m t) N := by
    let f : ℕ → ℚ := fun k => (b k m:ℚ)
    have he (k : ℕ) : f k = clipped m t k + excess m t k := by
      dsimp [f,clipped,excess]
      exact_mod_cast (show b k m=min t (b k m)+(b k m-t) by omega)
    change avg f N = _
    conv_lhs => rw [show f=(fun k => clipped m t k+excess m t k) from funext he]
    simp [avg,sum_add_distrib,add_div]

  have mean_eventually_gt (m : ℕ) (hm : 0 < m) (z : ℝ) (hz : z < value m) :
      ∀ᶠ N in atTop, z < avg (fun k => (b k m:ℚ)) N := by
    have ht := (residual_tends_zero m).eventually_lt_const (show 0 < (value m:ℝ)-z by linarith)
    obtain ⟨t,ht⟩ := ht.exists
    have hzt : z < (value m:ℝ)-(residual t m:ℝ) := by linarith
    filter_upwards [(clipped_mean m t hm).eventually_const_lt hzt] with N hn
    exact hn.trans_le (avg_mono (fun k => by unfold clipped; exact_mod_cast (Nat.min_le_right t (b k m))) N)

  have mean_iff_tail (m : ℕ) (hm : 0 < m) :
      Tendsto (avg (fun k => (b k m:ℚ))) atTop (nhds (value m:ℝ)) ↔ TailCondition m := by
    constructor
    · intro hall ε hε
      obtain ⟨t,ht⟩ := ((residual_tends_zero m).eventually_lt_const hε).exists
      have hh := hall.sub (clipped_mean m t hm)
      rw [show (value m:ℝ)-((value m:ℝ)-(residual t m:ℝ))=(residual t m:ℝ) by ring] at hh
      refine ⟨t,?_⟩
      filter_upwards [hh.eventually_lt_const ht] with N hN
      change avg (fun k => (b k m:ℚ)) N - avg (clipped m t) N < ε at hN
      rw [mean_split m t N] at hN
      linarith
    · intro ht
      apply tendsto_order.mpr
      refine ⟨mean_eventually_gt m hm,?_⟩
      intro z hz
      let ε := (z-(value m:ℝ))/2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨t,hu⟩ := ht ε hε
      have hx : (0:ℝ) ≤ residual t m := by exact_mod_cast (hres m t).1
      have hh : (value m:ℝ)-(residual t m:ℝ) < (value m:ℝ)+ε := by linarith
      filter_upwards [hu,(clipped_mean m t hm).eventually_lt_const hh] with N hN hc
      rw [mean_split m t N]
      dsimp [ε] at hN hc
      linarith

  let UniformTail (f : ℕ → ℕ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ᶠ N in atTop, avg (fun n => ((f n-t:ℕ):ℚ)) N ≤ ε

  have uniformTailLe {f g : ℕ → ℕ} (hg : UniformTail g) (h : ∀ n, f n ≤ g n) :
      UniformTail f := by
    intro ε hε
    obtain ⟨t,ht⟩ := hg ε hε
    refine ⟨t,?_⟩
    filter_upwards [ht] with N hN
    exact (avg_mono (fun k => by exact_mod_cast Nat.sub_le_sub_right (h k) t) N).trans hN

  have uniformTailAdd {f g : ℕ → ℕ} (hf : UniformTail f) (hg : UniformTail g) :
      UniformTail (fun n => f n+g n) := by
    intro ε he
    obtain ⟨s,hs⟩ := hf (ε/2) (by linarith)
    obtain ⟨t,ht⟩ := hg (ε/2) (by linarith)
    refine ⟨s+t,?_⟩
    filter_upwards [hs,ht] with N hN hN'
    have h := avg_mono (f:=fun k => ((f k+g k-(s+t):ℕ):ℚ))
      (g:=fun k => ((f k-s:ℕ):ℚ)+((g k-t:ℕ):ℚ))
      (fun k => by exact_mod_cast (show f k+g k-(s+t) ≤ (f k-s)+(g k-t) by omega)) N
    simp only [avg,Rat.cast_add,sum_add_distrib,add_div] at h hN hN' ⊢
    linarith

  let initialPhase (m n : ℕ) : ℕ :=
    min (b n m) (sInf {t : ℕ | (step^[t] (start m 1 n)).den < 2^m})

  let laterPhase (m n : ℕ) : ℕ := b n m-initialPhase m n

  have tail_iff_phases (m : ℕ) :
      TailCondition m ↔ UniformTail (initialPhase m) ∧ UniformTail (laterPhase m) := by
    have hi (n : ℕ) : initialPhase m n ≤ b n m := Nat.min_le_left _ _
    constructor
    · intro h
      change UniformTail (fun n => b n m) at h
      exact ⟨uniformTailLe h hi,uniformTailLe h (fun n => Nat.sub_le _ _)⟩
    · rintro ⟨h₁,h₂⟩
      have hh := uniformTailAdd h₁ h₂
      have he : (fun n => initialPhase m n+laterPhase m n)=(fun n => b n m) := by
        funext n
        dsimp [laterPhase]
        have := hi n
        omega
      rwa [he] at hh

  have original_mean_iff (m : ℕ) (hm : 0 < m) :
      Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, (b k m:ℝ)) / (((m+1:ℕ):ℝ)*(N:ℝ))) atTop (nhds 1) ↔
      UniformTail (initialPhase m) ∧ UniformTail (laterPhase m) := by
    rw [←tail_iff_phases,←mean_iff_tail m hm]
    let C : ℝ := m+1
    have hC : C ≠ 0 := by dsimp [C]; positivity
    have hval : (value m:ℝ)=C := by simp [value,hm.ne',C]
    rw [hval]
    have he (n : ℕ) : (∑ k ∈ Icc 1 n, (b k m:ℝ)) / (((m+1:ℕ):ℝ)*(n:ℝ)) =
        avg (fun k => (b k m:ℚ)) n / C := by simp [avg,C,div_div,mul_comm]
    simp_rw [he]
    constructor
    · intro hl
      have hh := hl.mul_const C
      simpa [hC] using hh
    · intro hl
      simpa [hC] using hl.div_const C
  apply (original_mean_iff m (by omega)).mpr
  constructor
  · simpa [UniformTail,initialPhase,avg,start] using h₁ m hm
  · simpa [UniformTail,laterPhase,initialPhase,avg,start] using h₂ m hm

set_option maxHeartbeats 1000000 in
/-- The finite sum at denominator two is 2N minus the binary digit sum.
The stopping time at n+1/2 is 1+v₂(n), as in Lagarias–Sloane, Theorem 1. -/
theorem denominator_two :
    (∀ N : ℕ, ∑ n ∈ Icc 1 N, b n 1 = N+(N-((2:ℕ).digits N).sum)) ∧
    Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, (b k 1:ℝ))/(2*(N:ℝ))) atTop (nhds 1) := by
  let half (n : ℕ) : ℚ := n+1/2

  have half_not_int (n : ℕ) : (half n).den ≠ 1 := by
    have he : half n = ((2*n+1:ℕ):ℚ)/((2:ℕ):ℚ) := by unfold half; push_cast; ring
    intro h
    rw [he] at h
    have := (Rat.den_div_natCast_eq_one_iff (2*n+1) 2 (by decide)).mp h
    omega

  have half_step (n : ℕ) : step (half n) = (half n)*(n+1) := by
    unfold step half
    rw [Int.ceil_natCast_add]
    norm_num

  have half_step_even (j : ℕ) : step (half (2*j)) = half (j*(4*j+3)) := by
    rw [half_step]; unfold half; push_cast; ring

  have half_step_odd (j : ℕ) : step (half (2*j+1)) = (((4*j+3)*(j+1):ℕ):ℚ) := by
    rw [half_step]; unfold half; push_cast; ring

  have first_half (e u : ℕ) (hu : Odd u) :
      IsLeast {t : ℕ | (step^[t] (half (2^e*u))).den = 1} (e+1) := by
    induction e generalizing u with
    | zero =>
      obtain ⟨j,rfl⟩ := hu
      simp only [pow_zero,one_mul]
      constructor
      · change (step (half (2*j+1))).den = 1
        rw [half_step_odd,Rat.den_natCast]
      · intro t ht
        by_contra! hh
        have h0 : t = 0 := by omega
        subst t
        exact half_not_int _ ht
    | succ e ih =>
      let j := 2^e*u
      let v := u*(4*j+3)
      have hv : Odd v := hu.mul (by exact ⟨2*j+1,by ring⟩)
      have he : 2^(e+1)*u = 2*j := by dsimp [j]; ring
      have he' : j*(4*j+3) = 2^e*v := by dsimp [j,v]; ring
      have hstep : step (half (2^(e+1)*u)) = half (2^e*v) := by rw [he,half_step_even,he']
      have hh := ih v hv
      constructor
      · change (step^[(e+1)+1] _).den = 1
        rw [Function.iterate_succ_apply,hstep]
        exact hh.1
      · intro t ht
        rcases t with _|t
        · exact (half_not_int _ ht).elim
        · change (step^[t+1] _).den = 1 at ht
          rw [Function.iterate_succ_apply,hstep] at ht
          exact Nat.succ_le_succ (hh.2 ht)

  have half_time {n : ℕ} (hn : 0<n) : b n 1 = padicValNat 2 n + 1 := by
    obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hu0 : u ≠ 0 := by intro hz; simp [hz] at he; omega
    have ho : ¬ 2 ∣ u := by obtain ⟨j,hj⟩ := hu; omega
    rw [he,padicValNat.mul (by positivity) hu0,padicValNat.pow,padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd ho,mul_one,add_zero]
    unfold b
    simp only [pow_one]
    exact (first_half e u hu).csInf_eq

  have half_time_sum (N : ℕ) :
      ∑ n ∈ Icc 1 N, b n 1 = N + padicValNat 2 N.factorial := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega),ih,half_time (by omega),Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero N)]
      omega

  have half_time_sum_digits (N : ℕ) :
      ∑ n ∈ Icc 1 N, b n 1 = N + (N - ((2:ℕ).digits N).sum) := by
    rw [half_time_sum]
    simpa using congrArg (N+·) (sub_one_mul_padicValNat_factorial (p:=2) N)

  have digit_ratio_zero :
      Tendsto (fun N : ℕ => ((((2:ℕ).digits N).sum : ℝ) / N)) atTop (nhds 0) := by
    let g := fun N : ℕ => (Real.log (N:ℝ) / N) / Real.log 2 + 1/(N:ℝ)
    apply squeeze_zero' (g:=g) (Eventually.of_forall fun _ => by positivity)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hl : ((2:ℕ).digits N).sum ≤ Nat.log 2 N+1 := by
        have h := List.sum_le_card_nsmul ((2:ℕ).digits N) 1
          (fun d hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd))
        simpa [Nat.length_digits 2 N (by decide) (by omega)] using h
      have hl2 : ((Nat.log 2 N:ℕ):ℝ) * Real.log 2 ≤ Real.log N := by
        have hh : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N≠0)
        simpa using Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 N)) hh
      have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
      have hNR : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
      calc
        _ ≤ ((Nat.log 2 N:ℝ)+1) / N := by gcongr; exact_mod_cast hl
        _ ≤ ((Real.log N / Real.log 2)+1) / N := by gcongr; exact (le_div_iff₀ hlog).mpr hl2
        _ = _ := by dsimp [g]; ring
    · have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have h₂ := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
      simpa [g] using (h₁.div_const (Real.log 2)).add h₂

  have mean_half :
      Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, (b k 1:ℝ)) / (2*(N:ℝ))) atTop (nhds 1) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (digit_ratio_zero.div_const 2)
    rw [zero_div,sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hh := congrArg (fun t : ℕ => (t:ℝ)) (half_time_sum_digits N)
    simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_sub (Nat.digit_sum_le 2 N)] at hh
    rw [hh]
    have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N≠0)
    field_simp
    ring
  exact ⟨half_time_sum_digits,mean_half⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081885.main := by
  intro h₁ h₂ m hm
  rcases (show m=1 ∨ 2 ≤ m by omega) with rfl|hm'
  · simpa using denominator_two.2
  · exact from_phases h₁ h₂ m hm'

end OMA.R_oeis_a081885_R1
