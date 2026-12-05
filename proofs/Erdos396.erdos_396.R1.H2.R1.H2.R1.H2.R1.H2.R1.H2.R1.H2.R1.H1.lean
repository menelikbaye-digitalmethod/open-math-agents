import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun

/-! Effective sparsity of the first m power bands in reduction #89759.
A squarefree harmonic detector gives a translation-uniform upper bound for
primes in short intervals. Slicing at consecutive binary powers of p^v
makes the main cost linear in the radius r. Each prime pays the congruence
rounding error only once per exponent. The lower parameter range absorbs
the excluded initial rows, uniformly for every factorial progression. -/

namespace SquareSieveBounds396
open Finset Real

def primeBand (l u : ℕ) := (Ioc l u).filter Nat.Prime

theorem chebyshev_band {l u h : ℕ} (hl : 2^h ≤ l) :
    h*(primeBand l u).card ≤ 2*u := by
  have htwo : 0 < Real.log 2 := log_pos (by norm_num)
  have four : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have sub : primeBand l u ⊆ primeBand 0 u := by
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,(mem_Ioc.mp b).2⟩,pr⟩
  have point (p : ℕ) (hp : p ∈ primeBand l u) : h*log 2 ≤ log p := by
    have hp2 := hl.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    have cast : (2:ℝ)^h ≤ p := by exact_mod_cast hp2
    simpa [log_pow] using log_le_log (by positivity : 0 < (2:ℝ)^h) cast
  have posWeight (p : ℕ) (hp : p ∈ primeBand 0 u) (_ : p ∉ primeBand l u) : 0 ≤ log p :=
    log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have low := (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg sub posWeight)
  have upper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg u)
  simp only [Chebyshev.theta,Nat.floor_natCast,four] at upper
  change (∑ p ∈ primeBand 0 u, log p) ≤ _ at upper
  simp only [sum_const,nsmul_eq_mul] at low
  have cast : (h:ℝ)*(primeBand l u).card ≤ 2*u := by
    apply (le_of_mul_le_mul_right (a:=log 2) _ htwo)
    nlinarith [low.trans upper]
  exact_mod_cast cast

end SquareSieveBounds396

namespace SquarefreeHarmonic396
open Finset

noncomputable def harmonic (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, 1/(n:ℝ)
noncomputable def mass (N : ℕ) : ℝ := ∑ n ∈ (Ioc 0 N).filter Squarefree, 1/(n:ℝ)

theorem square_sum (N : ℕ) : (∑ n ∈ Ioc 0 (N+1), 1/(n:ℝ)^2)+(1:ℝ)/((N:ℝ)+1) ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show Ioc 0 ((N+1)+1) = insert (N+2) (Ioc 0 (N+1)) by ext i; simp; omega]
    rw [sum_insert (by simp)]
    push_cast at ih ⊢
    have a : 0 < (N:ℝ)+1 := by positivity
    have b : 0 < (N:ℝ)+2 := by positivity
    have inc : 1/((N:ℝ)+2)^2+1/(N+2:ℝ) ≤ 1/(N+1:ℝ) := by
      field_simp
      linarith
    rw [show (N:ℝ)+1+1=N+2 by ring]
    linarith

theorem harmonic_le_mass (N : ℕ) : harmonic N ≤ 2*mass N := by
  classical
  let S := Ioc 0 N
  let Q := S.filter Squarefree
  let V := S ×ˢ Q
  let v : ℕ × ℕ → ℕ := fun t => t.1^2*t.2
  have nonneg (n : ℕ) : 0 ≤ 1/(n:ℝ) := by positivity
  have sub : S ⊆ V.image v := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    obtain ⟨a,b,ap,bp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos lo
    have ab : a ≤ n := eq ▸ Nat.le_mul_of_pos_left a (pow_pos bp _)
    have bb : b ≤ n := calc
      b ≤ b^2 := by nlinarith
      _ ≤ n := eq ▸ Nat.le_mul_of_pos_right _ ap
    exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_Ioc.mpr ⟨bp,bb.trans hi⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨ap,ab.trans hi⟩,sf⟩⟩,eq⟩
  have harm : harmonic N ≤ ∑ t ∈ V, 1/(v t:ℝ) := calc
    _ ≤ ∑ n ∈ V.image v, 1/(n:ℝ) := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nonneg i)
    _ ≤ _ := sum_image_le_of_nonneg (fun i _ => nonneg i)
  have fac : (∑ t ∈ V, 1/(v t:ℝ)) = (∑ b ∈ S, 1/(b:ℝ)^2)*mass N := by
    simp only [V,sum_product,v,Nat.cast_mul,Nat.cast_pow,one_div,mul_inv_rev,Finset.mul_sum,
      Finset.sum_mul, mass,Q,S]
    rw [sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [fac] at harm
  have bound : (∑ b ∈ S, 1/(b:ℝ)^2) ≤ 2 := by
    have larger : S ⊆ Ioc 0 (N+1) := by intro x hx; obtain ⟨l,r⟩ := mem_Ioc.mp hx; exact mem_Ioc.mpr ⟨l,by omega⟩
    apply (sum_le_sum_of_subset_of_nonneg (f:=fun b : ℕ => 1/(b:ℝ)^2) larger (fun i _ _ => by positivity)).trans
    linarith [square_sum N,show (0:ℝ) ≤ 1/((N:ℝ)+1) by positivity]
  exact harm.trans (mul_le_mul_of_nonneg_right bound (by dsimp [mass]; positivity))

theorem dyadic_lower (h : ℕ) : (h:ℝ)/2 ≤ harmonic (2^h) := by
  induction h with
  | zero => norm_num [harmonic]
  | succ h ih =>
    let a := 2^h
    have ap : 0<a := pow_pos (by decide) _
    have split : Ioc 0 (2*a)= Ioc 0 a ∪ Ioc a (2*a) := by ext i; simp; omega
    have disj : Disjoint (Ioc 0 a) (Ioc a (2*a)) := by
      apply disjoint_left.mpr
      intro i hl hr
      have := (mem_Ioc.mp hl).2
      have := (mem_Ioc.mp hr).1
      omega
    have sq (n : ℕ) (hn : n∈Ioc a (2*a)) : 1/(2*(a:ℝ)) ≤ 1/(n:ℝ) := by
      obtain ⟨l,r⟩ := mem_Ioc.mp hn
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast r)
    have block := sum_le_sum sq
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*a-a=a by omega] at block
    have ar : (0:ℝ)<a := by exact_mod_cast ap
    have exactHalf : (a:ℝ)*(1/(2*(a:ℝ)))=1/2 := by field_simp
    rw [exactHalf] at block
    change (h:ℝ)/2 ≤ ∑ n ∈ Ioc 0 a, 1/(n:ℝ) at ih
    rw [harmonic,show 2^(h+1)=2*a by dsimp [a]; ring,split,sum_union disj]
    push_cast
    linarith

theorem mass_bound {N h : ℕ} (low : 2^h ≤ N) : (h:ℝ) ≤ 4*mass N := by
  have mono : harmonic (2^h) ≤ harmonic N :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl low) (fun i _ _ => by positivity)
  linarith [dyadic_lower h,harmonic_le_mass N]

end SquarefreeHarmonic396

namespace ShortSieveWeights396
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)

theorem mu_divisor_sum (n : ℕ) : (∑ a ∈ n.divisors, mu a) = if n=1 then 1 else 0 := by
  have eq := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply] at eq
  by_cases h : n=1
  · subst n; norm_num [mu]
  · simp [h] at eq
    simp only [mu,←Int.cast_sum,eq,Int.cast_zero,if_neg h]

theorem interval_inverse {Z n t : ℕ} (nz : n≤Z) (np : 0<n) (tp : 0<t) :
    (∑ h ∈ (Ioc 0 Z).filter (fun h => t∣h ∧ h∣n), mu (n/h)) =
      if t=n then 1 else 0 := by
  classical
  by_cases tn : t∣n
  · have dn : n/t≠0 := (Nat.div_pos (Nat.le_of_dvd np tn) tp).ne'
    have swap : (∑ h ∈ (Ioc 0 Z).filter (fun h => t∣h ∧ h∣n), mu (n/h)) =
        ∑ a ∈ (n/t).divisors, mu a := by
      apply sum_bij' (fun h _ => n/h) (fun a _ => n/a)
      · intro h hh
        obtain ⟨_,th,hn⟩ := mem_filter.mp hh
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div_left hn th,dn⟩
      · intro a ha
        have atv := Nat.dvd_of_mem_divisors ha
        have an := atv.trans (Nat.div_dvd_of_dvd tn)
        have apos := Nat.pos_of_mem_divisors ha
        have hv : t∣n/a := by
          have rd : n/(n/t) ∣ n/a := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd tn) atv
          rwa [Nat.div_div_self tn np.ne'] at rd
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd np an) apos,
          (Nat.div_le_self ..).trans nz⟩,hv,Nat.div_dvd_of_dvd an⟩
      · intro h hh
        exact Nat.div_div_self (mem_filter.mp hh).2.2 np.ne'
      · intro a ha
        exact Nat.div_div_self ((Nat.dvd_of_mem_divisors ha).trans (Nat.div_dvd_of_dvd tn)) np.ne'
      · intros; rfl
    rw [swap,mu_divisor_sum]
    have iff : n/t=1 ↔ t=n := by
      constructor
      · intro h
        simpa [h] using Nat.mul_div_cancel' tn
      · rintro rfl; exact Nat.div_self tp
    simp only [iff]
  · have ne : t≠n := by rintro rfl; exact tn (dvd_refl _)
    have empty : (Ioc 0 Z).filter (fun h => t∣h ∧ h∣n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h hh
      obtain ⟨_,th,hn⟩ := mem_filter.mp hh
      exact tn (th.trans hn)
    simp [empty,ne]

noncomputable def coef (Z h : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 Z, if h∣n then mu (n/h)*mu n/n else 0

theorem lower_sum {Z t : ℕ} (ht : t∈Ioc 0 Z) :
    (∑ h ∈ Ioc 0 Z, if t∣h then coef Z h else 0) = mu t/t := by
  classical
  unfold coef
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ Ioc 0 Z, (if t=n then 1 else 0)*(mu n/n) := by
      apply sum_congr rfl
      intro n hn
      rw [←interval_inverse (mem_Ioc.mp hn).2 (mem_Ioc.mp hn).1 (mem_Ioc.mp ht).1,sum_mul,sum_filter]
      apply sum_congr rfl
      intro h _
      by_cases th : t∣h <;> by_cases hn : h∣n <;> simp [th,hn]
      ring
    _ = _ := by simp [ite_mul,ht]

end ShortSieveWeights396

namespace ShortSieveDiagonal396
open Finset ShortSieveWeights396 SquarefreeHarmonic396

noncomputable def w (Z d : ℕ) : ℝ := d*coef Z d

theorem weight_abs (Z d : ℕ) : |w Z d| ≤ Z := by
  have absMu (n : ℕ) : |mu n| ≤ 1 := by
    unfold mu
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
  rw [w,coef,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _n ∈ Ioc 0 Z, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨npos,_⟩ := mem_Ioc.mp hn
      split_ifs with h
      · simp only [abs_mul,abs_div,Nat.abs_cast]
        have m : |mu (n/d)| * |mu n| ≤ 1 := by nlinarith [mul_le_mul (absMu (n/d)) (absMu n) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
        have dp : (d:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd npos h
        have np : (0:ℝ)<n := by exact_mod_cast npos
        rw [←mul_div_assoc,div_le_one np]
        exact (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg d)).trans (by simpa using dp)
      · simp
    _ = _ := by simp

theorem gcd_sum {Z d e : ℕ} (dZ : d≤Z) (dp : 0<d) :
    ((d.gcd e:ℕ):ℝ) = ∑ t ∈ Ioc 0 Z, if t∣d ∧ t∣e then (t.totient:ℝ) else 0 := by
  have gp : 0<d.gcd e := Nat.gcd_pos_of_pos_left e dp
  have dz := (Nat.gcd_le_left e dp).trans dZ
  have setEq : (Ioc 0 Z).filter (fun t => t∣d ∧ t∣e) = (d.gcd e).divisors := by
    ext t
    rw [mem_filter,Nat.mem_divisors,←Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_,td⟩; exact ⟨td,gp.ne'⟩
    · rintro ⟨td,_⟩
      exact ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos td gp,(Nat.le_of_dvd gp td).trans dz⟩,td⟩
  rw [←sum_filter,setEq,←Nat.cast_sum,Nat.sum_totient]

theorem diagonal (Z : ℕ) :
    (∑ d ∈ Ioc 0 Z, ∑ e ∈ Ioc 0 Z, coef Z d * coef Z e * (d.gcd e:ℕ)) ≤ SquarefreeHarmonic396.harmonic Z := by
  classical
  let S := Ioc 0 Z
  have per (d e : ℕ) (hd : d∈S) :
      coef Z d * coef Z e * ((d.gcd e:ℕ):ℝ) =
      ∑ t ∈ S, (t.totient:ℝ)*(if t∣d then coef Z d else 0)*(if t∣e then coef Z e else 0) := by
    rw [gcd_sum (mem_Ioc.mp hd).2 (mem_Ioc.mp hd).1,mul_sum]
    apply sum_congr rfl
    intro t _
    by_cases a : t∣d <;> by_cases b : t∣e <;> simp [a,b]
    ring
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ t ∈ S, (t.totient:ℝ)*(if t∣d then coef Z d else 0)*(if t∣e then coef Z e else 0) := by
      apply sum_congr rfl; intro d hd
      apply sum_congr rfl; intro e _
      exact per d e hd
    _ = ∑ t ∈ S, (t.totient:ℝ)*(∑ d ∈ S, if t∣d then coef Z d else 0)^2 := by
      conv_rhs => simp only [pow_two,mul_sum,sum_mul]
      conv_lhs => enter [2,d]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl; intro t _
      apply sum_congr rfl; intro d _
      apply sum_congr rfl; intro e _
      ring
    _ ≤ ∑ t ∈ S, 1/(t:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [lower_sum ht,div_pow]
      have po : (0:ℝ)<t := by exact_mod_cast (mem_Ioc.mp ht).1
      have mo : (mu t)^2 ≤ 1 := by
        unfold mu
        exact_mod_cast (show ArithmeticFunction.moebius t ^ 2 ≤ 1 by rw [ArithmeticFunction.moebius_sq]; split_ifs <;> omega)
      have tle : (t.totient:ℝ) ≤ t := by exact_mod_cast t.totient_le
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left mo (Nat.cast_nonneg t.totient)]

end ShortSieveDiagonal396

namespace ShortSieveInterval396
open Finset ShortSieveWeights396 ShortSieveDiagonal396 SquarefreeHarmonic396

def mults (X L d : ℕ) := ((Ioc X (X+L)).filter (d∣·)).card

theorem discrepancy (X L : ℕ) {d : ℕ} (dp : 0<d) :
    |(mults X L d:ℝ)-(L:ℝ)/d| ≤ 1 := by
  let A := (Ioc 0 X).filter (d∣·)
  let B := (Ioc X (X+L)).filter (d∣·)
  have union : (Ioc 0 (X+L)).filter (d∣·) = A ∪ B := by
    ext i
    simp [A,B]
    omega
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro i ha hb
    have := (mem_Ioc.mp (mem_filter.mp ha).1).2
    have := (mem_Ioc.mp (mem_filter.mp hb).1).1
    omega
  have count := congrArg card union
  rw [card_union_of_disjoint disj,Nat.Ioc_filter_dvd_card_eq_div] at count
  change (X+L)/d = ((Ioc 0 X).filter (d∣·)).card+mults X L d at count
  rw [Nat.Ioc_filter_dvd_card_eq_div] at count
  have e := Nat.mod_add_div (X+L) d
  rw [count] at e
  have x := Nat.mod_add_div X d
  rw [Nat.mul_add] at e
  have h1 := Nat.mod_lt (X+L) dp
  have h2 := Nat.mod_lt X dp
  have r1 : (d:ℝ)*(mults X L d:ℝ) ≤ (L:ℝ)+d := by
    exact_mod_cast (show d*mults X L d ≤ L+d by omega)
  have r2 : (L:ℝ) ≤ (d:ℝ)*(mults X L d:ℝ)+d := by
    exact_mod_cast (show L ≤ d*mults X L d+d by omega)
  rw [abs_le]
  have pos : (0:ℝ)<d := by exact_mod_cast dp
  constructor <;> field_simp <;> linarith

noncomputable def detector (Z n : ℕ) : ℝ := ∑ d ∈ Ioc 0 Z, if d∣n then w Z d else 0

theorem detects {Z p : ℕ} (zp : Z<p) (pr : p.Prime) (pos : 0<Z) : detector Z p = mass Z := by
  rw [detector,sum_eq_single 1]
  · simp only [one_dvd,if_true,w,Nat.cast_one,one_mul,coef,Nat.div_one,mass,sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases sf : Squarefree n
    · rw [if_pos sf,←pow_two]
      have val : (mu n)^2=1 := by unfold mu; exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sf
      rw [val]
    · simp [sf,mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree sf]
  · intro d hd ne
    have bound := (mem_Ioc.mp hd).2
    have nd : ¬d∣p := by
      intro dv
      rcases (Nat.dvd_prime pr).mp dv with h1 | h2 <;> omega
    simp [nd]
  · intro notMem
    exact False.elim (notMem (mem_Ioc.mpr ⟨by decide,pos⟩))

theorem window (Z X L : ℕ) (zp : 0<Z) (zx : Z≤X) :
    (((Ioc X (X+L)).filter Nat.Prime).card:ℝ)*(mass Z)^2 ≤
      (L:ℝ)*SquarefreeHarmonic396.harmonic Z+(Z:ℝ)^4 := by
  classical
  let S := Ioc 0 Z
  let I := Ioc X (X+L)
  let W := fun d : ℕ => w Z d
  let V := fun n d : ℕ => if d∣n then W d else 0
  have low : (((I.filter Nat.Prime).card:ℝ))*(mass Z)^2 ≤ ∑ n ∈ I, detector Z n ^2 := calc
    _ = ∑ n ∈ I.filter Nat.Prime, detector Z n^2 := by
      rw [←nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro n hn
      obtain ⟨band,pr⟩ := mem_filter.mp hn
      rw [detects (lt_of_le_of_lt zx (mem_Ioc.mp band).1) pr zp]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => sq_nonneg _)
  have cross (d e : ℕ) :
      (∑ n ∈ I, V n d * V n e) = (mults X L (d.lcm e):ℝ)*(W d*W e) := by
    rw [mults,←nsmul_eq_mul,←sum_const,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases nd : d∣n <;> by_cases ne : e∣n <;> simp [V,Nat.lcm_dvd_iff,nd,ne]
  have expand : (∑ n ∈ I, detector Z n^2) =
      ∑ d ∈ S, ∑ e ∈ S, (mults X L (d.lcm e):ℝ)*(W d*W e) := by
    change (∑ n ∈ I, (∑ d ∈ S, V n d)^2) = _
    simp only [pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro d _
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    simpa only [mul_comm (V _ d) (V _ e)] using cross d e
  have comp (d e : ℕ) (hd : d∈S) (he : e∈S) :
      (mults X L (d.lcm e):ℝ)*(W d*W e) ≤
      (L:ℝ)*(coef Z d*coef Z e*(d.gcd e:ℕ))+(Z:ℝ)^2 := by
    have dpos := (mem_Ioc.mp hd).1
    have epos := (mem_Ioc.mp he).1
    have lp := Nat.lcm_pos dpos epos
    have disc := discrepancy X L lp
    have ae : |W d*W e| ≤ (Z:ℝ)^2 := by rw [abs_mul,pow_two]; exact mul_le_mul (weight_abs ..) (weight_abs ..) (abs_nonneg _) (Nat.cast_nonneg Z)
    have er : ((mults X L (d.lcm e):ℝ)-(L:ℝ)/(d.lcm e:ℕ))*(W d*W e) ≤ (Z:ℝ)^2 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact
        (mul_le_mul disc ae (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _))
    have lp' : (0:ℝ)<(d.lcm e:ℕ) := by exact_mod_cast lp
    have gg : ((d.gcd e:ℕ):ℝ)*(d.lcm e:ℕ)=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
    have main : (L:ℝ)/(d.lcm e:ℕ)*(W d*W e) = (L:ℝ)*(coef Z d*coef Z e*(d.gcd e:ℕ)) := by
      dsimp [W,w]
      field_simp
      linear_combination (L:ℝ)*coef Z d*coef Z e * -gg
    linarith only [er,main]
  apply (low.trans_eq expand).trans
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ((L:ℝ)*(coef Z d*coef Z e*(d.gcd e:ℕ))+(Z:ℝ)^2) :=
      sum_le_sum (fun d hd => sum_le_sum (fun e he => comp d e hd he))
    _ = (L:ℝ)*(∑ d ∈ S, ∑ e ∈ S, coef Z d*coef Z e*(d.gcd e:ℕ))+(Z:ℝ)^4 := by
      simp [S,sum_add_distrib,mul_sum]
      ring
    _ ≤ _ := by gcongr; exact diagonal Z

end ShortSieveInterval396

namespace ShortSieveCount396
open Finset SquarefreeHarmonic396 ShortSieveInterval396

theorem short_count {t X L : ℕ} (left : 2^t ≤ X) (length : 2^(4*t) ≤ L) :
    t*((Ioc X (X+L)).filter Nat.Prime).card ≤ 12*L := by
  let Z := 2^t
  have zp : 0<Z := pow_pos (by decide) _
  have mone : 1 ≤ mass Z := by
    have h : 1 ∈ (Ioc 0 Z).filter Squarefree := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,zp⟩,squarefree_one⟩
    simpa only [mass,Nat.cast_one,div_one] using
      (single_le_sum (s:=(Ioc 0 Z).filter Squarefree) (f:=fun i : ℕ => (1:ℝ)/i) (fun i _ => by positivity) h)
  have c := window Z X L zp left
  have mh := harmonic_le_mass Z
  have tZ := mass_bound (N:=Z) (h:=t) le_rfl
  have scale : (Z:ℝ)^4 ≤ L := by
    exact_mod_cast (show Z^4≤L by dsimp [Z]; rw [←pow_mul, Nat.mul_comm t 4]; exact length)
  have Lp : (0:ℝ) ≤ L := Nat.cast_nonneg _
  let n : ℝ := ((Ioc X (X+L)).filter Nat.Prime).card
  have np : 0≤n := Nat.cast_nonneg _
  have tcount : (t:ℝ)*n ≤ 12*(L:ℝ) := by
    have first : n*mass Z ≤ 3*L := by
      apply le_of_mul_le_mul_right (a:=mass Z) _ (by linarith)
      change n*(mass Z)^2 ≤ _ at c
      nlinarith [mul_le_mul_of_nonneg_left mh Lp,mul_le_mul_of_nonneg_left mone Lp]
    nlinarith [mul_le_mul_of_nonneg_right tZ np]
  change (t:ℝ)*((Ioc X (X+L)).filter Nat.Prime).card ≤ 12*(L:ℝ) at tcount
  exact_mod_cast tcount

theorem root_width {v A X Y : ℕ} (vpos : 0<v) (xp : 0<X)
    (xr : A<(X+1)^v) (yr : Y^v≤2*A) :
    v*(Y-X) ≤ X+1+v := by
  by_cases h : Y≤X+1
  · have d : Y-X≤1 := by omega
    nlinarith [Nat.mul_le_mul_left v d]
  let b := X+1
  let c := Y-b
  have eq : Y=b+c := by dsimp [b,c]; omega
  have bp : 0<b := by dsimp [b]; omega
  have vrest : v-1+1=v := by omega
  have lin : b^v + v*c*b^(v-1) ≤ (b+c)^v := by
    simpa only [Nat.cast_id,mul_right_comm v c (b^(v-1))] using
      (pow_add_mul_le_add_pow_of_sq_nonneg (Nat.zero_le b) (Nat.zero_le (c^2))
        (Nat.zero_le ((b+c)^2)) (Nat.zero_le (2*b+c)) v)
  have upper : (b+c)^v ≤ 2*b^v := by rw [←eq]; exact yr.trans (Nat.mul_le_mul_left 2 xr.le)
  have less : v*c*b^(v-1) ≤ b*b^(v-1) := by
    have step : b^v=b*b^(v-1) := by conv_lhs => rw [←vrest,pow_succ']; rfl
    nlinarith [lin.trans upper]
  have vb := Nat.le_of_mul_le_mul_right less (pow_pos bp _)
  have restore : Y-X=c+1 := by dsimp [c,b]; omega
  rw [restore]
  dsimp [b] at vb
  nlinarith


theorem shell_count {U v t : ℕ} (vp : 0<v) (tp : 0<t)
    (room : v*2^(4*t) ≤ Nat.nthRoot v U) :
    let X := Nat.nthRoot v U
    let Y := Nat.nthRoot v (2*U)
    t*v*((Ioc X Y).filter Nat.Prime).card ≤ 24*X := by
  intro X Y
  let L := X/v+2
  have pw : 2^(4*t) ≤ X := (Nat.le_mul_of_pos_left _ vp).trans room
  have xp : 0<X := (pow_pos (by decide) _).trans_le pw
  have xl : 2^t ≤ X := (Nat.pow_le_pow_right (by decide) (by omega : t≤4*t)).trans pw
  have big : 2^(4*t) ≤ L := (show 2^(4*t)≤X/v from (Nat.le_div_iff_mul_le vp).mpr (by simpa only [Nat.mul_comm] using room)).trans (by dsimp [L]; omega)
  have width := root_width (A:=U) (X:=X) (Y:=Y) vp xp
    ((Nat.nthRoot_lt_iff vp.ne').mp (Nat.lt_succ_self X)) (Nat.pow_nthRoot_le (Or.inl vp.ne'))
  have yl : Y ≤ X+L := by
    have rem := Nat.mod_lt X vp
    have eq := Nat.mod_add_div X v
    by_contra! bad
    have inc := Nat.mul_le_mul_left v (show X/v+3 ≤ Y-X by dsimp [L] at bad; omega)
    nlinarith only [width,eq,rem,inc,vp]
  have sub : (Ioc X Y).filter Nat.Prime ⊆ (Ioc X (X+L)).filter Nat.Prime :=
    filter_subset_filter _ (Ioc_subset_Ioc le_rfl yl)
  have count := (Nat.mul_le_mul_left t (card_le_card sub)).trans (short_count xl big)
  have x2 : 2*v ≤ X := (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ 4*t by omega))).trans room |>.trans' (by simp [Nat.mul_comm])
  have div := Nat.div_mul_le_self X v
  have lbd : v*L ≤ 2*X := by dsimp [L]; nlinarith
  nlinarith [Nat.mul_le_mul_left v count]

end ShortSieveCount396

namespace PowerShellBudget396
open Finset

def budget (Q m r : ℕ) := 5472*Q*m*r
def depth (Q m r v : ℕ) := 3000*Q*m*r/v+1
def cutoff (e t v : ℕ) := (e+2+4*t)*v

theorem scale {Q m r v e : ℕ} (qp : 0 < Q) (mp : 0 < m) (rp : 0 < r)
    (vp : 0 < v) (vm : v ≤ m+1) :
    let t := depth Q m r v
    3000*Q*m*r ≤ v*t ∧ cutoff e t v + r + budget Q m r ≤
      4*budget Q m r+(e+4)*(m+1) := by
  intro t
  have div := Nat.div_mul_le_self (3000*Q*m*r) v
  have mod := Nat.mod_add_div (3000*Q*m*r) v
  have rem := Nat.mod_lt (3000*Q*m*r) vp
  have qmr : m ≤ Q*m*r := (Nat.le_mul_of_pos_left m qp).trans (Nat.le_mul_of_pos_right _ rp)
  have rqm : r ≤ Q*m*r := Nat.le_mul_of_pos_left r (Nat.mul_pos qp mp)
  have cap := Nat.mul_le_mul_left (e+2) vm
  dsimp only [t,depth,cutoff,budget]
  constructor <;> nlinarith

theorem room {a v e t : ℕ} (vp : 0<v) (width : v≤2^e) (big : cutoff e t v≤a) :
    v*2^(4*t) ≤ Nat.nthRoot v (2^a) := by
  apply (Nat.le_nthRoot_iff vp.ne').mpr
  calc
    _ ≤ (2^e*2^(4*t))^v := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ width) _
    _ = 2^((e+4*t)*v) := by rw [←pow_add,←pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by
      apply le_trans _ big
      dsimp [cutoff]
      nlinarith)

noncomputable def envelope (r a s : ℕ) : ℝ := min 1 ((2:ℝ)^(r+a+1)/2^s)

theorem sum_envelope (r s : ℕ) :
    ∑ a ∈ range (s+r+1), envelope r a s ≤ 2*(r:ℝ)+4 := by
  let c := s-r
  let n := s+r+1
  have cn : c≤n := by dsimp [c,n]; omega
  have upper : ∑ a ∈ Ico c n, envelope r a s ≤ (n-c:ℕ) := calc
    _ ≤ ∑ _a ∈ Ico c n, (1:ℝ) := sum_le_sum (fun _ _ => min_le_left ..)
    _ = _ := by simp
  have small : (∑ a ∈ range c, envelope r a s) ≤ 2 := by
    by_cases sr : s<r
    · have zero : c=0 := by dsimp [c]; omega
      simp [zero]
    have eq : r+c=s := by dsimp [c]; omega
    have ge (k : ℕ) : (∑ a ∈ range k, (2:ℝ)^a)+1=2^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,pow_succ]; linarith
    calc
      _ ≤ ∑ a ∈ range c, (2:ℝ)^(r+a+1)/2^s := sum_le_sum (fun _ _ => min_le_right ..)
      _ = ((2:ℝ)^r*2/2^s) * ∑ a ∈ range c, (2:ℝ)^a := by
        rw [mul_sum]
        apply sum_congr rfl; intro a _
        rw [pow_succ,pow_add]
        ring
      _ ≤ ((2:ℝ)^r*2/2^s)*2^c := by gcongr; linarith [ge c]
      _ = 2 := by rw [←eq,pow_add]; field_simp
  have split := sum_range_add_sum_Ico (f:=fun a => envelope r a s) cn
  change ∑ a ∈ range n, envelope r a s ≤ _
  rw [←split]
  have count : ((n-c:ℕ):ℝ) ≤ 2*(r:ℝ)+1 := by exact_mod_cast (show n-c≤2*r+1 by dsimp [c,n]; omega)
  linarith

end PowerShellBudget396

namespace PowerPrimeCut396
open Finset SquareSieveBounds396 PowerShellBudget396

theorem prime_cut {J T : ℕ} (big : 2^(8*J) ≤ T) :
    J*(primeBand 0 T).card ≤ T := by
  let Z := 2^(4*J)
  have zs : Z^2 ≤ T := by simpa only [Z,←pow_mul,show 4*J*2=8*J by ring] using big
  have cb : 4*J ≤ Z := Nat.lt_two_pow_self.le
  have lc : (primeBand 0 Z).card ≤ Z := (card_filter_le _ _).trans (by simp)
  have low : 4*J*(primeBand 0 Z).card ≤ T := (Nat.mul_le_mul cb lc).trans (by simpa [pow_two] using zs)
  have high := chebyshev_band (l:=Z) (u:=T) (show 2^(4*J) ≤ Z from le_rfl)
  have total : (primeBand 0 T).card ≤ (primeBand 0 Z).card+(primeBand Z T).card := by
    apply (card_le_card (show primeBand 0 T ⊆ primeBand 0 Z ∪ primeBand Z T from ?_)).trans (card_union_le _ _)
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp b
    by_cases cp : p ≤ Z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,cp⟩,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,u⟩,pr⟩)
  nlinarith [Nat.mul_le_mul_left (4*J) total]

theorem expenses {Q m r e T : ℕ} (mp : 0 < m) (rp : 0 < r)
    (size : 2^(4*budget Q m r+(e+4)*(m+1)) ≤ T) :
    10*Q*(T/2^(budget Q m r)+1) ≤ T ∧
    1000*Q*m*(primeBand 0 T).card ≤ T := by
  let D := budget Q m r
  have main : 2^D ≤ T := (Nat.pow_le_pow_right (by decide) (show D ≤ 4*D+(e+4)*(m+1) by omega)).trans size
  have qm : Q ≤ Q*m := Nat.le_mul_of_pos_right _ mp
  have prod : Q*m ≤ Q*m*r := Nat.le_mul_of_pos_right _ rp
  have large : 20*Q ≤ 2^D := (show 20*Q ≤ D by dsimp [D,budget]; nlinarith only [qm,prod]).trans Nat.lt_two_pow_self.le
  have div := Nat.div_mul_le_self T (2^D)
  constructor
  · change 10*Q*(T/2^D+1) ≤ T
    nlinarith [Nat.mul_le_mul_left (T/2^D) large,large.trans main]
  · apply prime_cut
    apply (Nat.pow_le_pow_right (by decide) ?_).trans size
    dsimp [budget]
    nlinarith only [prod,Nat.zero_le ((e+4)*(m+1))]

end PowerPrimeCut396

namespace PowerShellAggregate396
open Finset PowerShellBudget396

theorem one_row {r s v t T π : ℕ} (vp : 0<v) (tp : 0<t)
    (R : Finset ℕ) (rows primes : ℕ → Finset ℕ)
    (cover : R ⊆ (range (s+r+1)).biUnion rows)
    (cost : ∀ a ∈ range (s+r+1), ((rows a).card:ℝ) ≤
      (24*(T:ℝ)/((v:ℝ)*t))*envelope r a s+2*(primes a).card)
    (once : (∑ a ∈ range (s+r+1), (primes a).card) ≤ π) :
    (R.card:ℝ) ≤ 24*(T:ℝ)/((v:ℝ)*t)*(2*(r:ℝ)+4)+2*π := by
  have crude := (card_le_card cover).trans card_biUnion_le
  have crude' : (R.card:ℝ) ≤ ∑ a ∈ range (s+r+1), ((rows a).card:ℝ) := by exact_mod_cast crude
  apply crude'.trans ((sum_le_sum cost).trans ?_)
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have pos : 0 ≤ 24*(T:ℝ)/((v:ℝ)*t) := by positivity
  have er : (∑ a ∈ range (s+r+1), ((primes a).card:ℝ)) ≤ π := by exact_mod_cast once
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_envelope r s) pos) (by linarith)

theorem budget_total {T Q m r π E : ℕ} (rp : 0 < r) (qp : 0 < Q) (mp : 0 < m)
    (early : 10*Q*E ≤ T) (pc : 1000*Q*m*π ≤ T)
    (U : Finset ℕ) (rows : ℕ → Finset ℕ)
    (cover : U ⊆ range E ∪ (range m).biUnion rows)
    (cost : ∀ j ∈ range m, ((rows j).card:ℝ) ≤
      18*(24*(T:ℝ)/((j+2:ℕ)*((depth Q m r (j+2)):ℝ))*(2*(r:ℝ)+4)+2*π)) :
    Q*U.card ≤ T := by
  have crude : U.card ≤ E+∑ j ∈ range m, (rows j).card := calc
    _ ≤ _ := (card_le_card cover).trans (card_union_le _ _)
    _ ≤ _ := by rw [card_range]; gcongr; exact card_biUnion_le
  let M : ℝ := 3000*Q*m*r
  have Mpos : 0 < M := by dsimp [M]; positivity
  have uni (j : ℕ) (hj : j∈range m) : ((rows j).card:ℝ) ≤ 18*(24*T/M*(2*r+4)+2*π) := by
    apply (cost j hj).trans
    have scale := (PowerShellBudget396.scale (e:=0) qp mp rp (show 0<j+2 by omega)
      (show j+2 ≤ m+1 by have := mem_range.mp hj; omega)).1
    have denom : M ≤ ((j+2:ℕ):ℝ)*depth Q m r (j+2) := by dsimp [M]; exact_mod_cast scale
    gcongr
  have total := sum_le_sum uni
  simp only [sum_const,nsmul_eq_mul,card_range] at total
  have crude' : (U.card:ℝ) ≤ E+∑ j ∈ range m, ((rows j).card:ℝ) := by exact_mod_cast crude
  have er : 10*(Q:ℝ)*E ≤ T := by exact_mod_cast early
  have pr : 1000*(Q:ℝ)*m*π ≤ T := by exact_mod_cast pc
  have factor : (Q:ℝ)*m*(18*(24*T/M*(2*r+4))) ≤ 864*(T:ℝ)/1000 := by
    have one : (1:ℝ) ≤ r := by exact_mod_cast rp
    dsimp [M]
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg T) (sub_nonneg.mpr one)]
  have main := mul_le_mul_of_nonneg_left (crude'.trans (add_le_add_right total (E:ℝ))) (Nat.cast_nonneg Q)
  exact_mod_cast (show (Q:ℝ)*U.card ≤ T by nlinarith only [er,pr,factor,main])

end PowerShellAggregate396

namespace PowerShellCell396
open Finset PowerShellBudget396

theorem cell_bound {A T X s r a v t c : ℕ} (ap : 0<A) (xp : 0<X) (vp : 0<v) (tp : 0<t)
    (scale : 2^s≤A*T) (R P : Finset ℕ) (density : t*v*P.card ≤ 24*X)
    (moduli : ∀ p ∈ P, X<p ∧ p.Coprime c)
    (cover : ∀ u ∈ R, u<T ∧ A*u≤2^(r+a+1) ∧ ∃ p ∈ P, c*(u+1) ≡ 1 [MOD p]) :
    (R.card:ℝ) ≤ 24*(T:ℝ)/((v:ℝ)*t)*envelope r a s+2*P.card := by
  classical
  let k := r+a+1
  let H := min T (2^k/A+1)
  let hit := fun p => (range H).filter (fun u => c*(u+1) ≡ 1 [MOD p])
  have inc : R ⊆ P.biUnion hit := by
    intro u hu
    obtain ⟨ut,bound,p,hp,cong⟩ := cover u hu
    have small : u≤2^k/A := (Nat.le_div_iff_mul_le ap).mpr (by simpa only [Nat.mul_comm,k] using bound)
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr (lt_min ut (by omega)),cong⟩⟩
  have naive : R.card ≤ ∑ p ∈ P, (H/p+1) := calc
    _ ≤ _ := (card_le_card inc).trans card_biUnion_le
    _ ≤ _ := sum_le_sum (fun p hp =>
      OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.congruence_count c H p (moduli p hp).2)
  have numer : (H:ℝ) ≤ T*envelope r a s+1 := by
    have ht : (H:ℝ) ≤ T := by exact_mod_cast (min_le_left T (2^k/A+1))
    have hh : (H:ℝ) ≤ ((2^k/A:ℕ):ℝ)+1 := by exact_mod_cast (min_le_right T (2^k/A+1))
    have div : ((2^k/A:ℕ):ℝ) ≤ (2:ℝ)^k/A := by
      calc
        _ ≤ ((2^k:ℕ):ℝ)/A := Nat.cast_div_le
        _ = _ := by push_cast; rfl
    have ar : (0:ℝ)<A := by exact_mod_cast ap
    have pow : (0:ℝ)<2^s := by positivity
    have big : (2:ℝ)^s ≤ (A:ℝ)*T := by exact_mod_cast scale
    have bound : (2:ℝ)^k/(A:ℝ) ≤ T*(2^k/(2:ℝ)^s) := by
      field_simp
      exact big
    change (H:ℝ) ≤ T*min 1 ((2:ℝ)^k/2^s)+1
    by_cases b : 1≤(2:ℝ)^k/2^s
    · rw [min_eq_left b,mul_one]; linarith
    · rw [min_eq_right (le_of_not_ge b)]; linarith
  have xr : (1:ℝ)≤X := by exact_mod_cast xp
  have con (p : ℕ) (hp : p∈P) : ((H/p+1:ℕ):ℝ) ≤ T*envelope r a s/X+2 := by
    have xpr : (X:ℝ)≤p := by exact_mod_cast (moduli p hp).1.le
    have pp : (0:ℝ)<p := by linarith
    have px : (0:ℝ)<X := by linarith
    have epos : 0≤envelope r a s := by dsimp [envelope]; positivity
    have dle : ((H/p:ℕ):ℝ) ≤ (H:ℝ)/p := Nat.cast_div_le
    have upper : (H:ℝ)/p ≤ (T*envelope r a s+1)/X := by
      gcongr
    push_cast
    rw [add_div] at upper
    have ux : 1/(X:ℝ) ≤ 1 := (div_le_one px).mpr xr
    linarith
  have naive' : (R.card:ℝ) ≤ ∑ p ∈ P, ((H/p+1:ℕ):ℝ) := by exact_mod_cast naive
  have n := naive'.trans (sum_le_sum con)
  simp only [sum_const,nsmul_eq_mul] at n
  have den : (t:ℝ)*v*P.card ≤ 24*X := by exact_mod_cast density
  have epos : 0≤envelope r a s := by dsimp [envelope]; positivity
  have xpo : (0:ℝ)<X := by exact_mod_cast xp
  have vpo : (0:ℝ)<v := by exact_mod_cast vp
  have tpo : (0:ℝ)<t := by exact_mod_cast tp
  have coeff : (P.card:ℝ)/X ≤ 24/((v:ℝ)*t) := by field_simp; linarith
  have scaled := mul_le_mul_of_nonneg_right coeff (mul_nonneg (Nat.cast_nonneg T) epos)
  apply n.trans
  simp only [div_eq_mul_inv] at scaled ⊢
  nlinarith only [scaled]

end PowerShellCell396

namespace PowerShellTarget396
open Finset PowerShellBudget396 PowerShellAggregate396 PowerShellCell396 PowerPrimeCut396
  SquareSieveBounds396 ShortSieveCount396

def index (p v : ℕ) := Nat.log 2 (p^v-1)

theorem index_bounds {p v : ℕ} (p2 : 2≤p) (vp : 0<v) :
    2^(index p v)<p^v ∧ p^v≤2^(index p v+1) := by
  have pp := (Nat.pow_le_pow_right (by omega : 0<p) (show 1≤v by omega))
  have pbig : 2≤p^v := p2.trans (by simpa using pp)
  have low := Nat.pow_log_le_self 2 (show p^v-1≠0 by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) (p^v-1)
  dsimp [index]; omega

theorem full :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro B T r m Q e rp mp hb _fit span wide bands big
  let M := 2431*Nat.factorial 18
  let n := fun B u : ℕ => M*(B.factorial*(u+1))-1
  let q := fun B u i : ℕ => M/(i+1)*(B.factorial*(u+1))-1
  by_cases zero : Q=0
  · simp [zero]
  have qp : 0<Q := Nat.pos_of_ne_zero zero
  let A := M*B.factorial
  let D := budget Q m r
  let t := depth Q m r
  let E := T/2^D+1
  let s := Nat.log 2 (A*T)
  let P := primeBand 0 T
  let primes (v a : ℕ) := P.filter (fun p => B<p ∧ cutoff e (t v) v≤a ∧ index p v=a)
  let c (i : ℕ) := M/(i+1)*B.factorial
  let cell (i v a : ℕ) := (range T).filter fun u =>
    A*u≤2^(r+a+1) ∧ ∃ p ∈ primes v a, c i*(u+1) ≡ 1 [MOD p]
  let row (i v : ℕ) := (range (s+r+1)).biUnion (cell i v)
  let rows (j : ℕ) := (range 18).biUnion fun i => row i (j+2)
  have size : 2^(4*D+(e+4)*(m+1))≤T := by
    change 2^(4*budget Q m r+(e+4)*(m+1))≤T
    simpa only [budget,show 4*(Q*m*(2*r*2736))=4*(5472*Q*m*r) by ring] using big
  have ap : 0<A := Nat.mul_pos (by decide : 0<2431*Nat.factorial 18) (Nat.factorial_pos _)
  have Tp : 0<T := (pow_pos (by decide) _).trans_le size
  have scaleAT : 2^s≤A*T := Nat.pow_log_le_self 2 (Nat.mul_pos ap Tp).ne'
  have charges := expenses mp rp size
  apply budget_total rp qp mp charges.1 charges.2 bands rows
  · intro u hu
    obtain ⟨j,hj,hu'⟩ := mem_biUnion.mp hu
    simp only [mem_filter] at hu'
    obtain ⟨ut,i,hi,p,pr,b,dv,lower,upper⟩ := hu'
    let v := j+2
    let a := index p v
    have hvm : v ≤ m+1 := by have hj' := mem_range.mp hj; dsimp [v]; omega
    have vpos : 0<v := by dsimp [v]; omega
    have I := index_bounds (p:=p) (v:=v) pr.two_le vpos
    have uT := mem_range.mp ut
    have apu := Nat.mul_pos ap (show 0<u+1 by omega)
    have site : n B u = A*(u+1)-1 := by change M*(B.factorial*(u+1))-1=M*B.factorial*(u+1)-1; rw [←Nat.mul_assoc M]
    have un : A*u≤n B u := by rw [site,Nat.mul_add,Nat.mul_one]; omega
    have nt : n B u≤A*T := (site ▸ Nat.sub_le _ _).trans (Nat.mul_le_mul_left A (show u+1≤T by omega))
    have powup : 2^r*p^v ≤ 2^(r+a+1) := calc
      _ ≤ 2^r*2^(a+1) := Nat.mul_le_mul_left _ I.2
      _ = 2^(r+(a+1)) := (pow_add ..).symm
      _ = _ := by rw [Nat.add_assoc]
    have endpoint := (un.trans upper).trans powup
    by_cases fits : cutoff e (t v) v ≤ a
    · have amax : a < s+r+1 := by
        have top := Nat.lt_pow_succ_log_self (by decide : 1<2) (A*T)
        have powlt : 2^a < 2^(s+r+1) := calc
          _ < p^v := I.1
          _ ≤ 2^r*n B u := lower
          _ ≤ 2^r*(A*T) := Nat.mul_le_mul_left _ nt
          _ < 2^r*2^(s+1) := Nat.mul_lt_mul_of_pos_left top (pow_pos (by decide) _)
          _ = _ := by rw [←pow_add]; congr 1; omega
        exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp powlt
      have pT : p≤T := by
        have sq : p^2 ≤ 2^r*(A*T) := ((Nat.pow_le_pow_right pr.pos (show 2≤v by dsimp [v]; omega)).trans lower).trans (Nat.mul_le_mul_left _ nt)
        have mul := Nat.mul_le_mul_right T span
        change 2^r*A*T≤T*T at mul
        by_contra! bad
        nlinarith [pow_lt_pow_left₀ bad (Nat.zero_le T) (by decide : 2≠0)]
      have pmem : p∈primes v a := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,pT⟩,pr⟩,b,fits,rfl⟩
      have ih := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i (mem_range.mpr hi)
      have cp : 0<c i := Nat.mul_pos (show 0<M/(i+1) by have : 2≤M/(i+1) := ih.2.1; omega) (Nat.factorial_pos _)
      have pos : 1≤c i*(u+1) := Nat.mul_pos cp (show 0<u+1 by omega)
      have cong : c i*(u+1) ≡ 1 [MOD p] := Nat.ModEq.symm ((Nat.modEq_iff_dvd' pos).mpr (by simpa only [c,Nat.mul_assoc] using dv))
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨i,mem_range.mpr hi,
        mem_biUnion.mpr ⟨a,mem_range.mpr amax,mem_filter.mpr ⟨ut,endpoint,p,pmem,cong⟩⟩⟩⟩)
    · have early : u*2^D≤T := calc
        _ ≤ 2^(r+a+1)*2^D := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ ap).trans endpoint)
        _ = 2^(r+a+1+D) := (pow_add ..).symm
        _ ≤ 2^(4*D+(e+4)*(m+1)) := Nat.pow_le_pow_right (by decide) (by
          have lim := (PowerShellBudget396.scale (e:=e) qp mp rp vpos hvm).2
          change cutoff e (t v) v + r + D ≤ _ at lim
          omega)
        _ ≤ T := size
      exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr early)))
  · intro j hj
    let v := j+2
    have vpos : 0<v := by dsimp [v]; omega
    have tpos : 0<t v := Nat.succ_pos _
    have hvm : v ≤ m+1 := by have := mem_range.mp hj; dsimp [v]; omega
    have once : (∑ a ∈ range (s+r+1), (primes v a).card) ≤ P.card := by
      rw [←card_biUnion]
      · apply card_le_card
        intro p hp
        obtain ⟨a,_,h⟩ := mem_biUnion.mp hp
        exact (mem_filter.mp h).1
      · intro a _ b _ ne
        apply disjoint_left.mpr
        intro p pa pb
        exact ne ((mem_filter.mp pa).2.2.2.symm.trans (mem_filter.mp pb).2.2.2)
    have each (i : ℕ) (hi : i∈range 18) : ((row i v).card:ℝ) ≤
        24*(T:ℝ)/((v:ℝ)*t v)*(2*(r:ℝ)+4)+2*P.card := by
      apply one_row vpos tpos _ (cell i v) (primes v) (by rfl) _ once
      intro a _
      by_cases fits : cutoff e (t v) v ≤ a
      · let X := Nat.nthRoot v (2^a)
        let Y := Nat.nthRoot v (2*2^a)
        have safe := room vpos (show v≤2^e from hvm.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<4)).trans wide)) fits
        have xp : 0<X := (Nat.mul_pos vpos (pow_pos (by decide) _)).trans_le safe
        have smaller : primes v a ⊆ (Ioc X Y).filter Nat.Prime := by
          intro p hp
          obtain ⟨pp,_,_,eq⟩ := mem_filter.mp hp
          have pr := (mem_filter.mp pp).2
          have idx := index_bounds (v:=v) pr.two_le vpos
          rw [eq] at idx
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.nthRoot_lt_iff vpos.ne').mpr idx.1,
            (Nat.le_nthRoot_iff vpos.ne').mpr (by simpa only [pow_succ,Nat.mul_comm] using idx.2)⟩,pr⟩
        have density := (Nat.mul_le_mul_left (t v*v) (card_le_card smaller)).trans (shell_count vpos tpos safe)
        apply cell_bound ap xp vpos tpos scaleAT (cell i v a) (primes v a) density
        · intro p hp
          obtain ⟨pb,pr⟩ := mem_filter.mp (smaller hp)
          have cp := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.coprime_sq_coeff (show 35≤B by omega) hi pr (mem_filter.mp hp).2.1
          exact ⟨(mem_Ioc.mp pb).1,cp.of_dvd_left (dvd_pow_self _ (by decide : 2≠0))⟩
        · intro u hu
          obtain ⟨ut,bnd,exist⟩ := mem_filter.mp hu
          exact ⟨mem_range.mp ut,bnd,exist⟩
      · have empty : primes v a=∅ := by apply eq_empty_iff_forall_notMem.mpr; intro p hp; exact fits (mem_filter.mp hp).2.2.1
        have no : cell i v a=∅ := by simp [cell,empty]
        rw [no,empty]
        dsimp [envelope]
        simp only [Nat.cast_zero,mul_zero,add_zero]
        positivity
    have total := sum_le_sum each
    simp only [sum_const,nsmul_eq_mul,card_range] at total
    have nat : (rows j).card ≤ ∑ i ∈ range 18, (row i v).card := card_biUnion_le
    exact (show ((rows j).card:ℝ) ≤ ∑ i ∈ range 18, ((row i v).card:ℝ) by exact_mod_cast nat).trans total

end PowerShellTarget396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  PowerShellTarget396.full
