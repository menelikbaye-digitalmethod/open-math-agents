import OMAStatements.S_oeis_a306653
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! # Counting the simultaneous congruences in Granvik's weighted sum

For d,e positive, count the representatives 1≤m≤de with d dividing
m and e dividing m+c. Their number is gcd(d,e) if that gcd divides
c, and zero otherwise. The periodic-shift argument also occurs for
the related unweighted problem in LeftToSolve proof A306652.
-/

namespace Conjectures.Granvik
open Finset ArithmeticFunction
open scoped ArithmeticFunction

def congruenceCount (d e c : ℕ) := ((range (d*e)).filter fun i =>
  d∣i+1 ∧ e∣i+1+c).card

private theorem dvd_iff {k a b : ℕ} (h : a ≡ b [MOD k]) : k∣a ↔ k∣b := by
  rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
  exact ⟨fun ha => h.symm.trans ha, fun hb => h.trans hb⟩

theorem count_matches {d e : ℕ} (hd : 0<d) (he : 0<e) (c : ℕ) :
    congruenceCount d e c=if d.gcd e∣c then d.gcd e else 0 := by
  unfold congruenceCount
  by_cases h : d.gcd e∣c
  · rw [if_pos h]
    have compatible : 0 ≡ c [MOD d.gcd e] := (Nat.modEq_zero_iff_dvd.mpr h).symm
    obtain ⟨t,htd,hte⟩ := Nat.chineseRemainder' compatible
    have dt := Nat.modEq_zero_iff_dvd.mp htd
    let pred := fun i : ℕ => d.lcm e∣i+1
    have per : Function.Periodic pred (d*e) := by
      intro i
      apply propext
      change d.lcm e∣i+d*e+1 ↔ d.lcm e∣i+1
      rw [show i+d*e+1=i+1+d*e by ring]
      exact Nat.dvd_add_left (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
    have key (i : ℕ) : (d∣i+1 ∧ e∣i+1+c) ↔ pred (i+t) := by
      change _ ↔ d.lcm e∣i+t+1
      rw [Nat.lcm_dvd_iff,show i+t+1=i+1+t by omega,Nat.dvd_add_left dt]
      exact and_congr_right fun _ => (dvd_iff (hte.add_left (i+1))).symm
    have shift : ((range (d*e)).filter fun i => d∣i+1 ∧ e∣i+1+c).card =
        ((Ico t (t+d*e)).filter pred).card := by
      rw [show Ico t (t+d*e)=(range (d*e)).map (addRightEmbedding t) by
        rw [range_eq_Ico,map_add_right_Ico,zero_add,add_comm]]
      rw [filter_map,card_map]
      congr 1
      exact filter_congr fun i _ => key i
    rw [shift,Nat.filter_Ico_card_eq_of_periodic t (d*e) pred per,Nat.count_eq_card_filter_range]
    change ((range (d*e)).filter fun i => d.lcm e∣i+1).card=_
    rw [Nat.card_multiples,←Nat.gcd_mul_lcm,Nat.mul_div_cancel _ (Nat.lcm_pos hd he)]
  · rw [if_neg h,card_eq_zero,filter_eq_empty_iff]
    rintro i _ ⟨h₁,h₂⟩
    apply h
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_left d e).trans h₁)).mp ((Nat.gcd_dvd_right d e).trans h₂)

/-- The unnormalized headline double sum, over exactly the divisors k of n. -/
def raw (p n : ℕ) : ℤ := ∑ i∈range n,∑ k∈n.divisors,
  if n/k∣i+1 ∧ k∣i+1+2^p then moebius (n/k)*(n/k:ℕ)*moebius k*k else 0

def weight (p d e : ℕ) : ℤ := moebius d*moebius e*(if d.gcd e∣2^p then (d.gcd e:ℤ) else 0)
def total (p n : ℕ) : ℤ := ∑ de∈n.divisorsAntidiagonal,weight p de.1 de.2

theorem raw_eq (p n : ℕ) : raw p n=(n:ℤ)*total p n := by
  unfold raw total
  rw [sum_comm,mul_sum,Nat.sum_divisorsAntidiagonal (f:=fun a b => (n:ℤ)*weight p a b)]
  apply sum_congr rfl
  intro k hk
  obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hk
  have pos := Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero nz)
  have eq := Nat.div_mul_cancel dv
  have non : 0<n/k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv) pos
  have factor : moebius (n/k)*(n/k:ℕ)*moebius k*k=(n:ℤ)*(moebius (n/k)*moebius k) := by
    have castEq : (n/k:ℕ)*(k:ℤ)=n := by exact_mod_cast eq
    rw [←castEq]
    ring
  simp_rw [factor]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have counts := count_matches non pos (2^p)
  unfold congruenceCount at counts
  rw [eq] at counts
  rw [counts]
  simp only [weight,Nat.gcd_comm k (n/k)]
  split_ifs <;> push_cast <;> ring

end Conjectures.Granvik

/-! # The local Möbius weights

Complementary factors contribute their usual Möbius product when they
are coprime. The only further contribution comes when both contain a
single factor of 2 and their odd parts are coprime.
-/

namespace Conjectures.Granvik
open ArithmeticFunction Finset

def oddMu (n : ℕ) : ℤ := if 2∣n then 0 else moebius n
def extra (d e : ℕ) : ℤ :=
  if 2∣d ∧ 2∣e then 2*oddMu ((d/2)*(e/2)) else 0

private theorem mu_non_coprime {a b : ℕ} (h : ¬a.Coprime b) : moebius (a*b)=0 :=
  moebius_eq_zero_of_not_squarefree (fun s => h (Nat.coprime_of_squarefree_mul s))

private theorem odd_dvd_pow {g p : ℕ} (hg : ¬2∣g) (h : g∣2^p) : g=1 := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hg).symm.pow_right p
  simpa only [Nat.Coprime,Nat.gcd_eq_left h] using hc

private theorem gcd_odd {a b : ℕ} (h : ¬(2∣a ∧ 2∣b)) : ¬2∣a.gcd b :=
  fun d => h ⟨d.trans (Nat.gcd_dvd_left _ _),d.trans (Nat.gcd_dvd_right _ _)⟩

private theorem double_mu {a : ℕ} (h : ¬2∣a) : moebius (2*a)= -moebius a := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr h),
    moebius_apply_prime Nat.prime_two,neg_one_mul]

private theorem doubled_weight {p : ℕ} (hp : 0<p) (a b : ℕ) :
    weight p (2*a) (2*b)=2*oddMu (a*b) := by
  unfold weight oddMu
  rw [Nat.gcd_mul_left]
  by_cases e : 2∣a*b
  · rw [if_pos e]
    rcases Nat.prime_two.dvd_mul.mp e with h|h
    · rw [mu_non_coprime (show ¬Nat.Coprime 2 a from fun c => Nat.prime_two.coprime_iff_not_dvd.mp c h)]
      ring
    · rw [mu_non_coprime (show ¬Nat.Coprime 2 b from fun c => Nat.prime_two.coprime_iff_not_dvd.mp c h)]
      ring
  have ha : ¬2∣a := fun d => e (dvd_mul_of_dvd_left d b)
  have hb : ¬2∣b := fun d => e (dvd_mul_of_dvd_right d a)
  rw [if_neg e,double_mu ha,double_mu hb]
  by_cases cop : a.Coprime b
  · rw [cop.gcd_eq_one,mul_one,if_pos (dvd_pow_self 2 (by omega : p≠0)),
      isMultiplicative_moebius.map_mul_of_coprime cop]
    push_cast; ring
  · have bad : ¬2*a.gcd b∣2^p := by
      intro d
      apply cop
      exact odd_dvd_pow (gcd_odd (fun h => ha h.1)) ((dvd_mul_left _ _).trans d)
    rw [if_neg bad,mu_non_coprime cop]; ring

theorem weight_eq {p : ℕ} (hp : 0<p) (d e : ℕ) :
    weight p d e=moebius (d*e)+extra d e := by
  by_cases both : 2∣d ∧ 2∣e
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := both
    have notcop : ¬Nat.Coprime (2*a) (2*b) := by
      intro co
      have z := Nat.dvd_gcd (dvd_mul_right 2 a) (dvd_mul_right 2 b)
      rw [co.gcd_eq_one] at z
      omega
    simp [extra,doubled_weight hp,mu_non_coprime notcop]
  · rw [extra,if_neg both,add_zero]
    unfold weight
    by_cases co : d.Coprime e
    · rw [co.gcd_eq_one,if_pos (one_dvd _),isMultiplicative_moebius.map_mul_of_coprime co]
      simp
    · have ng : ¬d.gcd e∣2^p := fun q => co (odd_dvd_pow (gcd_odd both) q)
      rw [if_neg ng,mu_non_coprime co,mul_zero]

end Conjectures.Granvik

/-! # The full coefficient formula for the normalized Granvik sum -/

namespace Conjectures.Granvik
open ArithmeticFunction Finset

def base (n : ℕ) : ℤ := n.divisors.card*moebius n
def oddBase (n : ℕ) : ℤ := n.divisors.card*oddMu n
def evenPairs (n : ℕ) := n.divisorsAntidiagonal.filter fun de => 2∣de.1 ∧ 2∣de.2

private theorem card_anti (n : ℕ) : n.divisorsAntidiagonal.card=n.divisors.card := by
  rw [←Nat.map_div_right_divisors,card_map]

private theorem halve {n a b : ℕ} (hab : a*b=n) (ha : 2∣a) (hb : 2∣b) :
    (a/2)*(b/2)=n/4 ∧ 4∣n := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have he : n=4*(i*j) := by rw [←hab]; ring
  simp [he]

private theorem even_card (n : ℕ) :
    (evenPairs n).card=if 4∣n then (n/4).divisors.card else 0 := by
  by_cases h : 4∣n
  · obtain ⟨u,rfl⟩ := h
    simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<4)]
    rw [←card_anti]
    apply card_nbij' (fun p => (p.1/2,p.2/2)) (fun p => (2*p.1,2*p.2))
    · rintro ⟨a,b⟩ hp
      obtain ⟨hab,ha,hb⟩ := mem_filter.mp hp
      obtain ⟨e,nz⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      have v := (halve e ha hb).1
      apply Nat.mem_divisorsAntidiagonal.mpr
      exact ⟨by simpa using v,by aesop⟩
    · rintro ⟨a,b⟩ hp
      obtain ⟨e,nz⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,by positivity⟩,by simp⟩
      change 2*a*(2*b)=4*u
      rw [←e]
      dsimp
      ring
    · rintro ⟨a,b⟩ hp
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
      exact Prod.ext (Nat.mul_div_cancel' ha) (Nat.mul_div_cancel' hb)
    · rintro ⟨a,b⟩ _; simp
  · rw [if_neg h,card_eq_zero,evenPairs,filter_eq_empty_iff]
    rintro ⟨a,b⟩ hab ⟨ha,hb⟩
    exact h (halve (Nat.mem_divisorsAntidiagonal.mp hab).1 ha hb).2

theorem coefficient {p : ℕ} (hp : 0<p) (n : ℕ) :
    total p n=base n+if 4∣n then 2*oddBase (n/4) else 0 := by
  unfold total
  simp_rw [weight_eq hp]
  rw [sum_add_distrib]
  have first : (∑ de∈n.divisorsAntidiagonal,moebius (de.1*de.2))=base n := by
    rw [sum_congr rfl (fun de hd => congrArg (fun s : ℕ => moebius s) (Nat.mem_divisorsAntidiagonal.mp hd).1)]
    simp [base,card_anti]
  rw [first]
  congr 1
  unfold extra
  rw [←sum_filter]
  change (∑ de∈evenPairs n,2*oddMu (de.1/2*(de.2/2)))=_
  have eq (de) (hd : de∈evenPairs n) : de.1/2*(de.2/2)=n/4 := by
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hd
    exact (halve (Nat.mem_divisorsAntidiagonal.mp hm).1 ha hb).1
  rw [sum_congr rfl (fun de hd => congrArg (fun t => 2*oddMu t) (eq de hd)),sum_const,nsmul_eq_mul,even_card]
  split_ifs <;> simp [oddBase] <;> ring

theorem published_coefficient {p : ℕ} (hp : 0<p) (n : ℕ) :
    3*total p n=(n.divisors.card:ℤ)*(3*moebius n+
      if 4∣n ∧ ¬2∣n/4 ∧ Squarefree (n/4) then 2*liouville n else 0) := by
  rw [coefficient hp]
  unfold base oddBase oddMu
  by_cases d : 4∣n
  · obtain ⟨u,rfl⟩ := d
    simp only [dvd_mul_right,ite_true,true_and,Nat.mul_div_cancel_left _ (by decide : 0<4)]
    by_cases e : 2∣u
    · simp [e]; ring
    by_cases sf : Squarefree u
    · have hc : Nat.Coprime 4 u := by
        simpa only [show 2^2=4 by decide] using (Nat.prime_two.coprime_iff_not_dvd.mpr e).pow_left 2
      have li : liouville (4*u)=moebius u := by
        rw [liouville_apply_mul,liouville_apply sf.ne_zero,moebius_apply_of_squarefree sf]
        have v : liouville 4=1 := by
          change liouville (2*2)=1
          rw [liouville_apply_mul,liouville_apply (by decide : 2≠0),cardFactors_apply_prime Nat.prime_two]
          norm_num
        rw [v,one_mul]
      rw [hc.card_divisors_mul,li]
      simp only [e,sf,not_false_eq_true,and_self,if_true,if_false,
        show (4:ℕ).divisors.card=3 by decide,Nat.cast_mul,Nat.cast_ofNat,ite_true,ite_false]
      ring
    · simp [e,sf,moebius_eq_zero_of_not_squarefree sf]; ring
  · simp [d]; ring

end Conjectures.Granvik

/-! # Multiplicativity and the exceptional local factor at two -/

namespace Conjectures.Granvik
open ArithmeticFunction Finset

theorem base_mul {a b : ℕ} (hc : a.Coprime b) : base (a*b)=base a*base b := by
  simp only [base,hc.card_divisors_mul,isMultiplicative_moebius.map_mul_of_coprime hc,Nat.cast_mul]
  ring

private theorem oddBase_mul {a b : ℕ} (hc : a.Coprime b) (ha : ¬2∣a) :
    oddBase (a*b)=base a*oddBase b := by
  simp only [oddBase,oddMu,base,hc.card_divisors_mul,Nat.cast_mul,Nat.prime_two.dvd_mul,ha,false_or]
  split_ifs
  · ring
  · rw [isMultiplicative_moebius.map_mul_of_coprime hc]; ring

private theorem total_mul_odd {p a b : ℕ} (hp : 0<p) (hc : a.Coprime b) (ha : ¬2∣a) :
    total p (a*b)=total p a*total p b := by
  have h4 : ¬4∣a := fun h => ha (dvd_trans (by decide : 2∣4) h)
  have cop4 : Nat.Coprime 4 a := by
    simpa only [show 2^2=4 by decide] using (Nat.prime_two.coprime_iff_not_dvd.mpr ha).pow_left 2
  simp only [coefficient hp,base_mul hc,if_neg h4,add_zero]
  by_cases d : 4∣b
  · obtain ⟨u,rfl⟩ := d
    have eq : a*(4*u)=4*(a*u) := by ring
    have cop := hc.coprime_dvd_right (dvd_mul_left u 4)
    rw [if_pos (show 4∣a*(4*u) by rw [eq]; exact dvd_mul_right ..),if_pos (dvd_mul_right 4 u),eq]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<4)]
    rw [oddBase_mul cop ha]
    ring
  · have no : ¬4∣a*b := fun h => d (cop4.dvd_of_dvd_mul_left h)
    simp [d,no]

theorem total_mul {p a b : ℕ} (hp : 0<p) (hc : a.Coprime b) :
    total p (a*b)=total p a*total p b := by
  by_cases ha : 2∣a
  · have hb : ¬2∣b := by
      intro d
      have : 2∣1 := hc.gcd_eq_one ▸ Nat.dvd_gcd ha d
      omega
    rw [mul_comm a b,total_mul_odd hp hc.symm hb,mul_comm]
  · exact total_mul_odd hp hc ha

theorem base_prime (q : ℕ) (hq : q.Prime) : base q= -2 := by
  simp [base,hq.divisors,hq.ne_one,hq.ne_one.symm,moebius_apply_prime hq]

theorem base_high (q j : ℕ) (hq : q.Prime) : base (q^(j+2))=0 := by
  rw [base,moebius_apply_prime_pow hq (by omega),if_neg (by omega)]
  ring

theorem local_one {p : ℕ} (hp : 0<p) : total p 1=1 := by norm_num [coefficient hp,base]
theorem local_prime {p : ℕ} (hp : 0<p) {q : ℕ} (hq : q.Prime) : total p q= -2 := by
  have no : ¬4∣q := fun d => by
    rcases (Nat.dvd_prime hq).mp d with e|e
    · omega
    · exact (by decide : ¬Nat.Prime 4) (e.symm ▸ hq)
  simp [coefficient hp,no,base_prime _ hq]

theorem local_high {p : ℕ} (hp : 0<p) {q : ℕ} (hq : q.Prime) (j : ℕ) :
    total p (q^(j+2))=if q=2 ∧ j=0 then 2 else 0 := by
  rw [coefficient hp,base_high q j hq,zero_add]
  by_cases e : q=2
  · subst q
    rw [show (2:ℕ)^(j+2)=4*2^j by rw [pow_add]; ring]
    simp only [true_and,dvd_mul_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<4)]
    cases j with
    | zero => norm_num [oddBase,oddMu]
    | succ j => simp [oddBase,oddMu,dvd_pow_self 2 (by omega : j+1≠0)]
  · have no : ¬4∣q^(j+2) := by
      intro d
      have v := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2∣4).trans d)
      exact e ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp v).symm
    simp [no,e]

end Conjectures.Granvik

/-! # Absolute convergence and Euler products for the two coefficient systems -/

namespace Conjectures.Granvik
open ArithmeticFunction Finset Complex

theorem base_bound (n : ℕ) : |base n|≤3*(n.divisors.card:ℤ) := by
  rw [base,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤n.divisors.card)]
  have h := mul_le_mul_of_nonneg_left (abs_moebius_le_one (n:=n)) (show (0:ℤ)≤n.divisors.card by positivity)
  linarith

theorem total_bound {p : ℕ} (hp : 0<p) (n : ℕ) : |total p n|≤3*(n.divisors.card:ℤ) := by
  have w (a b : ℕ) : |weight p a b|≤3 := by
    rw [weight_eq hp,extra,oddMu]
    have h₁ := abs_moebius_le_one (n:=a*b)
    have h₂ := abs_moebius_le_one (n:=a/2*(b/2))
    apply (abs_add_le ..).trans
    split_ifs <;> norm_num [abs_mul] <;> linarith
  unfold total
  calc
    _ ≤ _ := abs_sum_le_sum_abs .. 
    _ ≤ ∑ _∈n.divisorsAntidiagonal,(3:ℤ) := sum_le_sum fun de _ => w de.1 de.2
    _ = _ := by rw [sum_const,nsmul_eq_mul,←Nat.map_div_right_divisors,card_map]; ring

noncomputable def term (f : ℕ → ℤ) (s : ℂ) (n : ℕ) := (f n:ℂ)*(n:ℂ)^(-s)

private theorem divisorSummable {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : ℕ => ‖(n.divisors.card:ℂ)*(n:ℂ)^(-s)‖) := by
  have z := LSeriesSummable_one_iff.mpr hs
  have z₂ := (z.convolution z).norm
  have eq : LSeries.convolution (1 : ℕ → ℂ) 1=fun n : ℕ => (n.divisors.card:ℂ) := by
    ext n
    rw [LSeries.convolution_def]
    simp [←Nat.map_div_right_divisors]
  rw [eq] at z₂
  simpa only [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs),cpow_neg,div_eq_mul_inv] using z₂

theorem termSummable (f : ℕ → ℤ) (bound : ∀ n,|f n|≤3*(n.divisors.card:ℤ)) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n => ‖term f s n‖) := by
  apply ((divisorSummable hs).mul_left 3).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  simp only [term,norm_mul]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := bound n
  rw [Complex.norm_intCast,Complex.norm_natCast]
  exact_mod_cast h

theorem prime_product (f : ℕ → ℤ) (h₁ : f 1=1)
    (hm : ∀ {a b : ℕ},a.Coprime b → f (a*b)=f a*f b)
    (hb : ∀ n,|f n|≤3*(n.divisors.card:ℤ)) {s : ℂ} (hs : 1<s.re) :
    HasProd (fun q : Nat.Primes => ∑' j : ℕ,term f s (q.val^j)) (∑' n : ℕ,term f s n) := by
  apply EulerProduct.eulerProduct_hasProd
  · simp [term,h₁]
  · intro a b hc
    have v := (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)).map_mul a b
    change ((a*b:ℕ):ℂ)^(-s)=(a:ℂ)^(-s)*(b:ℂ)^(-s) at v
    simp only [term,hm hc,Int.cast_mul,v]
    ring
  · exact termSummable f hb hs
  · simp [term,ne_zero_of_one_lt_re hs]

end Conjectures.Granvik

/-! # Both proposed forms of the Dirichlet generating function

All sums and products converge throughout Re(s)>1. Away from two the
Euler factor is 1−2p^(−s). The extra coefficient at 4 contributes
2·2^(−2s) to the factor at two.
-/

namespace Conjectures.Granvik
open ArithmeticFunction Finset Complex

noncomputable def primeFactor (s : ℂ) (q : Nat.Primes) := 1-2*(q.val:ℂ)^(-s)
noncomputable def xTwo (s : ℂ) := (2:ℂ)^(-s)
noncomputable def correction (s : ℂ) := 1+2*(xTwo s)^2/(1-2*xTwo s)

private theorem sum_three (f : ℕ → ℂ) (hf : ∀ j,3≤j → f j=0) :
    ∑' j,f j=f 0+f 1+f 2 := by
  rw [tsum_eq_sum (s:=range 3) (fun j hj => hf j (by simpa using hj))]
  simp [sum_range_succ]

private theorem power_term {s : ℂ} (hs : 1<s.re) (f : ℕ → ℤ) (q j : ℕ) :
    term f s (q^j)=(f (q^j):ℂ)*((q:ℂ)^(-s))^j := by
  exact congrArg (fun x : ℂ => (f (q^j):ℂ)*x) ((riemannZetaSummandHom (ne_zero_of_one_lt_re hs)).map_pow q j)

theorem base_factor_for_series {s : ℂ} (hs : 1<s.re) (q : Nat.Primes) :
    (∑' j,term base s (q.val^j))=primeFactor s q := by
  rw [sum_three]
  · rw [power_term hs,power_term hs,power_term hs,pow_zero,pow_one,base_prime _ q.property]
    have v := base_high q.val 0 q.property
    norm_num [base,primeFactor] at v ⊢
    simp_all [base,moebius_apply_prime_pow q.property]
    ring
  · intro j h
    obtain ⟨k,rfl⟩ : ∃ k,j=k+2 := ⟨j-2,by omega⟩
    simp [term,base_high _ _ q.property]

private theorem weighted_factor {s : ℂ} (hs : 1<s.re) {p : ℕ} (hp : 0<p) (q : Nat.Primes) :
    (∑' j,term (total p) s (q.val^j))=primeFactor s q+
      if q.val=2 then 2*(xTwo s)^2 else 0 := by
  rw [sum_three]
  · rw [power_term hs,power_term hs,power_term hs,pow_zero,pow_one,local_one hp,local_prime hp q.property]
    have v := local_high hp q.property 0
    simp only [Nat.zero_add,and_true] at v
    rw [v]
    by_cases q₂ : q.val=2 <;> simp [primeFactor,xTwo,q₂] <;> ring
  · intro j h
    obtain ⟨k,rfl⟩ : ∃ k,j=k+2 := ⟨j-2,by omega⟩
    simp [term,local_high hp q.property,show k≠0 by omega]

theorem small_two {s : ℂ} (hs : 1<s.re) : ‖2*xTwo s‖<1 := by
  have eq : ‖xTwo s‖=(2:ℝ)^(-s.re) := by
    simpa [xTwo] using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0<(2:ℝ)) (-s)
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) (show -s.re< -1 by linarith)
  rw [norm_mul,eq]
  norm_num at h ⊢
  linarith

private theorem denom_ne {s : ℂ} (hs : 1<s.re) : 1-2*xTwo s≠0 := by
  intro e
  have one : 2*xTwo s=1 := by linear_combination -e
  have h := small_two hs
  rw [one,norm_one] at h
  exact lt_irrefl _ h

theorem product_formula {s : ℂ} (hs : 1<s.re) {p : ℕ} (hp : 0<p) :
    (∑' n : ℕ,term (total p) s n)=(∏' q : Nat.Primes,primeFactor s q)*correction s := by
  have b := prime_product base (by norm_num [base]) (fun h => base_mul h) base_bound hs
  have a := prime_product (total p) (local_one hp) (fun h => total_mul hp h) (total_bound hp) hs
  simp_rw [base_factor_for_series hs] at b
  simp_rw [weighted_factor hs hp] at a
  rw [b.tprod_eq]
  apply a.unique
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  apply (b.mul (hasProd_ite_eq two (correction s))).congr_fun
  intro q
  by_cases e : q.val=2
  · have qe : q=two := Subtype.ext e
    subst q
    change primeFactor s two+(if two.val=2 then 2*(xTwo s)^2 else 0)=primeFactor s two*(if two=two then correction s else 1)
    rw [if_pos (show two.val=2 from rfl),if_pos (show two=two from rfl)]
    change (1-2*xTwo s)+2*(xTwo s)^2=(1-2*xTwo s)*(1+2*(xTwo s)^2/(1-2*xTwo s))
    have den := denom_ne hs
    field_simp [den]
  · have qe : q≠two := fun eq => e (congrArg Subtype.val eq)
    simp [e,qe]

theorem correction_closed {s : ℂ} (hs : 1<s.re) :
    correction s=1+(2:ℂ)^(1-s)/((2:ℂ)^s-2) := by
  have hn : (2:ℂ)^s≠0 := (cpow_ne_zero_iff).2 (Or.inl (by norm_num))
  have den := denom_ne hs
  simp only [correction,xTwo,cpow_neg] at den ⊢
  rw [cpow_sub 1 s (by norm_num : (2:ℂ)≠0),cpow_one]
  have v : (2:ℂ)^s-2≠0 := by
    intro h
    have h' : (2:ℂ)^s=2 := sub_eq_zero.mp h
    rw [h'] at den
    norm_num at den
  field_simp [hn,den,v]

theorem correction_geometric {s : ℂ} (hs : 1<s.re) :
    HasSum (fun j : ℕ => ((2*xTwo s)^(j+2))/2) (correction s-1) := by
  have h := (hasSum_geometric_of_norm_lt_one (small_two hs)).mul_right ((2*xTwo s)^2/2)
  have eq : correction s-1=(1-2*xTwo s)⁻¹*((2*xTwo s)^2/2) := by unfold correction; ring
  rw [eq]
  apply h.congr_fun
  intro j
  rw [pow_add]
  ring


theorem original_geometric {s : ℂ} (hs : 1<s.re) :
    HasSum (fun j : ℕ => 1/(2*((2:ℂ)^(s-1))^(j+2)))
      ((2:ℂ)^(1-s)/((2:ℂ)^s-2)) := by
  have eq : ((2:ℂ)^(s-1))⁻¹=2*xTwo s := by
    rw [cpow_sub s 1 (by norm_num : (2:ℂ)≠0),cpow_one,inv_div,xTwo,cpow_neg,div_eq_mul_inv]
  have v := correction_geometric hs
  rw [correction_closed hs] at v
  have addsub : (1+(2:ℂ)^(1-s)/(2^s-2))-1=(2:ℂ)^(1-s)/(2^s-2) := by ring
  rw [addsub] at v
  apply v.congr_fun
  intro j
  rw [one_div,mul_inv_rev,←inv_pow,eq,div_eq_mul_inv]

end Conjectures.Granvik

open Conjectures.Granvik ArithmeticFunction
private theorem raw_same (p n : ℕ) : OMA.S_oeis_a306653.headline p n=raw p n := rfl
private theorem a_same (p n : ℕ) : OMA.S_oeis_a306653.a p n=total p n := by
  rw [OMA.S_oeis_a306653.a,raw_same,raw_eq]
  by_cases h : n=0
  · subst n
    simp [total]
  · exact Int.mul_ediv_cancel_left _ (by exact_mod_cast h)
private theorem series_same (p : ℕ) (s : ℂ) (n : ℕ) : OMA.S_oeis_a306653.summand p s n=term (total p) s n := by
  simp only [OMA.S_oeis_a306653.summand,a_same,term]
private theorem factor_same (s : ℂ) : OMA.S_oeis_a306653.factor s=primeFactor s := rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a306653.main := by
  refine ⟨?_,?_,?_⟩
  · intro p hp n
    rw [a_same,raw_same,raw_eq]
    exact ⟨rfl,published_coefficient hp n⟩
  · intro p q hp hq n
    rw [a_same,a_same,coefficient hp,coefficient hq]
  · intro p hp s hs
    simp only [series_same,factor_same]
    have b := prime_product base (by norm_num [base]) (fun h => base_mul h) base_bound hs
    refine ⟨termSummable _ (total_bound hp) hs,?_,?_,original_geometric hs⟩
    · exact (b.congr_fun (fun q => (base_factor_for_series hs q).symm)).multipliable
    · rw [product_formula hs hp,correction_closed hs]
