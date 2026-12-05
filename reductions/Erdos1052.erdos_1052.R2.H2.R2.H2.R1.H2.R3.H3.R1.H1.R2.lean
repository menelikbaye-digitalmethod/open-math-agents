import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-!
The support of five simple primes has an absolute bound 43. For larger
supports, a prime q dividing w+1 is coprime to w-1, so every q factor can
be removed from the binary exponent while preserving the seed divisor w.
When neither child p nor r divides (w+1)/q + 2, both are also coprime to
w-1 and their factors can likewise be removed. A residual exponent at most
c bounds the fork directly. The remaining questions separate these two
arithmetic cases on supports of size at least six.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R2

namespace FiveFork
open Finset
open scoped BigOperators

theorem ratio_contradiction {A c u p r t q w : ℕ} (ha : 32 ≤ A) (hc : 0 < c)
    (hu : 18*u ≤ 25*c) (hp : 44 ≤ p) (hr : 44 ≤ r) (ht : 3 ≤ t)
    (hq : 10000 ≤ q) (hw : 10000 ≤ w)
    (balance : (1+A)*u*((1+w)*((1+q)*((1+p)*((1+r)*(1+t))))) =
      2*(A*c)*(w*(q*(p*(r*t))))) : False := by
  have iA : 32*(1+A) ≤ 33*A := by omega
  have ip : 44*(1+p) ≤ 45*p := by omega
  have ir : 44*(1+r) ≤ 45*r := by omega
  have it : 3*(1+t) ≤ 4*t := by omega
  have iq : 10000*(1+q) ≤ 10001*q := by omega
  have iw : 10000*(1+w) ≤ 10001*w := by omega
  have bound := Nat.mul_le_mul (Nat.mul_le_mul iA hu)
      (Nat.mul_le_mul iw (Nat.mul_le_mul iq (Nat.mul_le_mul ip (Nat.mul_le_mul ir it))))
  let N := A*c*(w*(q*(p*(r*t))))
  have pos : 0 < N := by dsimp [N]; positivity
  have lo : 32*18*10000^2*44^2*3*(2*N) ≤ 33*25*10001^2*45^2*4*N := by
    calc
      _ = (32*18*10000^2*44^2*3)*((1+A)*u*((1+w)*((1+q)*((1+p)*((1+r)*(1+t)))))) := by
        rw [balance]; dsimp [N]; ring
      _ ≤ _ := by convert bound using 1 <;> dsimp [N] <;> ring
  omega

theorem min_le_of_five {a c u : ℕ} {S : Finset ℕ} {p r t q w : ℕ}
    (hc : 0 < c) (ha : 5 ≤ a) (hu : 18*u ≤ 25*c) (hcard : S.card = 5)
    (hp : p ∈ S) (hr : r ∈ S) (ht : t ∈ S) (hq : q ∈ S) (hw : w ∈ S)
    (ht3 : 3 ≤ t) (hpr : p ≠ r) (htp : t ≠ p) (htr : t ≠ r)
    (fork : 2*p*r*t ∣ q+1) (seed : q ∣ w+1)
    (hprimes : ∀ z ∈ S, z.Prime ∧ 3 ≤ z)
    (balance : (1+2^a)*u*(∏ z ∈ S, (1+z)) = 2*(2^a*c)*(∏ z ∈ S, z)) :
    min p r ≤ 43 := by
  classical
  by_contra! big
  have p44 : 44 ≤ p := by omega
  have r44 : 44 ≤ r := by omega
  have b := Nat.le_of_dvd (Nat.succ_pos q) fork
  have prlarge := Nat.mul_le_mul p44 r44
  have prtlarge := Nat.mul_le_mul prlarge ht3
  have fac : 2*p*r*t = 2*(p*r*t) := by ring
  rw [fac] at b
  have qlarge : 10000 ≤ q := by omega
  have qodd := (hprimes q hq).1.odd_of_ne_two (by omega)
  have wodd := (hprimes w hw).1.odd_of_ne_two (by have := (hprimes w hw).2; omega)
  have h2q : 2*q ∣ w+1 := (Nat.coprime_two_left.mpr qodd).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp wodd.add_one) seed
  have ltqw : q < w := by have := Nat.le_of_dvd (Nat.succ_pos w) h2q; omega
  have maxp : p ≤ p*r*t := by
    calc p ≤ p*r := Nat.le_mul_of_pos_right p (by omega)
         _ ≤ p*r*t := Nat.le_mul_of_pos_right _ (by omega)
  have maxr : r ≤ p*r*t := by
    calc r ≤ p*r := Nat.le_mul_of_pos_left r (by omega)
         _ ≤ p*r*t := Nat.le_mul_of_pos_right _ (by omega)
  have maxt : t ≤ p*r*t := Nat.le_mul_of_pos_left t (by positivity)
  have lp : p < q := by omega
  have lr : r < q := by omega
  have lt : t < q := by omega
  have seteq : ({w,q,p,r,t} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hcard]
      simp [hpr,Ne.symm htp,Ne.symm htr,show q≠p by omega,show q≠r by omega,
        show q≠t by omega,show w≠q by omega,show w≠p by omega,show w≠r by omega,show w≠t by omega]
  rw [← seteq] at balance
  simp [hpr,Ne.symm htp,Ne.symm htr,show q≠p by omega,show q≠r by omega,
    show q≠t by omega,show w≠q by omega,show w≠p by omega,show w≠r by omega,show w≠t by omega] at balance
  exact ratio_contradiction (Nat.pow_le_pow_right (by decide : 0<2) ha) hc hu p44 r44 ht3
    qlarge (by omega) balance

end FiveFork

namespace CoreRatio

private lemma tail_step (x : ℚ) (hx : 0 < x) :
    (x-1)/x * (1 + 1/x^2) ≤ x/(x+1) := by
  field_simp
  nlinarith

private lemma tail_interval (k : ℕ) :
    (∏ p ∈ Finset.Ico 5 (5+k), (1 + 1/(p:ℚ)^2)) ≤
      (5/4 : ℚ) * ((k:ℚ)+4)/((k:ℚ)+5) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.add_succ, Finset.prod_Ico_succ_top (by omega : 5 ≤ 5+k)]
    have term : 0 ≤ 1+1/((5+k:ℕ):ℚ)^2 := by positivity
    apply (mul_le_mul_of_nonneg_right ih term).trans
    push_cast
    have h := mul_le_mul_of_nonneg_left (tail_step ((k:ℚ)+5) (by positivity)) (by norm_num : (0:ℚ) ≤ 5/4)
    convert h using 1 <;> ring_nf

theorem core_ratio (c : ℕ) (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / c ≤ (25/18 : ℚ) := by
  classical
  have hpos := hodd.pos
  have hnat : ∏ p ∈ c.primeFactors, p^c.factorization p = c := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hpos.ne'
  have hrat : ∏ p ∈ c.primeFactors, (p:ℚ)^c.factorization p = c := by exact_mod_cast hnat
  let f (p : ℕ) : ℚ := 1 + 1/(p:ℚ)^2
  have pf (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have ratio : ((∏ p ∈ c.primeFactors, (1+p^c.factorization p) : ℕ) : ℚ) / c ≤
      ∏ p ∈ c.primeFactors, f p := by
    push_cast
    rw [← hrat, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have ht : (0:ℚ)<p := by exact_mod_cast pr.pos
      have hsq : (p:ℚ)^2 ≤ (p:ℚ)^c.factorization p := by
        exact_mod_cast Nat.pow_le_pow_right pr.pos (hpow p hp)
      dsimp [f]
      rw [add_div, div_self (ne_of_gt (pow_pos ht _)), add_comm (1/_)]
      gcongr
  let T := c.primeFactors.erase 3
  have sub : T ⊆ Finset.Ico 5 (5+c) := by
    intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    have dv := Nat.dvd_of_mem_primeFactors mem
    have n2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ dv)
    have p2 := pr.two_le
    have n4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ pr)
    have pc := Nat.le_of_dvd hpos dv
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have tail : (∏ p ∈ T, f p) ≤ 5/4 := by
    refine (Finset.prod_le_prod_of_subset_of_one_le sub (fun p _ => pf p) (fun p _ _ => ?_)).trans ((tail_interval c).trans ?_)
    · dsimp [f]
      exact le_add_of_nonneg_right (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < (c:ℚ)+5)).mpr
      linarith
  apply ratio.trans
  by_cases three : 3 ∈ c.primeFactors
  · rw [← Finset.mul_prod_erase _ _ three]
    change f 3 * (∏ p ∈ T, f p) ≤ 25/18
    have h3 : f 3 = 10/9 := by norm_num [f]
    rw [h3]
    linarith
  · have he : T = c.primeFactors := Finset.erase_eq_of_notMem three
    rw [← he]
    linarith

end CoreRatio

namespace FiveFork
open Finset
open scoped BigOperators

/-- A uniform bound for the binary-seed fork on a support of five simple primes. -/
theorem five_prime_bound {a c : ℕ} {S : Finset ℕ} {p r t q w : ℕ}
    (hc : Odd c) (powerful : ∀ z ∈ c.primeFactors, 2 ≤ c.factorization z)
    (ha : 5 ≤ a) (hcard : S.card = 5)
    (hS : ∀ z ∈ S, z.Prime ∧ 3 ≤ z)
    (balance : (∏ z ∈ (2^a*c).primeFactors, (1+z^(2^a*c).factorization z)) *
        (∏ z ∈ S, (1+z)) = 2*(2^a*c)*(∏ z ∈ S, z))
    (hp : p∈S) (hr : r∈S) (ht : t∈S) (hq : q∈S) (hw : w∈S)
    (hpr : p≠r) (htp : t≠p) (htr : t≠r) (fork : 2*p*r*t ∣ q+1)
    (parent : q ∣ w+1) : min p r ≤ 43 := by
  let u := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
  have hc0 : 0 < c := hc.pos
  have hu := CoreRatio.core_ratio c hc powerful
  change (u : ℚ) / c ≤ 25/18 at hu
  have huc := (div_le_div_iff₀ (by exact_mod_cast hc0 : (0:ℚ)<c) (by norm_num : (0:ℚ)<18)).mp hu
  have cap : 18*u ≤ 25*c := by
    exact_mod_cast (show (18:ℚ)*u ≤ 25*c by linarith)
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1.u_split (by omega) hc] at balance
  exact min_le_of_five hc0 ha cap hcard hp hr ht hq hw (hS t ht).2 hpr htp htr fork parent hS balance

end FiveFork

namespace BinaryFork
theorem strip_odd_factor {w b m : ℕ} (hw : w.Prime) (ho : Odd m)
    (hc : m.Coprime (w-1)) (hd : w ∣ 2^(b*m)+1) : w ∣ 2^b+1 := by
  let : Fact w.Prime := ⟨hw⟩
  have hmod := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hmod
  let x : ZMod w := -(2^b)
  have hx : x^m=1 := by
    change (-(2:ZMod w)^b)^m=1
    rw [ho.neg_pow, ← pow_mul]
    linear_combination -hmod
  have hn : x ≠ 0 := by
    intro h
    rw [h,zero_pow ho.pos.ne'] at hx
    exact zero_ne_one hx
  have hx1 : x=1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change -(2:ZMod w)^b=1 at hx1
  linear_combination -hx1

theorem fork_child_coprime {p q w k : ℕ} (hp : p.Prime) (hw : 1≤w)
    (hchild : p ∣ q+1) (hparent : w+1 = k*q) (hexclude : ¬p∣k+2) :
    p.Coprime (w-1) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro bad
  have hh : w-1+(k+2) = k*(q+1) := by
    rw [Nat.mul_add, Nat.mul_one, ← hparent]
    omega
  apply hexclude
  apply (Nat.dvd_add_right bad).mp
  rw [hh]
  exact dvd_mul_of_dvd_right hchild k

theorem fork_parent_coprime {q w : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hw : 1≤w) (hparent : q ∣ w+1) : q.Coprime (w-1) := by
  apply hq.coprime_iff_not_dvd.mpr
  intro bad
  have h : q ∣ (w-1)+2 := by rwa [show w-1+2=w+1 by omega]
  exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((Nat.dvd_add_right bad).mp h))

end BinaryFork

private theorem shrink {w a z : ℕ} (hw : w.Prime) (hz : z.Prime) (hz2 : z ≠ 2)
    (cop : z.Coprime (w-1)) (seed : w ∣ 2^a+1) : w ∣ 2^(ordCompl[z] a)+1 := by
  apply BinaryFork.strip_odd_factor (m:=ordProj[z] a) hw (hz.odd_of_ne_two hz2).pow
    (cop.pow_left _)
  simpa only [mul_comm (ordCompl[z] a) _, Nat.ordProj_mul_ordCompl_eq_self] using seed

private theorem small_residual {c d p q r w : ℕ} (hd : d ≤ c) (seed : w ∣ 2^d+1)
    (parent : q ∣ 1+w) (child : p ∣ 1+q) : min p r ≤ 2^c+4 := by
  have hw := Nat.le_of_dvd (by positivity) seed
  have hq := Nat.le_of_dvd (Nat.zero_lt_succ w : 0<w+1) (show q∣w+1 by simpa [Nat.add_comm] using parent)
  have hp := Nat.le_of_dvd (Nat.zero_lt_succ q : 0<q+1) (show p∣q+1 by simpa [Nat.add_comm] using child)
  have h := Nat.pow_le_pow_right (by decide : 0<2) hd
  exact (min_le_left p r).trans (by omega)

/-- At least one branch prime divides the cofactor of the parent edge plus two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 6 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q ∧ 2 * p * r * t ∣ 1 + q ∧
          ¬ t ∣ u ∧ (∀ s ∈ S, s ≠ q → ¬ t ∣ 1 + s)) →
        ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        ∀ w ∈ S, w ≠ q → w ≠ p → w ≠ r → q ∣ 1 + w →
        (∀ s ∈ S, q ∣ 1 + s → s = w) → w ∣ 2 ^ a + 1 →
        c < ordCompl[q] a →
        (p ∣ (w+1)/q + 2 ∨ r ∣ (w+1)/q + 2) → min p r ≤ B₁

/-- Both branch primes may be removed from the binary exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 6 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q ∧ 2 * p * r * t ∣ 1 + q ∧
          ¬ t ∣ u ∧ (∀ s ∈ S, s ≠ q → ¬ t ∣ 1 + s)) →
        ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        ∀ w ∈ S, w ≠ q → w ≠ p → w ≠ r → q ∣ 1 + w →
        (∀ s ∈ S, q ∣ 1 + s → s = w) → w ∣ 2 ^ a + 1 →
        ¬p ∣ (w+1)/q + 2 → ¬r ∣ (w+1)/q + 2 →
        c < ordCompl[r] (ordCompl[p] (ordCompl[q] a)) → min p r ≤ B₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro hExc hFree c hc powerful
  obtain ⟨Bexc,bexc⟩ := hExc c hc powerful
  obtain ⟨Bfree,bfree⟩ := hFree c hc powerful
  refine ⟨max (max 43 (2^c+4)) (max Bexc Bfree), ?_⟩
  intro a S b u ha hc5 hSI hS bal q hq qseed p r pp rp hp hr hpr witness qU pU rU uniq parent
  obtain ⟨t,ht,tp,htp,htr,prt,fork,tU,ti⟩ := witness
  obtain ⟨w,hw,hwq,hwp,hwr,edge,qonly,seed⟩ := parent
  have simple (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 3 ≤ z :=
    ⟨(hS z hz).1,(Finset.mem_Icc.mp (hSI hz)).1⟩
  have hfork : 2*p*r*t ∣ q+1 := by simpa only [Nat.add_comm] using fork
  have hedge : q ∣ w+1 := by simpa only [Nat.add_comm] using edge
  by_cases five : S.card=5
  · have small := FiveFork.five_prime_bound hc powerful ha five simple bal hp hr ht hq hw
      hpr htp htr hfork hedge
    omega
  have six : 6≤S.card := by omega
  have q3 := (simple q hq).2
  have p3 := (simple p hp).2
  have r3 := (simple r hr).2
  have wp := (simple w hw).1
  have qp := (simple q hq).1
  have phit : p ∣ 1+q := (Nat.dvd_mul_right p r).trans ((Nat.dvd_mul_right (p*r) t).trans prt)
  have rhit : r ∣ 1+q := (Nat.dvd_mul_left r p).trans ((Nat.dvd_mul_right (p*r) t).trans prt)
  have shrinkQ := shrink wp qp (by omega)
    (BinaryFork.fork_parent_coprime qp (by omega) wp.one_lt.le hedge) seed
  by_cases low : ordCompl[q] a ≤ c
  · have m := small_residual (r:=r) low shrinkQ edge phit
    omega
  have coreless := lt_of_not_ge low
  have be := bexc a S ha six hSI hS bal q hq qseed p r pp rp hp hr hpr
    ⟨t,ht,tp,htp,htr,prt,fork,tU,ti⟩ qU pU rU uniq w hw hwq hwp hwr edge qonly seed coreless
  by_cases exceptional : p ∣ (w+1)/q+2 ∨ r ∣ (w+1)/q+2
  · have m := be exceptional
    omega
  obtain ⟨pnot,rnot⟩ := not_or.mp exceptional
  have mult := (Nat.div_mul_cancel hedge).symm
  have cp := BinaryFork.fork_child_coprime pp wp.one_lt.le
    (show p∣q+1 by simpa only [Nat.add_comm] using phit) mult pnot
  have cr := BinaryFork.fork_child_coprime rp wp.one_lt.le
    (show r∣q+1 by simpa only [Nat.add_comm] using rhit) mult rnot
  have shrinkR := shrink wp rp (by omega) cr (shrink wp pp (by omega) cp shrinkQ)
  by_cases lowAll : ordCompl[r] (ordCompl[p] (ordCompl[q] a)) ≤ c
  · have m := small_residual (r:=r) lowAll shrinkR edge phit
    omega
  have m := bfree a S ha six hSI hS bal q hq qseed p r pp rp hp hr hpr
    ⟨t,ht,tp,htp,htr,prt,fork,tU,ti⟩ qU pU rU uniq w hw hwq hwp hwr edge qonly seed
    pnot rnot (lt_of_not_ge lowAll)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R2
