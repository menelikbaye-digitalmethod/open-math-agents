import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R1
import Mathlib

/-!
Classify repeated-prime sources of seed-simple divisors of 2^a+1. The product bound
is equivalent to pointwise bounds for one-way edges and reciprocal higher powers,
plus an index bound for reciprocal squares. Vieta descent identifies the square
pairs with consecutive odd-index Fibonacci numbers. Both indices must be prime.
Unless 3 or 17 repeats, the indices are at least 431 and 433 and their midpoint is
a multiple of 18. The finite certificate records the proper factors it uses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R1_H1_R1

open Finset

/-- Descent for positive solutions of x²+y²+1=kxy. At each step the other root is
u=(x²+1)/y. The smallest positive ordered solution is (1,1). -/
theorem descend {P : ℕ → ℕ → Prop} (base : P 1 1)
    (step : ∀ u x y : ℕ, u+y=3*x → P u x → P x y)
    {x y k : ℕ} (pos : 0<x) (ord : x≤y) (eqn : x^2+y^2+1=k*x*y) : k=3 ∧ P x y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases same : x=y
    · subst y
      have dx : x ∣ x^2+x^2 := dvd_add (dvd_pow_self x (by decide : 2≠0)) (dvd_pow_self x (by decide : 2≠0))
      have da : x ∣ x^2+x^2+1 := by rw [eqn]; exact dvd_mul_left _ _
      have one := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right dx).mpr da)
      subst x
      norm_num at eqn
      exact ⟨eqn.symm,base⟩
    · have xy : x<y := lt_of_le_of_ne ord same
      have dy : y ∣ (x^2+1)+y^2 := by rw [show x^2+1+y^2=x^2+y^2+1 by ring,eqn]; exact dvd_mul_left _ _
      obtain ⟨u,hu⟩ := (Nat.dvd_add_iff_left (dvd_pow_self y (by decide : 2≠0))).mpr dy
      have up : 0<u := by
        by_contra! hn
        have hz : u=0 := by omega
        rw [hz,mul_zero] at hu
        omega
      have ux : u≤x := by
        by_contra! big
        have h := Nat.mul_le_mul (show x+1≤y by omega) (show x+1≤u by omega)
        nlinarith [hu]
      have lin : u+y=k*x := Nat.eq_of_mul_eq_mul_right (by omega : 0<y) (by nlinarith [hu,eqn])
      have prev : u^2+x^2+1=k*u*x := by nlinarith [hu,congrArg (fun v : ℕ => v*u) lin]
      obtain ⟨hk,older⟩ := ih x xy up ux prev
      subst k
      exact ⟨rfl,step u x y lin older⟩

private theorem divides_sum {x y : ℕ} (cop : x.Coprime y) (xp : x∣y^2+1) (yp : y∣x^2+1) :
    x*y ∣ x^2+y^2+1 := by
  apply cop.mul_dvd_of_dvd_of_dvd
  · rw [add_assoc]; exact dvd_add (dvd_pow_self _ (by decide : 2≠0)) xp
  · rw [show x^2+y^2+1=y^2+(x^2+1) by ring]; exact dvd_add (dvd_pow_self _ (by decide : 2≠0)) yp

theorem fib_step (i : ℕ) : Nat.fib i + Nat.fib (i+4) = 3*Nat.fib (i+2) := by
  rw [show i+4=(i+2)+2 by omega,Nat.fib_add_two (n:=i+2),
    show i+2+1=(i+1)+2 by omega,Nat.fib_add_two (n:=i+1),Nat.fib_add_two (n:=i)]
  omega

theorem classify {x y : ℕ} (xp : x.Prime) (yp : y.Prime) (xy : x<y)
    (sourceX : x∣y^2+1) (sourceY : y∣x^2+1) :
    x^2+y^2+1=3*x*y ∧ ∃ i : ℕ, x=Nat.fib (2*i+1) ∧ y=Nat.fib (2*i+3) := by
  obtain ⟨k,hk⟩ := divides_sum ((Nat.coprime_primes xp yp).mpr xy.ne) sourceX sourceY
  have eqn : x^2+y^2+1=k*x*y := by rw [hk]; ring
  let P (u v : ℕ) := (u=1 ∧ v=1) ∨ ∃ i : ℕ, u=Nat.fib (2*i+1) ∧ v=Nat.fib (2*i+3)
  obtain ⟨rfl,orbit⟩ := descend (P:=P) (by exact Or.inl ⟨rfl,rfl⟩) (by
    intro u v w linear old
    rcases old with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩
    · right; exact ⟨0,by decide,by rw [show Nat.fib (2*0+3)=2 by decide]; omega⟩
    · right
      refine ⟨i+1,?_,?_⟩
      · congr 1
      · have h := fib_step (2*i+1)
        change Nat.fib (2*i+1)+Nat.fib (2*i+5)=3*Nat.fib (2*i+3) at h
        rw [show 2*(i+1)+3=2*i+5 by omega]; omega) xp.pos xy.le eqn
  exact ⟨eqn,orbit.resolve_left (fun h => xp.ne_one h.1)⟩



theorem fib_period (n t : ℕ) : Nat.fib (n+36*t)%34 = Nat.fib n%34 := by
  have step (k : ℕ) : Nat.fib (k+36) ≡ Nat.fib k [MOD 34] ∧
      Nat.fib (k+37) ≡ Nat.fib (k+1) [MOD 34] := by
    induction k with
    | zero => exact ⟨by decide, by decide⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      change Nat.fib ((k+36)+2) ≡ Nat.fib (k+2) [MOD 34]
      rw [Nat.fib_add_two (n:=k+36),Nat.fib_add_two (n:=k)]
      exact ih.1.add ih.2
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n+36*(t+1)=n+36*t+36 by omega]
    exact ((step _).1 : Nat.fib (n+36*t+36)%34 = _).trans ih

private theorem root_seventeen (x : ℕ) (h : x%17=4 ∨ x%17=13) : 17∣x^2+1 := by
  have c : x ≡ x%17 [MOD 17] := (Nat.mod_modEq _ _).symm
  have v : (x^2+1)%17=((x%17)^2+1)%17 := (c.pow 2).add_right 1
  rcases h with h|h <;> rw [h] at v <;> exact Nat.dvd_of_mod_eq_zero (v.trans (by decide))

/-- Mutually supplying odd squares either force a factor 17, or their Fibonacci index
falls in one residue class and both primes have the same sign modulo 17. -/
theorem sieve_seventeen {i x y : ℕ} (fx : x=Nat.fib (2*i+1)) (fy : y=Nat.fib (2*i+3))
    (xo : x%2=1) (yo : y%2=1) :
    (17∣x^2+1 ∨ 17∣y^2+1) ∨
      ((i+1)%9=0 ∧ ((x%17=1 ∧ y%17=1) ∨ (x%17=16 ∧ y%17=16))) := by
  have scan (b : Fin 18) : let X := Nat.fib (2*b.val+1)%34; let Y := Nat.fib (2*b.val+3)%34
      X%2=1 → Y%2=1 → ((X%17=4 ∨ X%17=13) ∨ (Y%17=4 ∨ Y%17=13)) ∨
        ((b.val+1)%9=0 ∧ ((X%17=1 ∧ Y%17=1) ∨ (X%17=16 ∧ Y%17=16))) := by
    fin_cases b <;> decide
  let b : Fin 18 := ⟨i%18,Nat.mod_lt _ (by decide)⟩
  have red (w : ℕ) : Nat.fib (2*i+w)%34 = Nat.fib (2*b.val+w)%34 := by
    rw [show 2*i+w=(2*b.val+w)+36*(i/18) by dsimp [b]; omega,fib_period]
  have erx : x%34=Nat.fib (2*b.val+1)%34 := by rw [fx]; exact red 1
  have ery : y%34=Nat.fib (2*b.val+3)%34 := by rw [fy]; exact red 3
  have checked := scan b
  dsimp only at checked
  rw [←erx,←ery] at checked
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2∣34),Nat.mod_mod_of_dvd _ (by decide : 17∣34)] at checked
  rcases checked xo yo with (h|h)|⟨h,sign⟩
  · exact Or.inl (Or.inl (root_seventeen x h))
  · exact Or.inl (Or.inr (root_seventeen y h))
  · exact Or.inr ⟨by dsimp [b] at h; omega,sign⟩


/- Source valuation and the single-source criterion from Cata Posta, upstream commit
   0d753f509c. They are used here for the odd suppliers of seed-simple receivers. -/
theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e + 1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem subtraction_lift {p x k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : 1 < x) (hd : p ∣ x-1) (hNo : ¬ p ∣ x) (hk : k ≠ 0) :
    (x^k-1).factorization p = (x-1).factorization p + k.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [one_pow, Nat.factorization_def _ hp] using
    padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hx hd hNo hk

/-- The contribution of a source (q^e+1) is its Fermat valuation
modulo powers of (p), plus the valuation of the exponent. -/
theorem source_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = (q^(p-1)-1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have hpNoTwo : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hpNoSub : ¬ p ∣ p-1 := fun h =>
    (Nat.not_le_of_gt (by omega : p-1 < p)) (Nat.le_of_dvd (by omega) h)
  have hNoPow : ¬ p ∣ q^e := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right h).mp hSource)
  have hNoQ : ¬ p ∣ q := fun h => hNoPow (dvd_pow h he)
  have hqCast : (q : ZMod p) ≠ 0 := fun h =>
    hNoQ ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hSmall : ¬ p ∣ q^e-1 := by
    intro h
    have hZero := (ZMod.natCast_eq_zero_iff (q^e-1) p).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one, hSign] at hZero
    exact ZMod.neg_one_ne_one (sub_eq_zero.mp hZero)
  have hTwoFactor : (2*e).factorization p = e.factorization p := by
    rw [Nat.factorization_mul (by decide) he, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpNoTwo, zero_add]
  have hSquared : (q^(2*e)-1).factorization p = (q^e+1).factorization p := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two,
      Nat.factorization_mul (by omega)
        (Nat.sub_ne_zero_of_lt (one_lt_pow' hq he)),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hSmall, add_zero, one_pow]
  have hDoubled : p ∣ q^(2*e)-1 := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two]
    exact hSource.mul_right _
  have hSubDvd : p ∣ q^(p-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hLeft := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : 2*e ≠ 0))
    hDoubled (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : p-1 ≠ 0)
  have hRight := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : p-1 ≠ 0))
    hSubDvd (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : 2*e ≠ 0)
  rw [← pow_mul, hSquared, Nat.factorization_eq_zero_of_not_dvd hpNoSub, add_zero] at hLeft
  rw [← pow_mul, hTwoFactor] at hRight
  rw [Nat.mul_comm (p-1) (2*e)] at hRight
  exact hLeft.symm.trans hRight

theorem source_single_iff {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = 1 ↔
      ¬ p^2 ∣ q^(p-1)-1 ∧ ¬ p ∣ e := by
  have hVal := source_valuation hp hp2 hq he hSource
  have hFermatPos : q^(p-1)-1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow' hq (by omega))
  have : Fact p.Prime := ⟨hp⟩
  have hFermat : p ∣ q^(p-1)-1 := by
    have hqCast : (q : ZMod p) ≠ 0 := by
      intro h
      have hd := dvd_pow ((ZMod.natCast_eq_zero_iff q p).mp h) he
      exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp hSource)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hPos := hp.factorization_pos_of_dvd hFermatPos hFermat
  rw [hp.pow_dvd_iff_le_factorization hFermatPos, hp.dvd_iff_one_le_factorization he, hVal]
  omega



open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

/-- Valuations of all odd blocks supplying a seed-simple prime. -/
theorem raw_budget {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (p2 : 2<p) (a : 0<n.factorization 2) (seed : (2^n.factorization 2+1).factorization p=1) :
    n.factorization p = 1+∑ q ∈ n.primeFactors.erase 2,(q^n.factorization q+1).factorization p := by
  have two : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  obtain ⟨_,bal⟩ := sum_udiv_of_isUnitaryPerfect perfect
  rw [sum_udiv_eq_prod perfect.2.ne'] at bal
  simp only [Nat.add_comm 1] at bal
  have z := congrArg (fun N : ℕ => N.factorization p) bal
  simp only [Nat.factorization_prod_apply (show ∀ q∈ n.primeFactors, q^n.factorization q+1≠0 by intros; positivity),
    Nat.factorization_mul (by decide : 2≠0) perfect.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬p∣2 from fun h => (not_le_of_gt p2) (Nat.le_of_dvd (by decide) h)),
    zero_add] at z
  rw [←add_sum_erase _ _ two,seed] at z
  exact z.symm

theorem receiver_budget {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (p2 : 2<p) (a : 0<n.factorization 2) (seed : (2^n.factorization 2+1).factorization p=1) :
    let D := (n.primeFactors.erase 2).filter (fun q => p∣q^n.factorization q+1)
    n.factorization p = 1+∑ q ∈ D, ((q^(p-1)-1).factorization p+(n.factorization q).factorization p) := by
  dsimp only
  rw [raw_budget perfect p2 a seed,Finset.sum_filter]
  congr 1
  apply sum_congr rfl
  intro q hq
  have hmem := (mem_erase.mp hq).2
  have qp := Nat.prime_of_mem_primeFactors hmem
  split_ifs with h
  · exact source_valuation hp p2 qp.one_lt (qp.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors hmem)).ne' h
  · exact Nat.factorization_eq_zero_of_not_dvd h

theorem square_receiver {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (p2 : 2<p) (a : 0<n.factorization 2) (seed : (2^n.factorization 2+1).factorization p=1)
    (sq : n.factorization p=2) (qmem : q∈n.primeFactors.erase 2) (edge : p∣q^n.factorization q+1) :
    (¬ p^2∣q^(p-1)-1) ∧ (¬ p∣n.factorization q) ∧
      ∀ r∈(n.primeFactors.erase 2).erase q, ¬ p∣r^n.factorization r+1 := by
  let f (r : ℕ) := (r^n.factorization r+1).factorization p
  have val := raw_budget perfect p2 a seed
  change n.factorization p=1+∑ r∈n.primeFactors.erase 2,f r at val
  rw [←add_sum_erase _ f qmem,sq] at val
  have pos : 0<f q := hp.factorization_pos_of_dvd (by positivity) edge
  have single : f q=1 := by omega
  have qm := (mem_erase.mp qmem).2
  have qp := Nat.prime_of_mem_primeFactors qm
  obtain ⟨base,exp⟩ := (source_single_iff hp p2 qp.one_lt (qp.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors qm)).ne' edge).mp single
  refine ⟨base,exp,?_⟩
  intro r hr hit
  have hpos : 0<f r := hp.factorization_pos_of_dvd (by positivity) hit
  have hle := Finset.single_le_sum (f:=f) (fun j _ => Nat.zero_le (f j)) hr
  omega

private theorem block_dvd {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (hp : p∈n.primeFactors) :
    p^n.factorization p+1 ∣ 2*n := by
  obtain ⟨_,bal⟩ := sum_udiv_of_isUnitaryPerfect perfect
  rw [sum_udiv_eq_prod perfect.2.ne'] at bal
  rw [←bal,Nat.add_comm (p^_)]
  exact dvd_prod_of_mem (fun q => 1+q^n.factorization q) hp

theorem seventeen_forces_repeat {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (sq : n.factorization p=2) (hit : 17∣p^2+1) :
    2≤n.factorization 3 ∨ 2≤n.factorization 17 := by
  have root : 17∣2*n := hit.trans (sq ▸ block_dvd perfect pm)
  have d17 : 17∣n := ((show Nat.Prime 17 by decide).dvd_mul.mp root).resolve_left (by decide)
  have pp : Nat.Prime 17 := by decide
  have epos := pp.factorization_pos_of_dvd perfect.2.ne' d17
  by_cases rich : 2≤n.factorization 17
  · exact Or.inr rich
  have simple : n.factorization 17=1 := by omega
  have adv := block_dvd perfect (Nat.mem_primeFactors.mpr ⟨pp,d17,perfect.2.ne'⟩)
  rw [simple,pow_one] at adv
  have nine : 9∣n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left ((show 9∣17+1 by decide).trans adv)
  exact Or.inl (((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization perfect.2.ne').mp (by exact nine))



private theorem conic_forward {x y z : ℕ} (eqn : x^2+y^2+1=3*x*y) (linear : x+z=3*y) :
    y^2+z^2+1=3*y*z := by
  nlinarith [congrArg (fun v : ℕ => v*x) linear,congrArg (fun v : ℕ => v*z) linear]

theorem fib_conic (i : ℕ) :
    Nat.fib (2*i+1)^2+Nat.fib (2*i+3)^2+1=3*Nat.fib (2*i+1)*Nat.fib (2*i+3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 2*(i+1)+1=2*i+3 by omega,show 2*(i+1)+3=2*i+5 by omega]
    exact conic_forward ih (fib_step (2*i+1))

theorem mutual_of_fib {i x y : ℕ} (fx : x=Nat.fib (2*i+1)) (fy : y=Nat.fib (2*i+3)) :
    x∣y^2+1 ∧ y∣x^2+1 := by
  have conic := fib_conic i
  rw [←fx,←fy] at conic
  constructor
  · apply (Nat.dvd_add_iff_right (dvd_pow_self x (by decide : 2≠0))).mpr
    rw [←Nat.add_assoc,conic,Nat.mul_comm 3 x,Nat.mul_assoc]; exact dvd_mul_right _ _
  · apply (Nat.dvd_add_iff_left (dvd_pow_self y (by decide : 2≠0))).mpr
    rw [show (x^2+1)+y^2=x^2+y^2+1 by ring,conic]; exact dvd_mul_left _ _

theorem prime_index {n : ℕ} (odd : Odd n) (prime : (Nat.fib n).Prime) : n.Prime := by
  have nz := odd.pos
  have n1 : n≠1 := by intro h; subst n; exact prime.ne_one (by decide)
  have r := Nat.minFac_prime n1
  have d := Nat.minFac_dvd n
  have r2 : n.minFac≠2 := by intro h; rw [h] at d; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)
  have at3 : 3≤n.minFac := by have := r.two_le; omega
  have fpos : 1<Nat.fib n.minFac := (show 1<Nat.fib 3 by decide).trans_le (Nat.fib_mono at3)
  have equal := ((Nat.dvd_prime prime).mp (Nat.fib_dvd _ _ d)).resolve_left (by omega)
  have rn : n.minFac=n := by
    have le := Nat.le_of_dvd nz d
    by_contra! ne
    have := (Nat.fib_lt_fib (show 2≤n.minFac by omega)).mpr (show n.minFac<n by omega)
    omega
  exact rn ▸ r

theorem pair_restrictions {n x y i : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈n.primeFactors) (ym : y∈n.primeFactors) (x2 : x≠2) (y2 : y≠2)
    (xs : n.factorization x=2) (ys : n.factorization y=2)
    (fx : x=Nat.fib (2*i+1)) (fy : y=Nat.fib (2*i+3)) :
    (2*i+1).Prime ∧ (2*i+3).Prime ∧
      (2≤n.factorization 3 ∨ 2≤n.factorization 17 ∨
       ((i+1)%9=0 ∧ ((x%17=1 ∧ y%17=1) ∨ (x%17=16 ∧ y%17=16)))) := by
  have xp := Nat.prime_of_mem_primeFactors xm
  have yp := Nat.prime_of_mem_primeFactors ym
  refine ⟨prime_index (by exact ⟨i,by omega⟩) (fx ▸ xp),prime_index (by exact ⟨i+1,by omega⟩) (fy ▸ yp),?_⟩
  rcases sieve_seventeen fx fy (xp.mod_two_eq_one_iff_ne_two.mpr x2) (yp.mod_two_eq_one_iff_ne_two.mpr y2) with (h|h)|h
  · rcases seventeen_forces_repeat perfect xm xs h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases seventeen_forces_repeat perfect ym ys h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)



private theorem proper_factor {N d : ℕ} (prime : N.Prime) (one : 1<d) (lt : d<N) (factor : d∣N) : False := by
  rcases (Nat.dvd_prime prime).mp factor with h|h <;> omega

set_option maxRecDepth 4000 in
/-- In the allowed residue class, a pair of prime Fibonacci numbers needs indices
at least 431 and 433. The six pairs of smaller twin prime indices have explicit
proper factors. All other indices are excluded by primality of the indices. -/
theorem lower_index {i : ℕ} (residue : (i+1)%9=0)
    (leftIndex : (2*i+1).Prime) (rightIndex : (2*i+3).Prime)
    (leftPrime : (Nat.fib (2*i+1)).Prime) (rightPrime : (Nat.fib (2*i+3)).Prime) : 215 ≤ i := by
  have checked (t : Fin 24) (nonzero : 0<t.val) (leftIndex : (18*t.val-1).Prime) (rightIndex : (18*t.val+1).Prime)
      (leftPrime : (Nat.fib (18*t.val-1)).Prime) (rightPrime : (Nat.fib (18*t.val+1)).Prime) : False := by
    fin_cases t
    · exact (by decide : ¬0<0) nonzero
    · exact proper_factor rightPrime (d:=37) (by decide) (by decide) (by decide)
    · exact (by decide : ¬Nat.Prime 35) leftIndex
    · exact (by decide : ¬Nat.Prime 55) rightIndex
    · exact proper_factor leftPrime (d:=6673) (by decide) (by decide) (by decide)
    · exact (by decide : ¬Nat.Prime 91) rightIndex
    · exact proper_factor leftPrime (d:=1247833) (by decide) (by decide) (by decide)
    · exact (by decide : ¬Nat.Prime 125) leftIndex
    · exact (by decide : ¬Nat.Prime 143) leftIndex
    · exact (by decide : ¬Nat.Prime 161) leftIndex
    · exact proper_factor rightPrime (d:=8689) (by decide) (by decide) (by decide)
    · exact proper_factor rightPrime (d:=397) (by decide) (by decide) (by decide)
    · exact (by decide : ¬Nat.Prime 215) leftIndex
    · exact (by decide : ¬Nat.Prime 235) rightIndex
    · exact (by decide : ¬Nat.Prime 253) rightIndex
    · exact proper_factor leftPrime (d:=5381) (by decide) (by decide) (by decide)
    · exact (by decide : ¬Nat.Prime 287) leftIndex
    · exact (by decide : ¬Nat.Prime 305) leftIndex
    · exact (by decide : ¬Nat.Prime 323) leftIndex
    · exact (by decide : ¬Nat.Prime 341) leftIndex
    · exact (by decide : ¬Nat.Prime 361) rightIndex
    · exact (by decide : ¬Nat.Prime 377) leftIndex
    · exact (by decide : ¬Nat.Prime 395) leftIndex
    · exact (by decide : ¬Nat.Prime 413) leftIndex
  by_contra! short
  let t : Fin 24 := ⟨(i+1)/9,by omega⟩
  have a : 18*t.val-1=2*i+1 := by dsimp [t]; omega
  have b : 18*t.val+1=2*i+3 := by dsimp [t]; omega
  exact checked t (by dsimp [t]; omega) (a ▸ leftIndex) (b ▸ rightIndex) (a ▸ leftPrime) (b ▸ rightPrime)

theorem paired_window {n x y i : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈n.primeFactors) (ym : y∈n.primeFactors) (x2 : x≠2) (y2 : y≠2)
    (xs : n.factorization x=2) (ys : n.factorization y=2)
    (fx : x=Nat.fib (2*i+1)) (fy : y=Nat.fib (2*i+3)) :
    (2*i+1).Prime ∧ (2*i+3).Prime ∧
      (2≤n.factorization 3 ∨ 2≤n.factorization 17 ∨
       (215 ≤ i ∧ (i+1)%9=0 ∧ ((x%17=1 ∧ y%17=1) ∨ (x%17=16 ∧ y%17=16)))) := by
  obtain ⟨li,ri,h⟩ := pair_restrictions perfect xm ym x2 y2 xs ys fx fy
  refine ⟨li,ri,?_⟩
  rcases h with h|h|⟨residue,sign⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨lower_index residue li ri (fx ▸ Nat.prime_of_mem_primeFactors xm)
      (fy ▸ Nat.prime_of_mem_primeFactors ym),residue,sign⟩)



private theorem three_not_square_block (w : ℕ) : ¬3∣w^2+1 := by
  intro h
  have congruence := ((Nat.mod_modEq w 3).pow 2).add_right 1
  have rem : ((w%3)^2+1)%3=0 := congruence.trans (Nat.modEq_zero_iff_dvd.mpr h)
  have range := Nat.mod_lt w (by decide : 0<3)
  rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with h|h|h <;> rw [h] at rem <;> norm_num at rem

private theorem seventeen_not_mutual {w : ℕ} (prime : w.Prime) (odd : w≠2)
    (takes : 17∣w^2+1) (gives : w∣17^2+1) : False := by
  rw [show 17^2+1=2*5*29 by decide] at gives
  rcases prime.dvd_mul.mp gives with g|g
  · rcases prime.dvd_mul.mp g with g|g
    · exact odd ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 2)).mp g)
    · have eq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 5)).mp g
      subst w; exact (by decide : ¬17∣5^2+1) takes
  · have eq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 29)).mp g
    subst w; exact (by decide : ¬17∣29^2+1) takes

/-- If these are the only two repeated odd primes, the smaller is at least F_431.
The first possible index pair is (431,433). -/
theorem isolated_pair {n x y : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈n.primeFactors) (ym : y∈n.primeFactors) (x2 : x≠2) (y2 : y≠2)
    (xy : x<y) (xs : n.factorization x=2) (ys : n.factorization y=2)
    (forward : x∣y^2+1) (back : y∣x^2+1)
    (only : ∀ p, p.Prime → p≠2 → 2≤n.factorization p → p=x ∨ p=y) :
    Nat.fib 431≤x ∧ Nat.fib 433≤y ∧ 17∣y-x := by
  have xp := Nat.prime_of_mem_primeFactors xm
  have yp := Nat.prime_of_mem_primeFactors ym
  obtain ⟨_,i,fx,fy⟩ := classify xp yp xy forward back
  obtain ⟨_,_,h⟩ := paired_window perfect xm ym x2 y2 xs ys fx fy
  rcases h with h|h|⟨low,_,sign⟩
  · rcases only 3 (by decide) (by decide) h with h|h
    · exact False.elim (three_not_square_block y (h.symm ▸ forward))
    · exact False.elim (three_not_square_block x (h.symm ▸ back))
  · rcases only 17 (by decide) (by decide) h with h|h
    · rw [←h] at forward back
      exact False.elim (seventeen_not_mutual yp y2 forward back)
    · rw [←h] at forward back
      exact False.elim (seventeen_not_mutual xp x2 back forward)
  · have same : x≡y [MOD 17] := by rcases sign with ⟨hx,hy⟩|⟨hx,hy⟩ <;> exact hx.trans hy.symm
    refine ⟨?_,?_,(Nat.modEq_iff_dvd' xy.le).mp same⟩
    · rw [fx]; exact Nat.fib_mono (by omega : 431≤2*i+1)
    · rw [fy]; exact Nat.fib_mono (by omega : 433≤2*i+3)

/-- Bound a seed-simple receiver when the supplying edge does not return. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p))) →
    ∀ p∈R, ∀ q∈R.erase p, p∣z → (¬p^2∣2^(p-1)-1) → (¬p∣n.factorization 2) →
    p∣q^n.factorization q+1 →
    (n.factorization p=2 → (¬p^2∣q^(p-1)-1) ∧ (¬p∣n.factorization q) ∧
      ∀ r∈(n.primeFactors.erase 2).erase q, ¬p∣r^n.factorization r+1) →
    (¬q∣p^n.factorization p+1) → p≤A

/-- Bound a seed-simple receiver in a reciprocal pair with at least one exponent above two. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p))) →
    ∀ p∈R, ∀ q∈R.erase p, p∣z → (¬p^2∣2^(p-1)-1) → (¬p∣n.factorization 2) →
    p∣q^n.factorization q+1 →
    (n.factorization p=2 → (¬p^2∣q^(p-1)-1) ∧ (¬p∣n.factorization q) ∧
      ∀ r∈(n.primeFactors.erase 2).erase q, ¬p∣r^n.factorization r+1) →
    q∣p^n.factorization p+1 → (3≤n.factorization p ∨ 3≤n.factorization q) → p≤A

/-- Bound the common index of a reciprocal square pair in the Fibonacci sequence. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p))) →
    ∀ i x y : ℕ, x=Nat.fib (2*i+1) → y=Nat.fib (2*i+3) → x∈R → y∈R → x<y →
    n.factorization x=2 → n.factorization y=2 → (z.factorization x=1 ∨ z.factorization y=1) →
    (2*i+1).Prime → (2*i+3).Prime →
    (2≤n.factorization 3 ∨ 2≤n.factorization 17 ∨
      (215 ≤ i ∧ (i+1)%9=0 ∧ ((x%17=1 ∧ y%17=1) ∨ (x%17=16 ∧ y%17=16)))) → i ≤ A

theorem individual {R : Finset ℕ} {e : ℕ → ℕ} {z p q A : ℕ}
    (positive : ∀ x∈R, 0<x)
    (cap : (∏ r∈R.filter (fun r => z.factorization r=1 ∧ ∃ s∈R.erase r, r∣1+s^e s), r) ≤ A)
    (pr : p∈R) (qr : q∈R.erase p) (single : z.factorization p=1) (hit : p∣q^e q+1) : p≤A := by
  let U := R.filter (fun r => z.factorization r=1 ∧ ∃ s∈R.erase r, r∣1+s^e s)
  have mem : p∈U := mem_filter.mpr ⟨pr,single,q,qr,by simpa only [Nat.add_comm 1] using hit⟩
  have pos := Finset.prod_pos (fun r (hr : r∈U) => positive r (mem_filter.mp hr).1)
  exact (Nat.le_of_dvd pos (dvd_prod_of_mem (fun r : ℕ => r) mem)).trans cap

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  let M := max (max A B) (Nat.fib (2*C+3))
  refine ⟨∏ p ∈ Icc 1 M,p,?_⟩
  intro n perfect S R z hs ha hc hz cross
  let U := R.filter (fun p => z.factorization p=1 ∧ ∃ q∈R.erase p, p∣1+q^n.factorization q)
  change (∏ p∈U,p) ≤ _
  have pinfo (p : ℕ) (pr : p∈R) : p∈n.primeFactors ∧ p≠2 ∧ 2≤n.factorization p := by
    obtain ⟨pm,p2,en⟩ := mem_filter.mp pr
    have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    exact ⟨pm,p2,by omega⟩
  have forPair (x y : ℕ) (xr : x∈R) (yr : y∈R) (xy : x<y)
      (xs : n.factorization x=2) (ys : n.factorization y=2) (forward : x∣y^2+1) (back : y∣x^2+1)
      (seeded : z.factorization x=1 ∨ z.factorization y=1) : y≤M := by
    obtain ⟨xm,x2,_⟩ := pinfo x xr
    obtain ⟨ym,y2,_⟩ := pinfo y yr
    obtain ⟨_,i,fx,fy⟩ := classify (Nat.prime_of_mem_primeFactors xm) (Nat.prime_of_mem_primeFactors ym) xy forward back
    obtain ⟨left,right,window⟩ := paired_window perfect xm ym x2 y2 xs ys fx fy
    have bound := hC n perfect hs ha hc hz cross i x y fx fy xr yr xy xs ys seeded left right window
    exact fy ▸ ((Nat.fib_mono (show 2*i+3≤2*C+3 by omega)).trans (le_max_right _ _))
  have point (p : ℕ) (inU : p∈U) : p≤M := by
    obtain ⟨pr,single,q,qr,source⟩ := mem_filter.mp inU
    obtain ⟨different,qR⟩ := mem_erase.mp qr
    obtain ⟨pm,p2,ep⟩ := pinfo p pr
    obtain ⟨qm,q2,eq⟩ := pinfo q qR
    have pp := Nat.prime_of_mem_primeFactors pm
    have oddp : 2<p := by have := pp.two_le; omega
    have hit : p∣q^n.factorization q+1 := by simpa only [Nat.add_comm 1] using source
    have zd : p∣z := (pp.dvd_iff_one_le_factorization (by dsimp [z]; positivity)).mpr (by omega)
    have clean := (source_single_iff pp oddp (by decide : 1<2) (by omega : n.factorization 2≠0) zd).mp single
    have uniq := fun sq => square_receiver perfect pp oddp (by omega) single sq (mem_erase.mpr ⟨q2,qm⟩) hit
    by_cases reverse : q∣p^n.factorization p+1
    · by_cases both : n.factorization p=2 ∧ n.factorization q=2
      · have forward : p∣q^2+1 := by simpa only [both.2] using hit
        have back : q∣p^2+1 := by simpa only [both.1] using reverse
        rcases lt_or_gt_of_ne different.symm with lt|gt
        · exact lt.le.trans (forPair p q pr qR lt both.1 both.2 forward back (Or.inl single))
        · exact forPair q p qR pr gt both.2 both.1 back forward (Or.inr single)
      · have high : 3≤n.factorization p ∨ 3≤n.factorization q := by omega
        have b := hB n perfect hs ha hc hz cross p pr q qr zd clean.1 clean.2 hit uniq reverse high
        exact b.trans ((le_max_right A B).trans (le_max_left _ _))
    · have b := hA n perfect hs ha hc hz cross p pr q qr zd clean.1 clean.2 hit uniq reverse
      exact b.trans ((le_max_left A B).trans (le_max_left _ _))
  have sub : U ⊆ Icc 1 M := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (pinfo p (mem_filter.mp hp).1).1).pos,point p hp⟩
  exact prod_le_prod_of_subset_of_one_le' sub (fun p h _ => (mem_Icc.mp h).1)

/-- Every proposed bound follows back from any uniform bound for the parent's product. -/
theorem bounds_necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R1.H1) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨A,cap⟩ := parent
  refine ⟨⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩
  all_goals intro n perfect S R z hs ha hc hz cross
  all_goals
    have bound := cap n perfect hs ha hc hz cross
    have pos (p : ℕ) (pr : p∈R) : 0<p := (Nat.prime_of_mem_primeFactors (mem_filter.mp pr).1).pos
  · intro p pr q qr zd cf ce hit _ _
    have pm := (mem_filter.mp pr).1
    have pp := Nat.prime_of_mem_primeFactors pm
    have big : 2<p := by have := pp.two_le; have := (mem_filter.mp pr).2.1; omega
    have ss := (source_single_iff pp big (by decide : 1<2) (by omega : n.factorization 2≠0) zd).mpr ⟨cf,ce⟩
    exact individual pos bound pr qr ss hit
  · intro p pr q qr zd cf ce hit _ _ _
    have pm := (mem_filter.mp pr).1
    have pp := Nat.prime_of_mem_primeFactors pm
    have big : 2<p := by have := pp.two_le; have := (mem_filter.mp pr).2.1; omega
    have ss := (source_single_iff pp big (by decide : 1<2) (by omega : n.factorization 2≠0) zd).mpr ⟨cf,ce⟩
    exact individual pos bound pr qr ss hit
  · intro i x y fx fy xr yr xy xs ys seed _ _ _
    obtain ⟨forward,back⟩ := mutual_of_fib fx fy
    have bix : i≤x := by have := Nat.le_fib_add_one (2*i+1); omega
    rcases seed with seed|seed
    · have onX := individual pos bound xr (mem_erase.mpr ⟨xy.ne.symm,yr⟩) seed (by simpa [ys] using forward)
      exact bix.trans onX
    · have onY := individual pos bound yr (mem_erase.mpr ⟨xy.ne,xr⟩) seed (by simpa [xs] using back)
      exact bix.trans (xy.le.trans onY)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R1_H1_R1
