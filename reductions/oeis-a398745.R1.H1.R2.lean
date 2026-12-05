import OMAReductions.R_oeis_a398745_R1

/-!
# Critical prime divisors and long inverse paths for the Pell cubic

Igor Zhuk posed this conjecture in OEIS A398745. The finite-field orbit formulation and periodic-point criterion come from KoaOkano's parent reduction. David N. Breslauer previously checked the range up to Pell index 53 and found avoiding cycles at indices 29 and 59 (desk note 871103).

The first two hypotheses separate primality testing from the finite dynamics. The seven surviving Pell indices are 29, 53, 59, 101, 181, 523 and 1301. The hypotenuses at 53 and 101 have complete inverse basins of sizes 19 and 7, both omitting 2. The other five have explicit avoiding cycles. The arithmetic sieve and finite dynamics have been checked separately with Lean.

For the third hypothesis, set f(x)=x(1−2x²). A completely collapsing prime in the residual family must divide exactly one factor D_j⁴+B_j² of the critical orbit. Moreover, for every d with 2·3^d+1<p there must be a point x for which 4(f^[d](x))⁴+1=0. The two necessary conditions and their connection to the original statement are proved here.

Formalization and new certificates by @i-qedaudit. https://oeis.org/A398745
-/

namespace OMA.A398745.CubicPell
theorem all_pairs (u : ℕ → ℕ × ℕ) (zero : u 0=(0,1))
    (step : ∀ k, u (k+1)=(fun (t : ℕ × ℕ) => (3*t.1+2*t.2+1,4*t.1+3*t.2+2)) (u k)) (n p : ℕ) (square : p^2=n^2+(n+1)^2) : ∃ k, u k=(n,p) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases small : n<3
    · interval_cases n <;> norm_num at square
      · obtain rfl : p=1 := by nlinarith
        exact ⟨0,zero⟩
      · by_cases q : p≤2 <;> nlinarith
      · by_cases q : p≤3 <;> nlinarith
    · have large : 3≤n := by omega
      have o : n<p := by nlinarith
      have below : 2*p ≤ 3*n+1 := by
        by_contra! h
        nlinarith [sq_nonneg (n-3:ℤ), Nat.mul_le_mul (show 3≤n from large) (show n+1≤n+1 from le_rfl)]
      have above : 4*n+2 ≤ 3*p := by
        by_contra! h
        nlinarith [Nat.pow_le_pow_left (show 3*p≤4*n+2 from h.le) 2]
      let a := 3*n+1-2*p
      let b := 3*p-(4*n+2)
      have ha : a+2*p=3*n+1 := Nat.sub_add_cancel below
      have hb : b+(4*n+2)=3*p := Nat.sub_add_cancel above
      have less : a<n := by omega
      have next : b^2=a^2+(a+1)^2 := by
        zify at ha hb square ⊢
        linear_combination square - ((b:ℤ)+3*p-4*n-2)*(-hb)
          + ((a:ℤ)+3*n+1-2*p)*(-2*ha) - 2*ha
      obtain ⟨k,hk⟩ := ih a less b next
      refine ⟨k+1,?_⟩
      simp only [step,hk,Prod.mk.injEq]
      omega

theorem mod24_pairs (u : ℕ → ℕ × ℕ) (zero : u 0=(0,1))
    (step : ∀ k, u (k+1)=(fun (t : ℕ × ℕ) => (3*t.1+2*t.2+1,4*t.1+3*t.2+2)) (u k)) (k : ℕ) :
    let a := (u k).1
    let b := (u k).2
    (a%24=0 ∧ b%24=1) ∨ (a%24=3 ∧ b%24=5) ∨
    (a%24=20 ∧ b%24=5) ∨ (a%24=23 ∧ b%24=1) := by
  induction k with
  | zero => rw [zero]; decide
  | succ k ih =>
    rcases eq : u k with ⟨a,b⟩
    simp only [step,eq] at ih ⊢
    omega
end OMA.A398745.CubicPell

namespace OMA.A398745.CubicPell
open Polynomial
open scoped Polynomial

theorem iter_polynomial {K : Type*} [Field K] (two : (2:K)≠0) (d : ℕ) :
    ∃ P : K[X], P.natDegree=3^d ∧ ∀ z : K,
      P.eval z=(fun u : K => u*(1-2*u^2))^[d] z := by
  let F : K[X] := X - C 2 * X^3
  have degF : F.natDegree=3 := by
    have deg3 : (C (2:K)*X^3).natDegree=3 := by rw [natDegree_C_mul two,natDegree_X_pow]
    change (X-C (2:K)*X^3).natDegree=3
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_X,deg3]; decide),deg3]
  induction d with
  | zero => exact ⟨X,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨P,hdeg,heval⟩ := ih
    refine ⟨F.comp P,by rw [natDegree_comp,degF,hdeg,pow_succ'],?_⟩
    intro z
    simp only [eval_comp,F,eval_sub,eval_X,eval_mul,eval_C,eval_pow,heval,Function.iterate_succ_apply']
    ring

theorem long_root_needed {p : ℕ} (hp : p.Prime) (h8 : p%8=5) (d : ℕ) (large : 2*3^d+1<p)
    (all : ∀ x : ZMod p, ∃ j : ℕ, let y := (fun u : ZMod p => u*(1-2*u^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) :
    ∃ x : ZMod p, 4*((fun u : ZMod p => u*(1-2*u^2))^[d] x)^4+1=0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have positive : 0<3^d := by positivity
  have hgt : 2<p := by omega
  have htwo : (2:ZMod p)≠0 := by
    intro z
    have := Nat.le_of_dvd (by decide : 0<2)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z))
    omega
  let f := fun u : ZMod p => u*(1-2*u^2)
  obtain ⟨P,degP,eP⟩ := iter_polynomial htwo d
  have degP2 : (P^2).natDegree=2*3^d := by rw [natDegree_pow,degP]
  have degS : (P^2-1).natDegree=2*3^d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,degP2]; omega),degP2]
  have S0 : P^2-1≠0 := by
    intro hz; rw [hz,natDegree_zero] at degS; omega
  let Q := (X : (ZMod p)[X])*(P^2-1)
  have degQ : Q.natDegree=2*3^d+1 := by rw [show Q=X*(P^2-1) from rfl,natDegree_X_mul S0,degS]
  have exists_x : ∃ x : ZMod p, Q.eval x≠0 := by
    by_contra! none
    have h := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q Function.injective_id none
      (by rw [ZMod.card,degQ]; exact large)
    rw [h,natDegree_zero] at degQ
    omega
  obtain ⟨x,hx⟩ := exists_x
  have hx' : x*((f^[d] x)^2-1)≠0 := by
    simpa only [Q,eval_mul,eval_X,eval_sub,eval_pow,eval_one,eP,f] using hx
  have xn : x≠0 := fun h => hx' (by rw [h,zero_mul])
  have notSquare : ¬ IsSquare (2:ZMod p) := by
    intro hs
    have := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mp hs
    omega
  have nonzero (u : ZMod p) (hu : u≠0) : f u≠0 := by
    intro z
    rcases mul_eq_zero.mp z with h|h
    · exact hu h
    · exact notSquare ⟨2*u, by linear_combination 2*h⟩
  have nonzeroIter (k : ℕ) : f^[k] x ≠ 0 := by
    induction k with
    | zero => exact xn
    | succ k ih => rw [Function.iterate_succ_apply']; exact nonzero _ ih
  have factor (u : ZMod p) : (f u)^2-1=(u^2-1)*(4*u^4+1) := by dsimp [f]; ring
  have keep (k : ℕ) (u : ZMod p) (hu : u^2-1=0) : (f^[k] u)^2-1=0 := by
    induction k with
    | zero => exact hu
    | succ k ih => rw [Function.iterate_succ_apply',factor,ih,zero_mul]
  by_contra! no
  have previous (u : ZMod p) (hit : (f^[d] (f u))^2-1=0) : (f^[d] u)^2-1=0 := by
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',factor] at hit
    exact (mul_eq_zero.mp hit).resolve_right (no u)
  have back (j : ℕ) (hit : (f^[d] (f^[j] x))^2-1=0) : (f^[d] x)^2-1=0 := by
    induction j with
    | zero => exact hit
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hit
      exact ih (previous _ hit)
  obtain ⟨j,hj⟩ := all x
  change f^[j] x = -1 ∨ f^[j] x = 0 ∨ f^[j] x = 1 at hj
  have ht : (f^[j] x)^2-1=0 := by
    rcases hj with h|h|h
    · rw [h]; ring
    · exact (nonzeroIter j h).elim
    · rw [h]; ring
  exact hx' (by rw [back j (keep d _ ht),mul_zero])
end OMA.A398745.CubicPell

namespace OMA.A398745.CubicPell
theorem square_six {p : ℕ} (hp : p.Prime) (large : 6<p) (h8 : p%8=5) (h3 : p%3=2) :
    IsSquare (6:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have l2 : legendreSym p 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff' p (a:=2)).mpr
    intro h
    have := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mp (by simpa using h)
    omega
  have pm : (p:ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod p 3,h3]
    rfl
  have l3 : legendreSym p 3 = -1 := by
    have swap : legendreSym p 3=legendreSym 3 p := by
      simpa only [Nat.cast_ofNat] using
        (legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=3) (by omega) (by decide)).symm
    rw [swap]
    apply (legendreSym.eq_neg_one_iff' 3).mpr
    rw [pm]
    intro h
    have := (ZMod.exists_sq_eq_two_iff (p:=3) (by decide)).mp h
    omega
  have hn : ((6:ℕ):ZMod p)≠0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<6) ((ZMod.natCast_eq_zero_iff 6 p).mp h)
    omega
  apply (legendreSym.eq_one_iff' p hn).mp
  change legendreSym p 6=1
  rw [show (6:ℤ)=2*3 from rfl,legendreSym.mul,l2,l3]
  norm_num

theorem critical_factor_identity {K : Type*} [CommRing K] (a b v : K)
    (sm : a+b=0) (df : a-b = -v^2) (ff : v^4+b^2=0) : 5*b^2=0 := by
  linear_combination ff + (v^2+2*b)*(sm-df)

theorem critical_condition {p : ℕ} (hp : p.Prime) (large : 6<p) (h8 : p%8=5) (h3 : p%3=2)
    (all : ∀ x : ZMod p, ∃ j : ℕ, let y := (fun u : ZMod p => u*(1-2*u^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) :
    let criticalAB : ℕ → ℤ × ℤ := Nat.rec (2,3) (fun (_ : ℕ) (t : ℤ × ℤ) => (t.1^3-t.1^2*t.2+t.2^3,t.2^3))
    let criticalD : ℕ → ℤ := Nat.rec (1:ℤ) (fun j z => z*(criticalAB j).1)
    ∃! j : ℕ, (p:ℤ) ∣ (criticalD j)^4+(criticalAB j).2^2 := by
  let criticalAB : ℕ → ℤ × ℤ := Nat.rec (2,3) (fun (_ : ℕ) (t : ℤ × ℤ) => (t.1^3-t.1^2*t.2+t.2^3,t.2^3))
  let criticalD : ℕ → ℤ := Nat.rec (1:ℤ) (fun j z => z*(criticalAB j).1)
  let criticalFactor := fun j => (criticalD j)^4+(criticalAB j).2^2
  have ab0 : criticalAB 0=(2,3) := rfl
  have abS (k : ℕ) : criticalAB (k+1)=(fun (_ : ℕ) (t : ℤ × ℤ) => (t.1^3-t.1^2*t.2+t.2^3,t.2^3)) k (criticalAB k) := rfl
  have d0 : criticalD 0=1 := rfl
  have dS (k : ℕ) : criticalD (k+1)=criticalD k*(criticalAB k).1 := rfl
  change ∃! j : ℕ, (p:ℤ) ∣ criticalFactor j
  have critical_divisor {p : ℕ} (hp : p.Prime) (large : 6<p) (h8 : p%8=5) (h3 : p%3=2)
      (all : ∀ x : ZMod p, ∃ j : ℕ, let y := (fun u : ZMod p => u*(1-2*u^2))^[j] x
        y = -1 ∨ y = 0 ∨ y = 1) :
      ∃ j : ℕ, (p:ℤ) ∣ (criticalAB j).1 + (criticalAB j).2 := by
    let _ : Fact p.Prime := ⟨hp⟩
    have six : (6:ZMod p)≠0 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0<6) ((ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h))
      omega
    obtain ⟨s,hs⟩ := square_six hp large h8 h3
    have sn : s≠0 := by intro h; apply six; simp [h] at hs; exact hs
    let c := s⁻¹
    have ccrit : (6:ZMod p)*c^2=1 := by dsimp [c]; rw [hs]; field_simp [sn]
    let f := fun u : ZMod p => u*(1-2*u^2)
    let v := fun u : ZMod p => 1-2*u^2
    have vnext (x : ZMod p) : v (f x)=(v x)^3-(v x)^2+1 := by dsimp [f,v]; ring
    have coord (k : ℕ) : ((criticalAB k).1:ZMod p)=((criticalAB k).2:ZMod p)*v (f^[k] c) := by
      induction k with
      | zero =>
        norm_num only [ab0,Function.iterate_zero_apply,Int.cast_ofNat,v]
        linear_combination ccrit
      | succ k ih =>
        rcases e : criticalAB k with ⟨a,b⟩
        simp only [abS,e,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,
          Function.iterate_succ_apply',vnext] at ⊢
        rw [e] at ih
        simp only at ih
        rw [ih]; ring
    have notSquare : ¬IsSquare (2:ZMod p) := by
      intro h
      have := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mp h
      omega
    have nz (k : ℕ) : f^[k] c≠0 := by
      induction k with
      | zero => exact inv_ne_zero sn
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change f^[k] c * (1-2*(f^[k] c)^2) ≠ 0
        apply mul_ne_zero ih
        intro h
        exact notSquare ⟨2*(f^[k] c),by linear_combination 2*h⟩
    obtain ⟨j,hj⟩ := all c
    change f^[j] c = -1 ∨ f^[j] c = 0 ∨ f^[j] c = 1 at hj
    have last : v (f^[j] c) = -1 := by
      rcases hj with h|h|h
      · rw [h]; dsimp [v]; ring
      · exact (nz j h).elim
      · rw [h]; dsimp [v]; ring
    refine ⟨j,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    rw [Int.cast_add,coord j,last]
    ring
  have critical_diff (k : ℕ) :
      (criticalAB k).1 - (criticalAB k).2 = -(criticalD k)^2 := by
    induction k with
    | zero => norm_num [ab0,d0]
    | succ k ih =>
      rcases h : criticalAB k with ⟨a,b⟩
      simp only [abS,dS,h] at ih ⊢
      linear_combination a^2*ih

  have critical_sum (k : ℕ) :
      (criticalAB (k+1)).1+(criticalAB (k+1)).2 =
        ((criticalAB k).1+(criticalAB k).2)*criticalFactor k := by
    rcases h : criticalAB k with ⟨a,b⟩
    have hd := critical_diff k
    simp only [h] at hd
    have t : (a-b)^2=(criticalD k)^4 := by rw [hd]; ring
    simp only [abS,h,criticalFactor]
    rw [←t]; ring

  have critical_denom (k : ℕ) : (criticalAB k).2=(3:ℤ)^(3^k:ℕ) := by
    induction k with
    | zero => norm_num [ab0,d0]
    | succ k ih =>
      rcases h : criticalAB k with ⟨a,b⟩
      simp only [abS,h] at ih ⊢
      rw [ih,←pow_mul,pow_succ]

  have entry_unique {p : ℕ} (hp : p.Prime) (large : 6<p)
      (hits : ∃ j : ℕ, (p:ℤ) ∣ (criticalAB j).1 + (criticalAB j).2) :
      ∃! j : ℕ, (p:ℤ) ∣ criticalFactor j := by
    let _ : Fact p.Prime := ⟨hp⟩
    have primeZ : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have nonzeroNat (q : ℕ) (pos : 0<q) (small : q<p) : (q:ZMod p)≠0 := by
      intro z
      have := Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff q p).mp z)
      omega
    have five : (5:ZMod p)≠0 := by simpa using nonzeroNat 5 (by decide) (by omega)
    have three : (3:ZMod p)≠0 := by simpa using nonzeroNat 3 (by decide) (by omega)
    have enters (j : ℕ) (h : (p:ℤ) ∣ (criticalAB j).1+(criticalAB j).2) :
        ∃ i, (p:ℤ)∣criticalFactor i := by
      induction j with
      | zero =>
        have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
        exact (five (by norm_num [ab0] at eq ⊢; exact eq)).elim
      | succ j ih =>
        rw [critical_sum] at h
        rcases primeZ.dvd_mul.mp h with h|h
        · exact ih h
        · exact ⟨j,h⟩
    have persists (i t : ℕ) (hi : (p:ℤ)∣criticalFactor i) (lt : i<t) :
        (p:ℤ)∣(criticalAB t).1+(criticalAB t).2 := by
      induction t with
      | zero => omega
      | succ t ih =>
        rw [critical_sum]
        rcases (show i=t ∨ i<t by omega) with h|h
        · exact dvd_mul_of_dvd_right (h ▸ hi) _
        · exact dvd_mul_of_dvd_left (ih h) _
    have distinct (i t : ℕ) (hi : (p:ℤ)∣criticalFactor i) (lt : i<t) : ¬(p:ℤ)∣criticalFactor t := by
      intro ht
      have sm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (persists i t hi lt)
      have ff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
      have df := congrArg (fun z : ℤ => (z : ZMod p)) (critical_diff t)
      push_cast at sm df
      simp only [criticalFactor,Int.cast_add,Int.cast_pow] at ff
      have bne : ((criticalAB t).2:ZMod p)≠0 := by
        rw [critical_denom,Int.cast_pow,Int.cast_ofNat]; exact pow_ne_zero _ three
      have contradiction := critical_factor_identity _ _ _ sm df ff
      exact mul_ne_zero five (pow_ne_zero _ bne) contradiction
    obtain ⟨j,h⟩ := hits
    obtain ⟨i,hi⟩ := enters j h
    refine ⟨i,hi,?_⟩
    intro t ht
    rcases lt_trichotomy i t with lt|eq|lt
    · exact (distinct i t hi lt ht).elim
    · exact eq.symm
    · exact (distinct t i ht lt hi).elim
  exact entry_unique hp large (critical_divisor hp large h8 h3 all)

end OMA.A398745.CubicPell

namespace OMA.R_oeis_a398745_R1_H1_R2
open OMA.A398745.CubicPell

/-- The finite prime sieve on Pell hypotenuses before odd index 8093. -/
def H1 : Prop :=
  let u : ℕ → ℕ × ℕ := Nat.rec (0,1) (fun (_ : ℕ) (t : ℕ × ℕ) => (3*t.1+2*t.2+1,4*t.1+3*t.2+2))
  ∀ k : ℕ, k < 4046 → 23660 < (u k).1 → (u k).2.Prime → (u k).2 % 3 ≠ 1 →
    k ∈ ([14,26,29,50,90,261,650] : List ℕ)

/-- For the seven surviving indices a cycle or a closed inverse basin suffices. -/
def H2 : Prop :=
  let u : ℕ → ℕ × ℕ := Nat.rec (0,1) (fun (_ : ℕ) (t : ℕ × ℕ) => (3*t.1+2*t.2+1,4*t.1+3*t.2+2))
  ∀ k ∈ ([14,26,29,50,90,261,650] : List ℕ), let p := (u k).2
    p.Prime → ¬(∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1)

/-- For larger indices only primes entering the critical orbit at a unique factor
and supporting long quartic preimages need an avoiding periodic point. -/
def H3 : Prop :=
  let u : ℕ → ℕ × ℕ := Nat.rec (0,1) (fun (_ : ℕ) (t : ℕ × ℕ) => (3*t.1+2*t.2+1,4*t.1+3*t.2+2))
  let criticalAB : ℕ → ℤ × ℤ := Nat.rec (2,3) (fun (_ : ℕ) (t : ℤ × ℤ) => (t.1^3-t.1^2*t.2+t.2^3,t.2^3))
  let criticalD : ℕ → ℤ := Nat.rec (1:ℤ) (fun j z => z*(criticalAB j).1)
  ∀ k : ℕ, 4046 ≤ k → let p := (u k).2
    p.Prime → p % 24 = 5 →
    (∃! j : ℕ, (p:ℤ) ∣ (criticalD j)^4 + (criticalAB j).2^2) →
    (∀ d : ℕ, 2*3^d+1 < p → ∃ x : ZMod p,
      4*((fun z : ZMod p => z*(1-2*z^2))^[d] x)^4+1 = 0) →
    ∃ m : ℕ, ∃ x : ZMod p, m ≠ 0 ∧ (fun z : ZMod p => z*(1-2*z^2))^[m] x = x ∧
      x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398745_R1.H1 := by
  intro sieve known large n p hn hp hs h3 all
  let u : ℕ → ℕ × ℕ := Nat.rec (0,1) (fun (_ : ℕ) (t : ℕ × ℕ) => (3*t.1+2*t.2+1,4*t.1+3*t.2+2))
  have zero : u 0=(0,1) := rfl
  have step (k : ℕ) : u (k+1) = (3*(u k).1+2*(u k).2+1,4*(u k).1+3*(u k).2+2) := rfl
  obtain ⟨k,src⟩ := all_pairs u zero step n p hs
  have nval : n=(u k).1 := (congrArg Prod.fst src).symm
  have pval : p=(u k).2 := (congrArg Prod.snd src).symm
  subst n
  subst p
  by_cases small : k < 4046
  · exact known k (sieve k small hn hp h3) hp all
  have residues := mod24_pairs u zero step k
  have res : (u k).2 % 24 = 5 := by omega
  have e8 : (u k).2 % 8 = 5 := by omega
  have e3 : (u k).2 % 3 = 2 := by omega
  have lt : (u k).1 < (u k).2 := by nlinarith
  have hcrit := critical_condition hp (by omega) e8 e3 all
  obtain ⟨m,x,hm,hper,neg,z,one⟩ :=
    large k (by omega) hp res hcrit (fun d bound => long_root_needed hp e8 d bound all)
  apply CollapsePrime.noncollapse_cycle (Nat.pos_of_ne_zero hm) hper _ all
  rintro (e|e|e)
  · exact neg e
  · exact z e
  · exact one e

end OMA.R_oeis_a398745_R1_H1_R2
