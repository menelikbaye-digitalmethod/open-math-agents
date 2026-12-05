import OMAReductions.R_OeisA236998_conjecture_2_R1
import Mathlib

/-! Exact quadratic progressions for totient pairs and unconditional prime-square witnesses. -/
namespace TotientPartners

/-- The root is necessarily odd. Halving both even totients turns the square
condition into factoring two consecutive integers. -/
theorem square_iff_consecutive (A B : ℕ) :
    IsSquare ((2*A)*(2*B)+1) ↔ ∃ r : ℕ, A*B = r*(r+1) := by
  constructor
  · rintro ⟨s, hs⟩
    have odd : Odd s := by
      rcases Nat.even_or_odd s with ⟨z,rfl⟩ | h
      · have : 4*(A*B)+1 = 4*(z*z) := by nlinarith only [hs]
        omega
      · exact h
    obtain ⟨r,hr⟩ := odd
    refine ⟨r,?_⟩
    rw [hr] at hs
    nlinarith only [hs]
  · rintro ⟨r,hr⟩
    exact ⟨2*r+1,by nlinarith only [hr]⟩

/-- For fixed A, every valid partner belongs to one of finitely many explicit
quadratic progressions indexed by a residue less than A. -/
theorem partners_iff (A B : ℕ) (pos : 0 < A) :
    IsSquare ((2*A)*(2*B)+1) ↔ ∃ r < A, A ∣ r*(r+1) ∧ ∃ t : ℕ,
      B = A*t^2 + (2*r+1)*t + r*(r+1)/A := by
  rw [square_iff_consecutive]
  constructor
  · rintro ⟨s,hs⟩
    let r := s % A
    let t := s / A
    have parts : r+A*t=s := Nat.mod_add_div _ _
    have expand : (r+A*t)*(r+A*t+1) =
        A*(A*t^2+(2*r+1)*t) + r*(r+1) := by ring
    rw [← parts,expand] at hs
    have hdvd : A ∣ r*(r+1) := (Nat.dvd_add_right (dvd_mul_right A _)).mp
      (show A ∣ A*(A*t^2+(2*r+1)*t) + r*(r+1) from hs ▸ dvd_mul_right A B)
    refine ⟨r,Nat.mod_lt _ pos,hdvd,t,?_⟩
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.mul_add A, Nat.mul_div_cancel' hdvd]
    exact hs
  · rintro ⟨r,_,hdvd,t,rfl⟩
    refine ⟨r+A*t,?_⟩
    rw [Nat.mul_add A,Nat.mul_div_cancel' hdvd]
    ring

/-- Each allowable residue assigns every prime power of A to exactly one of
two coprime factors, according as it divides r or r+1. -/
theorem admissible_iff_unitary (A r : ℕ) (pos : 0 < A) :
    A ∣ r*(r+1) ↔ ∃ u v : ℕ, u*v = A ∧ u.Coprime v ∧ u ∣ r ∧ v ∣ r+1 := by
  constructor
  · intro h
    obtain ⟨u,v,hur,hvr,huv⟩ := Nat.dvd_mul.mp h
    refine ⟨u,v,?_,?_,hur,hvr⟩
    · omega
    · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)).coprime_dvd_left hur |>.coprime_dvd_right hvr
  · rintro ⟨u,v,rfl,_,hur,hvr⟩
    exact Nat.mul_dvd_mul hur hvr

/-- Twenty-five ordered choices of small multipliers have phi(a) phi(d) = 4.
Every prime coprime to d gives the square (2p-1)^2. -/
theorem prime_square_family (a d p : ℕ) (hp : p.Prime) (cop : d.Coprime p)
    (coeff : a.totient*d.totient=4) :
    IsSquare (a.totient * (d*p^2).totient + 1) := by
  rw [Nat.totient_mul (cop.pow_right 2), Nat.totient_prime_pow_succ hp 1, pow_one,
    ← Nat.mul_assoc,coeff]
  refine ⟨2*p-1,?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  subst p
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  have : 2*(j+1)-1=2*j+1 := by omega
  rw [this]
  ring

/-- Exactly one residue for each coprime ordered factorization of A. -/
theorem crt_partners (A B : ℕ) (pos : 0 < A) :
    IsSquare ((2*A)*(2*B)+1) ↔
      ∃ u v : ℕ, u*v=A ∧ ∃ h : u.Coprime v,
        let r : ℕ := Nat.chineseRemainder h 0 (v-1)
        ∃ t : ℕ, B=A*t^2+(2*r+1)*t+r*(r+1)/A := by
  rw [partners_iff A B pos]
  constructor
  · rintro ⟨r,hr,hd,t,ht⟩
    obtain ⟨u,v,eq,h,hu,hv⟩ := (admissible_iff_unitary A r pos).mp hd
    have pu : 0 < u := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq; omega
    have pv : 0 < v := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq; omega
    have ev : v-1+1=v := by omega
    have mz : (v-1)+1 ≡ 0 [MOD v] := by rw [ev]; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    have mr : r ≡ v-1 [MOD v] := Nat.ModEq.add_right_cancel' 1
      ((Nat.modEq_zero_iff_dvd.mpr hv).trans mz.symm)
    have unique := Nat.chineseRemainder_modEq_unique h (Nat.modEq_zero_iff_dvd.mpr hu) mr
    have er := unique.eq_of_lt_of_lt (eq ▸ hr) (Nat.chineseRemainder_lt_mul h _ _ pu.ne' pv.ne')
    exact ⟨u,v,eq,h,t,er ▸ ht⟩
  · rintro ⟨u,v,eq,h,t,ht⟩
    let r : ℕ := Nat.chineseRemainder h 0 (v-1)
    have pu : 0 < u := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq; omega
    have pv : 0 < v := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq; omega
    have prop := (Nat.chineseRemainder h 0 (v-1)).property
    have er : r < A := eq ▸ Nat.chineseRemainder_lt_mul h _ _ pu.ne' pv.ne'
    have hv : v ∣ r+1 := by
      apply Nat.modEq_zero_iff_dvd.mp
      have plus := prop.2.add_right 1
      rw [show v-1+1=v by omega] at plus
      exact plus.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    exact ⟨r,er,(admissible_iff_unitary A r pos).mpr
      ⟨u,v,eq,h,Nat.modEq_zero_iff_dvd.mp prop.1,hv⟩,t,ht⟩

theorem totient_double (i : ℕ) :
    (2*i).totient = (if Even i then 2*i.totient else i.totient) := by
  split_ifs with h
  · exact Nat.totient_two_mul_of_even h
  · exact Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.mp h)

/-- Distinctness of the two indices is automatic for positive totients. -/
theorem witness_of_sum {x y n : ℕ} (hx : 0 < x) (hy : 0 < y) (sum : x+y=n)
    (square : IsSquare (x.totient*y.totient+1)) :
    ∃ k : ℕ, 0 < k ∧ 2*k<n ∧ IsSquare (k.totient*(n-k).totient+1) := by
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact ⟨x,hx,by omega,by rwa [show n-x=y by omega]⟩
  · obtain ⟨s,hs⟩ := square
    have px := Nat.totient_pos.mpr hx
    by_cases lt : x.totient < s
    · have le : x.totient+1 ≤ s := lt
      nlinarith only [hs,Nat.mul_le_mul le le,px]
    · have le : s ≤ x.totient := by omega
      nlinarith only [hs,Nat.mul_le_mul le le]
  · exact ⟨y,hy,by omega,by rwa [show n-y=x by omega,mul_comm]⟩


/-- This certificate is exact whenever the two inputs are positive even totients. -/
theorem chart_iff (x y : ℕ) (hx : 0 < x) (ex : Even x) (ey : Even y) :
    IsSquare (x*y+1) ↔ (∃ u v : ℕ, ∃ h : (u+1).Coprime (v+1),
      let A := (u+1)*(v+1)
      let r : ℕ := Nat.chineseRemainder h 0 v
      ∃ t : ℕ, x=2*A ∧ y=2*(A*t^2+(2*r+1)*t+r*(r+1)/A)) := by
  obtain ⟨a,ha⟩ := ex
  obtain ⟨b,hb⟩ := ey
  have hxa : x=2*a := by omega
  have hyb : y=2*b := by omega
  have pa : 0 < a := by omega
  rw [hxa,hyb,crt_partners a b pa]
  constructor
  · rintro ⟨u,v,eq,h,t,ht⟩
    cases u with
    | zero => simp_all
    | succ i =>
      cases v with
      | zero => simp_all
      | succ j =>
        refine ⟨i,j,h,t,by rw [eq],?_⟩
        simpa only [Nat.succ_sub_one, show j+1-1=j by omega,← eq] using congrArg (2*·) ht
  · rintro ⟨u,v,h,t,hx',hy'⟩
    have eq : (u+1)*(v+1)=a := by omega
    refine ⟨u+1,v+1,eq,h,t,?_⟩
    simp only [← eq]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hy'

theorem chart_sound (x y : ℕ) (cert : ∃ u v : ℕ, ∃ h : (u+1).Coprime (v+1),
      let A := (u+1)*(v+1)
      let r : ℕ := Nat.chineseRemainder h 0 v
      ∃ t : ℕ, x=2*A ∧ y=2*(A*t^2+(2*r+1)*t+r*(r+1)/A)) : IsSquare (x*y+1) := by
  obtain ⟨u,v,h,t,hx,hy⟩ := cert
  have ex : Even x := ⟨(u+1)*(v+1), by omega⟩
  have ey : Even y := by rw [hy]; exact even_two_mul _
  have px : 0 < x := by rw [hx]; positivity
  exact (chart_iff x y px ex ey).mpr ⟨u,v,h,t,hx,hy⟩

/-- Every fixed pair of multipliers with totient product four supplies infinitely
many solutions with the same smaller summand. -/
theorem infinite_fixed_witness (a d : ℕ) (coeff : a.totient * d.totient = 4) :
    {n : ℕ | 5000 < n ∧ 0 < a ∧ 2*a < n ∧
      IsSquare (a.totient * (n-a).totient + 1)}.Infinite := by
  have ha : 0 < a := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at coeff
  have hd : 0 < d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at coeff
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,hpbig,hp⟩ := Nat.exists_infinite_primes (N + d + a + 5001)
  have cop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt (by omega : d < p)) (Nat.le_of_dvd hd h))).symm
  have sq := prime_square_family a d p hp cop coeff
  have hpow : p ≤ p^2 := by simpa only [pow_two,one_mul] using
      (Nat.mul_le_mul_right p (show 1 ≤ p by omega))
  have hdprod : p^2 ≤ d*p^2 := by simpa only [one_mul] using
      (Nat.mul_le_mul_right (p^2) (show 1 ≤ d by omega))
  refine ⟨a + d*p^2,⟨by omega,ha,by omega,?_⟩,by omega⟩
  simpa using sq

end TotientPartners

/-
A coprime factorization of half a totient determines a single CRT residue
and one quadratic sequence of possible partner totients. The remaining
covering questions have different forms for odd and even totals. An odd
total requires an odd index and a doubled index. For an even total either
both indices are odd, or both can be divided by two before testing their sum.
The exception with totient one and the coprime prime-square families are
already settled in the proof.
-/
namespace OMA.R_OeisA236998_conjecture_2_R1_H2_R1

def H1 : Prop :=
  let chart (x y : ℕ) := ∃ u v : ℕ, ∃ h : (u+1).Coprime (v+1),
      let A := (u+1)*(v+1)
      let r : ℕ := Nat.chineseRemainder h 0 v
      ∃ t : ℕ, x=2*A ∧ y=2*(A*t^2+(2*r+1)*t+r*(r+1)/A)
  let doubled (i : ℕ) := if Even i then 2*i.totient else i.totient
  ∀ m : ℕ, 5000 < 2*m →
    (∀ j : ℕ, j=1 ∨ j=2 → ¬ IsSquare ((2*m-j).totient+1)) →
    (¬ ∃ a d p : ℕ, p.Prime ∧ d.Coprime p ∧ a.totient*d.totient=4 ∧ 2*m=a+d*p^2) →
    (∃ i j : ℕ, Odd i ∧ Odd j ∧ i+j=2*m ∧ chart i.totient j.totient) ∨
    (∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j=m ∧ chart (doubled i) (doubled j))

def H2 : Prop :=
  let chart (x y : ℕ) := ∃ u v : ℕ, ∃ h : (u+1).Coprime (v+1),
      let A := (u+1)*(v+1)
      let r : ℕ := Nat.chineseRemainder h 0 v
      ∃ t : ℕ, x=2*A ∧ y=2*(A*t^2+(2*r+1)*t+r*(r+1)/A)
  let doubled (i : ℕ) := if Even i then 2*i.totient else i.totient
  ∀ m : ℕ, 5000 < 2*m+1 →
    (∀ j : ℕ, j=1 ∨ j=2 → ¬ IsSquare ((2*m+1-j).totient+1)) →
    (¬ ∃ a d p : ℕ, p.Prime ∧ d.Coprime p ∧ a.totient*d.totient=4 ∧ 2*m+1=a+d*p^2) →
    ∃ i j : ℕ, Odd i ∧ 0 < j ∧ i+2*j=2*m+1 ∧ chart i.totient (doubled j)

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_2_R1.H2 := by
  intro ec oc n hn
  classical
  by_cases small : ∃ j : ℕ, (j=1 ∨ j=2) ∧ IsSquare ((n-j).totient+1)
  · obtain ⟨j,hj,sq⟩ := small
    exact ⟨j,by omega,by omega,by simpa [(Nat.totient_eq_one_iff.mpr hj)] using sq⟩
  by_cases family : ∃ a d p : ℕ, p.Prime ∧ d.Coprime p ∧ a.totient*d.totient=4 ∧ n=a+d*p^2
  · obtain ⟨a,d,p,hp,co,c,eq⟩ := family
    have ha : 0<a := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at c
    have hd : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at c
    have pp := hp.pos
    exact TotientPartners.witness_of_sum ha (by positivity) eq.symm
      (TotientPartners.prime_square_family a d p hp co c)
  have exc (j : ℕ) (hj : j=1 ∨ j=2) : ¬ IsSquare ((n-j).totient+1) :=
    fun sq => small ⟨j,hj,sq⟩
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · have eq : n=2*m := by omega
    clear hm
    subst n
    rcases ec m hn exc family with ⟨i,j,hi,hj,sum,c⟩ | ⟨i,j,hi,hj,sum,c⟩
    · exact TotientPartners.witness_of_sum (by obtain ⟨k,hk⟩ := hi; omega : 0 < i)
        (by obtain ⟨k,hk⟩ := hj; omega : 0 < j) sum (TotientPartners.chart_sound _ _ c)
    · apply TotientPartners.witness_of_sum (Nat.mul_pos (by decide : 0<2) hi)
        (Nat.mul_pos (by decide : 0<2) hj) (by omega : 2*i+2*j=2*m)
      rw [TotientPartners.totient_double,TotientPartners.totient_double]
      exact TotientPartners.chart_sound _ _ c
  · have eq : n=2*m+1 := by omega
    clear hm
    subst n
    obtain ⟨i,j,hi,hj,sum,c⟩ := oc m hn exc family
    apply TotientPartners.witness_of_sum (by obtain ⟨k,hk⟩ := hi; omega : 0 < i)
      (Nat.mul_pos (by decide : 0<2) hj) sum
    rw [TotientPartners.totient_double]
    exact TotientPartners.chart_sound _ _ c

end OMA.R_OeisA236998_conjecture_2_R1_H2_R1
