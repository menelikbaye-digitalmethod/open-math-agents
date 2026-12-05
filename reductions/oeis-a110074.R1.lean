import OMAStatements.S_oeis_a110074

/-! Firoozbakht's 2005 conjecture on the double totient and the divisor sum.
The cases with two or three prime factors reduce exactly to the two totient
equations below. The even case would require a composite Lehmer number.
https://oeis.org/A110074
https://doi.org/10.1090/S0002-9904-1932-05521-5
-/
namespace Firoozbakht
open OMA.S_oeis_a110074 ArithmeticFunction

private theorem pred_even {q : ℕ} (hq : q.Prime) (h : q≠2) : Even (q-1) := by
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two h
  exact ⟨j,by omega⟩

theorem four_eq {q : ℕ} (hq : q.Prime) (h : q≠2) :
    P (4*q) ↔ 6*(q-1).totient+7=q := by
  have cop : Nat.Coprime 4 q :=
    (show Nat.Coprime 2 q from (Nat.coprime_primes Nat.prime_two hq).mpr h.symm).pow_left 2
  have qsig : sigma 1 q=q+1 := by simpa [add_comm] using @sigma_one_apply_prime_pow q 1 hq
  have fsig : sigma 1 4=7 := by decide
  have ft : (4:ℕ).totient=2 := by decide
  have muls := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime cop
  have qt := Nat.totient_prime hq
  unfold P
  rw [muls,qsig,fsig,Nat.totient_mul cop,ft,qt,Nat.totient_two_mul_of_even (pred_even hq h)]
  push_cast
  omega

theorem six_coprime {v : ℕ} (eq : (6*v).totient+1=v) : Nat.Coprime 6 v := by
  have h2 : ¬2∣v := by
    rintro ⟨d,rfl⟩
    have dv : 4∣6*(2*d) := ⟨3*d,by ring⟩
    have h := Nat.totient_dvd_of_dvd dv
    change 2∣(6*(2*d)).totient at h
    omega
  have h3 : ¬3∣v := by
    rintro ⟨d,rfl⟩
    have dv : 9∣6*(3*d) := ⟨2*d,by ring⟩
    have h := Nat.totient_dvd_of_dvd dv
    change 6∣(6*(3*d)).totient at h
    omega
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).mul_left
    ((by decide : (3:ℕ).Prime).coprime_iff_not_dvd.mpr h3)

theorem four_iff {q : ℕ} (hq : q.Prime) (ho : q≠2) : P (4*q) ↔
    ∃ v : ℕ, q=6*v+1 ∧ 1<v ∧ Nat.Coprime 6 v ∧ 2*v.totient+1=v := by
  rw [four_eq hq ho]
  constructor
  · intro h
    let v := (q-1).totient+1
    have qv : q=6*v+1 := by dsimp [v]; omega
    have vp : (6*v).totient+1=v := by
      have ident : 6*v=q-1 := by omega
      rw [ident]
    have cop := six_coprime vp
    have t6 : (6:ℕ).totient=2 := by decide
    rw [Nat.totient_mul cop,t6] at vp
    exact ⟨v,qv,by by_contra! hh; interval_cases v <;> norm_num at vp,cop,vp⟩
  · rintro ⟨v,rfl,_,cop,eq⟩
    simp only [Nat.add_sub_cancel,Nat.totient_mul cop]
    change 6*(2*v.totient)+7=6*v+1
    omega
end Firoozbakht

namespace Firoozbakht
open OMA.S_oeis_a110074 ArithmeticFunction

theorem nine_eq {q : ℕ} (hq : q.Prime) (h : q≠3) : P (9*q) ↔
    3*(6*(q-1)).totient+8=5*(q-1) := by
  have cop : Nat.Coprime 9 q :=
    (show Nat.Coprime 3 q from (Nat.coprime_primes (by decide) hq).mpr h.symm).pow_left 2
  have qsig : sigma 1 q=q+1 := by simpa [add_comm] using @sigma_one_apply_prime_pow q 1 hq
  have nsig : sigma 1 9=13 := by decide
  have nt : (9:ℕ).totient=6 := by decide
  have muls := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime cop
  have qt := Nat.totient_prime hq
  unfold P
  rw [muls,qsig,nsig,Nat.totient_mul cop,nt,qt]
  push_cast
  have := hq.two_le
  omega

private theorem collapse {u : ℕ} (hh : Even u) (cop : Nat.Coprime 3 u) :
    (6*u).totient=4*u.totient := by
  have c : Nat.Coprime 3 (2*u) := (show Nat.Coprime 3 2 by decide).mul_right cop
  rw [show 6*u=3*(2*u) by ring,Nat.totient_mul c,Nat.totient_two_mul_of_even hh]
  change 2*(2*u.totient)=4*u.totient
  ring

theorem nine_iff {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : P (9*q) ↔
    ∃ v : ℕ, q=8*v+1 ∧ Odd v ∧ Nat.Coprime 3 v ∧ 6*v.totient+1=5*v := by
  rw [nine_eq hq h3]
  have hp := hq.two_le
  constructor
  · intro he
    let u := q-1
    change 3*(6*u).totient+8=5*u at he
    have uc : Nat.Coprime 3 u := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
    have eu : Even u := by
      obtain ⟨j,hj⟩ := hq.odd_of_ne_two h2
      exact ⟨j,by dsimp [u]; omega⟩
    rw [collapse eu uc] at he
    have pos := Nat.totient_pos.mpr (show 0<u by dsimp [u]; omega)
    have large : 2<u := by omega
    have et := Nat.totient_even large
    obtain ⟨v,hv⟩ : 8∣u := by have := et.two_dvd; omega
    have nd : ¬ 16∣u := by
      intro dv
      have multiple := Nat.totient_dvd_of_dvd dv
      change 8∣u.totient at multiple
      omega
    have ov : Odd v := by rw [Nat.odd_iff]; omega
    have cop8 : Nat.Coprime 8 v := (Nat.prime_two.coprime_iff_not_dvd.mpr ov.not_two_dvd_nat).pow_left 3
    rw [hv,Nat.totient_mul cop8] at he
    change 3*(4*(4*v.totient))+8=5*(8*v) at he
    have c3 : Nat.Coprime 3 v := uc.coprime_dvd_right ⟨8,by omega⟩
    exact ⟨v,by dsimp [u] at hv; omega,ov,c3,by omega⟩
  · rintro ⟨v,rfl,ov,cv,he⟩
    simp only [Nat.add_sub_cancel]
    have eu : Even (8*v) := ⟨4*v,by ring⟩
    have cu : Nat.Coprime 3 (8*v) := (show Nat.Coprime 3 8 by decide).mul_right cv
    have c8 : Nat.Coprime 8 v := (Nat.prime_two.coprime_iff_not_dvd.mpr ov.not_two_dvd_nat).pow_left 3
    rw [collapse eu cu,Nat.totient_mul c8]
    change 3*(4*(4*v.totient))+8=5*(8*v)
    omega
end Firoozbakht


namespace Firoozbakht
open OMA.S_oeis_a110074 ArithmeticFunction

private theorem totient_mul_le (b a : ℕ) : (a*b).totient ≤ a*b.totient := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    by_cases h : p ∣ a*b
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      gcongr
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le ..) ih

private theorem natural_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h : P (p^2*q)) :
    (p^2+p+1)*(q+1)+3*(p*(p-1)*(q-1)).totient = 2*p^2*q := by
  have cop := ((Nat.coprime_primes hp hq).mpr hne).pow_left 2
  have s1 : sigma 1 (p^2)=p^2+p+1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
    ring
  have s2 : sigma 1 q=q+1 := by simpa [add_comm] using @sigma_one_apply_prime_pow q 1 hq
  unfold P at h
  rw [(isMultiplicative_sigma (k:=1)).map_mul_of_coprime cop,s1,s2,
    Nat.totient_mul cop,Nat.totient_prime_pow_succ hp 1,pow_one,Nat.totient_prime hq] at h
  push_cast at h
  zify
  linarith

theorem no_odd_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hq2 : q ≠ 2) (hne : p ≠ q) : ¬P (p^2*q) := by
  intro h
  have eq := natural_eq hp hq hne h
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have qp := hq.two_le
  let M := p*(p-1)*(q-1)
  change (p^2+p+1)*(q+1)+3*M.totient = 2*p^2*q at eq
  have pt : p-1=2*j := by omega
  have pk : ¬ 3∣p := fun hh => (by have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hh; omega)
  have q3 : q ≠ 3 := by
    rintro rfl
    have dv : 4*p∣M := ⟨j,by dsimp [M]; rw [pt]; ring⟩
    have cop : Nat.Coprime 4 p := (Nat.coprime_primes Nat.prime_two hp |>.mpr (by omega)).pow_left 2
    have td := Nat.totient_dvd_of_dvd dv
    rw [Nat.totient_mul cop, Nat.totient_prime hp,pt] at td
    change 2*(2*j)∣M.totient at td
    obtain ⟨k,hk⟩ := td
    rw [hk,hj] at eq
    ring_nf at eq
    omega
  have qk : ¬ 3∣q := fun hh => q3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hh).symm
  have q1 : 3∣q-1 := by
    by_contra hh
    have d : 3∣q+1 := by omega
    have ds : 3∣(p^2+p+1)*(q+1) := dvd_mul_of_dvd_right d _
    have de : 3∣2*p^2*q := eq ▸ dvd_add ds (dvd_mul_right ..)
    rcases (show Nat.Prime 3 by decide).dvd_mul.mp de with dp | dq
    · rcases (show Nat.Prime 3 by decide).dvd_mul.mp dp with dt | dp
      · norm_num at dt
      · exact pk ((show Nat.Prime 3 by decide).dvd_of_dvd_pow dp)
    · exact qk dq
  have hq7 : 7≤q := by obtain ⟨b,hb⟩ := hq.odd_of_ne_two hq2; omega
  obtain ⟨k,hk⟩ := q1
  have mrep : M = (j*k)*(6*p) := by dsimp [M]; rw [pt,hk]; ring
  have cp : Nat.Coprime 6 p := (show Nat.Coprime 2 p from
    (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_left
    (show Nat.Coprime 3 p from (Nat.coprime_primes (by decide) hp).mpr (by omega))
  have bnd := totient_mul_le (6*p) (j*k)
  rw [← mrep,Nat.totient_mul cp,Nat.totient_prime hp] at bnd
  change M.totient ≤ j*k*(2*(p-1)) at bnd
  have t : q = 3*k+1 := by omega
  rw [pt] at bnd
  rw [hj,t] at eq
  have j2 : 2≤j := by omega
  have k2 : 2≤k := by omega
  nlinarith [Nat.zero_le ((j-2)*(k-2)), Nat.mul_le_mul j2 k2,
    Nat.mul_le_mul_left j k2, Nat.mul_le_mul_right k j2]

end Firoozbakht

namespace Firoozbakht
open OMA.S_oeis_a110074 ArithmeticFunction

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p=p+1 := by
  simpa [add_comm] using @sigma_one_apply_prime_pow p 1 hp

theorem not_twice_odd {s : ℕ} (ho : Odd s) : ¬P (2*s) := by
  intro h
  have co : Nat.Coprime 2 s := Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat
  have sm := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime co
  have two : sigma 1 2=3 := by decide
  unfold P at h
  rw [sm,two] at h
  push_cast at h
  have ds : 3∣s := by omega
  obtain ⟨t,ht⟩ := ds
  have dt : 6∣2*s := ⟨t,by omega⟩
  have spos : 0<s := by obtain ⟨j,hj⟩ := ho; omega
  have tp : 0<t := by omega
  have sd : 2*(2*s) ≤ sigma 1 (2*s) := by
    rw [sigma_one_apply]
    let U : Finset ℕ := {t,2*t,3*t,6*t}
    have sub : U ⊆ (2*s).divisors := by
      intro i hi
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at hi
      apply Nat.mem_divisors.mpr
      refine ⟨?_,by omega⟩
      rcases hi with rfl|rfl|rfl|rfl
      · exact ⟨6,by omega⟩
      · exact ⟨3,by omega⟩
      · exact ⟨2,by omega⟩
      · exact ⟨1,by omega⟩
    have eq : U.sum id = 12*t := by
      simp [U,show t≠2*t by omega,show t≠3*t by omega,show t≠6*t by omega,
        show 2*t≠3*t by omega,show 2*t≠6*t by omega,show 3*t≠6*t by omega]
      omega
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) sub (fun _ _ _ => Nat.zero_le _)
    change U.sum id ≤ (2*s).divisors.sum id at le
    change _ ≤ (2*s).divisors.sum id
    calc
      2*(2*s) = 12*t := by omega
      _ = U.sum id := eq.symm
      _ ≤ _ := le
  have pt : 0<((2*s).totient).totient := Nat.totient_pos.mpr (Nat.totient_pos.mpr (by omega))
  rw [sm,two] at sd
  omega

theorem four_div_tot {m : ℕ} (hm : 4 ∣ m) (lg : 4 < m) : 4 ∣ m.totient := by
  obtain ⟨u,rfl⟩ := hm
  by_cases h : 2∣u
  · obtain ⟨v,hv⟩ := h
    have dv : 8∣4*u := ⟨v,by omega⟩
    exact Nat.totient_dvd_of_dvd dv
  · have co : Nat.Coprime 4 u := (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 2
    have even := (Nat.totient_even (show 2<u by omega)).two_dvd
    rw [Nat.totient_mul co]
    change 4 ∣ 2*u.totient
    omega

private theorem no_mod4 {n : ℕ} (odd : Odd n) (s : 4∣sigma 1 n)
    (v : 4∣n.totient.totient) : ¬P n := by
  unfold P
  obtain ⟨j,hj⟩ := odd
  omega

theorem odd_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (po : Odd p)
    (qo : Odd q) (ne : p≠q) : ¬P (p*q) := by
  have cop := (Nat.coprime_primes hp hq).mpr ne
  have sm := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime cop
  rw [sigma_prime hp,sigma_prime hq] at sm
  have tot := Nat.totient_mul cop
  rw [Nat.totient_prime hp,Nat.totient_prime hq] at tot
  have a := hp.two_le
  have b := hq.two_le
  obtain ⟨u,hu⟩ := po
  obtain ⟨v,hv⟩ := qo
  have pu : p-1=2*u := by omega
  have qv : q-1=2*v := by omega
  rw [pu,qv] at tot
  apply no_mod4 (show Odd (p*q) from (show Odd p from ⟨u,hu⟩).mul ⟨v,hv⟩)
  · exact ⟨(u+1)*(v+1),by rw [sm,hu,hv]; ring⟩
  · apply four_div_tot
    · exact ⟨u*v,by rw [tot]; ring⟩
    · have base : 1≤u ∧ 1≤v := by omega
      have step : 2≤u ∨ 2≤v := by omega
      rcases step with h|h
      · nlinarith [Nat.mul_le_mul h base.2]
      · nlinarith [Nat.mul_le_mul base.1 h]
end Firoozbakht

namespace Firoozbakht
open OMA.S_oeis_a110074 ArithmeticFunction

theorem no_square {p : ℕ} (hp : p.Prime) : ¬P (p*p) := by
  by_cases eq : p=2
  · subst p
    unfold P
    decide
  have a := hp.two_le
  have big : 2<p*(p-1) := by
    have b : 3≤p ∧ 2≤p-1 := by omega
    nlinarith [Nat.mul_le_mul b.1 b.2]
  have f := (Nat.totient_even big).two_dvd
  intro h
  unfold P at h
  rw [←pow_two,Nat.totient_prime_pow_succ hp 1,sigma_one_apply_prime_pow hp] at h
  simp [Finset.sum_range_succ] at h
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two eq
  obtain ⟨k,hk⟩ := f
  have pp : p^2=2*(2*t*t+2*t)+1 := by rw [ht]; ring
  rw [hk] at h
  push_cast at h
  have hc : (p:ℤ)^2=2*((2:ℤ)*t*t+2*t)+1 := by exact_mod_cast pp
  have oddp : (p:ℤ)=2*t+1 := by exact_mod_cast ht
  omega

theorem no_cube {p : ℕ} (hp : p.Prime) : ¬P (p*p*p) := by
  have big := hp.two_le
  have div : p^2 ∣ p^2*(p-1) := dvd_mul_right _ _
  have tt := Nat.totient_dvd_of_dvd div
  rw [Nat.totient_prime_pow_succ hp 1,pow_one] at tt
  have td := dvd_trans (dvd_mul_right p (p-1)) tt
  intro h
  unfold P at h
  rw [show p*p*p=p^3 by ring,Nat.totient_prime_pow_succ hp 2,sigma_one_apply_prime_pow hp] at h
  simp [Finset.sum_range_succ] at h
  obtain ⟨b,hb⟩ := td
  have dv : (p:ℤ) ∣ 1 := by
    refine ⟨(p:ℤ)^2-p-1-3*b,?_⟩
    rw [hb] at h
    push_cast at h
    linarith
  exact hp.not_dvd_one (by exact_mod_cast dv)

theorem odd_triple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (po : Odd p) (qo : Odd q) (ro : Odd r) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    ¬P (p*q*r) := by
  have pc := (Nat.coprime_primes hp hq).mpr pq
  have rc := ((Nat.coprime_primes hp hr).mpr pr).mul_left ((Nat.coprime_primes hq hr).mpr qr)
  have s (x : ℕ) (hx : x.Prime) : sigma 1 x=x+1 := by simpa [add_comm] using @sigma_one_apply_prime_pow x 1 hx
  have sig : sigma 1 (p*q*r)=(p+1)*(q+1)*(r+1) := by
    rw [(isMultiplicative_sigma (k:=1)).map_mul_of_coprime rc,
      (isMultiplicative_sigma (k:=1)).map_mul_of_coprime pc,s p hp,s q hq,s r hr]
  have tot : (p*q*r).totient=(p-1)*(q-1)*(r-1) := by
    rw [Nat.totient_mul rc,Nat.totient_mul pc,Nat.totient_prime hp,Nat.totient_prime hq,Nat.totient_prime hr]
  obtain ⟨a,ha⟩ := po
  obtain ⟨b,hb⟩ := qo
  obtain ⟨c,hc⟩ := ro
  have sv : 4∣sigma 1 (p*q*r) := ⟨(a+1)*(b+1)*(r+1),by rw [sig,ha,hb]; ring⟩
  have dt : 8∣(p*q*r).totient := ⟨a*b*c,by rw [tot,show p-1=2*a by omega,show q-1=2*b by omega,show r-1=2*c by omega];ring⟩
  have tf := Nat.totient_dvd_of_dvd dt
  change 4∣(p*q*r).totient.totient at tf
  have odd : Odd (p*q*r) := ((show Odd p from ⟨a,ha⟩).mul (show Odd q from ⟨b,hb⟩)).mul ⟨c,hc⟩
  obtain ⟨t,ht⟩ := odd
  unfold P
  omega
end Firoozbakht


namespace OMA.R_oeis_a110074_R1
open Firoozbakht OMA.S_oeis_a110074

/-- A possible even three-factor solution gives a Lehmer-number obstruction. -/
def H1 : Prop := ∀ v : ℕ, 1<v → Nat.Coprime 6 v → 2*v.totient+1=v → ¬(6*v+1).Prime

/-- The residual odd three-factor equation singles out v=5 (q=41). -/
def H2 : Prop := ∀ v : ℕ, Odd v → Nat.Coprime 3 v → 6*v.totient+1=5*v → (8*v+1).Prime → v=5

/-- Composite candidates with at least four prime factors, counted with multiplicity. -/
def H3 : Prop := ∀ n : ℕ, 1<n → 4≤n.primeFactorsList.length → ¬P n

theorem no_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ¬ P (p*q) := by
  by_cases eq : p=q
  · subst q; exact no_square hp
  by_cases p2 : p=2
  · subst p; exact not_twice_odd (hq.odd_of_ne_two (Ne.symm eq))
  by_cases q2 : q=2
  · subst q; rw [mul_comm]; exact not_twice_odd (hp.odd_of_ne_two p2)
  exact odd_pair hp hq (hp.odd_of_ne_two p2) (hq.odd_of_ne_two q2) eq

private theorem repeated {p q : ℕ} (h1 : H1) (h2 : H2) (hp : p.Prime) (hq : q.Prime)
    (solution : P (p*p*q)) : p*p*q=369 := by
  by_cases eq : p=q
  · subst q; exact False.elim (no_cube hp solution)
  by_cases p2 : p=2
  · subst p
    obtain ⟨v,qv,big,co,e⟩ := (four_iff hq (Ne.symm eq)).1 solution
    exact False.elim (h1 v big co e (qv ▸ hq))
  by_cases q2 : q=2
  · subst q
    rw [mul_comm] at solution
    exact False.elim (not_twice_odd ((hp.odd_of_ne_two p2).mul (hp.odd_of_ne_two p2)) solution)
  by_cases p3 : p=3
  · subst p
    obtain ⟨v,qv,odd,co,e⟩ := (nine_iff hq q2 (Ne.symm eq)).1 solution
    have := h2 v odd co e (qv ▸ hq)
    omega
  have five : 5≤p := by
    have pos := hp.two_le
    by_contra! small
    interval_cases p <;> norm_num at *
  rw [←pow_two] at solution
  exact False.elim (no_odd_square hp hq five q2 eq solution)

private theorem deal_triple {p q r : ℕ} (h1 : H1) (h2 : H2) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (sol : P (p*q*r)) : p*q*r=369 := by
  by_cases pq : p=q
  · subst q; exact repeated h1 h2 hp hr sol
  by_cases pr : p=r
  · subst r
    rw [show p*q*p=p*p*q by ring] at *
    exact repeated h1 h2 hp hq sol
  by_cases qr : q=r
  · subst r
    rw [show p*q*q=q*q*p by ring] at *
    exact repeated h1 h2 hq hp sol
  by_cases p2 : p=2
  · subst p
    rw [mul_assoc] at sol
    exact False.elim (not_twice_odd ((hq.odd_of_ne_two (Ne.symm pq)).mul (hr.odd_of_ne_two (Ne.symm pr))) sol)
  by_cases q2 : q=2
  · subst q
    rw [show p*2*r=2*(p*r) by ring] at sol
    exact False.elim (not_twice_odd ((hp.odd_of_ne_two p2).mul (hr.odd_of_ne_two (Ne.symm qr))) sol)
  by_cases r2 : r=2
  · subst r
    rw [mul_comm] at sol
    exact False.elim (not_twice_odd ((hp.odd_of_ne_two p2).mul (hq.odd_of_ne_two q2)) sol)
  exact False.elim (odd_triple hp hq hr (hp.odd_of_ne_two p2) (hq.odd_of_ne_two q2)
    (hr.odd_of_ne_two r2) pq pr qr sol)

set_option maxRecDepth 16000 in
private theorem example_369 : P 369 := by unfold P; decide

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a110074.main := by
  intro h1 h2 h3 n big composite
  refine ⟨?_,fun eq => eq ▸ example_369⟩
  intro h
  by_cases large : 4≤n.primeFactorsList.length
  · exact False.elim (h3 n big large h)
  have prod := Nat.prod_primeFactorsList (show n≠0 by omega)
  have primes : ∀ p ∈ n.primeFactorsList, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  rcases hn : n.primeFactorsList with _|⟨p,ps⟩
  · simp [hn] at prod; omega
  rw [hn] at prod primes large
  rcases ps with _|⟨q,qs⟩
  · simp at prod primes
    exact False.elim (composite (prod ▸ primes))
  rcases qs with _|⟨r,rs⟩
  · simp at prod primes
    exact False.elim (no_semiprime primes.1 primes.2 (prod ▸ h))
  rcases rs with _|⟨s,ss⟩
  · simp [←mul_assoc] at prod
    simp at primes
    rw [←prod] at h ⊢
    exact deal_triple h1 h2 primes.1 primes.2.1 primes.2.2 h
  · simp at large
end OMA.R_oeis_a110074_R1
