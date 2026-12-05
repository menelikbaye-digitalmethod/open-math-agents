import OMAStatements.S_oeis_a130654

/-!
# Adamchuk's conjecture and diagonal irregular pairs

Away from two, no prime can divide the common numerator factor unless it lies
on a diagonal irregular branch of order two. This proof uses the factorial and
lifting-the-exponent valuations and von Staudt–Clausen. H1 is the standard
order-two Kummer divisibility congruence. H2 is the remaining inequality
restricted to the diagonal obstruction related to Morishima's conjecture.
For the diagonal equivalence see Kellner, The structure of Bernoulli numbers,
Theorem 5.1 and remarks after Corollary 5.2 (arXiv:math/0411498).
-/

namespace Adamchuk

theorem num_div_gcd (q : ℚ) (d : ℕ) (hd : 0<d) :
    q.num = (Nat.gcd q.num.natAbs d : ℤ) * (q/(d:ℚ)).num := by
  have e := Rat.num_mul_num_eq_num_mul_gcd q (d:ℚ)⁻¹
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have sn : ((d:ℚ)⁻¹).num = 1 := by
    rw [Rat.num_inv]
    simp [Int.sign_eq_one_iff_pos.mpr (by exact_mod_cast hd : (0:ℤ)<d)]
  have sd : ((d:ℚ)⁻¹).den = d := by simp [Rat.den_inv_of_ne_zero hdq]
  rw [sn,sd,mul_one,← div_eq_mul_inv,Nat.mul_comm q.den d,
      Nat.Coprime.gcd_mul_right_cancel_right _ q.reduced.symm,mul_comm] at e
  exact e

theorem power_of_no_odd (q : ℚ) (d : ℕ) (hd : 0<d)
    (h : ∀ p : ℕ, p.Prime → p≠2 → p∣d → ¬p∣q.num.natAbs) :
    ∃ m : ℕ, q.num=(2:ℤ)^m*(q/(d:ℚ)).num := by
  have f := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (Nat.gcd_pos_of_pos_right q.num.natAbs hd).ne'
    (by intro p hp hpd;by_contra h2;exact h p hp h2 (hpd.trans (Nat.gcd_dvd_right _ _)) (hpd.trans (Nat.gcd_dvd_left _ _)))
  refine ⟨(q.num.natAbs.gcd d).primeFactorsList.length, ?_⟩
  have e := num_div_gcd q d hd
  conv at e => rhs; lhs; rw [f]
  exact_mod_cast e

theorem factorial_lower {p m : ℕ} [Fact p.Prime] :
    m ≤ padicValNat p (p*m).factorial := by
  rw [padicValNat_factorial_mul]
  omega

theorem small_power {p m : ℕ} [Fact p.Prime] (hp : 5≤p) (hm : 0 < m) :
    padicValNat p (4^m-1) < m := by
  have h4 : 1 < 4^m := Nat.one_lt_pow hm.ne' (by decide)
  have dvd := @pow_padicValNat_dvd p (4^m-1)
  have low := Nat.le_of_dvd (by omega : 0<4^m-1) dvd
  by_contra! h
  have mid := Nat.pow_le_pow_right (by omega : 0<p) h
  have eq := Nat.pow_le_pow_left (by omega : 4≤p) m
  omega

theorem val_bound {p m : ℕ} [Fact p.Prime] (hp : 5≤p) (hm : 0 < m) :
    padicValNat p (4^(p*m)-1) ≤ padicValNat p (4^m-1)+1 := by
  have pp : p.Prime := Fact.out
  have oddp := pp.odd_of_ne_two (by omega)
  have h4 : 1 < 4^m := Nat.one_lt_pow hm.ne' (by decide)
  have h4p : 1 ≤ (4^m)^p := Nat.succ_le_of_lt (by positivity)
  have hnd : ¬p∣4 := fun h => by have := Nat.le_of_dvd (by decide : 0<4) h;omega
  rw [Nat.mul_comm p m, pow_mul]
  by_cases h : p∣4^m-1
  · have e := padicValNat.pow_sub_pow oddp h4 h
        (fun h => hnd (pp.dvd_of_dvd_pow h)) (n:=p) pp.ne_zero
    simpa [padicValNat_self] using e.le
  · have hd : ¬p∣(4^m)^p-1 := by
      intro a
      apply h
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h4.le]
      have z := (ZMod.natCast_eq_zero_iff _ _).2 a
      rw [Nat.cast_sub h4p,Nat.cast_pow,ZMod.pow_card] at z
      exact z
    simp [padicValNat.eq_zero_of_not_dvd hd]

theorem val_small {p m : ℕ} [Fact p.Prime] (hp : 5≤p) (hm : 2 ≤ m) :
    padicValNat p m+2 ≤ m := by
  have p0 : 0 < p := by omega
  have h := Nat.le_of_dvd (by omega : 0 < m) (@pow_padicValNat_dvd p m)
  generalize hv : padicValNat p m = v at *
  cases v with
  | zero => omega
  | succ v =>
    have z := Nat.lt_pow_self (a:=p) (n:=v) (by omega)
    rw [pow_succ] at h
    nlinarith [Nat.zero_le v]

theorem absorb {p n : ℕ} [Fact p.Prime] (hp : 5≤p) (hn : 0<n) (hpn : p∣n) :
    padicValNat p (4^n-1) + padicValNat p (2*n) +1 ≤ padicValNat p (2*n).factorial := by
  obtain ⟨m,rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have nd : ¬p∣2 := by intro d; have := Nat.le_of_dvd (by decide : 0<2) d;omega
  have pn : p ≠ 0 := by omega
  rw [padicValNat.mul (by decide) (Nat.mul_ne_zero pn hm.ne'),
      padicValNat.eq_zero_of_not_dvd nd,zero_add, padicValNat.mul pn hm.ne',padicValNat_self]
  have lb : 2*m ≤ padicValNat p (2*(p*m)).factorial := by simpa [Nat.mul_left_comm] using factorial_lower (p:=p) (m:=2*m)
  by_cases he : m=1
  · subst m
    have e : ¬p∣(4^p-1) := by
      intro a
      have z := (ZMod.natCast_eq_zero_iff _ _).2 a
      rw [Nat.cast_sub (show 1≤4^p from Nat.succ_le_of_lt (by positivity)),Nat.cast_pow,ZMod.pow_card] at z
      have h : p∣3 := (ZMod.natCast_eq_zero_iff _ _).1 (by norm_num at z ⊢;exact_mod_cast z)
      have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    simp [e,padicValNat.eq_zero_of_not_dvd e] at *
    omega
  · have s := small_power hp hm
    have g := val_bound hp hm
    have t := val_small hp (show 2 ≤ m by omega)
    omega
end Adamchuk

namespace Adamchuk
open OMA.S_oeis_a130654

/-- The principal branch valuation in von Staudt–Clausen. The common-denominator method for two
appears in the accepted A131262 proof, PR 51188. -/
theorem bern_principal {q k : ℕ} [Fact q.Prime] (hk : 0<k) (divides : q-1∣2*k) :
    bernoulli (2*k) ≠ 0 ∧ padicValRat q (bernoulli (2*k)) = -1 := by
  have qp : q.Prime := Fact.out
  have le := Nat.le_of_dvd (by omega : 0<2*k) divides
  have qq : (q:ℚ)≠0 := by exact_mod_cast qp.ne_zero
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  have mem : q ∈ (Finset.range (2*k+2)).filter (fun p => p.Prime ∧ (p-1)∣2*k) := by
    rw [Finset.mem_filter,Finset.mem_range]; exact ⟨by omega,qp,divides⟩
  rw [←Finset.add_sum_erase _ _ mem] at hz
  have hclear : ∃ b:ℕ, ¬q∣b ∧ ∃ a:ℤ,
      (∑ p ∈ ((Finset.range (2*k+2)).filter (fun p => p.Prime ∧ (p-1)∣2*k)).erase q,(1:ℚ)/p)*b=a := by
    apply Finset.sum_induction _ (fun x:ℚ => ∃ b:ℕ, ¬q∣b ∧ ∃ a:ℤ, x*b=a)
    · rintro x y ⟨b,hb,a,ha⟩ ⟨b',hb',a',ha'⟩
      refine ⟨b*b',fun h => (qp.dvd_mul.mp h).elim hb hb',a*b'+a'*b,?_⟩
      push_cast; rw [←ha,←ha'];ring
    · exact ⟨1,qp.not_dvd_one,0,by simp⟩
    · intro p hp
      simp only [Finset.mem_erase,Finset.mem_filter] at hp
      have nd : ¬q∣p := by
        intro d
        exact hp.1 ((Nat.prime_dvd_prime_iff_eq qp hp.2.2.1).mp d).symm
      refine ⟨p,nd,1,?_⟩
      have pn : (p:ℚ)≠0 := by exact_mod_cast hp.2.2.1.ne_zero
      field_simp;norm_num
  obtain ⟨b,hb,a,ha⟩ := hclear
  have b0 : b≠0 := by rintro rfl;exact hb (dvd_zero _)
  have d0 : ((q*b:ℕ):ℚ)≠0 := by exact_mod_cast Nat.mul_ne_zero qp.ne_zero b0
  let c : ℤ := q*z*b-b-q*a
  have ce : bernoulli (2*k)= (c:ℚ)/((q*b:ℕ):ℚ) := by
    apply (eq_div_iff d0).2
    dsimp [c]; push_cast; rw [←ha,hz];field_simp;ring
  have cnd : ¬(q:ℤ)∣c := by
    intro h
    have hn : ¬(q:ℤ)∣(b:ℤ) := by exact_mod_cast hb
    apply hn
    obtain ⟨j,hj⟩ := h
    exact ⟨z*b-a-j,by dsimp [c] at hj;linarith⟩
  have c0 : (c:ℚ)≠0 := by
    intro h;have eq : c=0 := by exact_mod_cast h
    exact cnd (eq ▸ dvd_zero _)
  rw [ce]
  refine ⟨div_ne_zero c0 d0,?_⟩
  rw [padicValRat.div c0 d0,padicValRat.of_int,padicValRat.of_nat,
      padicValInt.eq_zero_of_not_dvd cnd,padicValNat.mul qp.ne_zero b0,padicValNat_self,
      padicValNat.eq_zero_of_not_dvd hb]
  norm_num

theorem num_pos (q : ℚ) {p : ℕ} [Fact p.Prime] (hq : q≠0) (h : p∣q.num.natAbs) :
    0 < padicValRat p q := by
  have hp : p.Prime := Fact.out
  have nd : ¬p∣q.den := by
    intro d;have hg := Nat.dvd_gcd h d
    rw [q.reduced.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have pos : 1 ≤ padicValNat p q.num.natAbs := by
    apply (padicValNat_dvd_iff_le (show q.num.natAbs≠0 by simpa using Rat.num_ne_zero.mpr hq)).mp
    simpa using h
  change 0 < (padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den
  rw [padicValNat.eq_zero_of_not_dvd nd]
  omega

theorem tangent_val {p n : ℕ} [Fact p.Prime] (hp : 2<p) (hn : 0<n)
    (hb : bernoulli (2*n)≠0) :
    padicValRat p (tangentCoeff n) =
      padicValNat p (4^n-1) + padicValRat p (bernoulli (2*n)) - padicValNat p (2*n).factorial := by
  have pp : p.Prime := Fact.out
  have nv : ¬p∣4 := by
    intro h
    have d : p∣(2:ℕ)^2 := by simpa using h
    have := Nat.le_of_dvd (by decide : 0<2) (pp.dvd_of_dvd_pow d)
    omega
  have hv : padicValRat p 4 = 0 := by rw [show (4:ℚ)=((4:ℕ):ℚ) from rfl,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nv];simp
  have pos : 1 < (4:ℕ)^n := Nat.one_lt_pow hn.ne' (by decide)
  have c : (4:ℚ)^n-1=((4^n-1:ℕ):ℚ) := by rw [Nat.cast_sub pos.le];push_cast;ring
  have nz : (4:ℚ)^n-1≠0 := by rw [c];exact_mod_cast Nat.sub_ne_zero_of_lt pos
  have pz : (4:ℚ)^n≠0 := by positivity
  have sz : (-1:ℚ)^(n-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have fz : (((2*n).factorial:ℕ):ℚ)≠0 := by positivity
  unfold tangentCoeff
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero (mul_ne_zero sz pz) nz) hb) fz,
      padicValRat.mul (mul_ne_zero (mul_ne_zero sz pz) nz) hb,
      padicValRat.mul (mul_ne_zero sz pz) nz,padicValRat.mul sz pz,
      padicValRat.pow, padicValRat.pow,padicValRat.neg,padicValRat.one,hv,c,
      padicValRat.of_nat,padicValRat.of_nat]
  ring
end Adamchuk


namespace OMA.R_oeis_a130654_R1
open OMA.S_oeis_a130654

/-- The order-two Kummer congruence for divided Bernoulli numbers away from the principal branch. -/
def H1 : Prop := ∀ p a b : ℕ, p.Prime → 5≤p → 4≤a → 4≤b → ¬(p-1)∣a →
    a ≡ b [MOD p*(p-1)] →
    2 ≤ padicValRat p (bernoulli a / a) → 2 ≤ padicValRat p (bernoulli b / b)

/-- Only a prime on a diagonal order-two irregular branch can require a high-valuation bound. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → 5≤p → 0 < m →
    let l := 2*m%(p-1)
    0<l → 2 ≤ padicValRat p (bernoulli (p*l) / ((p*l:ℕ):ℚ)) →
      padicValRat p (bernoulli (2*(p*m))) + padicValNat p (4^(p*m)-1) ≤
        padicValNat p (2*(p*m)).factorial

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130654.main := by
  intro kum residual n hn
  have hB := (Adamchuk.bern_principal (q:=3) hn (by simp)).1
  have tpos : tangentCoeff n ≠ 0 := by
    unfold tangentCoeff
    have h : 1<(4:ℚ)^n := one_lt_pow₀ (by norm_num) hn.ne'
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by positivity)) (sub_ne_zero.mpr h.ne')) hB) (by positivity)
  apply Adamchuk.power_of_no_odd (tangentCoeff n) (2*n) (by omega)
  intro p pp ne hdiv hbad
  let : Fact p.Prime := ⟨pp⟩
  have pn : p∣n := (pp.dvd_mul.mp hdiv).resolve_left (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  have pos := Adamchuk.num_pos _ tpos hbad
  have pbig := pp.two_le
  have val := Adamchuk.tangent_val (p:=p) (by omega : 2<p) hn hB
  by_cases ht : p=3
  · subst p
    have hh := (Adamchuk.bern_principal (q:=3) hn (by simp)).2
    have lte := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1) (by decide) (by decide)
      (by decide) (by decide) hn.ne'
    norm_num [padicValNat_self] at lte
    have fd : padicValNat 3 n ≤ padicValNat 3 (2*n).factorial := by
      apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      exact pow_padicValNat_dvd.trans (Nat.dvd_factorial hn (by omega))
    omega
  · have hp : 5≤p := by
      rcases pp.eq_two_or_odd with eq|odd
      · contradiction
      · omega
    have env := Adamchuk.absorb hp hn pn
    have nz : (((2*n):ℕ):ℚ)≠0 := by positivity
    have vb : padicValRat p (bernoulli (2*n)/((2*n:ℕ):ℚ)) =
        padicValRat p (bernoulli (2*n)) - padicValNat p (2*n) := by
      rw [padicValRat.div hB nz,padicValRat.of_nat]
    have hi : 2 ≤ padicValRat p (bernoulli (2*n)/((2*n:ℕ):ℚ)) := by omega
    have branch : ¬(p-1)∣2*n := by
      intro h
      have hv := (Adamchuk.bern_principal hn h).2
      omega
    obtain ⟨m,rfl⟩ := pn
    have mpos : 0 < m := Nat.pos_of_mul_pos_left hn
    let l := 2*m%(p-1)
    have lp : 0<l := by
      by_contra! h
      have d := Nat.dvd_of_mod_eq_zero (show 2*m%(p-1)=0 by omega)
      exact branch (by simpa [Nat.mul_left_comm] using dvd_mul_of_dvd_right d p)
    have hmod : 2*(p*m) ≡ p*l [MOD p*(p-1)] := by
      simpa [l,Nat.mul_left_comm] using (Nat.mod_modEq (2*m) (p-1)).symm.mul_left' p
    have diag := kum p (2*(p*m)) (p*l) pp hp (by nlinarith) (by nlinarith) branch hmod hi
    have hh := residual p m pp hp mpos lp diag
    omega
end OMA.R_oeis_a130654_R1
