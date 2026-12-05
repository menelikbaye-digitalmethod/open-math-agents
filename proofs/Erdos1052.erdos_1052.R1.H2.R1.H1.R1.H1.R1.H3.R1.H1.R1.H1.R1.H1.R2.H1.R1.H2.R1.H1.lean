import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Formalization of Katsurado's terminal-prime argument, notes 316997 and 319438. -/
-- uses note #319438

namespace TernaryTerminal

theorem order_data {l e : ℕ} [Fact l.Prime] (hl : 3 < l) (he : e % 4 = 2)
    (hz : (3 : ZMod l)^e = -1) :
    ∃ d : ℕ, Odd d ∧ d ∣ e ∧ orderOf (3 : ZMod l) = 4*d ∧ (3 : ZMod l)^(2*d) = -1 := by
  have neg : (-1 : ZMod l) ≠ 1 := by
    intro h
    have hz2 : ((2 : ℕ) : ZMod l) = 0 := by push_cast; linear_combination -h
    have hd := (ZMod.natCast_eq_zero_iff 2 l).mp hz2
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let t := e/2
  have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have et : e=2*t := by dsimp [t]; omega
  have ha : orderOf (3 : ZMod l) ∣ 4*t := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*t=e*2 by omega, pow_mul, hz]; norm_num
  have hb : ¬ orderOf (3 : ZMod l) ∣ e := fun h => neg (hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨u,d,hu,hd,hr⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  have hu4 : u = 4 := by
    by_contra hn
    have ub := Nat.le_of_dvd (by decide : 0<4) hu
    have hu2 : u ∣ 2 := by interval_cases u <;> norm_num at *
    exact hb (by rw [et,hr]; exact mul_dvd_mul hu2 hd)
  subst u
  have dp := (ht.of_dvd_nat hd).pos
  have one : ((3 : ZMod l)^(2*d))^2=1 := by
    rw [← pow_mul, show 2*d*2 = orderOf (3 : ZMod l) by omega, pow_orderOf_eq_one]
  refine ⟨d,ht.of_dvd_nat hd,et ▸ hd.trans (dvd_mul_left _ _),hr,?_⟩
  rcases sq_eq_one_iff.mp one with h | h
  · have hdvd := orderOf_dvd_of_pow_eq_one h
    rw [hr] at hdvd
    have := Nat.le_of_dvd (by omega : 0 < 2*d) hdvd
    omega
  · exact h

theorem size_bound {l v d : ℕ} (hv : 0 < v) (hl : l+1=2*3^v)
    (hz : (3 : ZMod l)^(2*d) = -1) : v*v ≤ 2*d := by
  by_contra! small
  let j := (2*d)/v
  let r := (2*d)%v
  have hj : j < v := (Nat.div_lt_iff_lt_mul hv).mpr small
  have hr : r < v := Nat.mod_lt _ hv
  have decomp : 2*d = v*j+r := (Nat.div_add_mod (2*d) v).symm
  have h := congrArg (fun x : ℕ => (x : ZMod l)) hl
  push_cast at h
  have hb : (2 : ZMod l)*3^v=1 := by simpa using h.symm
  have hz' : (3 : ZMod l)^r = - (2 : ZMod l)^j := by
    calc
      _ = ((2:ZMod l)*3^v)^j * 3^r := by rw [hb]; simp
      _ = (2:ZMod l)^j * 3^(2*d) := by rw [decomp, pow_add, pow_mul, mul_pow]; ring
      _ = _ := by rw [hz]; ring
  have dvd : l ∣ 2^j + 3^r := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination hz')
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have h1 : (2:ℕ)^j ≤ 3^v := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : (3:ℕ)^r ≤ 3^v := Nat.pow_le_pow_right (by decide) (by omega)
  have big := Nat.le_of_dvd (by positivity) dvd
  rw [pow_succ] at hl
  have : 0 < (3:ℕ)^v := by positivity
  omega

theorem exponent_odd {l v d : ℕ} [Fact l.Prime] (hp : l.Prime) (big : 3<l)
    (hv : 0<v) (shape : l+1=2*3^v) (h4 : l%4=1)
    (hd : Odd d) (ho : orderOf (3:ZMod l)=4*d) (hnz : (3:ZMod l)≠0) : Odd v := by
  by_contra hn
  have ve := Nat.not_odd_iff_even.mp hn
  obtain ⟨w,hw⟩ := ve
  have h3 : 3 ∣ 3^v := dvd_pow_self _ hv.ne'
  have lmod : l%3=2 := by omega
  have nonsq : ¬IsSquare (3 : ZMod l) := by
    intro h
    have h' := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=l) (q:=3) h4 (by decide)).mp h
    rw [← ZMod.natCast_mod l 3, lmod] at h'
    obtain ⟨y,hy⟩ := h'
    exact (by decide : ∀ z : ZMod 3, (2:ZMod 3) ≠ z*z) y hy
  have hcon : (3:ℕ)^v ≡ 1 [MOD 4] := by
    rw [show v=2*w by omega, pow_mul]
    exact (show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow w |>.trans (by simp [Nat.ModEq])
  have h8 : 8 ∣ l-1 := by have : 3^v % 4 = 1 := hcon; omega
  have hcard := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hcard
  obtain ⟨k,hk⟩ := hcard
  have hk2 : 2 ∣ k := by
    have grouped : l-1 = 4*(d*k) := by rw [hk]; ring
    have h2 : 2 ∣ d*k := by omega
    exact (Nat.prime_two.dvd_mul.mp h2).resolve_left hd.not_two_dvd_nat
  obtain ⟨m,hm⟩ := hk2
  apply nonsq
  apply (ZMod.euler_criterion l hnz).mpr
  apply orderOf_dvd_iff_pow_eq_one.mp
  refine ⟨m,?_⟩
  rw [ho]
  have hmul : l-1 = 2*(4*d*m) := by rw [hk,hm]; ring
  omega

end TernaryTerminal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro l e hp big he hs hdiv
  let _ : Fact l.Prime := ⟨hp⟩
  have hnz : (3 : ZMod l) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 l).mp h
    exact (Nat.not_le_of_lt big) (Nat.le_of_dvd (by decide) hd)
  have hz : (3 : ZMod l)^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
    push_cast at h
    linear_combination h
  obtain ⟨d,hd,hde,ho,hpow⟩ := TernaryTerminal.order_data big he hz
  have hcard := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hcard
  have hl4 : 4 ∣ l-1 := (dvd_mul_right 4 d).trans hcard
  have hmod : l%4=1 := by omega
  obtain ⟨i,v,h⟩ := hs
  have hi : i=1 := by
    by_cases hi0 : i=0
    · subst i
      simp at h
      have := Nat.odd_iff.mp (show Odd ((3:ℕ)^v) from (by decide : Odd 3).pow)
      omega
    by_contra hi
    have : (2:ℕ)^2 ∣ 2^i := pow_dvd_pow _ (by omega)
    have hl : 4 ∣ l+1 := h ▸ this.trans (dvd_mul_right _ _)
    omega
  subst i
  simp only [pow_one] at h
  have hv : 0<v := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at h; omega
  have odd := TernaryTerminal.exponent_odd hp big hv h hmod hd ho hnz
  have vd : v=1 ∨ v%4=3 := by
    by_contra! no
    have vm : v%4=1 := by have := Nat.odd_iff.mp odd; omega
    have hmod5 : (3:ℕ)^v ≡ 3 [MOD 5] := by
      rw [show v=4*(v/4)+1 by omega, pow_succ, pow_mul]
      have H := (show (3:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (v/4)
      simpa using H.mul_right 3
    have h5 : 5 ∣ l := by have : 3^v%5=3 := hmod5; omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h5
    have too := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤v by omega)
    norm_num at too
    omega
  have dl : d ∣ l-1 := (dvd_mul_left d 4).trans hcard
  have ho' : 4*d ∣ 2*(3^v-1) := by
    have pv : 0 < (3:ℕ)^v := by positivity
    rwa [show 2*(3^v-1)=l-1 by omega]
  have dper : d ∣ 3^v-1 := by
    have d2 : 2*d ∣ 2*(3^v-1) := dvd_trans (show 2*d ∣ 4*d from mul_dvd_mul_right (by decide : 2∣4) _) ho'
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d2
  exact ⟨v,d,hv,odd,vd,by omega,hd,hde,dl,dper,TernaryTerminal.size_bound hv h hpow⟩
