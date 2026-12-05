import OMAReductions.R_mo_235576_R1

/-!
# Removing the least prime power from the divisor-sum equation

The two-prime obstruction was described in a desk note by @rgoldman73-dev.
Here we prove it and give equations for the remaining cofactor. The first
branch has an additional lower bound on every prime dividing the cofactor.
Source: https://mathoverflow.net/questions/235576
Credit: @William7743
-/

namespace OMA.R_mo_235576_R1_H1_R1

open OMA.S_mo_235576 ArithmeticFunction

private theorem geom {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((p : ℤ)-1) * (sigma 1 ((p^a)^2) : ℕ) = (p : ℤ)*(p^a)^2-1 := by
  have h := geom_sum_mul_of_one_le (show 1 ≤ p from hp.one_lt.le) (a*2+1)
  have hpos : 0 < p ^ (a*2+1) := pow_pos hp.pos _
  have hh : (∑ j ∈ Finset.range (a*2+1), p^j)*(p-1)+1 = p^(a*2+1) := by omega
  rw [← pow_mul, sigma_one_apply_prime_pow hp]
  zify [hp.one_le] at hh
  simp only [pow_succ] at hh
  push_cast
  rw [pow_mul] at hh
  linear_combination hh

private theorem sigma_split (c : ℕ) :
    (sigma 1 (c^2) : ℤ) = (c : ℤ)^2 + (properSigmaSq c : ℤ) := by
  have h : c^2 ≤ sigma 1 (c^2) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  simp [properSigmaSq, Nat.cast_sub h]

private theorem peel {p a c : ℕ} (hp : p.Prime) (hc : 0 < c) (hcop : p.Coprime c)
    (heq : (p^a*c)^2 - 1 = 2 * properSigmaSq (p^a*c)) :
    2 * ((p : ℤ)*(p^a)^2-1) * (properSigmaSq c : ℤ) =
      (((p : ℤ)-3)*(p^a)^2+2) * (c : ℤ)^2 - (p-1 : ℤ) := by
  have hz : 1 ≤ (p^a*c)^2 := by have := hp.pos; exact Nat.succ_le_of_lt (by positivity)
  zify [hz] at heq
  have hs := sigma_split (p^a*c)
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left a).pow_left 2 |>.pow_right 2)] at hs
  push_cast at hs
  have eqn : 3 * ((p : ℤ)^a)^2 * (c : ℤ)^2 =
      2 * (sigma 1 ((p^a)^2) : ℕ) * (sigma 1 (c^2) : ℕ) + 1 := by
    linear_combination heq - 2*hs
  rw [sigma_split c] at eqn
  linear_combination -2*((c : ℤ)^2 + properSigmaSq c) * geom hp a - ((p : ℤ)-1) * eqn

private theorem cofactor_not_power {p a c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : 1 < c) (hmin : p < c.minFac)
    (eqn : 2 * ((p : ℤ)*(p^a)^2-1) * (properSigmaSq c : ℤ) =
      (((p : ℤ)-3)*(p^a)^2+2) * (c : ℤ)^2 - (p-1 : ℤ)) : ¬ IsPrimePow c := by
  rintro hpow
  obtain ⟨q,d,hq,hd,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  have hpq : p < q := hmin.trans_le (Nat.minFac_le_of_dvd hq.two_le
    (dvd_pow_self q hd.ne'))
  let X : ℤ := ((p : ℤ)^a)^2
  let Y : ℤ := ((q : ℤ)^d)^2
  let D : ℤ := properSigmaSq (q^d)
  have geomq := geom hq d
  rw [sigma_split] at geomq
  push_cast at geomq
  have hD : ((q : ℤ)-1)*D = Y-1 := by
    dsimp [D,Y]; linear_combination geomq
  have hY : 1 < Y := by
    have hc' : (1 : ℤ) < (q : ℤ)^d := by exact_mod_cast hc
    dsimp [Y]; nlinarith
  have hDpos : 0 < D := by
    by_contra! h
    have hq1 := hq.one_le
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (q : ℤ)-1 by omega) h
    omega
  push_cast at eqn
  change 2*((p : ℤ)*X-1)*D = (((p : ℤ)-3)*X+2)*Y-((p : ℤ)-1) at eqn
  by_cases h3 : p = 3
  · subst p
    norm_num at eqn
    have hh : 2 * (((3 : ℤ)*X-q)*D) = 0 := by linear_combination eqn - 2*hD
    have h : ((3 : ℤ)*X-q)*D = 0 := by omega
    have he := (mul_eq_zero.mp h).resolve_right hDpos.ne'
    have hdiv : 3 ∣ q := by
      have : (q : ℤ) = 3 * X := by omega
      exact_mod_cast (show (3 : ℤ) ∣ q from ⟨X,this⟩)
    have := (Nat.dvd_prime hq).mp hdiv
    omega
  · have hp5 : 5 ≤ p := by
      by_contra! h; have : p = 4 := by omega
      subst p; norm_num at hp
    have hq7 : 7 ≤ q := by
      by_contra! h; have : q = 6 := by omega
      subst q; norm_num at hq
    have hx : 1 ≤ X := by dsimp [X]; have := hp.pos; have h : 1 ≤ (p^a)^2 := Nat.succ_le_of_lt (by positivity); exact_mod_cast h
    let K := ((p : ℤ)-3)*X+2
    have hK : (p : ℤ)-1 ≤ K := by
      dsimp [K]; nlinarith [mul_nonneg (show 0 ≤ (p : ℤ)-3 by omega) (sub_nonneg.mpr hx)]
    have hlt : 2*((p : ℤ)*X-1) < 6*K := by
      dsimp [K]; nlinarith [mul_nonneg (show 0 ≤ (p : ℤ)-5 by omega) (show 0 ≤ X by omega)]
    have hcoef : 2*((p : ℤ)*X-1) < ((q : ℤ)-1)*K :=
      hlt.trans_le (mul_le_mul_of_nonneg_right (by omega) (by omega))
    have he := mul_lt_mul_of_pos_right hcoef hDpos
    change 2*((p : ℤ)*X-1)*D = K*Y-((p : ℤ)-1) at eqn
    have he' : ((q : ℤ)-1)*K*D = K*(Y-1) := by
      rw [← hD]; ring
    linarith

private theorem minFac_bound (c : ℕ) (hc : 1 < c) :
    c^2 ≤ c.minFac * properSigmaSq c := by
  obtain ⟨t, ht⟩ := Nat.minFac_dvd c
  have hprod : c^2 = c.minFac * (t*c) := by
    calc c^2 = c*c := pow_two _
         _ = (c.minFac*t)*c := congrArg (·*c) ht
         _ = _ := by ring
  have htc : 0 < t*c := by
    by_contra! h
    simp [show t*c = 0 by omega] at hprod
    omega
  have hd : t*c ∈ (c^2).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · exact ⟨c.minFac, hprod.trans (mul_comm _ _)⟩
    · rw [hprod]; exact lt_mul_of_one_lt_left htc (Nat.minFac_prime (by omega)).one_lt
  have hle : t*c ≤ properSigmaSq c := by
    unfold properSigmaSq
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]
    exact Finset.single_le_sum (fun n _ => Nat.zero_le n) hd
  rw [hprod]; exact Nat.mul_le_mul_left _ hle

/-- After removing the full power of three, every remaining prime is large. -/
def H1 : Prop := ∀ a c : ℕ, 0 < a → 1 < c → Odd c → ¬ IsPrimePow c →
    3 ^ (2*a+1) ≤ c.minFac →
    (3 ^ (2*a+1) - 1) * properSigmaSq c ≠ c^2 - 1

/-- The remaining square has at least two distinct prime divisors above p. -/
def H2 : Prop := ∀ p a c : ℕ, p.Prime → 5 ≤ p → 0 < a → 1 < c → Odd c →
    p < c.minFac → ¬ IsPrimePow c →
    2 * ((p : ℤ)^(2*a+1)-1) * (properSigmaSq c : ℤ) ≠
      (((p : ℤ)-3)*p^(2*a)+2) * (c : ℤ)^2 - (p-1 : ℤ)

theorem main : H1 → H2 → OMA.R_mo_235576_R1.H1 := by
  intro hthree hlarge b hb hb1 hnp heq
  let p := b.minFac
  let a := b.factorization p
  let c := ordCompl[p] b
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ha : 0 < a := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd b)
  have hbpc : p^a*c = b := Nat.ordProj_mul_ordCompl_eq_self b p
  have hcpos : 0 < c := Nat.ordCompl_pos _ (by omega)
  have hc : 1 < c := by
    by_contra! h
    have h1 : c = 1 := by omega
    apply hnp
    exact (isPrimePow_nat_iff _).mpr ⟨p,a,hp,ha,by simpa [h1] using hbpc⟩
  have hcop : p.Coprime c := Nat.coprime_ordCompl hp (by omega)
  have hcd : c ∣ b := Nat.ordCompl_dvd _ _
  have hmin : p < c.minFac := by
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : c ≠ 1)).two_le
      ((Nat.minFac_dvd c).trans hcd)
    refine lt_of_le_of_ne hle ?_
    intro he
    exact (hp.coprime_iff_not_dvd.mp hcop) (he ▸ Nat.minFac_dvd c)
  have hp3 : 3 ≤ p := by
    have hh : p ≠ 2 := by
      intro he; exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (he ▸ Nat.minFac_dvd b))
    have := hp.two_le; omega
  have ho : Odd c := Nat.not_even_iff_odd.mp (fun he => (Nat.not_even_iff_odd.mpr hb)
    (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hcd)))
  have he := peel (a := a) hp hcpos hcop (by simpa [hbpc] using heq)
  have hnc := cofactor_not_power hp hp3 hc hmin he
  by_cases ht : p = 3
  · rw [ht] at he
    norm_num at he
    have hpow : 0 < 3^(2*a+1) := by positivity
    have hid : (3 ^ (2*a+1) - 1) * properSigmaSq c = c^2-1 := by
      zify [show 1 ≤ 3^(2*a+1) by omega, show 1 ≤ c^2 from Nat.succ_le_of_lt (by positivity)]
      rw [pow_succ, mul_comm 2 a, pow_mul]
      linarith only [he]
    have hm : 3^(2*a+1) ≤ c.minFac := by
      by_contra! h
      have hle := Nat.mul_le_mul_right (properSigmaSq c)
        (show c.minFac ≤ 3^(2*a+1)-1 by omega)
      have hcontra := (minFac_bound c hc).trans hle
      rw [hid] at hcontra
      have : 0 < c^2 := by positivity
      omega
    exact hthree a c ha hc ho hnc hm hid
  · have hp5 : 5 ≤ p := by
      by_contra! h; have : p = 4 := by omega
      rw [this] at hp; norm_num at hp
    apply hlarge p a c hp hp5 ha hc ho hmin hnc
    rw [pow_succ, mul_comm 2 a, pow_mul]
    convert he using 1; ring

end OMA.R_mo_235576_R1_H1_R1
