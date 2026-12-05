import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Combined proof for hypothesis H2 of reduction
Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.

Assembles sub-reduction R1 with proved hypotheses H1 and H2.
-/


/- Bound the second quotient of the shared-factor pair by the gcd of the two sums. -/

namespace CrystalVieta

theorem quotient_residues {q : ℕ} (hq : 2 ≤ q) :
    ∀ u v : ℕ, 0 < u → u ≤ v → (u+v-1)^2 = q*u*v →
      (u % q = 1 ∧ v % q = 0) ∨ (u % q = 0 ∧ v % q = 1) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v hu huv heq
    by_cases hu1 : u = 1
    · subst u
      have hvPos : 0 < v := by omega
      have he : v*v = q*v := by simpa [pow_two] using heq
      have hvq : v = q := Nat.eq_of_mul_eq_mul_right hvPos (by simpa [Nat.mul_comm] using he)
      subst v
      left
      constructor
      · exact Nat.mod_eq_of_lt (by omega)
      · simp
    · have hu2 : 2 ≤ u := by omega
      let w : ℤ := ((q : ℤ)-2)*u+2-v
      have huvpos : 1 ≤ u+v := by omega
      have heqZ : ((u : ℤ)+(v : ℤ)-1)^2 = (q : ℤ)*u*v := by
        have hc := congrArg (fun n : ℕ => (n : ℤ)) heq
        simpa only [Nat.cast_pow, Nat.cast_sub huvpos, Nat.cast_add, Nat.cast_one,
          Nat.cast_mul] using hc
      have hwprod : (v : ℤ)*w = ((u : ℤ)-1)^2 := by
        dsimp [w]
        nlinarith [heqZ]
      have hvZ : 0 < (v : ℤ) := by exact_mod_cast (show 0 < v by omega)
      have huZ : 2 ≤ (u : ℤ) := by exact_mod_cast hu2
      have hwpos : 0 < w := by nlinarith [hwprod]
      have hwlt : w < u := by
        by_contra h
        have huw : (u : ℤ) ≤ w := by omega
        have huuv : (u : ℤ)*(u : ℤ) ≤ (u : ℤ)*(v : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast huv) (by positivity)
        have huwprod : (u : ℤ)*(v : ℤ) ≤ w*(v : ℤ) :=
          mul_le_mul_of_nonneg_right huw (by positivity)
        nlinarith [hwprod]
      have hwCast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (le_of_lt hwpos)
      have hwNatPos : 0 < w.toNat := by
        have hwNatPosZ : (0 : ℤ) < (w.toNat : ℤ) := by rw [hwCast]; exact hwpos
        exact_mod_cast hwNatPosZ
      have hwNatLt : w.toNat < u := by
        have hwNatLtZ : (w.toNat : ℤ) < u := by rw [hwCast]; exact hwlt
        exact_mod_cast hwNatLtZ
      have hnewZ : (w+(u : ℤ)-1)^2 = (q : ℤ)*w*u := by
        dsimp [w]
        nlinarith [heqZ]
      have hNatCast : ((w.toNat+u-1 : ℕ) : ℤ) = (w.toNat : ℤ)+(u : ℤ)-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ w.toNat+u)]
        simp only [Nat.cast_add, Nat.cast_one]
      have hnewZ' : ((w.toNat+u-1 : ℕ) : ℤ)^2 =
          (q : ℤ)*(w.toNat : ℤ)*u := by
        calc
          _ = ((w.toNat : ℤ)+(u : ℤ)-1)^2 := by rw [hNatCast]
          _ = (w+(u : ℤ)-1)^2 := by rw [hwCast]
          _ = (q : ℤ)*w*u := hnewZ
          _ = (q : ℤ)*(w.toNat : ℤ)*u := by nlinarith [hwCast]
      have hnew : (w.toNat+u-1)^2 = q*w.toNat*u := by exact_mod_cast hnewZ'
      have hres := ih w.toNat hwNatLt u hwNatPos (Nat.le_of_lt hwNatLt) hnew
      have hsum : (w.toNat : ℕ)+v+2*u = q*u+2 := by
        dsimp [w] at hwCast
        have hwCastN : (w.toNat : ℤ) = ((q : ℤ)-2)*u+2-v := hwCast
        have hwCastN' : ((w.toNat : ℕ) : ℤ) + v + 2*u = (q : ℤ)*u+2 := by
          nlinarith [hwCastN]
        exact_mod_cast hwCastN'
      have hmod0 : (w.toNat+v+2*u) % q = 2 % q := by
        rw [hsum]
        simp [Nat.add_mod]
      have hmod : (((w.toNat % q)+(v % q)+2*(u % q)) % q) = 2 % q := by
        simpa [Nat.add_mod] using hmod0
      rcases hres with ⟨hwu, huv0⟩ | ⟨hwu0, huv1⟩
      · right
        have hv1 : v % q = 1 := by
          rw [hwu, huv0] at hmod
          simp only [Nat.add_zero, Nat.mul_zero] at hmod
          have hxlt : v % q < q := Nat.mod_lt _ (by omega)
          by_cases hq2 : q = 2
          · subst q
            norm_num at hmod
            omega
          · have hq3 : 3 ≤ q := by omega
            have hq2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
            rw [hq2mod] at hmod
            have hmod1 : (1+v%q)%q = 2 := hmod
            by_cases hlt : 1+v%q < q
            · rw [Nat.mod_eq_of_lt hlt] at hmod1
              omega
            · have hx : 1+v%q=q := by omega
              rw [hx, Nat.mod_self] at hmod1
              omega
        exact ⟨huv0, hv1⟩
      · left
        have hv0 : v % q = 0 := by
          rw [hwu0, huv1] at hmod
          simp only [Nat.zero_add, Nat.mul_one] at hmod
          have hxlt : v % q < q := Nat.mod_lt _ (by omega)
          by_cases hq2 : q = 2
          · subst q
            norm_num at hmod
            omega
          · have hq3 : 3 ≤ q := by omega
            have hq2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
            rw [hq2mod] at hmod
            have hmod1 : (v%q+2)%q = 2 := hmod
            by_cases hlt : v%q+2 < q
            · rw [Nat.mod_eq_of_lt hlt] at hmod1
              omega
            · have hqle : q ≤ v%q+2 := by omega
              have hqtop : v%q+2 ≤ q+1 := by omega
              by_cases heq : v%q+2=q
              · rw [heq, Nat.mod_self] at hmod1
                omega
              · have heq' : v%q+2=q+1 := by omega
                rw [heq'] at hmod1
                have hqplus : (q+1)%q=1 := by
                  rw [Nat.add_comm, Nat.add_mod_right 1 q]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hqplus] at hmod1
                omega
        exact ⟨huv1, hv0⟩

theorem quotient_sum_dvd {q u v : ℕ} (hq : 2 ≤ q) (hu : 0 < u)
    (huv : u ≤ v) (heq : (u+v-1)^2 = q*u*v) : q ∣ u+v-1 := by
  rcases quotient_residues hq u v hu huv heq with ⟨hu1,hv0⟩ | ⟨hu0,hv1⟩
  · have hsum : (u+v)%q = 1 := by
      rw [Nat.add_mod, hu1, hv0]
      exact Nat.mod_eq_of_lt (by omega)
    have hdecomp := Nat.mod_add_div (u+v) q
    rw [hsum] at hdecomp
    refine ⟨(u+v)/q, ?_⟩
    omega
  · have hsum : (u+v)%q = 1 := by
      rw [Nat.add_mod, hu0, hv1]
      exact Nat.mod_eq_of_lt (by omega)
    have hdecomp := Nat.mod_add_div (u+v) q
    rw [hsum] at hdecomp
    refine ⟨(u+v)/q, ?_⟩
    omega

theorem odd_crystal_factor {a b q : ℕ} (ha : Odd a) (hb : Odd b)
    (ha1 : 1 < a) (hb1 : 1 < b) (hq : 2 ≤ q)
    (heq : (a+b)^2 = q*((a+1)*(b+1))) :
    ∃ r : ℕ, Odd r ∧ (a+b)*r = a*b+1 ∧ r+1 ∣ a+b := by
  obtain ⟨x,hax⟩ := ha
  obtain ⟨y,hby⟩ := hb
  let u := x+1
  let v := y+1
  have hau : a+1=2*u := by dsimp [u]; omega
  have hbv : b+1=2*v := by dsimp [v]; omega
  have hu2 : 2 ≤ u := by dsimp [u]; omega
  have hv2 : 2 ≤ v := by dsimp [v]; omega
  have hsum : a+b=2*(u+v-1) := by omega
  have hquot : (u+v-1)^2=q*u*v := by
    have h := heq
    rw [hsum,hau,hbv] at h
    nlinarith [h]
  have hdiv : q ∣ u+v-1 := by
    by_cases huv : u ≤ v
    · exact quotient_sum_dvd hq (by omega) huv hquot
    · have hvu : v ≤ u := by omega
      have hquot' : (v+u-1)^2=q*v*u := by
        simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm] using hquot
      have hdiv' := quotient_sum_dvd hq (by omega) hvu hquot'
      simpa [Nat.add_comm] using hdiv'
  obtain ⟨k,hk⟩ := hdiv
  have hn : u+v=q*k+1 := by omega
  have hquot' : (q*k)^2=q*u*v := by rw [← hk]; exact hquot
  have hcancel : q*(q*k^2)=q*(u*v) := by
    calc
      q*(q*k^2)=(q*k)^2 := by ring
      _=q*u*v := hquot'
      _=q*(u*v) := by ring
  have hqPos : 0 < q := by omega
  have huvprod : u*v=q*k^2 := (Nat.eq_of_mul_eq_mul_left hqPos hcancel).symm
  have hkpos : 1 ≤ k := by
    by_contra h
    have hk0 : k=0 := by omega
    rw [hk0] at hk
    omega
  let r := 2*k-1
  have hrplus : r+1=2*k := by dsimp [r]; omega
  have hrodd : Odd r := by
    refine ⟨k-1, ?_⟩
    dsimp [r]
    omega
  have hsum2 : a+b=2*q*k := by rw [hsum,hk]; ring
  have habprod : a*b+1=(a+b)*r := by
    dsimp [r]
    nlinarith [huvprod, hn, hau, hbv, hsum2]
  refine ⟨r, hrodd, habprod.symm, ?_⟩
  refine ⟨q, ?_⟩
  rw [hrplus, hsum2]
  ring

theorem coprime_of_crystal_factor {a b r : ℕ}
    (h : (a+b)*r=a*b+1) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hsum : g ∣ a+b := Nat.dvd_add hga hgb
  have hprod : g ∣ a*b := dvd_mul_of_dvd_left hga b
  have hsuccessor : g ∣ a*b+1 := by
    rw [← h]
    exact dvd_mul_of_dvd_left hsum r
  have hsuccessorZ : (g : ℤ) ∣ (a : ℤ)*(b : ℤ)+1 := by exact_mod_cast hsuccessor
  have hprodZ : (g : ℤ) ∣ (a : ℤ)*(b : ℤ) := by exact_mod_cast hprod
  have honeZ : (g : ℤ) ∣ 1 := by
    have hdiff : (g : ℤ) ∣ (a : ℤ)*(b : ℤ)+1-(a : ℤ)*(b : ℤ) :=
      dvd_sub hsuccessorZ hprodZ
    have hdiffEq : (a : ℤ)*(b : ℤ)+1-(a : ℤ)*(b : ℤ)=1 := by ring
    rw [hdiffEq] at hdiff
    exact hdiff
  have hone : g ∣ 1 := by exact_mod_cast honeZ
  exact Nat.dvd_one.mp hone

theorem shared_sum_gcd_bound {g y z : ℕ} (hg : 2 ≤ g) (hy : 2 ≤ y)
    (hcop : Nat.Coprime g z)
    (hfirst : g+y*z ∣ g*y*z+1) (hsecond : g*y+z ∣ g*y*z+1) :
    z < g*Nat.gcd (g+y*z) (g*y+z) ∧
      Nat.gcd (g+y*z) (g*y+z) ∣ y^2-1 := by
  let s₁ := g+y*z
  let s₂ := g*y+z
  let D := Nat.gcd s₁ s₂
  have hD1 : D ∣ s₁ := by dsimp [D]; exact Nat.gcd_dvd_left _ _
  have hD2 : D ∣ s₂ := by dsimp [D]; exact Nat.gcd_dvd_right _ _
  have hys₂ : D ∣ y*s₂ := dvd_mul_of_dvd_right hD2 y
  have hySq : 1 ≤ y^2 := by nlinarith [hy]
  have hgGrow : g ≤ g*y^2 := by
    calc
      g = g*1 := by omega
      _ ≤ g*y^2 := Nat.mul_le_mul_left g hySq
  have hs₁le : s₁ ≤ y*s₂ := by
    dsimp [s₁,s₂]
    calc
      g+y*z ≤ g*y^2+y*z := Nat.add_le_add_right hgGrow _
      _ = y*(g*y+z) := by ring
  have hDg : D ∣ y*s₂-s₁ := Nat.dvd_sub hys₂ hD1
  have hdiff₁ : y*s₂-s₁ = g*(y^2-1) := by
    apply (Nat.sub_eq_iff_eq_add hs₁le).2
    calc
      y*s₂ = g*y^2+y*z := by dsimp [s₂]; ring
      _ = (g*y^2-g)+g+y*z := by rw [Nat.sub_add_cancel hgGrow]
      _ = g*(y^2-1)+s₁ := by
        rw [Nat.mul_sub_left_distrib]
        simp only [Nat.mul_one]
        dsimp [s₁]
        ring
  rw [hdiff₁] at hDg
  have hys₁ : D ∣ y*s₁ := dvd_mul_of_dvd_right hD1 y
  have hs₂le : s₂ ≤ y*s₁ := by
    dsimp [s₁,s₂]
    have hzGrow : z ≤ z*y^2 := by
      calc
        z = z*1 := by omega
        _ ≤ z*y^2 := Nat.mul_le_mul_left z hySq
    calc
      g*y+z ≤ g*y+z*y^2 := Nat.add_le_add_left hzGrow _
      _ = y*(g+y*z) := by ring
  have hDz : D ∣ y*s₁-s₂ := Nat.dvd_sub hys₁ hD2
  have hdiff₂ : y*s₁-s₂ = z*(y^2-1) := by
    apply (Nat.sub_eq_iff_eq_add hs₂le).2
    calc
      y*s₁ = g*y+y^2*z := by dsimp [s₁]; ring
      _ = (z*y^2-z)+g*y+z := by
        have hzGrow : z ≤ z*y^2 := by nlinarith [hy]
        have hcancel := Nat.sub_add_cancel hzGrow
        calc
          _ = g*y+(z*y^2-z+z) := by rw [hcancel]; ring
          _ = (z*y^2-z)+g*y+z := by omega
      _ = z*(y^2-1)+s₂ := by
        rw [Nat.mul_sub_left_distrib]
        simp only [Nat.mul_one]
        dsimp [s₂]
        ring
  rw [hdiff₂] at hDz
  have hDcommon : D ∣ Nat.gcd (g*(y^2-1)) (z*(y^2-1)) := Nat.dvd_gcd hDg hDz
  have hDtarget : D ∣ y^2-1 := by
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hDcommon
    exact hDcommon
  have hy2pos : 0 < y^2-1 := by
    have hySq2 : 2 ≤ y^2 := by nlinarith [hy]
    omega
  have hDbound : D ≤ y^2-1 := Nat.le_of_dvd hy2pos hDtarget
  have hLcmDvd : s₁.lcm s₂ ∣ g*y*z+1 := Nat.lcm_dvd hfirst hsecond
  have hNpos : 0 < g*y*z+1 := by positivity
  have hLcmBound : s₁.lcm s₂ ≤ g*y*z+1 := Nat.le_of_dvd hNpos hLcmDvd
  have hprodLcm : D*(s₁.lcm s₂) = s₁*s₂ := by
    dsimp [D]
    exact Nat.gcd_mul_lcm s₁ s₂
  have hprodBound : s₁*s₂ ≤ D*(g*y*z+1) := by
    rw [← hprodLcm]
    exact Nat.mul_le_mul_left D hLcmBound
  have hDpos : 0 < D := by
    apply Nat.gcd_pos_of_pos_left
    dsimp [s₁]
    positivity
  have hzD : z < g*D := by
    by_contra hnot
    have hlarge : g*D ≤ z := by omega
    have hbase : D*(g*y*z) ≤ (y*z)*z := by
      calc
        D*(g*y*z) = (y*z)*(g*D) := by ring
        _ ≤ (y*z)*z := Nat.mul_le_mul_left (y*z) hlarge
    have hfactor : 1 ≤ g*z := by nlinarith [hg,hDpos]
    have hDlt : D < y^2+1 := by omega
    have hrest : D < (y^2+1)*(g*z) := by
      calc
        D < y^2+1 := hDlt
        _ ≤ (y^2+1)*(g*z) := by
          have h := Nat.mul_le_mul_left (y^2+1) hfactor
          simpa only [Nat.mul_one] using h
    have hexp : s₁*s₂ = (y*z)*z+(y^2+1)*(g*z)+g^2*y := by
      dsimp [s₁,s₂]
      ring
    have hrestLower : (y*z)*z+(y^2+1)*(g*z) ≤ s₁*s₂ := by
      rw [hexp]
      omega
    have hstrict : D*(g*y*z+1) < s₁*s₂ := by
      calc
        D*(g*y*z+1) = D*(g*y*z)+D := by ring
        _ ≤ (y*z)*z+D := Nat.add_le_add_right hbase D
        _ < (y*z)*z+(y^2+1)*(g*z) := Nat.add_lt_add_left hrest _
        _ ≤ s₁*s₂ := hrestLower
    omega
  exact ⟨hzD,hDtarget⟩

theorem quotient_times_y_gcd_bound {g y z q : ℕ} (hg : 2 ≤ g) (hy : 2 ≤ y)
    (hgy : g*y ≤ z) (hgz : z < g*Nat.gcd (g+y*z) (g*y+z))
    (hq : (g*y+z)^2=q*((g*y+1)*(z+1))) :
    y*q < Nat.gcd (g+y*z) (g*y+z)+3*y := by
  let D := Nat.gcd (g+y*z) (g*y+z)
  have hgpos : 0 < g := by omega
  have hypos : 0 < y := by omega
  have hzpos : 0 < z := lt_of_lt_of_le (Nat.mul_pos hgpos hypos) hgy
  have hqpos : 0 < q := by
    by_contra hn
    have : q=0 := by omega
    rw [this] at hq
    have hsq : 0 < (g*y+z)^2 := Nat.pow_pos (by omega : 0 < g*y+z)
    nlinarith
  have hDpos : 0 < D := by
    dsimp [D]
    apply Nat.gcd_pos_of_pos_left
    positivity
  have hDgz : z^2 < g*D*z := by
    have := Nat.mul_lt_mul_of_pos_right hgz hzpos
    nlinarith [this]
  have hgy2 : (g*y)^2 ≤ g*y*z := by
    have := Nat.mul_le_mul_left (g*y) hgy
    nlinarith [this]
  have hcross : y*(g*y+z)^2 < (D+3*y)*(g*y*z) := by
    nlinarith [hDgz, hgy2]
  have hden : g*y*z < (g*y+1)*(z+1) := by nlinarith
  have hqnum : q*((g*y+1)*(z+1)) = (g*y+z)^2 := hq.symm
  have hqgyz : q*(g*y*z) < (g*y+z)^2 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hden hqpos
    calc
      q*(g*y*z) < q*((g*y+1)*(z+1)) := hmul
      _ = (g*y+z)^2 := hqnum
  have hqscaled : y*(q*(g*y*z)) < y*((g*y+z)^2) :=
    Nat.mul_lt_mul_of_pos_left hqgyz hypos
  have hcross' : y*(q*(g*y*z)) < (D+3*y)*(g*y*z) := by
    exact lt_trans hqscaled hcross
  have hfactorpos : 0 < g*y*z := Nat.mul_pos (Nat.mul_pos hgpos hypos) hzpos
  have hcancel : y*q < D+3*y := by
    by_contra hn
    have hle : D+3*y ≤ y*q := by omega
    have hmul := Nat.mul_le_mul_right (g*y*z) hle
    nlinarith [hcross']
  simpa [D] using hcancel

end CrystalVieta

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    Nat.gcd (g+y*z) (g*y+z) = y^2-1 →
    z < g*(y^2-1) → y*q < (y^2-1)+3*y → False

def H2 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    z < g*D → y*q < D+3*y → 2*q ≤ y+5 → False

theorem crystal_quotient_ge_two {a b q : ℕ} (ha : 1 < a) (hb : 1 < b)
    (heq : (a+b)^2 = q*((a+1)*(b+1))) : 2 ≤ q := by
  have hlt : (a+1)*(b+1) < (a+b)^2 := by
    calc
      _ < (a+b)*(b+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ (a+b)*(a+b) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [pow_two]
  by_contra! hq
  have hle := Nat.mul_le_mul_right ((a+1)*(b+1)) (show q ≤ 1 by omega)
  simp only [one_mul, ← heq] at hle
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hFull hProper g y z d q hg hy hgo hyo hzo horder hdiv
    hd hdup hde hgd hgd' hq hqeq
  have hg2 : 2 ≤ g := hg
  have hy2 : 2 ≤ y := by omega
  have hgy4 : 4 ≤ g*y := Nat.mul_le_mul hg2 hy2
  have hz2 : 2 ≤ z := by omega
  have hyz4 : 4 ≤ y*z := Nat.mul_le_mul hy2 hz2
  obtain ⟨p,hpeq⟩ := hdiv
  have hpeq' : (g+y*z)^2 = p*((g+1)*(y*z+1)) := by
    simpa only [Nat.mul_comm] using hpeq
  obtain ⟨r,_,hr,_⟩ := CrystalVieta.odd_crystal_factor hgo (hyo.mul hzo)
    hg (by omega) (crystal_quotient_ge_two hg (by omega) hpeq') hpeq'
  obtain ⟨s,_,hs,_⟩ := CrystalVieta.odd_crystal_factor (hgo.mul hyo) hzo
    (by omega) (by omega) (by omega) hqeq
  have hc₁ : g.Coprime (y*z) := CrystalVieta.coprime_of_crystal_factor hr
  have hc₂ : (g*y).Coprime z := CrystalVieta.coprime_of_crystal_factor hs
  obtain ⟨hcy,hcz⟩ := Nat.coprime_mul_iff_right.mp hc₁
  have hyz : y.Coprime z := (Nat.coprime_mul_iff_left.mp hc₂).2
  have hfirst : g+y*z ∣ g*y*z+1 :=
    ⟨r, by simpa only [Nat.mul_assoc] using hr.symm⟩
  have hsecond : g*y+z ∣ g*y*z+1 := ⟨s, hs.symm⟩
  let D := Nat.gcd (g+y*z) (g*y+z)
  obtain ⟨hzD,hDdiv⟩ := CrystalVieta.shared_sum_gcd_bound hg2 hy2 hcz hfirst hsecond
  have hqD := CrystalVieta.quotient_times_y_gcd_bound hg2 hy2 horder hzD hqeq
  change z < g*D at hzD
  change D ∣ y^2-1 at hDdiv
  change y*q < D+3*y at hqD
  exfalso
  by_cases hfull : D = y^2-1
  · exact hFull g y z d q hg hy hgo hyo hzo horder ⟨p,hpeq⟩
      hd hdup hde hgd hgd' hq hqeq hcy hcz hyz hfirst hsecond hfull
      (by simpa only [hfull] using hzD) (by simpa only [hfull] using hqD)
  · have hypos : 0 < y^2-1 := by
      have hySq : 2 ≤ y^2 := by nlinarith [hy2]
      omega
    have hDlt : D < y^2-1 := lt_of_le_of_ne (Nat.le_of_dvd hypos hDdiv) hfull
    obtain ⟨k,hk⟩ := hDdiv
    have hk2 : 2 ≤ k := by
      by_contra! hsmall
      interval_cases k <;> simp at hk <;> omega
    have hDdouble : 2*D ≤ y^2-1 := by
      rw [hk, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left D hk2
    have hqhalf : 2*q ≤ y+5 := by
      by_contra! hlarger
      have hyq : y*(y+6) ≤ y*(2*q) := Nat.mul_le_mul_left y (by omega)
      have hqDouble := Nat.mul_lt_mul_of_pos_left hqD (by decide : 0 < (2 : ℕ))
      have hsub := Nat.sub_le (y^2) 1
      nlinarith only [hyq,hqDouble,hDdouble,hsub]
    exact hProper g y z d q hg hy hgo hyo hzo horder ⟨p,hpeq⟩
      hd hdup hde hgd hgd' hq hqeq hcy hcz hyz hfirst hsecond ⟨k,hk⟩
      hDlt hzD hqD hqhalf

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1


/- Parity obstruction when the gcd of the two component sums is the full value y^2-1.

Both sums divide n+1 with odd cofactors, so after dividing by their gcd both reduced
sums are odd. With gcd equal to y^2-1 the identity y*s2 - s1 = g*(y^2-1) then
forces g = y*alpha - beta to be even, contradicting the oddness of g. -/

namespace OMA.Helpers

theorem odd_reduced_sums {s₁ s₂ r₁ r₂ : ℕ} (hs : 0 < s₁) (hr₁ : Odd r₁) (hr₂ : Odd r₂)
    (h : s₁ * r₁ = s₂ * r₂) :
    s₁ = Nat.gcd s₁ s₂ * (s₁ / Nat.gcd s₁ s₂) ∧ s₂ = Nat.gcd s₁ s₂ * (s₂ / Nat.gcd s₁ s₂) ∧
      Odd (s₁ / Nat.gcd s₁ s₂) ∧ Odd (s₂ / Nat.gcd s₁ s₂) := by
  have hD : 0 < Nat.gcd s₁ s₂ := Nat.gcd_pos_of_pos_left _ hs
  have hcop : Nat.Coprime (s₁ / Nat.gcd s₁ s₂) (s₂ / Nat.gcd s₁ s₂) :=
    Nat.coprime_div_gcd_div_gcd hD
  have hβ : s₁ = Nat.gcd s₁ s₂ * (s₁ / Nat.gcd s₁ s₂) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hα : s₂ = Nat.gcd s₁ s₂ * (s₂ / Nat.gcd s₁ s₂) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  generalize Nat.gcd s₁ s₂ = D at hD hcop hβ hα ⊢
  generalize s₁ / D = β at hcop hβ ⊢
  generalize s₂ / D = α at hcop hα ⊢
  have hrel : β * r₁ = α * r₂ := by
    have h' : D * (β * r₁) = D * (α * r₂) := by
      calc D * (β * r₁) = (D * β) * r₁ := by ring
        _ = s₁ * r₁ := by rw [← hβ]
        _ = s₂ * r₂ := h
        _ = (D * α) * r₂ := by rw [← hα]
        _ = D * (α * r₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hD h'
  have hnr₁ : ¬ Even r₁ := Nat.not_even_iff_odd.mpr hr₁
  have hnr₂ : ¬ Even r₂ := Nat.not_even_iff_odd.mpr hr₂
  have hβo : Odd β := by
    rcases Nat.even_or_odd β with he | ho
    · exfalso
      have h1 : Even (α * r₂) := by rw [← hrel]; exact he.mul_right r₁
      rcases Nat.even_mul.mp h1 with hae | hre
      · have h2 : (2 : ℕ) = 1 :=
          Nat.eq_one_of_dvd_coprimes hcop (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp hae)
        omega
      · exact hnr₂ hre
    · exact ho
  have hαo : Odd α := by
    rcases Nat.even_or_odd α with he | ho
    · exfalso
      have h1 : Even (β * r₁) := by rw [hrel]; exact he.mul_right r₂
      rcases Nat.even_mul.mp h1 with hbe | hre
      · exact (Nat.not_even_iff_odd.mpr hβo) hbe
      · exact hnr₁ hre
    · exact ho
  exact ⟨hβ, hα, hβo, hαo⟩

end OMA.Helpers


theorem h1_proved :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro g y z d q hg hy hgo hyo hzo horder hdiv hd hdup hde hgd hgd' hq hqeq
    hcy hcz hyz hfirst hsecond hD hzD hqD
  have hy1 : 1 ≤ y := by omega
  have hgy1 : 1 < g * y := by
    have := Nat.mul_le_mul_right y (show 2 ≤ g by omega)
    omega
  have hz1 : 1 < z := by omega
  have hyz1 : 1 < y * z := by
    have := Nat.mul_le_mul_left y (show 2 ≤ z by omega)
    omega
  obtain ⟨p, hp⟩ := hdiv
  have hpeq : (g + y * z) ^ 2 = p * ((g + 1) * (y * z + 1)) := by
    rw [hp, Nat.mul_comm]
  have hp2 := OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.crystal_quotient_ge_two
    hg hyz1 hpeq
  obtain ⟨r₁, hr₁o, hr₁, -⟩ := CrystalVieta.odd_crystal_factor hgo (hyo.mul hzo) hg hyz1 hp2 hpeq
  obtain ⟨r₂, hr₂o, hr₂, -⟩ := CrystalVieta.odd_crystal_factor (hgo.mul hyo) hzo hgy1 hz1
    (by omega) hqeq
  have hrel : (g + y * z) * r₁ = (g * y + z) * r₂ := by
    rw [hr₁, hr₂]; ring
  obtain ⟨hβ, hα, hβo, hαo⟩ := OMA.Helpers.odd_reduced_sums (by omega) hr₁o hr₂o hrel
  rw [hD] at hβ hα hβo hαo
  generalize (g + y * z) / (y ^ 2 - 1) = β at hβ hβo
  generalize (g * y + z) / (y ^ 2 - 1) = α at hα hαo
  obtain ⟨e, he⟩ : ∃ e, y ^ 2 = e + 1 := ⟨y ^ 2 - 1, by
    have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega⟩
  have hee : y ^ 2 - 1 = e := by omega
  rw [hee] at hβ hα
  have hepos : 0 < e := by
    have : 33 * 33 ≤ y ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hy hy
    omega
  have hid : y * (g * y + z) = (g + y * z) + g * e := by
    have h1 : y * (g * y + z) = g * y ^ 2 + y * z := by ring
    rw [h1, he]; ring
  rw [hα, hβ] at hid
  have hcancel : e * (y * α) = e * (β + g) := by
    calc e * (y * α) = y * (e * α) := by ring
      _ = e * β + g * e := hid
      _ = e * (β + g) := by ring
  have hfin : y * α = β + g := Nat.eq_of_mul_eq_mul_left hepos hcancel
  have hodd : Odd (y * α) := hyo.mul hαo
  have heven : Even (β + g) := hβo.add_odd hgo
  rw [hfin] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) heven


/- Original full statement of scored event Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2. Retains unabridged mathematical proofs of all reduction premises. -/

/- The common multiple of the two component sums has an odd least-common-multiple
cofactor. Accounting for that cofactor and the linear term of the product gives
a stronger quotient bound in both remaining cases. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem first_component_bound {g y z : ℕ}
    (hg : 2 ≤ g) (ho : g*y ≤ z) (hdiv : g+y*z ∣ g*y*z+1) :
    y^2+1 < g := by
  have hmul : g+y*z ∣ g*(g+y*z) := dvd_mul_left _ _
  have hsub := Nat.dvd_sub hmul hdiv
  have hdiff : g*(g+y*z)-(g*y*z+1)=g^2-1 := by
    have heq : g*(g+y*z)=g*y*z+g^2 := by ring
    omega
  rw [hdiff] at hsub
  have hsq : 1 < g^2 := by nlinarith
  have hs : g+y*z ≤ g^2-1 := Nat.le_of_dvd (by omega) hsub
  have hs' : g+y*z < g^2 := by omega
  have hb := Nat.mul_le_mul_left y ho
  have hgY : g*(y^2+1) ≤ g+y*z := by nlinarith only [hb]
  by_contra! h
  have hmul' := Nat.mul_le_mul_left g h
  nlinarith only [hs',hgY,hmul']

private theorem scaled_bounds {g y z q k D : ℕ}
    (hg : 2 ≤ g) (hy : 2 ≤ y) (ho : g*y ≤ z)
    (hgY : y^2+1 < g) (hD : D ≤ y^2-1) (hk : 0 < k)
    (heq : k*((g+y*z)*(g*y+z))=D*(g*y*z+1))
    (hq : 0 < q) (hquot : (g*y+z)^2=q*((g*y+1)*(z+1))) :
    k*(z+g*y) < g*D ∧ k*y*q < D+2*k*y := by
  have hyp : 0 < y := by omega
  have hgp : 0 < g := by omega
  have hzp : 0 < z := lt_of_lt_of_le (Nat.mul_pos hgp hyp) ho
  have hgz : g ≤ k*(g*z) := by
    calc
      g ≤ g*z := by
        simpa using Nat.mul_le_mul_left g (show 1 ≤ z by omega)
      _ ≤ k*(g*z) := by
        simpa using Nat.mul_le_mul_right (g*z) (show 1 ≤ k by omega)
  have hsmall : D < k*(g*z) := by omega
  have hprod : k*(y*z)*(z+g*y)+k*(g*z)+k*g^2*y =
      D*(g*y*z)+D := by nlinarith only [heq]
  have hless : k*(z+g*y) < g*D := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (y*z) h
    nlinarith only [hh,hprod,hsmall,Nat.zero_le (k*g^2*y)]
  refine ⟨hless, ?_⟩
  have hleft := Nat.mul_lt_mul_of_pos_left hless (Nat.mul_pos hyp hzp)
  have hright := Nat.mul_le_mul_left (k*g*y^2) (show g*y+z ≤ 2*z by omega)
  have hden : g*y*z < (g*y+1)*(z+1) := by nlinarith
  have hqgyz := Nat.mul_lt_mul_of_pos_left hden hq
  rw [← hquot] at hqgyz
  have hscaled := Nat.mul_lt_mul_of_pos_left hqgyz (Nat.mul_pos hk hyp)
  have hout : (k*y*q)*(g*y*z)<(D+2*k*y)*(g*y*z) := by
    nlinarith only [hleft,hright,hscaled]
  exact Nat.lt_of_mul_lt_mul_right hout

private theorem scaled_quotient_lower {g y z q k D r : ℕ}
    (hg : 2 ≤ g) (hy : 4 ≤ y) (hz : 0 < z) (hk : 0 < k)
    (hgY : y^2+1 < g) (hD : D ≤ y^2-1) (hscale : k*(z+g*y) < g*D)
    (hp : k*((g+y*z)*(g*y+z)) = D*(g*y*z+1))
    (hr : (g*y+z)*r = g*y*z+1)
    (hq : (g*y+z)^2 = q*((g*y+1)*(z+1))) : D+k*y < k*y*q := by
  have hsum : 0 < g*y+z := by positivity
  have hden : (g*y+1)*(z+1) = (g*y+z)*(r+1) := by
    nlinarith only [hr]
  have hq' : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hsum
    rw [hden] at hq
    nlinarith only [hq]
  have hr' : k*(g+y*z)=D*r := by
    apply Nat.eq_of_mul_eq_mul_left hsum
    nlinarith only [hp, congrArg (D*·) hr]
  have hmatch : q*(k*(g+y*z)+D)=D*(g*y+z) := by
    rw [hr']
    nlinarith only [congrArg (D*·) hq']
  have hDy : D ≤ y^2 := by omega
  have hdkg : D ≤ k*g := by
    have hkg : g ≤ k*g := by
      simpa only [one_mul] using Nat.mul_le_mul_right g (show 1 ≤ k by omega)
    exact le_trans (by omega) hkg
  have hdksq : D ≤ k*y^2 := by
    have hyk : y^2 ≤ k*y^2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (y^2) (show 1 ≤ k by omega)
    exact hDy.trans hyk
  have hyprod := Nat.mul_le_mul_right y (show 2 ≤ y by omega)
  have hycube : 3*y^2 < y^3 := by
    have hk' := Nat.mul_lt_mul_of_pos_right (show 3 < y by omega)
      (show 0 < y^2 by positivity)
    nlinarith only [hk']
  have hsumY : 2*y^2+2*y < y^3 := by
    nlinarith only [hyprod,hycube]
  have hsmall : D*k*g + D^2 + k^2*y*g + k*y*D < k^2*g*y^3 := by
    have hBd := Nat.mul_le_mul_left D hdkg
    have hBy := Nat.mul_le_mul_left (k*y) hdkg
    have hBtwo := Nat.mul_le_mul_left (2*k*g) hdksq
    have hScaledY := Nat.mul_lt_mul_of_pos_left hsumY (show 0 < k^2*g by positivity)
    nlinarith only [hBd,hBy,hBtwo,hScaledY]
  have hzscale := Nat.mul_lt_mul_of_pos_left hscale (show 0 < k*y^2 by positivity)
  have hcross : (D+k*y)*(k*(g+y*z)+D) < (k*y*q)*(k*(g+y*z)+D) := by
    have hqscale := congrArg (fun n => k*y*n) hmatch
    nlinarith only [hzscale,hsmall,hqscale]
  exact Nat.lt_of_mul_lt_mul_right hcross

private theorem quotient_eq_of_interval {D s q : ℕ} (hs : 0 < s)
    (hlo : D+s < s*q) (hhi : s*q < D+2*s) :
    q = D/s+2 := by
  have hlow : s*(D/s) ≤ D := Nat.mul_div_le D s
  have hhigh : D < s*(D/s+1) := by
    nlinarith only [Nat.div_add_mod D s, Nat.mod_lt D hs]
  have hqlo : D/s+2 ≤ q := by
    by_contra! hn
    have h := Nat.mul_le_mul_left s (show q ≤ D/s+1 by omega)
    nlinarith only [h,hlo,hlow]
  have hqhi : q ≤ D/s+2 := by
    by_contra! hn
    have h := Nat.mul_le_mul_left s (show D/s+3 ≤ q by omega)
    nlinarith only [h,hhi,hhigh]
  omega

private theorem cofactor_gap_bound {g y z q k D : ℕ}
    (hg : 0 < g) (hy : 0 < y) (ho : g*y ≤ z) (hq : 5 ≤ q)
    (he : (g*y+z)^2 = q*((g*y+1)*(z+1)))
    (hscale : k*(z+g*y) < g*D) (hlo : D+k*y < k*y*q) :
    let w := k*y*(q-1)-D
    0 < w ∧ (q-3)*w < k*y := by
  let w := k*y*(q-1)-D
  have ha := Nat.mul_add (k*y) (q-1) 1
  rw [show q-1+1=q by omega, mul_one] at ha
  have hw : w+D=k*y*(q-1) := by
    dsimp [w]
    exact Nat.sub_add_cancel (by omega)
  have hwpos : 0 < w := by omega
  have hz : 0 < z := lt_of_lt_of_le (Nat.mul_pos hg hy) ho
  have hden : (g*y)*z < (g*y+1)*(z+1) := by nlinarith
  have hqcomp := Nat.mul_lt_mul_of_pos_left hden (show 0 < q by omega)
  rw [← he] at hqcomp
  have hgyz := Nat.mul_le_mul_left (g*y) ho
  have hg1 : (q-3)*(g*y)*z < z*z := by
    have hsub := congrArg (fun n => n*(g*y)*z) (show q-3+3=q by omega)
    nlinarith only [hsub,hqcomp,hgyz]
  have hg2 := Nat.lt_of_mul_lt_mul_right hg1
  have hscaledq := Nat.mul_lt_mul_of_pos_left hqcomp (show 0 < k*y by
    have : 0 < k := by
      by_contra! h
      have hk0 : k=0 := by omega
      simp [hk0] at hlo
    positivity)
  have hscaledz := Nat.mul_lt_mul_of_pos_left hscale (Nat.mul_pos hy hz)
  have hbetter : (w*z)*(g*y) < (k*g*y^2)*(g*y) := by
    have hWscaled := congrArg (fun n => n*(g*y*z)) hw
    have hAscaled := congrArg (fun n => n*(g*y*z)) ha
    nlinarith only [hscaledq,hscaledz,hWscaled,hAscaled]
  have hWz := Nat.lt_of_mul_lt_mul_right hbetter
  have hWq := Nat.mul_lt_mul_of_pos_left hg2 hwpos
  have hWend : ((q-3)*w)*(g*y) < (k*y)*(g*y) := by
    nlinarith only [hWz,hWq]
  exact ⟨hwpos, Nat.lt_of_mul_lt_mul_right hWend⟩

private theorem quotient_le_cofactor_product {y q k D m : ℕ} (hy : 2 ≤ y)
    (hq : 5 ≤ q) (hm : 2 ≤ m) (hD : y^2-1=D*m)
    (hWpos : 0 < k*y*(q-1)-D) (hgap : (q-3)*(k*y*(q-1)-D)<k*y) :
    q ≤ m*k+2 := by
  let w := k*y*(q-1)-D
  change 0 < w at hWpos
  change (q-3)*w < k*y at hgap
  have hw : w+D=k*y*(q-1) := Nat.sub_add_cancel (by
    dsimp [w] at hWpos
    omega)
  have hD' : D*m+1=y^2 := by
    have hy2 : 1 ≤ y^2 := by nlinarith
    omega
  have hbalance : m*w+y*y=1+y*(m*k*(q-1)) := by
    nlinarith only [congrArg (m*·) hw,hD']
  have hres := congrArg (fun n => n % y) hbalance
  have hres' : (m*w)%y=1 := by
    have hy1 : 1 % y = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [Nat.add_mul_mod_self_left, hy1] using hres
  have hWlarge : y+1 ≤ m*w := by
    by_contra! hn
    rcases lt_or_eq_of_le (show m*w ≤ y by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hres'
      have hmw := Nat.mul_le_mul_left m (show 1 ≤ w by omega)
      omega
    · rw [heq, Nat.mod_self] at hres'
      omega
  have hl := Nat.mul_le_mul_right (q-3) hWlarge
  have hstrict := Nat.mul_lt_mul_of_pos_left hgap (show 0 < m by omega)
  by_contra! hn
  have hqsub : q-3+3=q := by omega
  have hqbound : m*k ≤ q-3 := by omega
  have hmul := Nat.mul_le_mul_right y hqbound
  nlinarith only [hl,hstrict,hmul,Nat.zero_le (q-3)]

private theorem quotient_square_bound {y q k D m : ℕ} (hq : 2 ≤ q)
    (hm : 0 < m) (hD : D*m < y^2) (hupper : k*y*q < D+2*k*y)
    (hcofactor : q ≤ m*k+2) : (q-2)^2 < y := by
  have hsub : q-2+2=q := by omega
  have hs := congrArg (fun n => k*y*n) hsub
  have hu : k*y*(q-2) < D := by nlinarith only [hupper,hs]
  have hm' := Nat.mul_lt_mul_of_pos_right hu hm
  have hsuble : q-2 ≤ m*k := by omega
  have hscaled := Nat.mul_le_mul_right (y*(q-2)) hsuble
  have hh : (q-2)^2*y < y*y := by nlinarith only [hD,hm',hscaled]
  exact Nat.lt_of_mul_lt_mul_right hh

/-- The product plus one is the least common multiple of the two sums. -/
def H1 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    (g+y*z).lcm (g*y+z) = g*y*z+1 →
    z+g*y < g*D → D+y < y*q → y*q < D+2*y → q = D/y+2 → (q-3)*(y*(q-1)-D) < y →
    q ≤ (y^2-1)/D+2 → (q-2)^2 < y → 2*q ≤ y+3 → False

/-- The product plus one is an odd multiple of the least common multiple,
with cofactor at least three. -/
def H2 : Prop :=
  ∀ g y z d q k : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    Odd k → 3 ≤ k → (g+y*z).lcm (g*y+z)*k = g*y*z+1 →
    k*(z+g*y) < g*D → D+k*y < k*y*q → k*y*q < D+2*k*y →
    q = D/(k*y)+2 → (q-3)*(k*y*(q-1)-D) < k*y →
    q ≤ ((y^2-1)/D)*k+2 → (q-2)^2 < y → 3*k*y < D →
    6*q ≤ y+11 → False

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hOne hMany g y z d q hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
    hq hquot hgy hgz hyz hfirst hsecond
  let D := Nat.gcd (g+y*z) (g*y+z)
  change D ∣ y^2-1 → D < y^2-1 → z < g*D → y*q < D+3*y → 2*q ≤ y+5 → False
  intro hDd hDl _ _ _
  have hg2 : 2 ≤ g := hg
  have hy2 : 2 ≤ y := by omega
  have hgy2 : 1 < g*y := by nlinarith
  have hz2 : 1 < z := by omega
  obtain ⟨k,hk⟩ := Nat.lcm_dvd hfirst hsecond
  have hkpos : 0 < k := by
    by_contra! hk0
    have he : k=0 := by omega
    simp [he] at hk
  obtain ⟨r,hr,he,_⟩ := CrystalVieta.odd_crystal_factor (hgo.mul hyo) hzo
    hgy2 hz2 (by omega) hquot
  have hkodd : Odd k := by
    obtain ⟨u,hu⟩ := Nat.dvd_lcm_right (g+y*z) (g*y+z)
    have hcancel : (g*y+z)*r=(g*y+z)*(u*k) := by
      calc
        (g*y+z)*r = g*y*z+1 := he
        _ = ((g+y*z).lcm (g*y+z))*k := hk
        _ = (g*y+z)*(u*k) := by rw [hu, mul_assoc]
    have hrk : r=u*k := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    exact hr.of_dvd_nat ⟨u, by simpa [Nat.mul_comm] using hrk⟩
  have hp : k*((g+y*z)*(g*y+z))=D*(g*y*z+1) := by
    calc
      k*((g+y*z)*(g*y+z))=k*(D*((g+y*z).lcm (g*y+z))) := by
        rw [Nat.gcd_mul_lcm]
      _ = D*((g+y*z).lcm (g*y+z)*k) := by ring
      _ = D*(g*y*z+1) := by rw [← hk]
  have hgY := first_component_bound hg2 ho hfirst
  obtain ⟨hzB,hqB⟩ := scaled_bounds hg2 hy2 ho hgY hDl.le hkpos hp (by omega) hquot
  obtain ⟨m,hm⟩ := hDd
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hqLower := scaled_quotient_lower hg2 (by omega) (by omega) hkpos hgY hDl.le hzB hp he hquot
  have hquotExact := quotient_eq_of_interval (show 0 < k*y by positivity) hqLower (by
    nlinarith only [hqB])
  have hm2 : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all
  have hy2sq : 2*D < y^2 := by
    have hm' := Nat.mul_le_mul_left D hm2
    have hsub : y^2-1 < y^2 := by
      have : 1 ≤ y^2 := by nlinarith
      omega
    nlinarith only [hm',hm,hsub]
  obtain ⟨hWpos,hGap⟩ := cofactor_gap_bound (show 0 < g by omega)
    (show 0 < y by omega) ho hq hquot hzB hqLower
  have hcof : (y^2-1)/D=m := by rw [hm, Nat.mul_div_cancel_left _ hDpos]
  have hQm := quotient_le_cofactor_product hy2 hq hm2 hm hWpos hGap
  have hDmul : D*m < y^2 := by omega
  have hqSquare := quotient_square_bound (by omega) (by omega) hDmul hqB hQm
  rw [← hcof] at hQm
  by_cases hko : k=1
  · subst k
    simp only [mul_one,one_mul] at hk hzB hqB hqLower hquotExact hGap hQm
    have hqB' : 2*q ≤ y+3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left y (show y+4 ≤ 2*q by omega)
      nlinarith only [hh,hy2sq,hqB]
    exact hOne g y z d q hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
      hq hquot hgy hgz hyz hfirst hsecond ⟨m,hm⟩ hDl hk.symm hzB hqLower hqB hquotExact hGap hQm hqSquare hqB'
  · have hThree : 3 ≤ k := by
      obtain ⟨j,hj⟩ := hkodd
      omega
    have hqB' : 6*q ≤ y+11 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left y (show y+12 ≤ 6*q by omega)
      have hmul := Nat.mul_le_mul_left (y*(q-2)) hThree
      have hqsub : q-2+2=q := by omega
      have e3 : 3*y*(q-2)+6*y=3*y*q := by
        calc
          _ = 3*y*(q-2+2) := by ring
          _ = _ := by rw [hqsub]
      have ek : k*y*(q-2)+2*k*y=k*y*q := by
        calc
          _ = k*y*(q-2+2) := by ring
          _ = _ := by rw [hqsub]
      nlinarith only [hh,hmul,hy2sq,hqB,e3,ek]
    have hDlarge : 3*k*y < D := by
      have hh := Nat.mul_le_mul_left (k*y) hq
      nlinarith only [hh,hqB]
    exact hMany g y z d q k hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
      hq hquot hgy hgz hyz hfirst hsecond ⟨m,hm⟩ hDl hkodd hThree hk.symm hzB hqLower hqB hquotExact hGap hQm hqSquare hDlarge hqB'

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1


/-
# Step H1 of the reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1

Write A = g + y z, B = g y + z and D = gcd(A, B). With lcm(A, B) = g y z + 1 we get
A = D r and B = q (r + 1) where g y z + 1 = B r. Put t = y (q - 1) - D, so 1 <= t < y and
y^2 - 1 = D m with m >= 2. Eliminating z and r gives a quadratic C2 g^2 - C1 g + C0 = 0 whose
leading coefficient is y^2 D E + q (t y + 1) with E = q m - y - t. If E > 0 the leading term is
too large, if E < 0 it is negative while C1 g > C0, and if E = 0 then m divides y and y^2 - 1,
so m = 1. All three cases are impossible. The core argument is proved for a general odd
cofactor k (here k = 1).
-/

namespace OMA.Helpers

theorem crystal_lower_g (g y z : ℤ) (hg : 2 ≤ g) (hy : 0 ≤ y) (ho : g*y ≤ z)
    (hdiv : g + y*z ∣ g*y*z+1) : y^2 < g := by
  have h1 : g + y*z ∣ g^2 - 1 := by
    have h2 : g + y*z ∣ g*(g + y*z) - (g*y*z+1) := dvd_sub (dvd_mul_left _ _) hdiv
    have h3 : g*(g + y*z) - (g*y*z+1) = g^2 - 1 := by ring
    rwa [h3] at h2
  have h4 : g + y*z ≤ g^2 - 1 := Int.le_of_dvd (by nlinarith) h1
  have h5 : g*y^2 ≤ y*z := by nlinarith [mul_le_mul_of_nonneg_left ho hy]
  by_contra! h6
  nlinarith [mul_le_mul_of_nonneg_left h6 (by omega : (0:ℤ) ≤ g)]

theorem crystal_basic (y q k t D : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y) (hq : 5 ≤ q)
    (ht1 : 1 ≤ t) (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t) :
    33 ≤ k*y ∧ k*y*(q-2) < D ∧ D < k*q*y ∧ 3*(k*y) < D ∧ q*t < 4*(k*y) := by
  have hky : 33 ≤ k*y := by nlinarith
  have hDlo : k*y*(q-2) < D := by rw [hD]; linarith
  have hDhi : D < k*q*y := by rw [hD]; linarith
  have hq2 : 3*(k*y) ≤ k*y*(q-2) := by nlinarith
  have hqt : q*t < 4*(k*y) := by linarith
  exact ⟨hky, hDlo, hDhi, by linarith, hqt⟩

theorem crystal_C0_pos (y q k t D : ℤ) (hq : 5 ≤ q) (ht1 : 1 ≤ t) (htk : t < k*y)
    (hky : 33 ≤ k*y) (hD3 : 3*(k*y) < D) : (k*y+t)^2 < k*q^2*y*D := by
  have h1 : (k*y+t)^2 < 4*(k*y)^2 := by nlinarith
  have hq2 : 25 ≤ q^2 := by nlinarith
  have h6 : 25*(k*y) ≤ q^2*D := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0:ℤ) ≤ k*y)
  have h8 : k*q^2*y*D = (k*y)*(q^2*D) := by ring
  nlinarith

theorem crystal_neg_case (g y q k t D E C0 C1 C2 : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y)
    (hq : 5 ≤ q) (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t)
    (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t)
    (hC2 : C2 = y^2*D*E + k*q*(t*y+k))
    (hC1 : C1 = q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t))
    (hC0 : C0 = k*q^2*y*D - (k*y+t)^2)
    (hT : C2*g^2 - C1*g + C0 = 0) (hneg : E < 0) : False := by
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hgpos : 0 < g := by nlinarith
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < k := by linarith
  have hDpos : 0 < D := by linarith
  have hyD : 0 < y^2*D := by positivity
  have hE1 : y^2*D*E ≤ y^2*D*(-1) := mul_le_mul_of_nonneg_left (by omega) hyD.le
  have hsmall : k*q*(t*y+k) < y^2*D := by
    have h1 : k*q*(t*y+k) = (q*t)*(k*y) + k^2*q := by ring
    have h2 : (q*t)*(k*y) < 4*(k*y)*(k*y) := by
      have := mul_lt_mul_of_pos_right hqt (by linarith : (0:ℤ) < k*y)
      linarith
    have h3 : k^2*q ≤ k^2*y := mul_le_mul_of_nonneg_left hqy (by positivity)
    have h4 : k^2*y ≤ (k*y)*(k*y) := by nlinarith
    have h5 : 5*((k*y)*(k*y)) ≤ y^2*(3*(k*y)) := by nlinarith
    have h6 : y^2*(3*(k*y)) < y^2*D := mul_lt_mul_of_pos_left hD3 (by positivity)
    linarith
  have hC2neg : C2 < 0 := by rw [hC2]; linarith
  have hg2 : 0 < g^2 := pow_pos hgpos 2
  have hC1g : C1*g < C0 := by linarith [mul_neg_of_neg_of_pos hC2neg hg2]
  have hsq : 0 < (k*y+t)^2 := pow_pos (by linarith) 2
  have hC0hi : C0 < k*q^2*y*D := by rw [hC0]; linarith
  have hC0hi2 : k*q^2*y*D ≤ k*q^2*y*(k*q*y) :=
    mul_le_mul_of_nonneg_left hDhi.le (by positivity)
  have hinner : k^2*y^3 ≤
      k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t := by
    have h1 : (q-1)*t < 3*(k*y) := by linarith
    have h2 : (q-1)*k*t*y^2 ≤ 3*k^2*y^3 := by
      have := mul_le_mul_of_nonneg_left h1.le (by positivity : (0:ℤ) ≤ k*y^2)
      have e1 : k*y^2*((q-1)*t) = (q-1)*k*t*y^2 := by ring
      have e2 : k*y^2*(3*(k*y)) = 3*k^2*y^3 := by ring
      linarith
    have h3 : (2*q-1)*k^2*y ≤ 2*k^2*y^2 := by
      have h31 : (2*q-1) ≤ 2*y := by linarith
      have := mul_le_mul_of_nonneg_right h31 (by positivity : (0:ℤ) ≤ k^2*y)
      have e1 : 2*y*(k^2*y) = 2*k^2*y^2 := by ring
      linarith
    have h4 : 0 ≤ t^2*y := by positivity
    have h5 : 0 ≤ k*t := by positivity
    have h6 : 3*k^2*y^3 + 2*k^2*y^2 + k^2*y^3 ≤ k^2*q*y^3 := by
      have h61 : 0 ≤ k^2*y^2 := by positivity
      have h62 : k^2*y^2*2 ≤ k^2*y^2*y := mul_le_mul_of_nonneg_left (by linarith) h61
      have h63 : 5*(k^2*y^2*y) ≤ q*(k^2*y^2*y) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      have e1 : k^2*y^2*y = k^2*y^3 := by ring
      have e2 : q*(k^2*y^2*y) = k^2*q*y^3 := by ring
      linarith
    linarith
  have hC1lo : q*(k^2*y^3) ≤ C1 := by
    rw [hC1]; exact mul_le_mul_of_nonneg_left hinner (by linarith)
  have hC1g2 : q*(k^2*y^3)*g ≤ C1*g := mul_le_mul_of_nonneg_right hC1lo hgpos.le
  have hfin : k*q^2*y*(k*q*y) ≤ q*(k^2*y^3)*g := by
    have h1 : q^2 ≤ y*g := by nlinarith
    have h2 : 0 ≤ q*k^2*y^2 := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    have e1 : q*k^2*y^2*q^2 = k*q^2*y*(k*q*y) := by ring
    have e2 : q*k^2*y^2*(y*g) = q*(k^2*y^3)*g := by ring
    linarith
  linarith

theorem crystal_pos_case (g y q k t D E C0 C1 C2 : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y)
    (hq : 5 ≤ q) (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t)
    (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t)
    (hC2 : C2 = y^2*D*E + k*q*(t*y+k))
    (hC1 : C1 = q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t))
    (hC0 : C0 = k*q^2*y*D - (k*y+t)^2)
    (hT : C2*g^2 - C1*g + C0 = 0) (hpos : 0 < E) : False := by
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hgpos : 0 < g := by nlinarith
  have hy0 : 0 < y := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hDpos : 0 < D := by linarith
  have hyD : 0 < y^2*D := by positivity
  have hC0pos : 0 < C0 := by
    have := crystal_C0_pos y q k t D hq ht1 htk hky hD3
    rw [hC0]; linarith
  have hC2lo : y^2*D ≤ C2 := by
    rw [hC2]
    have h1 : y^2*D*1 ≤ y^2*D*E := mul_le_mul_of_nonneg_left (by omega) hyD.le
    have h2 : 0 ≤ k*q*(t*y+k) := by
      have : 0 ≤ t*y+k := by positivity
      have : 0 ≤ q := by linarith
      positivity
    linarith
  have hinner : k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t ≤
      (q+2)*k^2*y^3 := by
    have h1 : t^2 ≤ (k*y)^2 := by nlinarith
    have h2 : t^2*y ≤ (k*y)^2*y := mul_le_mul_of_nonneg_right h1 hy0.le
    have h3 : k*t ≤ k*(k*y) := mul_le_mul_of_nonneg_left htk.le hk0
    have h3' : k*(k*y) ≤ k^2*y^3 := by
      have : k^2*y*1 ≤ k^2*y*(y^2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have e1 : k*(k*y) = k^2*y*1 := by ring
      have e2 : k^2*y*(y^2) = k^2*y^3 := by ring
      linarith
    have h4 : 0 ≤ (q-1)*k*t*y^2 := by
      have : 0 ≤ q-1 := by linarith
      positivity
    have h5 : 0 ≤ (2*q-1)*k^2*y := by
      have : 0 ≤ 2*q-1 := by linarith
      positivity
    have e1 : (k*y)^2*y = k^2*y^3 := by ring
    have e2 : (q+2)*k^2*y^3 = k^2*q*y^3 + 2*(k^2*y^3) := by ring
    linarith
  have hC1hi : C1 ≤ q*((q+2)*k^2*y^3) := by
    rw [hC1]; exact mul_le_mul_of_nonneg_left hinner (by linarith)
  have hC2g : C2*g < C1 := by
    have h1 : 0 < g*(C1 - C2*g) := by
      have e : g*(C1 - C2*g) = C0 := by linear_combination -hT
      linarith
    have h2 := pos_of_mul_pos_right h1 hgpos.le
    linarith
  have hyDg : y^2*D*g ≤ C2*g := mul_le_mul_of_nonneg_right hC2lo hgpos.le
  have h5 : (q+7)*k < g := by nlinarith
  have h6 : q*(q+2) ≤ (q-2)*(q+7) := by nlinarith
  have h7 : q*(q+2)*k < (q-2)*g := by
    have h8 := mul_le_mul_of_nonneg_right h6 hk0
    have h9 := mul_lt_mul_of_pos_left h5 (by linarith : (0:ℤ) < q-2)
    have e1 : (q-2)*(q+7)*k = (q-2)*((q+7)*k) := by ring
    linarith
  have hA1 : 0 < y^2*g*(D - k*y*(q-2)) := by
    have : 0 < D - k*y*(q-2) := by linarith
    positivity
  have hA2 : 0 < k*y^3*((q-2)*g - q*(q+2)*k) := by
    have : 0 < (q-2)*g - q*(q+2)*k := by linarith
    have : 0 < k := by linarith
    positivity
  have e1 : y^2*g*(D - k*y*(q-2)) + k*y^3*((q-2)*g - q*(q+2)*k)
      = y^2*D*g - q*((q+2)*k^2*y^3) := by ring
  linarith

theorem crystal_core (g y z q k t m r : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y) (hq : 5 ≤ q)
    (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t) (htk : t < k*y)
    (htq : (q-3)*t < k*y) (hm2 : 2 ≤ m)
    (hm : y^2 - 1 = (k*y*(q-1)-t)*m)
    (hkA : k*(g+y*z) = (k*y*(q-1)-t)*r)
    (hB : g*y + z = q*(r+1))
    (hG2 : k*(g+y*z)*(g*y+z) = (k*y*(q-1)-t)*(g*y*z+1)) : False := by
  have hG1 : z*(k*y+t) = g*((k*y*(q-1)-t)*y - q*k) - q*(k*y*(q-1)-t) := by
    linear_combination q*hkA - (k*y*(q-1)-t)*hB
  have hPk : k^2*y^2 - k*(q-2)*t*y + t^2 - k^2*q =
      (k*y*(q-1)-t)*(k^2*q*m - k*y - t) := by
    linear_combination k^2*q*hm
  obtain ⟨D, hD⟩ : ∃ D, D = k*y*(q-1)-t := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k^2*q*m - k*y - t := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = y^2*D*E + k*q*(t*y+k) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 =
      q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t) := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = k*q^2*y*D - (k*y+t)^2 := ⟨_, rfl⟩
  have hDT : D*(C2*g^2 - C1*g + C0) = 0 := by
    rw [hC2, hC1, hC0, hE, hD]
    linear_combination (k*y+t)^2*hG2
      - (k*y*(z*(k*y+t) + (g*((k*y*(q-1)-t)*y - q*k) - q*(k*y*(q-1)-t)))
          + g*(k*y^2+k-(k*y*(q-1)-t)*y)*(k*y+t))*hG1
      - (k*y*(q-1)-t)*y^2*g^2*hPk
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hT : C2*g^2 - C1*g + C0 = 0 := by
    rcases mul_eq_zero.mp hDT with h | h
    · linarith
    · exact h
  rcases lt_trichotomy E 0 with hneg | hzero | hpos
  · exact crystal_neg_case g y q k t D E C0 C1 C2 hk hy hq hg h3k hqy ht1 htk htq hD
      hC2 hC1 hC0 hT hneg
  · have hI1 : k*g*D*m = k*y*q*(r+1) - D*r := by
      rw [hD]; linear_combination (-k*g)*hm + k*y*hB - hkA
    have hgoal0 : k*q*(k*g*(y-k*m)*m - y - k*m*r) = 0 := by
      rw [hE] at hzero
      rw [hD] at hI1
      linear_combination hI1 - (g*k*m + r)*hzero
    have hkq : k*q ≠ 0 := by positivity
    have h0 : k*g*(y-k*m)*m - y - k*m*r = 0 := by
      rcases mul_eq_zero.mp hgoal0 with h | h
      · exact absurd h hkq
      · exact h
    have hmy : m ∣ y := ⟨k*g*(y-k*m) - k*r, by linear_combination -h0⟩
    have hmy2 : m ∣ y^2 - 1 := ⟨D, by rw [hm, hD]; ring⟩
    have hm1 : m ∣ 1 := by
      have h1 : m ∣ y*y := Dvd.dvd.mul_left hmy y
      have h2 := dvd_sub h1 hmy2
      have h3 : y*y - (y^2-1) = 1 := by ring
      rwa [h3] at h2
    have := Int.le_of_dvd one_pos hm1
    omega
  · exact crystal_pos_case g y q k t D E C0 C1 C2 hk hy hq hg h3k hqy ht1 htk htq hD
      hC2 hC1 hC0 hT hpos

end OMA.Helpers

open OMA.Helpers in
theorem OMA.closed_composition_h1 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro g y z d q hg hy _ _ _ ho _ _ _ _ _ _ hq hquot _ _ _ hfirst hsecond
  intro D hDd hDl hlcm _ hlo hhi _ hgap _ _ hqy
  have hgcd : D * (g*y*z+1) = (g+y*z)*(g*y+z) := by
    rw [← hlcm]; exact Nat.gcd_mul_lcm _ _
  obtain ⟨r, hr⟩ := hsecond
  have hBpos : 0 < g*y+z := by positivity
  have hA : g + y*z = D*r := by
    apply Nat.eq_of_mul_eq_mul_right hBpos
    rw [← hgcd, hr]; ring
  have hBq : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    have h1 : (g*y+1)*(z+1) = (g*y*z+1) + (g*y+z) := by ring
    calc (g*y+z)*(g*y+z) = (g*y+z)^2 := by ring
      _ = q*((g*y+1)*(z+1)) := hquot
      _ = (g*y+z)*(q*(r+1)) := by rw [h1, hr]; ring
  obtain ⟨m, hm⟩ := hDd
  have hy2 : 1089 ≤ y^2 := by nlinarith
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm; omega
    · exact h
  have hq1 : 1 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have hyq : y*(q-1) + y = y*q := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hle : D ≤ y*(q-1) := by omega
  have hgapZ : ((q:ℤ)-3)*((y:ℤ)*((q:ℤ)-1) - D) < y := by
    have h := (Nat.cast_lt (α := ℤ)).mpr hgap
    push_cast [Nat.cast_sub hle, Nat.cast_sub hq1, Nat.cast_sub hq3] at h
    exact h
  have hmZ : (y:ℤ)^2 - 1 = (D:ℤ)*m := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ y^2)] at h
    exact h
  have hAZ : (g:ℤ) + y*z = (D:ℤ)*r := by exact_mod_cast hA
  have hBZ : (g:ℤ)*y + z = (q:ℤ)*(r+1) := by exact_mod_cast hBq
  have hgcdZ : (D:ℤ)*(g*y*z+1) = ((g:ℤ)+y*z)*(g*y+z) := by exact_mod_cast hgcd
  have hloZ : (D:ℤ) + y < y*q := by exact_mod_cast hlo
  have hhiZ : (y:ℤ)*q < D + 2*y := by exact_mod_cast hhi
  have hfirstZ : (g:ℤ) + y*z ∣ g*y*z+1 := by exact_mod_cast hfirst
  have hgy : (y:ℤ)^2 < g :=
    crystal_lower_g g y z (by exact_mod_cast hg) (by positivity) (by exact_mod_cast ho) hfirstZ
  exact crystal_core g y z q 1 ((y:ℤ)*((q:ℤ)-1) - D) m r le_rfl (by exact_mod_cast hy)
    (by exact_mod_cast hq) hgy (by push_cast; omega) (by push_cast; omega)
    (by linarith) (by linarith) (by linarith) (by exact_mod_cast hm2)
    (by linear_combination hmZ) (by linear_combination hAZ) hBZ
    (by linear_combination -hgcdZ)


/-
# Step H2 of the reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1

Write A = g + y z, B = g y + z and D = gcd(A, B). With lcm(A, B) k = g y z + 1 we get
k A = D r and B = q (r + 1) where g y z + 1 = B r. Put t = k y (q - 1) - D, so 1 <= t < k y and
y^2 - 1 = D m with m >= 2. Eliminating z and r gives a quadratic C2 g^2 - C1 g + C0 = 0 whose
leading coefficient is y^2 D E + k q (t y + k) with E = k^2 q m - k y - t. If E > 0 the leading
term is too large, if E < 0 it is negative while C1 g > C0, and if E = 0 then m divides y and
y^2 - 1, so m = 1. All three cases are impossible.
-/


open OMA.Helpers in
theorem OMA.closed_composition_h2 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro g y z d q k hg hy _ _ _ ho _ _ _ _ _ _ hq hquot _ _ _ hfirst hsecond
  intro D hDd hDl _ hk3 hlcm _ hlo hhi _ hgap _ _ hDlarge hqy
  have hgcd : D * (g*y*z+1) = k*((g+y*z)*(g*y+z)) := by
    rw [← hlcm, ← mul_assoc, Nat.gcd_mul_lcm]; ring
  obtain ⟨r, hr⟩ := hsecond
  have hBpos : 0 < g*y+z := by positivity
  have hA : k*(g + y*z) = D*r := by
    apply Nat.eq_of_mul_eq_mul_right hBpos
    calc k*(g + y*z)*(g*y+z) = k*((g+y*z)*(g*y+z)) := by ring
      _ = D*(g*y*z+1) := hgcd.symm
      _ = D*r*(g*y+z) := by rw [hr]; ring
  have hBq : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    have h1 : (g*y+1)*(z+1) = (g*y*z+1) + (g*y+z) := by ring
    calc (g*y+z)*(g*y+z) = (g*y+z)^2 := by ring
      _ = q*((g*y+1)*(z+1)) := hquot
      _ = (g*y+z)*(q*(r+1)) := by rw [h1, hr]; ring
  obtain ⟨m, hm⟩ := hDd
  have hy2 : 1089 ≤ y^2 := by nlinarith
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm; omega
    · exact h
  have hq1 : 1 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have h3k : 3*k < y := by
    have h1 : 3*k*y < y*y := by
      have : y^2 = y*y := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hyq : k*y*(q-1) + k*y = k*y*q := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hle : D ≤ k*y*(q-1) := by omega
  have hgapZ : ((q:ℤ)-3)*((k:ℤ)*y*((q:ℤ)-1) - D) < k*y := by
    have h := (Nat.cast_lt (α := ℤ)).mpr hgap
    push_cast [Nat.cast_sub hle, Nat.cast_sub hq1, Nat.cast_sub hq3] at h
    exact h
  have hmZ : (y:ℤ)^2 - 1 = (D:ℤ)*m := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ y^2)] at h
    exact h
  have hAZ : (k:ℤ)*(g + y*z) = (D:ℤ)*r := by exact_mod_cast hA
  have hBZ : (g:ℤ)*y + z = (q:ℤ)*(r+1) := by exact_mod_cast hBq
  have hgcdZ : (D:ℤ)*(g*y*z+1) = (k:ℤ)*(((g:ℤ)+y*z)*(g*y+z)) := by exact_mod_cast hgcd
  have hloZ : (D:ℤ) + k*y < k*y*q := by exact_mod_cast hlo
  have hhiZ : (k:ℤ)*y*q < D + 2*k*y := by exact_mod_cast hhi
  have hfirstZ : (g:ℤ) + y*z ∣ g*y*z+1 := by exact_mod_cast hfirst
  have hgy : (y:ℤ)^2 < g :=
    crystal_lower_g g y z (by exact_mod_cast hg) (by positivity) (by exact_mod_cast ho) hfirstZ
  exact crystal_core g y z q k ((k:ℤ)*y*((q:ℤ)-1) - D) m r (by exact_mod_cast (by omega : 1 ≤ k))
    (by exact_mod_cast hy) (by exact_mod_cast hq) hgy (by exact_mod_cast h3k)
    (by exact_mod_cast (by omega : q ≤ y))
    (by linarith) (by linarith) (by linarith) (by exact_mod_cast hm2)
    (by linear_combination hmZ) (by linear_combination hAZ) hBZ
    (by linear_combination -hgcdZ)


theorem h2_proved : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.main OMA.closed_composition_h1 OMA.closed_composition_h2

theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.main h1_proved h2_proved
