import OMAStatements.S_oeis_a066023

/-!
Recover every candidate from the primitive direction
(n^5-m,n^2*m+1)=D*(A,L). The divisor S=A*n^2+L of A^7+L^7
gives a finite enumeration for every fixed direction. Its complementary
linear remainder enforces the size gap in the first branch. The least-element
argument uses the merged R1 arithmetic.
-/
namespace OMA.R_oeis_a066023_R4
open OMA.S_oeis_a066023

private lemma cube_mem {n : ℕ} (hn : 1 < n) :
    ∃ k : ℕ, 1 < k ∧ (n^3)^7+1 = k*(n^7+1) := by
  have h : 1 < n^7 := one_lt_pow₀ hn (by decide)
  refine ⟨n^7*(n^7-1)+1, by have := Nat.mul_pos (by omega : 0 < n^7)
                                 (by omega : 0 < n^7-1); omega, ?_⟩
  zify [show 1 ≤ n^7 by omega]
  ring

private lemma between {n m k : ℕ} (hk : 1 < k) (h : m^7+1 = k*(n^7+1)) : n < m := by
  by_contra! hm
  have h1 := Nat.pow_le_pow_left hm 7
  have h2 := Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
  omega

private lemma cube_of_no_interior {n : ℕ} (hn : 1 < n)
    (h : ∀ m : ℕ, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1) : a n = n^3 := by
  change sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3
  have hc := cube_mem hn
  apply le_antisymm (Nat.sInf_le (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) hc)
  refine le_csInf (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) ⟨n^3,hc⟩ ?_
  intro m hm
  obtain ⟨k,hk,he⟩ := hm
  have hl := between hk he
  by_contra! hu
  have hv : n^7+1 ∣ m^7+1 := ⟨k, by simpa [mul_comm] using he⟩
  exact h m hl hu hv

/-- Modulo the complementary divisor, the inverse cube of the reduced slope
recovers n, since n^7=-1 and A*n^2=-L. -/
theorem complementary_linear {n A L : ℤ}
    (h : A*n^2+L ∣ n^7+1) : A*n^2+L ∣ n*L^3-A^3 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨n*(L^2-L*(A*n^2)+(A*n^2)^2)-A^3*w,?_⟩
  linear_combination -A^3*hw

/-- The exceptional zero of the linear congruence yields m=A⁸−A and n=A³.
Reducing m's seventh power modulo A⁷+1 leaves 129. -/
theorem cube_slope_impossible {A m : ℕ} (hA : 2≤A)
    (heq : (m:ℤ)*((A:ℤ)^7+1) = (A:ℤ)^15-A)
    (hroot : (A^3)^7+1 ∣ m^7+1) : False := by
  have hm : (m:ℤ)=(A:ℤ)^8-A := by
    apply mul_right_cancel₀ (by positivity : (A:ℤ)^7+1 ≠ 0)
    linear_combination heq
  have hpart : (A:ℤ)^7+1 ∣ ((A:ℤ)^3)^7+1 := by
    refine ⟨(A:ℤ)^14-A^7+1,?_⟩
    ring
  have hr : ((A:ℤ)^3)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hroot
  have hbase : -(2*(A:ℤ)) ≡ (m:ℤ) [ZMOD ((A:ℤ)^7+1)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(A:ℤ),?_⟩
    linear_combination hm
  have htr : (-(2*(A:ℤ)))^7+1 ≡ (m:ℤ)^7+1 [ZMOD ((A:ℤ)^7+1)] :=
    (hbase.pow 7).add (Int.ModEq.refl _)
  have hv := Int.modEq_zero_iff_dvd.mp (htr.trans (Int.modEq_zero_iff_dvd.mpr (hpart.trans hr)))
  obtain ⟨t,ht⟩ := hv
  have h129 : (A:ℤ)^7+1 ∣ 129 := ⟨t+128,by linear_combination ht⟩
  have hb := Int.le_of_dvd (by decide : (0:ℤ)<129) h129
  have htwo : A=2 := by
    by_contra! h
    have h3 : (3:ℤ) ≤ A := by exact_mod_cast (show 3≤A by omega)
    have hpow := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) h3 7
    norm_num at hpow
    omega
  subst A
  norm_num at hm
  have hh : m=254 := by exact_mod_cast hm
  subst m
  norm_num at hroot

/-- The large-label projective chart cannot give the zero linear remainder
on any actual intermediate root. The rational coordinate m is supplied by
the exact identity m*(A*n²+L)=L*n⁵−A. -/
theorem primitive_height {n m A L : ℕ} (hn : 2≤n) (hA : 0<A)
    (hL : 0<L) (hprim : A.Coprime L) (hsmall : A<n)
    (hs : (A:ℤ)*n^2+L ∣ (n:ℤ)^7+1)
    (hm : (m:ℤ)*((A:ℤ)*n^2+L) = (L:ℤ)*n^5-A)
    (hr : n^7+1 ∣ m^7+1) : (n:ℤ)*A < (L:ℤ)^3 := by
  have hd := complementary_linear hs
  have hnz : (0:ℤ)<n := by positivity
  have hAz : (0:ℤ)<A := by positivity
  have hLz : (0:ℤ)<L := by positivity
  have hAn : (A:ℤ)<n := by exact_mod_cast hsmall
  let S := (A:ℤ)*n^2+L
  let W := (n:ℤ)*L^3-A^3
  have hSW : S ∣ W := hd
  have hS : 0<S := by dsimp [S]; positivity
  have hA3 : (A:ℤ)^3 < S := by
    have hn2 := pow_le_pow_left₀ hAz.le hAn.le 2
    dsimp [S]
    nlinarith only [mul_le_mul_of_nonneg_left hn2 hAz.le,hLz]
  have hW : 0≤W := by
    by_contra! hneg
    have := Int.le_of_dvd (neg_pos.mpr hneg) (dvd_neg.mpr hSW)
    dsimp [W,S] at *
    nlinarith only [this,hA3,mul_nonneg hnz.le (pow_nonneg hLz.le 3)]
  have hWne : W≠0 := by
    intro hzero
    have he : (n:ℤ)*L^3=(A:ℤ)^3 := by dsimp [W] at hzero; omega
    have hen : n*L^3=A^3 := by exact_mod_cast he
    have hla : L ∣ A := (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp
      (show L^3 ∣ A^3 from ⟨n,by rw [←hen,Nat.mul_comm]⟩)
    have hone : L=1 := Nat.eq_one_of_dvd_coprimes hprim hla dvd_rfl
    subst L
    simp only [one_pow,mul_one] at hen
    subst n
    have h2 : 2≤A := by
      by_contra! h
      interval_cases A
      norm_num at hn
    have hh : (m:ℤ)*((A:ℤ)^7+1) = (A:ℤ)^15-A := by
      push_cast at hm
      linear_combination hm
    exact cube_slope_impossible h2 hh hr
  have hle := Int.le_of_dvd (lt_of_le_of_ne hW (Ne.symm hWne)) hSW
  dsimp [S,W] at hle
  by_contra! h
  nlinarith only [hle,mul_le_mul_of_nonneg_left h hnz.le,
    pow_pos hAz 3,hLz]


/-- Enumerate the divisors of A^7+L^7 giving a root with A below n.
The linear remainder forces n*A<L³, and n is strictly below A². -/
def H1 : Prop :=
  ∀ n A L D : ℕ, 1<n → 0<A → 0<L → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    let S := A*n^2+L
    n^7+1=D*S → S ∣ A^7+L^7 → D^2<n^9 →
    ∀ k : ℕ, k*S+A=L*n^5 → n < k → k < n^3 → ¬ (n^7+1 ∣ k^7+1)

/-- Larger primitive directions leave a complementary divisor below n⁴.
The residue k, when integral, is uniquely reconstructed by a linear equation. -/
def H2 : Prop :=
  ∀ n A L D : ℕ, 1<n → 0<A → 0<L → A.Coprime L → n≤A →
    let S := A*n^2+L
    n^7+1=D*S → S ∣ A^7+L^7 → D<n^4 →
    ∀ k : ℕ, k*S+A=L*n^5 → n < k → k < n^3 → ¬ (n^7+1 ∣ k^7+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066023.main := by
  intro small large n hn
  apply cube_of_no_interior hn
  intro m hm ht hr
  let x := n^5-m
  let y := n^2*m+1
  have hn0 : 0<n := by omega
  have hn35 : n^3≤n^5 := Nat.pow_le_pow_right hn0 (by decide)
  have hxm : x+m=n^5 := Nat.sub_add_cancel (ht.le.trans hn35)
  have hx : 0<x := by dsimp [x]; omega
  have hy : 0<y := by dsimp [y]; positivity
  have hN : n^7+1=n^2*x+y := by
    dsimp [y]
    nlinarith only [Nat.mul_le_mul_left (n^2) hxm.le,Nat.mul_le_mul_left (n^2) hxm.ge]
  let D := Nat.gcd x y
  have hD : 0<D := Nat.gcd_pos_of_pos_left _ hx
  let A := x/D
  let L := y/D
  have hA : D*A=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hL : D*L=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hAp : 0<A := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) hD
  have hLp : 0<L := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right ..)) hD
  have hcop : A.Coprime L := Nat.coprime_div_gcd_div_gcd hD
  have hzn : (2:ℤ)≤n := by exact_mod_cast hn
  have hzD : (0:ℤ)<D := by exact_mod_cast hD
  have hzA : (0:ℤ)<A := by exact_mod_cast hAp
  have hzN : (0:ℤ)<n := by exact_mod_cast hn0
  have hxe : (D:ℤ)*A + m=(n:ℤ)^5 := by exact_mod_cast (hA ▸ hxm)
  have hye : (D:ℤ)*L=(n:ℤ)^2*m+1 := by exact_mod_cast hL
  have hsep : (A:ℤ)*(n:ℤ)^2+L ∣ (n:ℤ)^7+1 :=
    ⟨D,by linear_combination -(n:ℤ)^2*hxe-hye⟩
  have hcoord : (m:ℤ)*((A:ℤ)*(n:ℤ)^2+L)=(L:ℤ)*(n:ℤ)^5-A := by
    linear_combination L*hxe-A*hye
  have ht' : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast ht
  have hm0 : (0:ℤ) < m := by exact_mod_cast (hn0.trans hm)
  have htr : (D:ℤ)*A<(n:ℤ)^5 := by linarith only [hxe,hm0]
  have hlarge : (n:ℤ)<(A:ℤ)^2 := by
    by_cases hAn : n≤A
    · have hz : (n:ℤ)≤A := by exact_mod_cast hAn
      nlinarith only [hz,hzn,mul_nonneg (show 0≤(A:ℤ)-2 by omega) hzA.le]
    have hAn' : A<n := by omega
    have hheight := primitive_height hn hAp hLp hcop hAn' hsep hcoord hr
    have hLA : L≤A := by
      by_contra! hlt
      have hdiff : (A:ℤ)+1≤L := by exact_mod_cast hlt
      have hA' : (A:ℤ)≤n := by exact_mod_cast hAn'.le
      have hDlo := mul_le_mul_of_nonneg_left hA' hzD.le
      have hDhi := mul_le_mul_of_nonneg_left hdiff hzD.le
      have hN3 : (n:ℤ)^3≤(n:ℤ)^4 := pow_le_pow_right₀ (by omega) (by decide)
      have hN5 : (n:ℤ)^3+(n:ℤ)^4≤(n:ℤ)^5 := by
        nlinarith only [hN3,mul_nonneg (show (0:ℤ)≤n-2 by omega) (pow_nonneg hzN.le 4)]
      have hM : (m:ℤ)+1≤(n:ℤ)^3 := by omega
      have hDL : (D:ℤ)<(n:ℤ)^3 := by
        nlinarith only [hDhi,hxe,hye,mul_le_mul_of_nonneg_left hM (sq_nonneg (n:ℤ)),ht',
          show (1:ℤ)≤(n:ℤ)^2 by nlinarith only [hzn,sq_nonneg ((n:ℤ)-1)]]
      nlinarith only [hDlo,hxe,ht',hN5,mul_lt_mul_of_pos_right hDL hzN]
    have hLA' : (L:ℤ)≤A := by exact_mod_cast hLA
    have hbound := hheight.trans_le (pow_le_pow_left₀ (by positivity) hLA' 3)
    by_contra! h
    nlinarith only [hbound,mul_le_mul_of_nonneg_right h hzA.le]
  have h2 := pow_lt_pow_left₀ htr (mul_nonneg hzD.le hzA.le) (by decide : 2≠0)
  have h3 := mul_lt_mul_of_pos_left hlarge (sq_pos_of_pos hzD)
  have hfinal : (D:ℤ)^2<(n:ℤ)^9 := by
    by_contra! h
    nlinarith only [h2,h3,mul_le_mul_of_nonneg_right h hzN.le]

  let S := A*n^2+L
  have hNs : n^7+1=D*S := by
    change n^7+1=D*(A*n^2+L)
    rw [hN,← hA,← hL]
    ring
  have hcoord' : m*S+A=L*n^5 := by
    change m*(A*n^2+L)+A=L*n^5
    exact_mod_cast (show (m:ℤ)*((A:ℤ)*(n:ℤ)^2+L)+A=(L:ℤ)*(n:ℤ)^5 by linarith only [hcoord])
  have hnorm : S ∣ A^7+L^7 := by
    have hpoly := (show Odd 7 by decide).add_dvd_pow_add_pow ((A:ℤ)*(n:ℤ)^2) (L:ℤ)
    obtain ⟨z,hz⟩ := hpoly
    obtain ⟨t,htt⟩ := hsep
    have hv : ((A:ℤ)*(n:ℤ)^2+L) ∣ (A:ℤ)^7+(L:ℤ)^7 := by
      refine ⟨z-(A:ℤ)^7*((n:ℤ)^7-1)*t,?_⟩
      linear_combination hz-(A:ℤ)^7*((n:ℤ)^7-1)*htt
    exact_mod_cast hv
  have hnn : n<A^2 := by exact_mod_cast hlarge
  have hD9 : D^2<n^9 := by exact_mod_cast hfinal
  by_cases hcase : A<n
  · have hH := primitive_height hn hAp hLp hcop hcase hsep hcoord hr
    have hHH : n*A<L^3 := by exact_mod_cast hH
    exact small n A L D hn hAp hLp hcop hcase hnn hHH hNs hnorm hD9 m hcoord' hm ht hr
  · have hanti : n≤A := by omega
    have hanti' : (n:ℤ)≤A := by exact_mod_cast hanti
    have h4 : (D:ℤ)<(n:ℤ)^4 := by
      by_contra! h
      nlinarith only [htr,mul_le_mul_of_nonneg_left hanti' hzD.le,
        mul_le_mul_of_nonneg_right h hzN.le]
    exact large n A L D hn hAp hLp hcop hanti hNs hnorm (by exact_mod_cast h4) m hcoord' hm ht hr

end OMA.R_oeis_a066023_R4
