import OMAStatements.S_oeis_a357959

/-! Prime-index cases of Peter Bala’s 2022 Apéry supercongruences C6(a) and C6(b). -/


namespace OMA.S_oeis_a357959

open Finset
abbrev R (p : ℕ) := ZMod (p^5)

noncomputable def x (p i : ℕ) : R p := (p : R p) * ((i+1 : ℕ) : R p)⁻¹
noncomputable def S (p a k : ℕ) : R p := ∑ i ∈ range k, x p i ^ a
noncomputable def H (p a b k : ℕ) : R p := ∑ i ∈ range k, S p a i * x p i ^ b
noncomputable def T (p k : ℕ) : R p := ∏ i ∈ range k, (1 - x p i)
noncomputable def U (p k : ℕ) : R p := ∏ i ∈ range k, (1 - x p i ^ 2)
noncomputable def plusProd (p k : ℕ) : R p := ∏ i ∈ range k, (1 + x p i)
noncomputable def V (p k : ℕ) : R p := ∑ i ∈ range k, x p i ^ 2 * T p (i+1)

end OMA.S_oeis_a357959


namespace OMA.S_oeis_a357959
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem apery_unit {i : ℕ} (hi : i+1<p) : IsUnit ((i+1 : ℕ) : R p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by decide : 0<5)).2
    (fun h => (Nat.le_of_dvd (by omega) h).not_gt hi)

theorem minus_choose {k : ℕ} (hk : k<p) :
    T p k = (-1 : R p)^k * ((p-1).choose k : ℕ) := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    have hu := apery_unit hk
    have hu' := ZMod.mul_inv_of_unit _ hu
    have h := congrArg (Nat.castRingHom (R p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [map_mul, Nat.coe_castRingHom] at h
    rw [Nat.cast_sub (by omega : k ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
    rw [show T p (k+1)=T p k*(1-x p k) by simp [T,prod_range_succ]]
    rw [ih (by omega), pow_succ (-1:R p) k, x]
    push_cast at hu' h ⊢
    linear_combination ((-1:R p)^k)*((k:R p)+1)⁻¹*h -
      (-1:R p)^k*(((p-1).choose k : ℕ)+((p-1).choose (k+1):ℕ) : R p)*hu'

theorem plus_choose {k : ℕ} (hk : k<p) :
    plusProd p k = ((p+k).choose k : ℕ) := by
  induction k with
  | zero => simp [plusProd]
  | succ k ih =>
    have hu' := ZMod.mul_inv_of_unit _ (apery_unit hk)
    have h := congrArg (Nat.castRingHom (R p)) (Nat.add_one_mul_choose_eq (p+k) k)
    simp only [map_mul, Nat.coe_castRingHom] at h
    rw [show plusProd p (k+1)=plusProd p k*(1+x p k) by simp [plusProd,prod_range_succ]]
    rw [ih (by omega),x]
    rw [Nat.add_assoc] at h
    push_cast at hu' h ⊢
    linear_combination ((k:R p)+1)⁻¹*h + (((p+(k+1)).choose (k+1):ℕ):R p)*hu' -
      (((p+k).choose k:ℕ):R p)*hu'

theorem minus_full (hp : 3 ≤ p) : T p (p-1) = 1 := by
  rw [minus_choose (by omega), Nat.choose_self,Nat.cast_one,mul_one]
  obtain ⟨a,ha⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  exact (show Even (p-1) from ⟨a,by omega⟩).neg_one_pow

theorem central_choose (hp : 3 ≤ p) : (((p+p).choose p : ℕ) : R p) = 2 * plusProd p (p-1) := by
  rw [plus_choose (by omega)]
  have h := Nat.add_one_mul_choose_eq (p+(p-1)) (p-1)
  rw [show p-1+1=p by omega, show p+(p-1)+1=p+p by omega] at h
  have he : (p+p).choose p = 2*(p+(p-1)).choose (p-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<p by omega)
    rw [← h];ring
  rw [he,Nat.cast_mul,Nat.cast_ofNat]

omit [Fact p.Prime] in
theorem joint_product (k : ℕ) : T p k * plusProd p k = U p k := by
  unfold T plusProd U
  rw [←prod_mul_distrib]
  exact prod_congr rfl (fun _ _ => by ring)

private theorem lower_choose {i : ℕ} (hi : i+1<p) :
    ((p.choose (i+1):ℕ):R p) = x p i * ((p-1).choose i : ℕ) := by
  have hu := ZMod.mul_inv_of_unit _ (apery_unit hi)
  have h := congrArg (Nat.castRingHom (R p)) (Nat.add_one_mul_choose_eq (p-1) i)
  rw [show p-1+1=p by omega] at h
  simp only [map_mul,Nat.coe_castRingHom] at h
  unfold x
  linear_combination -((i+1:ℕ):R p)⁻¹*h - ((p.choose (i+1):ℕ):R p)*hu

private theorem upper_choose {i : ℕ} (hi : i+1<p) :
    (((p+i).choose (i+1):ℕ):R p) = x p i * plusProd p i := by
  rw [plus_choose (by omega),x]
  have hu := ZMod.mul_inv_of_unit _ (apery_unit hi)
  have h := congrArg (Nat.castRingHom (R p)) (Nat.choose_succ_right_eq (p+i) i)
  rw [Nat.add_sub_cancel] at h
  simp only [map_mul,Nat.coe_castRingHom] at h
  linear_combination ((i+1:ℕ):R p)⁻¹*h - (((p+i).choose (i+1):ℕ):R p)*hu

private theorem square_choose {i : ℕ} (hi : i<p) :
    (((p-1).choose i:ℕ):R p)^2 = T p i^2 := by
  rw [minus_choose hi, mul_pow,←pow_mul,pow_mul']
  simp

theorem W_summand {i : ℕ} (hi : i+1<p) :
    (((p-1).choose (i+1):ℕ):R p)^2 * (((p-1+(i+1)).choose (i+1):ℕ):R p)^2 =
      (x p i)^2 * (1-x p i)^2 * U p i^2 := by
  rw [show p-1+(i+1) = p+i by omega, upper_choose hi,square_choose hi,←joint_product]
  have ht : T p (i+1)=T p i*(1-x p i) := by simp [T,prod_range_succ]
  rw [ht];ring

theorem Z_summand {i : ℕ} (hi : i+1<p) :
    ((p.choose (i+1):ℕ):R p)^2 * (((p+(i+1)).choose (i+1):ℕ):R p) =
      (x p i)^2 * (1+x p i) * T p i * U p i := by
  rw [lower_choose hi, mul_pow,square_choose (by omega), ←plus_choose hi, ←joint_product]
  have ht : plusProd p (i+1)=plusProd p i*(1+x p i) := by simp [plusProd,prod_range_succ]
  rw [ht];ring

end OMA.S_oeis_a357959

namespace OMA.S_oeis_a357959
open Finset
private theorem prod_linear {K : Type*} [CommRing K] (q : K) (a : ℕ → K) (k : ℕ) :
    ∃ b, ∏ i ∈ range k, (1-q*a i) = 1-q*(∑ i ∈ range k, a i)+q^2*b := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+a k*((∑ i ∈ range k,a i)-q*b),?_⟩
    rw [prod_range_succ,sum_range_succ,hb]; ring

private theorem sum_scaled (p a k : ℕ) :
    S p a k = (p:R p)^a * ∑ i ∈ range k, (((i+1:ℕ):R p)⁻¹)^a := by
  simp only [S,x,mul_pow,mul_sum]

private theorem vanish {p j : ℕ} (hj : 5 ≤ j) : (p:R p)^j = 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, ←Nat.cast_pow, ZMod.natCast_self, zero_mul]

private theorem approx_T (p k : ℕ) : ∃ b, T p k = 1-S p 1 k+(p:R p)^2*b := by
  simpa only [T,S,x,pow_one,mul_sum] using
    prod_linear (p:R p) (fun i => ((i+1:ℕ):R p)⁻¹) k

private theorem approx_U (p k : ℕ) : ∃ b, U p k = 1-S p 2 k+(p:R p)^4*b := by
  obtain ⟨b,hb⟩ := prod_linear ((p:R p)^2) (fun i => (((i+1:ℕ):R p)⁻¹)^2) k
  refine ⟨b,?_⟩
  simp only [U,S,x,mul_pow,mul_sum] at hb ⊢
  linear_combination hb

theorem W_expand (p i : ℕ) :
    (x p i)^2 * (1-x p i)^2 * U p i^2 =
      x p i^2 - 2*x p i^3 + x p i^4 - 2*S p 2 i*x p i^2 := by
  obtain ⟨u,hu⟩ := approx_U p i
  rw [hu,sum_scaled p 2 i,x]
  ring_nf
  simp (disch := decide) only [vanish, zero_mul, add_zero, sub_zero]

theorem Z_expand (p i : ℕ) :
    (x p i)^2 * (1+x p i) * T p i * U p i =
      x p i^2 * T p (i+1) + 2*x p i^3 - 2*S p 1 i*x p i^3 - S p 2 i*x p i^2 := by
  obtain ⟨u,hu⟩ := approx_U p i
  obtain ⟨t,ht⟩ := approx_T p i
  have hT : T p (i+1)=T p i*(1-x p i) := by simp [T,prod_range_succ]
  rw [hT,ht,hu,sum_scaled p 1 i,sum_scaled p 2 i,x]
  ring_nf
  simp (disch := decide) only [vanish, zero_mul, add_zero, sub_zero]

theorem S2_square (p k : ℕ) : S p 2 k ^ 2 = S p 4 k + 2*H p 2 2 k := by
  induction k with
  | zero => simp [S,H]
  | succ k ih =>
    have step (a : ℕ) : S p a (k+1)=S p a k + x p k ^ a := by simp [S,sum_range_succ]
    have hH : H p 2 2 (k+1) = H p 2 2 k + S p 2 k * x p k ^2 := by simp [H,sum_range_succ]
    rw [step,step,hH]
    linear_combination ih

end OMA.S_oeis_a357959

namespace OMA.S_oeis_a357959
open Finset
section Binomial
variable {K : Type*} [CommRing K]

def binTransform (x : ℕ → K) (n s : ℕ) : K :=
  ∑ j ∈ range n, (-1:K)^j*(n.choose (j+1):K)*(x j)^s

private theorem transform_zero (x : ℕ → K) (n : ℕ) : binTransform x (n+1) 0=1 := by
  have hi := Int.alternating_sum_range_choose_of_ne (n:=n+1) (by omega)
  have h := congrArg (Int.castRingHom K) hi
  simp only [map_sum,map_mul,map_pow,map_neg,map_one,map_natCast,map_zero] at h
  rw [sum_range_succ' _ (n+1)] at h
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at h
  unfold binTransform
  simp only [pow_zero,mul_one]
  have h' : (∑ j ∈ range (n+1), (-1:K)^(j+1)*((n+1).choose (j+1):K)) =
      -(∑ j ∈ range (n+1), (-1:K)^j*((n+1).choose (j+1):K)) := by
    simp [pow_succ,←sum_neg_distrib]
  rw [h'] at h
  linear_combination -h

private theorem transform_step (x : ℕ → K) (z : K) (N : ℕ)
    (hx : ∀ i<N, (i+1:ℕ)*x i=z) (hu : ∀ i<N, IsUnit ((i+1:ℕ):K))
    (n s : ℕ) (hn : n<N) :
    binTransform x (n+1) (s+1) = binTransform x n (s+1)+ x n*binTransform x (n+1) s := by
  have pad : binTransform x n (s+1) =
      ∑ j ∈ range (n+1), (-1:K)^j*(n.choose (j+1):K)*x j^(s+1) := by
    simp [binTransform,sum_range_succ]
  rw [pad,binTransform,binTransform,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' : j<N := by have := mem_range.mp hj; omega
  have hcn : ((n+1:ℕ):K)*(n.choose j:K)=((j+1:ℕ):K)*((n+1).choose (j+1):K) := by
    simpa only [Nat.cast_mul] using congrArg (fun v : ℕ => (v:K)) ((Nat.add_one_mul_choose_eq n j).trans (Nat.mul_comm _ _))
  apply (hu n hn).mul_right_inj.mp
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_one] at hcn ⊢
  have zrel := (hx j hj').trans (hx n hn).symm
  simp only [Nat.cast_add, Nat.cast_one] at zrel
  linear_combination ((-1:K)^j*x j^(s+1))*hcn +
    ((-1:K)^j*x j^s*((n.choose j:K)+(n.choose (j+1):K)))*zrel

theorem weighted_binomial_transform (x : ℕ → K) (z : K) (N : ℕ)
    (hx : ∀ i<N, (i+1:ℕ)*x i=z) (hu : ∀ i<N, IsUnit ((i+1:ℕ):K)) :
    2*binTransform x N 2 = (∑ j ∈ range N, x j)^2 + ∑ j ∈ range N, x j^2 := by
  have both (n : ℕ) (hn : n≤N) :
      binTransform x n 1=(∑ j ∈ range n, x j) ∧
      2*binTransform x n 2=(∑ j ∈ range n, x j)^2+∑ j ∈ range n, x j^2 := by
    induction n with
    | zero => simp [binTransform]
    | succ n ih =>
      have lt : n<N := by omega
      obtain ⟨i1,i2⟩ := ih lt.le
      have b1 := transform_step x z N hx hu n 0 lt
      rw [transform_zero,i1,mul_one] at b1
      have b2 := transform_step x z N hx hu n 1 lt
      change binTransform x (n+1) 2 = binTransform x n 2+x n*binTransform x (n+1) 1 at b2
      rw [b1] at b2
      simp only [sum_range_succ]
      exact ⟨b1,by linear_combination 2*b2+i2⟩
  exact (both N le_rfl).2
end Binomial
end OMA.S_oeis_a357959

namespace OMA.S_oeis_a357959
open Finset
variable (p : ℕ) [hp : Fact p.Prime]
omit hp in
theorem five_zero : (p:R p)^5 = 0 := by simpa only [←Nat.cast_pow] using ZMod.natCast_self (p^5)

theorem unit_index {i : ℕ} (hi : i < p-1) : IsUnit ((i+1:ℕ):R p) := by
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by decide),Nat.coprime_comm,hp.out.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem x_denom {i : ℕ} (hi : i < p-1) : ((i+1:ℕ):R p)*x p i=p := by
  rw [x,mul_left_comm,ZMod.mul_inv_of_unit _ (unit_index p hi),mul_one]

private theorem field_moment {d : ℕ} (hd : 0<d) (small : d<p-1) :
    (∑ i ∈ range (p-1), (((i+1:ℕ):ZMod p)⁻¹)^d)=0 := by
  have bij : (∑ i ∈ range p, ((i:ZMod p)⁻¹)^d)=∑ z:ZMod p,z⁻¹^d :=
    sum_bij' (fun i _ => (i:ZMod p)) (fun z _ => z.val)
      (fun _ _ => mem_univ _) (fun z _ => mem_range.mpr z.val_lt)
      (fun _ hi => ZMod.val_natCast_of_lt (mem_range.mp hi))
      (fun z _ => ZMod.natCast_zmod_val _) (fun _ _ => rfl)
  have inv_perm := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun z : ZMod p => z^d)
  have all := FiniteField.sum_pow_lt_card_sub_one (ZMod p) d (by simpa using small)
  have pn : p=p-1+1 := by have := hp.out.two_le; omega
  conv at bij => lhs; arg 1; rw [pn]
  rw [sum_range_succ'] at bij
  simp only [Nat.cast_zero,inv_zero,zero_pow hd.ne',add_zero] at bij
  exact bij.trans (inv_perm.trans all)

theorem weighted_moment {d : ℕ} (hd : 0<d) (small : d<p-1) :
    (p:R p)^4*(∑ i ∈ range (p-1), (((i+1:ℕ):R p)⁻¹)^d)=0 := by
  let f : R p →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5≠0)) _
  let z : R p := ∑ i ∈ range (p-1), (((i+1:ℕ):R p)⁻¹)^d
  have hv : f z = 0 := by
    dsimp only [z]; rw [map_sum,←field_moment p hd small]
    apply sum_congr rfl
    intro i hi
    have ht := congrArg f (ZMod.mul_inv_of_unit _ (unit_index p (mem_range.mp hi)))
    simp only [map_mul,map_natCast,map_one] at ht
    rw [map_pow, inv_eq_of_mul_eq_one_right ht]
  have hc : (z.val:ZMod p)=0 := by simpa only [←map_natCast f, ZMod.natCast_zmod_val] using hv
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hc
  change (p:R p)^4*z=0
  rw [←ZMod.natCast_zmod_val z,hk,Nat.cast_mul,←mul_assoc,←pow_succ,five_zero,zero_mul]

end OMA.S_oeis_a357959

namespace OMA.S_oeis_a357959
open Finset
variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
private theorem x5 (i : ℕ) : x p i^5=0 := by simp [x,mul_pow,five_zero]

theorem reverse_relation {i : ℕ} (hi : i < p-1) :
    let r := p-1-1-i
    x p r+x p i=x p i*x p r := by
  dsimp only
  let r:=p-1-1-i
  have hr : r < p-1 := by dsimp [r]; omega
  have e : ((r+1:ℕ):R p) = (p:R p)-((i+1:ℕ):R p) := by
    have e' : r+1=p-(i+1) := by dsimp [r]; omega
    rw [e',Nat.cast_sub (by omega)]
  have t := x_denom p hr
  rw [e] at t
  have s := x_denom p hi
  apply (unit_index p hi).mul_right_inj.mp
  change ((i+1:ℕ):R p)*(x p r+x p i)=_
  linear_combination s-x p r*s-t

private theorem reverse_four {i : ℕ} (hi : i < p-1) :
    let y := x p i
    x p (p-1-1-i) = -y-y^2-y^3-y^4 := by
  have h := reverse_relation p hi
  dsimp only at h ⊢
  linear_combination (1+x p i+x p i^2+x p i^3+x p i^4)*h + x p (p-1-1-i)*x5 p i - x5 p i

private theorem reverse_cube {i : ℕ} (hi : i < p-1) :
    x p (p-1-1-i)^3 = -x p i^3-3*x p i^4 := by
  rw [reverse_four p hi]
  have high (n : ℕ) (hn : 5≤n) : x p i ^n=0 := pow_eq_zero_of_le hn (x5 p i)
  ring_nf
  simp [high]

theorem side_sums (big : 7≤p) :
    S p 1 (p-1)^2=0 ∧ S p 2 (p-1)^2=0 ∧ S p 3 (p-1)=0 ∧ S p 4 (p-1)=0 := by
  have h4 : S p 4 (p-1)=0 := by
    simpa only [S,x,mul_pow,mul_sum] using weighted_moment p (by decide : 0<4) (by omega)
  have h2 : (p:R p)^2*S p 2 (p-1)=0 := by
    simp only [S,x,mul_pow,←mul_sum,←mul_assoc,←pow_add]
    exact weighted_moment p (by decide : 0<2) (by omega)
  have two : IsUnit (2:R p) := by
    simpa using unit_index p (i:=1) (by omega)
  have sum_refl (a : ℕ) : (∑ i ∈ range (p-1),x p (p-1-1-i)^a)=S p a (p-1) :=
    sum_range_reflect (fun i => x p i^a) _
  have s3 : S p 3 (p-1)=0 := by
    have eq := sum_congr (s₁:=range (p-1)) rfl (fun i hi => reverse_cube p (mem_range.mp hi))
    rw [sum_refl, sum_sub_distrib,sum_neg_distrib,←mul_sum] at eq
    change S p 3 (p-1) = - S p 3 (p-1)-3*S p 4 (p-1) at eq
    apply two.mul_right_inj.mp
    linear_combination eq-3*h4
  have hsq2 : S p 2 (p-1)^2=0 := by
    have e : S p 2 (p-1) = (p:R p)^2*∑ i ∈ range (p-1),(((i+1:ℕ):R p)⁻¹)^2 := by simp [S,x,mul_pow,mul_sum]
    rw [pow_two]
    nth_rw 1 [e]
    rw [mul_right_comm,h2,zero_mul]
  have ab : 2*S p 1 (p-1) = -S p 2 (p-1) := by
    have eq := sum_congr (s₁:=range (p-1)) rfl (fun i hi => reverse_four p (mem_range.mp hi))
    rw [show (∑ i ∈ range (p-1),x p (p-1-1-i))=S p 1 (p-1) by simpa only [pow_one] using sum_refl 1] at eq
    simp only [sum_sub_distrib,sum_neg_distrib] at eq
    have e1 : (∑ i ∈ range (p-1), x p i) = S p 1 (p-1) := by simp [S]
    rw [e1] at eq
    change S p 1 (p-1) = -S p 1 (p-1)-S p 2 (p-1)-S p 3 (p-1)-S p 4 (p-1) at eq
    linear_combination eq-s3-h4
  refine ⟨?_,hsq2,s3,h4⟩
  apply (two.pow 2).mul_right_inj.mp
  calc
    _ = (2*S p 1 (p-1))^2 := (mul_pow ..).symm
    _ = _ := by rw [ab,neg_sq,hsq2,mul_zero]
end OMA.S_oeis_a357959

namespace OMA.S_oeis_a357959
open Finset

private theorem rect {K : Type*} [AddCommMonoid K] (n : ℕ) (f : ℕ → ℕ → K) :
    (∑ j ∈ range n, ∑ i ∈ range j,f i j) =
    ∑ j ∈ range n,∑ i ∈ range n,if i<j then f i j else 0 := by
  apply sum_congr rfl; intro j hj
  rw [←sum_filter]
  congr 1
  have jb := mem_range.mp hj; ext i; simp; omega

private theorem pair_reflect {K : Type*} [AddCommMonoid K] (n : ℕ) (f : ℕ → ℕ → K) :
    (∑ j ∈ range n,∑ i ∈ range j,f i j) =
    ∑ j ∈ range n,∑ i ∈ range j,f (n-1-j) (n-1-i) := by
  rw [rect,rect]
  conv_lhs => rw [←sum_range_reflect _ n]
  conv_lhs => arg 2; ext; rw [←sum_range_reflect _ n]
  rw [sum_comm]
  apply sum_congr rfl; intro j hj
  apply sum_congr rfl; intro i hi
  have jb := mem_range.mp hj
  have ib := mem_range.mp hi
  simp [show n-1-j<n-1-i ↔ i<j by omega]

private theorem pair_refl_x (p : ℕ) [Fact p.Prime] {i j : ℕ} (hi : i < p-1) (hj : j < p-1) :
    x p (p-1-1-i)*x p (p-1-1-j)^3=x p i*x p j^3 := by
  have ai : x p (p-1-1-i) = -x p i+x p i*x p (p-1-1-i) := by
    linear_combination reverse_relation p hi
  have aj : x p (p-1-1-j) = -x p j+x p j*x p (p-1-1-j) := by
    linear_combination reverse_relation p hj
  conv_lhs => rw [ai,aj]
  simp only [x]
  ring_nf
  have high (d:ℕ) (bound : 5≤d) : (p:R p)^d=0 := pow_eq_zero_of_le bound (five_zero p)
  simp [high]

private theorem stuffle (p a b k : ℕ) :
    S p a k*S p b k = H p a b k+H p b a k+S p (a+b) k := by
  induction k with
  | zero => simp [S,H]
  | succ k ih =>
    simp only [S,H,sum_range_succ] at ih ⊢
    rw [pow_add]
    linear_combination ih

theorem side_relations (p : ℕ) [Fact p.Prime] (big : 7≤p) :
    S p 1 (p-1)^2=0 ∧ S p 3 (p-1)=0 ∧ S p 4 (p-1)=0 ∧ H p 1 3 (p-1)=0 ∧ H p 2 2 (p-1)=0 := by
  obtain ⟨h1,h2,h3,h4⟩ := side_sums p big
  have two : IsUnit (2:R p) := by simpa using unit_index p (i:=1) (by omega)
  have symmetry : H p 1 3 (p-1)=H p 3 1 (p-1) := by
    simp only [H,S,sum_mul,pow_one]
    rw [pair_reflect (p-1) (fun i j => x p i*x p j^3)]
    apply sum_congr rfl; intro j hj
    apply sum_congr rfl; intro i hi
    rw [pair_refl_x p (mem_range.mp hj) ((mem_range.mp hi).trans (mem_range.mp hj)),mul_comm]
  refine ⟨h1,h3,h4,?_,?_⟩
  · have h := stuffle p 1 3 (p-1)
    rw [h3,mul_zero,←symmetry,h4,add_zero] at h
    apply two.mul_right_inj.mp; linear_combination -h
  · have h := stuffle p 2 2 (p-1)
    rw [←pow_two,h2,h4,add_zero] at h
    apply two.mul_right_inj.mp; linear_combination -h
end OMA.S_oeis_a357959


namespace OMA.S_oeis_a357959
open Finset
theorem binom_transform (p : ℕ) [Fact p.Prime] :
    2*V p (p-1) = -(S p 1 (p-1)^2+S p 2 (p-1)) := by
  have h := weighted_binomial_transform (x p) (p:R p) (p-1)
    (fun _ hi => x_denom p hi) (fun _ hi => unit_index p hi)
  have e : V p (p-1) = -binTransform (x p) (p-1) 2 := by
    rw [V,binTransform,←sum_neg_distrib]
    apply sum_congr rfl; intro i hi
    rw [minus_choose (p:=p) (k:=i+1) (by have := mem_range.mp hi; omega),pow_succ (-1:R p) i]
    ring
  rw [e,mul_neg,h]
  simp [S]

private theorem triple_square (p k : ℕ) : H p 2 2 k*x p k^2=0 := by
  simp only [H,S,sum_mul]
  apply sum_eq_zero; intro j hj
  apply sum_eq_zero; intro i hi
  simp only [x]
  ring_nf
  simp [pow_eq_zero_of_le (by decide : 5≤6) (five_zero p)]

theorem product_trunc (p k : ℕ) : U p k=1-S p 2 k+H p 2 2 k := by
  induction k with
  | zero => simp [U,S,H]
  | succ k ih =>
    unfold U; rw [prod_range_succ]
    change U p k*(1-x p k^2)=_
    have sc : S p 2 (k+1)= S p 2 k+x p k^2 := by simp [S,sum_range_succ]
    have hc : H p 2 2 (k+1)=H p 2 2 k+S p 2 k*x p k^2 := by simp [H,sum_range_succ]
    rw [ih,sc,hc]
    linear_combination -triple_square p k

theorem center_product (p : ℕ) [Fact p.Prime] (big : 7≤p) :
    plusProd p (p-1) = 1-S p 2 (p-1) := by
  have h := joint_product (p:=p) (p-1)
  rw [minus_full (p:=p) (by omega),one_mul,product_trunc,
    (side_relations p big).2.2.2.2,add_zero] at h
  exact h
end OMA.S_oeis_a357959


namespace OMA.S_oeis_a357959
open Finset
variable {p : ℕ} [Fact p.Prime]

private theorem W_total (hp : 7≤p) : (W (p-1) : R p) =
    1 + S p 2 (p-1) - 2*S p 3 (p-1) + S p 4 (p-1) - 2*H p 2 2 (p-1) := by
  unfold W
  push_cast
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul]
  have he := sum_congr (s₁:=range (p-1)) rfl (fun i hi => (W_summand (p:=p)
      (show i+1<p by have := mem_range.mp hi; omega)).trans (W_expand p i))
  rw [he]
  simp only [mul_assoc,sum_sub_distrib,sum_add_distrib,←mul_sum,S,H]
  ring

private theorem Z_total (hp : 7≤p) : (Z p : R p) =
    1 + 2*plusProd p (p-1) + V p (p-1) + 2*S p 3 (p-1) -
       2*H p 1 3 (p-1) - H p 2 2 (p-1) := by
  unfold Z
  push_cast
  rw [sum_range_succ]
  have hp' : p-1+1=p := by omega
  conv => lhs; arg 1; arg 1; rw [←hp']
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul,Nat.choose_self]
  have he := sum_congr (s₁:=range (p-1)) rfl (fun i hi => (Z_summand (p:=p)
      (show i+1<p by have := mem_range.mp hi; omega)).trans (Z_expand p i))
  rw [he,central_choose (by omega)]
  simp only [mul_assoc,sum_sub_distrib,sum_add_distrib,←mul_sum,S,H,V]
  ring

theorem prime_result (hp : 7≤p)
    (side : S p 1 (p-1)^2=0 ∧ S p 3 (p-1)=0 ∧ S p 4 (p-1)=0 ∧
      H p 1 3 (p-1)=0 ∧ H p 2 2 (p-1)=0)
    (center : plusProd p (p-1) = 1-S p 2 (p-1))
    (transform : 2*V p (p-1) = -(S p 1 (p-1)^2 + S p 2 (p-1))) :
    (5 * W (p-1) + 2 * Z p ≡ 11 [MOD p^5]) ∧ (W (p-1)^5 * Z p^6 ≡ 3^6 [MOD p^5]) := by
  obtain ⟨h1,h3,h4,h13,h22⟩ := side
  set u := S p 2 (p-1)
  have hu : u^2=0 := by rw [S2_square,h4,h22];ring
  have hw := W_total hp
  have hz := Z_total hp
  rw [h1] at transform
  rw [center,h3,h13,h22] at hz
  rw [h3,h4,h22] at hw
  have hw' : (W (p-1):R p)=1+u := by linear_combination hw
  have hz' : (2:R p)*(Z p:R p)=6-5*u := by linear_combination 2*hz + transform
  constructor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    linear_combination 5*hw'+hz'
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have unit64 : IsUnit (64:R p) := by
      have htwo : IsUnit (2:R p) := apery_unit (i:=1) (by omega)
      convert htwo.pow 6 using 1; norm_num
    apply unit64.mul_left_cancel
    rw [hw']
    calc
      64*((1+u)^5*(Z p:R p)^6) = (1+u)^5*(2*(Z p:R p))^6 := by ring
      _ = _ := by
        rw [hz']
        have hn {j : ℕ} (hj : 2 ≤ j) : u^j=0 := pow_eq_zero_of_le hj hu
        ring_nf
        simp (disch := decide) only [hn,zero_mul,add_zero,sub_zero]

end OMA.S_oeis_a357959

namespace OMA.S_oeis_a357959

private theorem prime_congruences : PrimeCongruences := by
  intro p hp h5
  by_cases big : 7≤p
  · letI : Fact p.Prime := ⟨hp⟩
    exact prime_result big (side_relations p big) (center_product p big) (binom_transform p)
  · have h : p = 5 := by
      interval_cases p <;> first | rfl | norm_num at hp | omega
    subst p
    have hw : W 4 = 33001 := by decide +kernel
    have hz : Z 5 = 11253 := by decide +kernel
    change (5 * W 4 + 2 * Z 5 ≡ 11 [MOD 5^5]) ∧ (W 4^5 * Z 5^6 ≡ 3^6 [MOD 5^5])
    rw [hw,hz]
    decide +kernel

end OMA.S_oeis_a357959

/-! Prime-power cases of Peter Bala’s C6(a) and C6(b). The preceding prime-index proof and the exact binomial transform are from open-math-agents PR #78662. -/

namespace OMA.S_oeis_a357959.Tower

/-- A rational has p-adic order at least e, including zero at every order. -/
def O (p : ℕ) (e : ℤ) (z : ℚ) : Prop := z=0 ∨ e ≤ padicValRat p z

namespace O
open Finset
variable {p : ℕ} {a b c : ℚ} {j k : ℤ}

@[simp] theorem zero (p e) : O p e 0 := Or.inl rfl

theorem weaken (h : O p k a) (hk : j≤k) : O p j a := h.imp id (hk.trans ·)

theorem neg (h : O p j a) : O p j (-a) := by
  rcases h with rfl | h
  · simp
  · exact Or.inr (by rwa [padicValRat.neg])

theorem integer (p : ℕ) (n : ℤ) : O p 0 n :=
  Or.inr (by simp)

theorem nat (p n : ℕ) : O p 0 n := Or.inr (by simp)

variable [hp : Fact p.Prime]
theorem add (h : O p j a) (h' : O p j b) : O p j (a+b) := by
  rcases h with rfl | ha
  · simpa using h'
  rcases h' with rfl | hb
  · simp [O,ha]
  by_cases hz : a+b=0
  · exact Or.inl hz
  · exact Or.inr ((le_min ha hb).trans (padicValRat.min_le_padicValRat_add hz))

theorem sub (h : O p j a) (h' : O p j b) : O p j (a-b) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : O p j a) (h' : O p k b) : O p (j+k) (a*b) := by
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  exact Or.inr (by rw [padicValRat.mul ha hb];exact add_le_add (h.resolve_left ha) (h'.resolve_left hb))

theorem mul_int (h : O p j a) (h' : O p 0 b) : O p j (a*b) := by simpa using h.mul h'

theorem int_mul (h : O p 0 a) (h' : O p j b) : O p j (a*b) := by simpa using h.mul h'

theorem pow (h : O p j a) (n : ℕ) : O p ((n:ℤ)*j) (a^n) := by
  induction n with
  | zero => simpa using (nat p 1)
  | succ n ih => simpa [Nat.cast_add_one,add_mul,pow_succ] using ih.mul h

theorem sum {α : Type*} (s : Finset α) (f : α → ℚ)
    (h : ∀ i ∈ s, O p j (f i)) : O p j (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem prod {α : Type*} (s : Finset α) (f : α → ℚ)
    (h : ∀ i ∈ s, O p 0 (f i)) : O p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nat p 1)
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul_int (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem prime (p : ℕ) [Fact p.Prime] : O p 1 p :=
  Or.inr (by rw [padicValRat.self (Fact.out : p.Prime).one_lt])

theorem inv_nat (n : ℕ) (hn : ¬p∣n) : O p 0 (n:ℚ)⁻¹ :=
  Or.inr (by simp [padicValNat.eq_zero_of_not_dvd hn])

theorem scale_inv {a z : ℚ} (hz : O p j z) (ha : a≠0) :
    O p (j-padicValRat p a) (z/a) := by
  rcases hz with rfl | hz
  · simp
  by_cases h0 : z=0
  · simp [h0]
  exact Or.inr (by rw [padicValRat.div h0 ha];omega)

theorem nat_congr {a b n : ℕ} (h : O p n ((a:ℚ)-b)) : a ≡ b [MOD p^n] := by
  rw [Nat.modEq_iff_dvd]
  rw [Int.natCast_pow,padicValInt_dvd_iff]
  have h' : O p n (((b:ℤ)-a:ℤ):ℚ) := by simpa using h.neg
  rcases h' with hz | hv
  · exact Or.inl (by exact_mod_cast hz)
  · rw [padicValRat.of_int] at hv
    exact Or.inr (by exact_mod_cast hv)

end O
end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

/-- We include the dummy index j=0 in prefixes. Division is total, so X N 0=0. -/
def X (N j : ℕ) : ℚ := (N:ℚ)/j
def F (N k : ℕ) : ℚ := ∏ j ∈ range k, (1-X N j)
def G (N k : ℕ) : ℚ := ∏ j ∈ range k, (1-X N j^2)
def QSum (N d k : ℕ) : ℚ := ∑ j ∈ range k, X N j^d

def K (y f g : ℚ) : ℚ :=
  5*y^2*(1-y)^2*g^2-y^2+4*y^3*f+2*y^2*(1+y)*f*(g-1)

def UnitsBelow (p k : ℕ) : Finset ℕ := (range k).filter (fun i => ¬p∣i)
def L (p d k : ℕ) : ℚ := ∑ j ∈ UnitsBelow p k, ((j:ℚ)⁻¹)^d
def FU (p N k : ℕ) : ℚ := ∏ j ∈ UnitsBelow p k, (1-X N j)
def GU (p N k : ℕ) : ℚ := ∏ j ∈ UnitsBelow p k, (1-X N j^2)

theorem F_next (N k : ℕ) : F N (k+1)=F N k*(1-X N k) := by simp [F,prod_range_succ]
theorem G_next (N k : ℕ) : G N (k+1)=G N k*(1-X N k^2) := by simp [G,prod_range_succ]
theorem Q_next (N d k : ℕ) : QSum N d (k+1)=QSum N d k+X N k^d := by simp [QSum,sum_range_succ]
end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

private theorem multiples_range {p k m : ℕ} (hb : ∀ i, p*i<k ↔ i < m) :
    (range k).filter (fun j => p∣j)=(range m).image (p*·) := by
  ext j
  simp only [mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨hj,i,rfl⟩;exact ⟨i,(hb i).mp hj,rfl⟩
  · rintro ⟨i,hi,rfl⟩;exact ⟨(hb i).mpr hi,dvd_mul_right ..⟩

theorem split_prod {p k m : ℕ} (hp : 0<p) (hb : ∀ i, p*i<k ↔ i < m) (v : ℕ → ℚ) :
    ∏ j ∈ range k,v j = (∏ i ∈ range m,v (p*i))*∏ j ∈ UnitsBelow p k,v j := by
  rw [←prod_filter_mul_prod_filter_not (range k) (fun j => p∣j) v,multiples_range hb,
    prod_image (by intro i _ j _ h;exact Nat.eq_of_mul_eq_mul_left hp h)]
  rfl

theorem split_sum {p k m : ℕ} (hp : 0<p) (hb : ∀ i, p*i<k ↔ i < m) (v : ℕ → ℚ) :
    ∑ j ∈ range k,v j = (∑ i ∈ range m,v (p*i))+∑ j ∈ UnitsBelow p k,v j := by
  rw [←sum_filter_add_sum_filter_not (range k) (fun j => p∣j) v,multiples_range hb,
    sum_image (by intro i _ j _ h;exact Nat.eq_of_mul_eq_mul_left hp h)]
  rfl

theorem cutoff_exact {p a : ℕ} (hp : 0<p) (i : ℕ) : p*i<p*a ↔ i<a :=
  Nat.mul_lt_mul_left hp

theorem cutoff_inside {p a s : ℕ} (hs : 0<s) (hsp : s≤p) (i : ℕ) : p*i<p*a+s ↔ i<a+1 := by
  constructor
  · intro h
    by_contra! nope
    have := Nat.mul_le_mul_left p nope
    rw [Nat.mul_add,Nat.mul_one] at this;omega
  · intro h
    have := Nat.mul_le_mul_left p (show i≤a by omega)
    omega

theorem X_scale {p M j : ℕ} (hp : 0<p) : X (p*M) (p*j)=X M j := by
  unfold X
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hp.ne' : (p:ℚ)≠0)]

theorem F_split {p M k m : ℕ} (hp : 0<p) (hb : ∀i,p*i<k ↔ i < m) :
    F (p*M) k=F M m*FU p (p*M) k := by
  simpa only [F,FU,X_scale hp] using split_prod hp hb (fun i => 1-X (p*M) i)

theorem G_split {p M k m : ℕ} (hp : 0<p) (hb : ∀i,p*i<k ↔ i < m) :
    G (p*M) k=G M m*GU p (p*M) k := by
  simpa only [G,GU,X_scale hp] using split_prod hp hb (fun i => 1-X (p*M) i^2)

theorem Q_split {p M a : ℕ} (hp : 0<p) :
    QSum (p*M) a (p*M)=QSum M a M+((p*M:ℕ):ℚ)^a*L p a (p*M) := by
  have hh := split_sum hp (cutoff_exact (a:=M) hp) (fun i => X (p*M) i^a)
  simp only [X_scale hp] at hh
  simpa only [QSum,L,X,div_eq_mul_inv,mul_pow,mul_sum] using hh

theorem block_sum (p M : ℕ) (v : ℕ → ℚ) :
    ∑ k ∈ range (p*M), v k = ∑ a ∈ range M,∑ s ∈ range p, v (p*a+s) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem X_ord {p M j : ℕ} [hp : Fact p.Prime] (hj : j<p^M) : O p 1 (X (p^M) j) := by
  by_cases hz : j=0
  · simp [hz,X]
  apply Or.inr
  have hdiv : p^(padicValNat p j) ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) pow_padicValNat_dvd
  have hlt : padicValNat p j<M := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp (hdiv.trans_lt hj)
  rw [X,Nat.cast_pow,padicValRat.div (pow_ne_zero M (by exact_mod_cast hp.out.ne_zero)) (by exact_mod_cast hz),padicValRat.pow,
      padicValRat.self hp.out.one_lt,padicValRat.of_nat]
  omega

theorem X_unit {p M j : ℕ} [Fact p.Prime] (hj : ¬p∣j) : O p (M:ℤ) (X (p^M) j) := by
  simpa [X,div_eq_mul_inv] using ((O.prime p).pow M).mul_int (O.inv_nat j hj)

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem prod_approx {α : Type*} (s : Finset α) (v : α → ℚ) (d : ℤ)
    (hd : 0≤d) (h : ∀ i∈s, O p d (v i)) :
    O p d ((∏ i∈s, (1-v i))-1) ∧
    O p (2*d) ((∏ i∈s, (1-v i))-1+∑i∈s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hass ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    have ha := h a (mem_insert_self ..)
    have h0 : O p 0 1 := by simpa using O.nat p 1
    set w := ∏i∈s, (1-v i)
    have hw : O p 0 w := by
      convert (h1.weaken hd).add h0 using 1;ring
    rw [prod_insert hass,sum_insert hass]
    constructor
    · convert h1.sub (ha.mul_int hw) using 1;ring
    · have hh : O p (2*d) ((w-1)*v a) := by simpa [two_mul] using h1.mul ha
      convert h2.sub hh using 1;ring

theorem prefix_bounds (r k : ℕ) (hk : k≤p^r) :
    O p 1 (F (p^r) k-1) ∧ O p 2 (F (p^r) k-1 + QSum (p^r) 1 k) ∧
    O p 2 (G (p^r) k-1) ∧ O p 4 (G (p^r) k-1 + QSum (p^r) 2 k) := by
  have hh (i : ℕ) (hi : i∈range k) : O p 1 (X (p^r) i) :=
    X_ord ((mem_range.mp hi).trans_le hk)
  have f := prod_approx (range k) (X (p^r)) 1 (by decide) hh
  have g := prod_approx (range k) (fun i => X (p^r) i^2) 2 (by decide)
    (fun i hi => by simpa using (hh i hi).pow 2)
  exact ⟨f.1,by simpa [F,QSum] using f.2,g.1,by simpa [G,QSum] using g.2⟩

theorem PU_bounds (r k : ℕ) :
    O p (2*(r:ℤ)) (FU p (p^r) k-1 + ((p:ℚ)^r)*L p 1 k) ∧
    O p (4*(r:ℤ)) (GU p (p^r) k-1 + ((p:ℚ)^r)^2*L p 2 k) := by
  have hh (i : ℕ) (hi : i ∈ UnitsBelow p k) : O p (r:ℤ) (X (p^r) i) :=
    X_unit (mem_filter.mp hi).2
  have hf := (prod_approx (UnitsBelow p k) (X (p^r)) r (by positivity) hh).2
  have hg := (prod_approx (UnitsBelow p k) (fun i => X (p^r) i^2) (2*(r:ℤ))
    (by positivity) (fun i hi => (hh i hi).pow 2)).2
  constructor
  · simpa [FU,X,L,div_eq_mul_inv,mul_sum] using hf
  · simpa [GU,X,L,div_eq_mul_inv,mul_pow,mul_sum,show (2:ℤ)*(2*(r:ℤ))=4*r by ring] using hg

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset


private def P (N k : ℕ) : ℚ := ∏ i ∈ range k, (1+X N i)

private theorem P_succ (N k : ℕ) : P N (k+1)=P N k*(1+X N k) := by simp [P,prod_range_succ]
theorem FG_one (N : ℕ) : F N 1=1 ∧ G N 1=1 := by simp [F,G,X]
theorem F_choose {N k : ℕ} (hk : k<N) :
    F N (k+1)=(-1:ℚ)^k * ((N-1).choose k : ℕ) := by
  induction k with
  | zero => simp [F,X]
  | succ k ih =>
    rw [F_next,ih (by omega),pow_succ (-1:ℚ),X]
    have h := congrArg (Nat.castRingHom ℚ) (Nat.choose_succ_right_eq (N-1) k)
    simp only [map_mul,Nat.coe_castRingHom] at h
    rw [Nat.cast_sub (by omega : k≤N-1), Nat.cast_sub (by omega : 1≤N)] at h
    push_cast at h ⊢
    field_simp
    linear_combination h

private theorem P_choose (N k : ℕ) : P N (k+1)=((N+k).choose k : ℕ) := by
  induction k with
  | zero => simp [P,X]
  | succ k ih =>
    rw [P_succ,ih,X]
    have h := congrArg (Nat.castRingHom ℚ) (Nat.add_one_mul_choose_eq (N+k) k)
    simp only [map_mul,Nat.coe_castRingHom] at h
    rw [Nat.add_assoc] at h
    push_cast at h ⊢
    field_simp
    linear_combination h

private theorem FG (N k : ℕ) : F N k*P N k=G N k := by
  unfold F P G
  rw [←prod_mul_distrib]
  exact prod_congr rfl (fun _ _ => by ring)

theorem F_full {N : ℕ} (ho : Odd N) : F N N = 1 := by
  obtain ⟨a,ha⟩ := ho
  have hn : 0<N := by omega
  calc
    _ = F N (N-1+1) := by rw [Nat.sub_add_cancel hn]
    _ = _ := by rw [F_choose (by omega),Nat.choose_self,Nat.cast_one,mul_one]
                exact (show Even (N-1) from ⟨a,by omega⟩).neg_one_pow

theorem inner_W {N i : ℕ} (hi : i+1<N) :
    (((N-1).choose (i+1):ℕ):ℚ)^2 * (((N-1+(i+1)).choose (i+1):ℕ):ℚ)^2 =
      X N (i+1)^2*(1-X N (i+1))^2*G N (i+1)^2 := by
  have sq : (((N-1).choose (i+1):ℕ):ℚ)^2=F N (i+1+1)^2 := by
    rw [F_choose hi,mul_pow,←pow_mul,pow_mul'];simp
  have h := congrArg (Nat.castRingHom ℚ) (Nat.choose_succ_right_eq (N+i) i)
  rw [Nat.add_sub_cancel] at h
  simp only [map_mul,Nat.coe_castRingHom] at h
  have c : (((N+i).choose (i+1):ℕ):ℚ) = X N (i+1)*P N (i+1) := by
    rw [P_choose,X];push_cast at h ⊢;field_simp;linear_combination h
  rw [show N-1+(i+1)=N+i by omega,sq,c,F_next,←FG];ring

theorem inner_Z {N i : ℕ} (hi : i+1<N) :
    ((N.choose (i+1):ℕ):ℚ)^2 * (((N+(i+1)).choose (i+1):ℕ):ℚ) =
      X N (i+1)^2*(1+X N (i+1))*F N (i+1)*G N (i+1) := by
  have h := congrArg (Nat.castRingHom ℚ) (Nat.add_one_mul_choose_eq (N-1) i)
  rw [show N-1+1=N by omega] at h
  simp only [map_mul,Nat.coe_castRingHom] at h
  have c : ((N.choose (i+1):ℕ):ℚ)=X N (i+1)*((N-1).choose i : ℕ) := by
    rw [X];push_cast at h ⊢;field_simp;linear_combination -h
  have sq : (((N-1).choose i:ℕ):ℚ)^2=F N (i+1)^2 := by
    rw [F_choose (by omega),mul_pow,←pow_mul,pow_mul'];simp
  rw [c,mul_pow,sq,←P_choose,P_succ,←FG];ring

theorem central {N : ℕ} (ho : Odd N) :
    (((N+N).choose N : ℕ):ℚ)=2*G N N := by
  obtain ⟨a,ha⟩ := ho
  have hn : 0<N := by omega
  have h := Nat.add_one_mul_choose_eq (N+(N-1)) (N-1)
  rw [show N-1+1=N by omega,show N+(N-1)+1=N+N by omega] at h
  have he : (N+N).choose N=2*(N+(N-1)).choose (N-1) := by
    apply Nat.eq_of_mul_eq_mul_right hn
    rw [←h];ring
  rw [←FG,F_full (show Odd N from ⟨a,ha⟩),one_mul,he,Nat.cast_mul,Nat.cast_ofNat,←P_choose,Nat.sub_add_cancel hn]

private theorem transform_N {N : ℕ} (hn : 0<N) :
    2*(∑ i ∈ range N, X N i^2*F N (i+1)) = -(QSum N 1 N^2+QSum N 2 N) := by
  have h := weighted_binomial_transform (fun i => X N (i+1)) (N:ℚ) (N-1)
    (fun i _ => by rw [X];push_cast;field_simp)
    (fun i _ => isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero i))
  have ht : (∑ i ∈ range N, X N i^2*F N (i+1)) =
      -binTransform (fun i => X N (i+1)) (N-1) 2 := by
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel hn]
    rw [sum_range_succ',binTransform,←sum_neg_distrib]
    simp only [X,div_zero,Nat.cast_zero,zero_pow (by decide : 2≠0),zero_mul,add_zero]
    apply sum_congr rfl;intro i hi
    rw [F_choose (by have:=mem_range.mp hi;omega),pow_succ (-1:ℚ)]
    ring
  have s (a:ℕ) (ha:0<a) : QSum N a N=∑i ∈ range (N-1),X N (i+1)^a := by
    unfold QSum
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel hn]
    rw [sum_range_succ'];simp [X,zero_pow ha.ne']
  rw [ht,mul_neg,h,s 1 (by decide),s 2 (by decide)];simp

theorem transformed {N : ℕ} (ho : Odd N) :
    (5*(W (N-1):ℚ)+2*(Z N:ℚ)) =
      7+4*G N N-(QSum N 1 N)^2 + ∑ k ∈ range N, K (X N k) (F N k) (G N k) := by
  have hn : 0<N := by obtain ⟨t,ht⟩:=ho;omega
  have split (b : ℕ → ℚ) : (∑ i ∈ range N, b i) = ∑ i ∈ range (N-1), b (i+1) + b 0 := by
    conv => lhs;arg 1;rw [←Nat.sub_add_cancel hn]
    rw [sum_range_succ']
  have ht := transform_N hn
  simp only [QSum,split,X,div_zero,Nat.cast_zero,zero_pow (by decide : 2≠0),pow_one,zero_mul,add_zero] at ht
  unfold W Z
  push_cast
  rw [Nat.sub_add_cancel hn,sum_range_succ]
  simp only [split,Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul,Nat.choose_self,central ho]
  have hw := sum_congr (s₁:=range (N-1)) rfl (fun i hi => inner_W (N:=N) (i:=i) (by have:=mem_range.mp hi;omega))
  have hz := sum_congr (s₁:=range (N-1)) rfl (fun i hi => inner_Z (N:=N) (i:=i) (by have:=mem_range.mp hi;omega))
  rw [hw,hz]
  have hk (k:ℕ) : K (X N k) (F N k) (G N k) = 5*(X N k^2*(1-X N k)^2*G N k^2)
      +2*(X N k^2*(1+X N k)*F N k*G N k)-2*(X N k^2*F N (k+1))-X N k^2 := by
    rw [F_next];unfold K;ring
  simp only [hk,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [QSum,split,
    X,div_zero,Nat.cast_zero,zero_pow (by decide : 2≠0),pow_one,zero_mul,mul_zero,add_zero,sub_zero]
  linear_combination ht

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem L_integral (d k : ℕ) : O p 0 (L p d k) := by
  apply O.sum
  intro i hi
  simpa using (O.inv_nat i (mem_filter.mp hi).2).pow d

theorem lower_s2 (base : O p 1 (L p 2 p)) (r : ℕ) (hr : 1≤r) :
    O p 3 (QSum (p^r) 2 (p^r)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [pow_succ',Q_split hp.out.pos]
    by_cases h : r=0
    · subst r
      simpa [QSum,X] using ((O.prime p).pow 2).mul base
    · have hh := (((O.prime p).pow (r+1)).pow 2).mul_int (L_integral 2 (p*p^r))
      norm_num only [Nat.cast_ofNat,Nat.cast_add_one,Int.mul_one] at hh
      convert (ih (by omega)).add (hh.weaken (by omega)) using 1
      push_cast;ring

private theorem QsplitIndex {N : ℕ} (hn : 0<N) {d : ℕ} (hd : 0<d) :
    QSum N d N = ∑ i ∈ range (N-1), X N (i+1)^d := by
  unfold QSum
  conv => lhs;arg 1;rw [←Nat.sub_add_cancel hn]
  rw [sum_range_succ'];simp [X,zero_pow hd.ne']

theorem lower_s1 (base : O p 1 (L p 2 p)) (h5 : 5≤p) (r : ℕ) (hr : 1≤r) :
    O p 3 (QSum (p^r) 1 (p^r)) := by
  set N := p^r
  have hn : 0<N := pow_pos hp.out.pos _
  have s2 := lower_s2 base r hr
  have reflect : 2*QSum N 1 N + QSum N 2 N =
     ∑ i ∈ range (N-1), X N (i+1)^2*X N (N-(i+1)) := by
    have he := sum_range_reflect (fun i => X N (i+1)) (N-1)
    have e : ∑ i ∈ range (N-1), X N (N-(i+1)) = ∑ i ∈ range (N-1), X N (i+1) := by
      rw [←he]
      apply sum_congr rfl
      intro i hi
      congr 1
      have := mem_range.mp hi;omega
    rw [QsplitIndex hn (by decide : 0<1),QsplitIndex hn (by decide : 0<2)]
    simp only [pow_one,two_mul]
    conv_lhs => arg 1;arg 1;rw [←e]
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have hle : i+1≤N := by omega
    have hne : (N:ℚ) -(i+1:ℕ) ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (show N≠i+1 by omega))
    rw [X,X,Nat.cast_sub hle]
    field_simp
    ring
  have divided : O p 3 (2*QSum N 1 N) := by
    have hh : O p 3 (∑ i ∈ range (N-1), X N (i+1)^2*X N (N-(i+1))) := by
      apply O.sum
      intro i hi
      have h := mem_range.mp hi
      exact ((X_ord (p:=p) (M:=r) (show i+1<N by omega)).pow 2).mul
        (X_ord (p:=p) (M:=r) (show N-(i+1)<N by omega))
    rw [←reflect] at hh
    convert hh.sub s2 using 1;ring
  have inv := O.inv_nat (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  convert divided.mul_int inv using 1 <;> push_cast <;> ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

/-- Discrete integration of a strict prefix sum. -/
theorem prefix_sum (v : ℕ → ℚ) (m : ℕ) :
    ∑ a ∈ range m, (∑ j ∈ range a,v j) =
      ((m:ℚ)-1)*(∑ j ∈ range m,v j)-∑j∈range m,(j:ℚ)*v j := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,sum_range_succ v,sum_range_succ]; push_cast;ring

theorem square_weighted_prefix (v : ℕ → ℚ) (m : ℕ) :
    ∑ a ∈ range m, (2*(a:ℚ)+1)*(∑j∈range (a+1),v j) =
      (m:ℚ)^2*(∑j∈range m,v j)-∑j∈range m,(j:ℚ)^2*v j := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,sum_range_succ v,sum_range_succ];push_cast;ring

private theorem mul_X (M j : ℕ) : (j:ℚ)*X M j^2=(M:ℚ)*X M j := by
  by_cases h : j=0
  · simp [X,h]
  · rw [X];field_simp

private theorem sq_X (M j : ℕ) : (j:ℚ)^2*X M j=(M:ℚ)*j := by
  by_cases h : j=0
  · simp [X,h]
  · rw [X];field_simp

theorem sum_theta_y (m : ℕ) :
    ∑ a ∈ range m, (F m a-1)*X m a=1-F m m-QSum m 1 m := by
  have hh (M k : ℕ) : ∑a∈range k, (F M a-1)*X M a=1-F M k-QSum M 1 k := by
    induction k with
    | zero => simp [F,QSum]
    | succ k ih => rw [sum_range_succ,ih,F_next,Q_next,pow_one];ring
  exact hh m m

variable {p : ℕ} [hp : Fact p.Prime]
theorem sum_gamma (r : ℕ) (s1 : O p 3 (QSum (p^r) 1 (p^r))) (s2 : O p 3 (QSum (p^r) 2 (p^r))) :
    O p 3 (∑a∈range (p^r), (G (p^r) a-1)) := by
  set M := p^r
  have h : O p 3 (∑a∈range M, (G M a-1+QSum M 2 a)) :=
    O.sum _ _ (fun i hi => ((prefix_bounds r i (mem_range.mp hi).le).2.2.2).weaken (by decide))
  have pref : (∑a ∈ range M, QSum M 2 a)=((M:ℚ)-1)*QSum M 2 M - (M:ℚ)*QSum M 1 M := by
    simp only [QSum,prefix_sum,mul_X,pow_one,mul_sum]
  rw [sum_add_distrib,pref] at h
  have muls : O p 3 (((M:ℚ)-1)*QSum M 2 M - (M:ℚ)*QSum M 1 M) :=
    (((O.nat p M).sub (by simpa using O.nat p 1)).int_mul s2).sub ((O.nat p M).int_mul s1)
  convert h.sub muls using 1;ring

theorem sum_gamma_next (r : ℕ) (s1 : O p 3 (QSum (p^r) 1 (p^r))) (s2 : O p 3 (QSum (p^r) 2 (p^r))) :
    O p 3 (∑a∈range (p^r), (G (p^r) (a+1)-1)) := by
  set M := p^r
  have hg : O p 3 (G M M-1) := by
    convert ((prefix_bounds r M le_rfl).2.2.2.weaken (by decide : (3:ℤ)≤4)).sub s2 using 1;ring
  have h := (sum_gamma r s1 s2).add hg
  have he (m : ℕ) : (∑a∈range m, (G M (a+1)-1)) + (G M 0-1) =
      ∑ a∈range m, (G M a-1) + (G M m-1) := by
    rw [←sum_range_succ' (fun a => G M a-1),sum_range_succ]
  have hh := he M
  rw [show G M 0=1 by simp [G],sub_self,add_zero] at hh
  rw [hh]
  exact h

theorem sum_theta_weight (r : ℕ) (hr : 1≤r) (h5 : 5≤p)
    (s1 : O p 3 (QSum (p^r) 1 (p^r))) :
    O p 2 (∑a ∈ range (p^r), (2*(a:ℚ)+1)*(F (p^r) (a+1)-1)) := by
  set M := p^r
  have corr : O p 2 (∑a∈range M,(2*(a:ℚ)+1)*(F M (a+1)-1+QSum M 1 (a+1))) := by
    apply O.sum
    intro a ha
    have hcoef : O p 0 (2*(a:ℚ)+1) := by exact_mod_cast O.nat p (2*a+1)
    exact hcoef.int_mul (prefix_bounds r (a+1) (mem_range.mp ha)).2.1
  have hsum : (∑ a∈range M, (2*(a:ℚ)+1)*QSum M 1 (a+1)) =
      (M:ℚ)^2*QSum M 1 M - (M:ℚ)*(∑a∈range M,(a:ℚ)) := by
    simp only [QSum,pow_one]
    rw [square_weighted_prefix]
    simp only [sq_X,mul_sum]
  have hm : O p 1 (M:ℚ) := by simpa [M] using ((O.prime p).pow r).weaken (by omega : 1≤(r:ℤ)*1)
  have hlast : O p 2 ((M:ℚ)*(∑a∈range M,(a:ℚ))) := by
    have hh := sum_range_id_mul_two M
    have e := congrArg (Nat.castRingHom ℚ) hh
    simp only [map_mul,map_sum,Nat.coe_castRingHom,Nat.cast_ofNat] at e
    have hi := O.inv_nat (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    convert ((hm.pow 2).mul_int (O.nat p (M-1))).mul_int hi using 1
    push_cast;linear_combination (M:ℚ)/2*e
  simp only [mul_add,sum_add_distrib,hsum] at corr
  have hwhole := ((O.nat p M).pow 2).int_mul (s1.weaken (by decide : (2:ℤ)≤3))
  convert corr.sub (hwhole.sub hlast) using 1;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
def Kcore (y f g : ℚ) := 5*(1-y)^2*g^2-1+4*y*f+2*(1+y)*f*(g-1)
def C (f g : ℚ) := 5*g^2-1+2*f*(g-1)
def D (f g : ℚ) := -10*g^2+4*f+2*f*(g-1)
def E (z h l : ℚ) := 5*z^2-4*z*h-12*l

theorem kernel_expand {p : ℕ} [Fact p.Prime] {r : ℤ} (hr : 2≤r)
    {n z t g w v h l : ℚ}
    (hn : O p r n) (ht : O p 1 t) (hg : O p 2 g) (hw : O p (2*r) w) (hv : O p (4*r) v)
    (iz : O p 0 z) (ih : O p 0 h) (il : O p 0 l) :
    O p (r+3) (Kcore (n*z) ((1+t)*(1-n*h+w)) ((1+g)*(1-n^2*l+v)) -
      (C (1+t) (1+g) +n*(z*D (1+t) (1+g)-2*(1+t)*g*h)+n^2*E z h l)) := by
  have in_ := hn.weaken (by omega : 0≤r)
  have it := ht.weaken (by omega : 0≤(1:ℤ))
  have ig := hg.weaken (by omega : 0≤(2:ℤ))
  have iw := hw.weaken (by omega : 0≤2*r)
  have iv := hv.weaken (by omega : 0≤4*r)
  let a0 : ℚ := (12 + (2 * w) + (5 * v) + (g * (22 + (2 * w) + (10 * v) + (g * (10 + (5 * v))))) + (n * (((-18) * z) + ((-2) * h) + (g * (((-38) * z) + ((-2) * h) + (g * (((-20) * z) + ((-10) * v * z))) + ((-20) * v * z) + (2 * w * z))) + (n * (((-10) * l) + (g * (((-20) * l) + (g * (((-10) * l) + (10 * (z ^ 2)) + (5 * v * (z ^ 2)))) + (z * (((-2) * h) + (20 * z))) + (10 * v * (z ^ 2)))) + (n * ((g * ((40 * l * z) + (20 * g * l * z))) + (n * ((g * (((-20) * l * (z ^ 2)) + ((-10) * g * l * (z ^ 2)))) + ((-10) * l * (z ^ 2)))) + (20 * l * z))) + (t * (((-2) * h * z) + ((-2) * g * h * z))) + (z * (((-2) * h) + (10 * z))) + (5 * v * (z ^ 2)))) + (t * (((-2) * h) + (2 * z) + (g * (((-2) * h) + (2 * z) + (2 * w * z))) + (2 * w * z))) + ((-10) * v * z) + (2 * w * z))) + (t * (2 + (2 * w) + (g * (2 + (2 * w))))))
  have ha0 : O p 0 a0 := ((((((show O p 0 (12:ℚ) from by exact_mod_cast O.integer p (12:ℤ)).add ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw)).add ((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int iv)).add (ig.mul_int ((((show O p 0 (22:ℚ) from by exact_mod_cast O.integer p (22:ℤ)).add ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw)).add ((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).mul_int iv)).add (ig.mul_int ((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).add ((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int iv)))))).add (in_.mul_int ((((((((show O p 0 (-18:ℚ) from by exact_mod_cast O.integer p (-18:ℤ)).mul_int iz).add ((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih)).add (ig.mul_int ((((((show O p 0 (-38:ℚ) from by exact_mod_cast O.integer p (-38:ℤ)).mul_int iz).add ((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih)).add (ig.mul_int (((show O p 0 (-20:ℚ) from by exact_mod_cast O.integer p (-20:ℤ)).mul_int iz).add (((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int iv).mul_int iz)))).add (((show O p 0 (-20:ℚ) from by exact_mod_cast O.integer p (-20:ℤ)).mul_int iv).mul_int iz)).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw).mul_int iz)))).add (in_.mul_int (((((((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int il).add (ig.mul_int (((((show O p 0 (-20:ℚ) from by exact_mod_cast O.integer p (-20:ℤ)).mul_int il).add (ig.mul_int ((((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int il).add ((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))).add (((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int iv).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))))).add (iz.mul_int (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih).add ((show O p 0 (20:ℚ) from by exact_mod_cast O.integer p (20:ℤ)).mul_int iz)))).add (((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).mul_int iv).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))))).add (in_.mul_int (((ig.mul_int ((((show O p 0 (40:ℚ) from by exact_mod_cast O.integer p (40:ℤ)).mul_int il).mul_int iz).add ((((show O p 0 (20:ℚ) from by exact_mod_cast O.integer p (20:ℤ)).mul_int ig).mul_int il).mul_int iz))).add (in_.mul_int ((ig.mul_int ((((show O p 0 (-20:ℚ) from by exact_mod_cast O.integer p (-20:ℤ)).mul_int il).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2)).add ((((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int ig).mul_int il).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2)))).add (((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int il).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))))).add (((show O p 0 (20:ℚ) from by exact_mod_cast O.integer p (20:ℤ)).mul_int il).mul_int iz)))).add (it.mul_int ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih).mul_int iz).add ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ig).mul_int ih).mul_int iz)))).add (iz.mul_int (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih).add ((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).mul_int iz)))).add (((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int iv).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))))).add (it.mul_int (((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih).add ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iz)).add (ig.mul_int ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih).add ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iz)).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw).mul_int iz)))).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw).mul_int iz)))).add (((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int iv).mul_int iz)).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw).mul_int iz)))).add (it.mul_int (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).add ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw)).add (ig.mul_int ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).add ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int iw))))))
  let a1 : ℚ := ((4 * z) + (n * (((-2) * l) + (n * ((t * (((-2) * l * z) + ((-2) * g * l * z))) + ((-2) * l * z) + ((-2) * g * l * z))) + (t * (((-2) * l) + ((-2) * g * l))) + ((-2) * g * l))) + (t * ((4 * z) + (2 * g * z))) + (2 * g * z))
  have ha1 : O p 0 a1 := (((((show O p 0 (4:ℚ) from by exact_mod_cast O.integer p (4:ℤ)).mul_int iz).add (in_.mul_int (((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).add (in_.mul_int (((it.mul_int ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).mul_int iz).add ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ig).mul_int il).mul_int iz))).add (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).mul_int iz)).add ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ig).mul_int il).mul_int iz)))).add (it.mul_int (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).add (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ig).mul_int il)))).add (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ig).mul_int il)))).add (it.mul_int (((show O p 0 (4:ℚ) from by exact_mod_cast O.integer p (4:ℤ)).mul_int iz).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ig).mul_int iz)))).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ig).mul_int iz))
  let a2 : ℚ := (2 + (2 * t))
  have ha2 : O p 0 a2 := ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).add ((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int it))
  let a3 : ℚ := ((g * ((2 * h * l) + (38 * l * z) + (20 * g * l * z))) + (n * ((5 * (l ^ 2)) + (g * ((10 * (l ^ 2)) + (g * ((5 * (l ^ 2)) + ((-10) * l * (z ^ 2)))) + (z * (((-20) * l * z) + (2 * h * l))))) + (n * ((g * (((-20) * z * (l ^ 2)) + ((-10) * g * z * (l ^ 2)))) + (n * ((g * ((10 * (l ^ 2) * (z ^ 2)) + (5 * g * (l ^ 2) * (z ^ 2)))) + (5 * (l ^ 2) * (z ^ 2)))) + ((-10) * z * (l ^ 2)))) + (t * ((2 * h * l * z) + (2 * g * h * l * z))) + (z * (((-10) * l * z) + (2 * h * l))))) + (t * ((g * (((-2) * l * z) + (2 * h * l))) + ((-2) * l * z) + (2 * h * l))) + (2 * h * l) + (18 * l * z))
  have ha3 : O p 0 a3 := (((((ig.mul_int (((((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ih).mul_int il).add (((show O p 0 (38:ℚ) from by exact_mod_cast O.integer p (38:ℤ)).mul_int il).mul_int iz)).add ((((show O p 0 (20:ℚ) from by exact_mod_cast O.integer p (20:ℤ)).mul_int ig).mul_int il).mul_int iz))).add (in_.mul_int ((((((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)).add (ig.mul_int ((((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)).add (ig.mul_int (((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)).add (((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int il).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))))).add (iz.mul_int ((((show O p 0 (-20:ℚ) from by exact_mod_cast O.integer p (-20:ℤ)).mul_int il).mul_int iz).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ih).mul_int il)))))).add (in_.mul_int (((ig.mul_int ((((show O p 0 (-20:ℚ) from by exact_mod_cast O.integer p (-20:ℤ)).mul_int iz).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)).add ((((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int ig).mul_int iz).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)))).add (in_.mul_int ((ig.mul_int ((((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2)).add ((((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int ig).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2)))).add (((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2)).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))))).add (((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int iz).mul_int (show O p 0 (l ^ 2) from by simpa using (il).pow 2))))).add (it.mul_int (((((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ih).mul_int il).mul_int iz).add (((((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ig).mul_int ih).mul_int il).mul_int iz)))).add (iz.mul_int ((((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int il).mul_int iz).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ih).mul_int il)))))).add (it.mul_int (((ig.mul_int ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).mul_int iz).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ih).mul_int il))).add (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).mul_int iz)).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ih).mul_int il)))).add (((show O p 0 (2:ℚ) from by exact_mod_cast O.integer p (2:ℤ)).mul_int ih).mul_int il)).add (((show O p 0 (18:ℚ) from by exact_mod_cast O.integer p (18:ℤ)).mul_int il).mul_int iz))
  let a4 : ℚ := (((-2) * l) + (g * (((-2) * l) + ((-2) * h * z))) + ((-4) * h * z))
  have ha4 : O p 0 a4 := ((((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).add (ig.mul_int (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int il).add (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih).mul_int iz)))).add (((show O p 0 (-4:ℚ) from by exact_mod_cast O.integer p (-4:ℤ)).mul_int ih).mul_int iz))
  let a5 : ℚ := (((-22) * l) + (g * (((-10) * l) + (5 * (z ^ 2)))) + (z * (((-2) * h) + (10 * z))))
  have ha5 : O p 0 a5 := ((((show O p 0 (-22:ℚ) from by exact_mod_cast O.integer p (-22:ℤ)).mul_int il).add (ig.mul_int (((show O p 0 (-10:ℚ) from by exact_mod_cast O.integer p (-10:ℤ)).mul_int il).add ((show O p 0 (5:ℚ) from by exact_mod_cast O.integer p (5:ℤ)).mul_int (show O p 0 (z ^ 2) from by simpa using (iz).pow 2))))).add (iz.mul_int (((show O p 0 (-2:ℚ) from by exact_mod_cast O.integer p (-2:ℤ)).mul_int ih).add ((show O p 0 (10:ℚ) from by exact_mod_cast O.integer p (10:ℤ)).mul_int iz))))
  have eqn : (Kcore (n*z) ((1+t)*(1-n*h+w)) ((1+g)*(1-n^2*l+v)) - (C (1+t) (1+g)+n*(z*D (1+t) (1+g)-2*(1+t)*g*h)+n^2*E z h l)) = (v * a0) + ((n * w) * a1) + ((g * w) * a2) + ((n ^ 3) * a3) + ((t * (n ^ 2)) * a4) + ((g * (n ^ 2)) * a5) := by
    change (Kcore (n*z) ((1+t)*(1-n*h+w)) ((1+g)*(1-n^2*l+v)) - (C (1+t) (1+g) +n*(z*D (1+t) (1+g)-2*(1+t)*g*h)+n^2*E z h l)) = _
    dsimp only [Kcore,C,D,E,a0,a1,a2,a3,a4,a5];ring
  rw [eqn]
  have b0 : O p (r+3) (v * a0) := (hv.weaken (by omega)).mul_int ha0
  have b1 : O p (r+3) ((n * w) * a1) := ((hn.mul hw).weaken (by omega)).mul_int ha1
  have b2 : O p (r+3) ((g * w) * a2) := ((hg.mul hw).weaken (by omega)).mul_int ha2
  have b3 : O p (r+3) ((n ^ 3) * a3) := ((hn.pow 3).weaken (by omega)).mul_int ha3
  have b4 : O p (r+3) ((t * (n ^ 2)) * a4) := ((ht.mul (hn.pow 2)).weaken (by omega)).mul_int ha4
  have b5 : O p (r+3) ((g * (n ^ 2)) * a5) := ((hg.mul (hn.pow 2)).weaken (by omega)).mul_int ha5
  exact (((((b0.add b1).add b2).add b3).add b4).add b5)
end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

def block (p a : ℕ) (f : ℕ → ℚ) := ∑ i ∈ range (p-1), f (p*a+(i+1))
def blockMoment (p a d : ℕ) := block p a (fun j => ((j:ℚ)⁻¹)^d)

theorem block_step (p a : ℕ) (hp : 0<p) (f : ℕ → ℚ) :
    ∑ j ∈ UnitsBelow p (p*(a+1)),f j =
    (∑ j ∈ UnitsBelow p (p*a),f j)+block p a f := by
  have ho := split_sum hp (cutoff_exact (a:=a+1) hp) f
  have h := split_sum hp (cutoff_exact (a:=a) hp) f
  have hb : (∑ i ∈ range p, f (p*a+i))=block p a f+f (p*a) := by
    conv_lhs => arg 1;rw [←Nat.sub_add_cancel hp]
    rw [sum_range_succ'];simp [block]
  rw [Nat.mul_succ,sum_range_add,h,hb,sum_range_succ] at ho
  linear_combination -ho

theorem blockMoment_step {p : ℕ} (hp : 0<p) (a d : ℕ) :
    L p d (p*(a+1))=L p d (p*a)+blockMoment p a d := block_step p a hp _

theorem blockMoment_sum {p : ℕ} (hp : 0<p) (M d : ℕ) :
    (∑ a∈range M,blockMoment p a d)=L p d (p*M) := by
  induction M with
  | zero => simp [L,UnitsBelow]
  | succ M ih => rw [sum_range_succ,ih,blockMoment_step hp]

theorem unit_prefix {p : ℕ} (hp : 0<p) (a s : ℕ) (hs : s≤p) (f : ℕ → ℚ) :
    (∑ j ∈ UnitsBelow p (p*a+s),f j) =
      (∑ j ∈ UnitsBelow p (p*a),f j) + ∑ i ∈ range (s-1), f (p*a+(i+1)) := by
  by_cases hz : s=0
  · simp [hz]
  have h := split_sum hp (cutoff_inside (Nat.pos_of_ne_zero hz) hs (a:=a)) f
  have full := split_sum hp (cutoff_exact (a:=a) hp) f
  have hb : (∑ i ∈ range s, f (p*a+i))=(∑ i ∈ range (s-1),f (p*a+(i+1)))+f (p*a) := by
    conv_lhs => arg 1;rw [←Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
    rw [sum_range_succ'];simp
  rw [sum_range_add,full,hb,sum_range_succ] at h
  linear_combination -h

theorem all_blocks {p : ℕ} (hp : 0<p) (M : ℕ) (f : ℕ → ℚ) :
    ∑i∈range (p*M),f i=(∑a∈range M,f (p*a)) + ∑a∈range M,block p a f := by
  rw [block_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro a ha
  conv_lhs => arg 1;rw [←Nat.sub_add_cancel hp]
  rw [sum_range_succ'];simp [block,add_comm]

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

def deltaLin (y f g : ℚ) := 10*g^2*y-5*g^2*y^3+2*f*((g-1)+g*y-g*y^2)

theorem C_step (N a : ℕ) :
    C (F N (a+1)) (G N (a+1))-C (F N a) (G N a) =
      -X N a * deltaLin (X N a) (F N a) (G N a) := by
  rw [F_next,G_next];unfold C deltaLin;ring

theorem product_parts (b c : ℕ → ℚ) (m : ℕ) :
    ∑a∈range m, c (a+1)*(b (a+1)-b a) =
    c m*b m - c 0*b 0 - ∑a∈range m,(c (a+1)-c a)*b a := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,sum_range_succ];ring

def J (p k : ℕ) := L p 2 k / (k:ℚ)

theorem CX_sum {p : ℕ} [hp : Fact p.Prime] (M : ℕ) :
    (∑a∈range M, C (F M (a+1)) (G M (a+1))*blockMoment p a 2) =
    (p*M:ℕ)*(C (F M M) (G M M)*J p (p*M) +
     ∑ a∈range M, deltaLin (X M a) (F M a) (G M a)*J p (p*a)) := by
  have hh (a : ℕ) : blockMoment p a 2=L p 2 (p*(a+1))-L p 2 (p*a) := by rw [blockMoment_step hp.out.pos];ring
  simp only [hh]
  rw [product_parts (fun a => L p 2 (p*a)) (fun a => C (F M a) (G M a))]
  simp only [C_step,Nat.mul_zero,L,UnitsBelow,range_zero,filter_empty,sum_empty,mul_zero,sub_zero]
  change C _ _*L p 2 (p*M) - ∑a∈range M, (-X M a)*deltaLin (X M a) (F M a) (G M a)*L p 2 (p*a) = _
  rw [mul_add,mul_sum]
  have times (k:ℕ) : (k:ℚ)*J p k = L p 2 k := by
    by_cases h : k=0
    · simp [h,J,L,UnitsBelow]
    · unfold J;field_simp
  rw [←times (p*M)]
  have localEq (a:ℕ) : (-(X M a))*deltaLin (X M a) (F M a) (G M a)*L p 2 (p*a) =
      -((p*M:ℕ)*(deltaLin (X M a) (F M a) (G M a)*J p (p*a))) := by
    by_cases h:a=0
    · simp [h,X,F,G,J,L,UnitsBelow,deltaLin]
    · rw [←times (p*a),X]
      push_cast
      field_simp
  simp only [localEq,sum_neg_distrib,sub_neg_eq_add]
  ring

variable {p : ℕ} [hp : Fact p.Prime]
private theorem number (k:ℕ) : O p 0 (k:ℚ) := O.nat p k

theorem delta_approx {y f g : ℚ} (hy : O p 1 y) (ht : O p 1 (f-1)) (hg : O p 2 (g-1)) :
    O p 3 (deltaLin y f g-(12*y+2*(f-1)*y-2*y^2+2*(g-1))) := by
  have one : O p 0 1 := by simpa using number (p:=p) 1
  have ii {a : ℚ} {e : ℤ} (ha : O p e (a-1)) (he : 0≤e) : O p 0 a := by
    convert (ha.weaken he).add one using 1;ring
  have f0 := ii ht (by decide)
  have g0 := ii hg (by decide)
  have fg : O p 1 (f*g-1) := by
    convert ht.add ((f0.int_mul hg).weaken (by decide : (1:ℤ)≤2)) using 1;ring
  have iden : deltaLin y f g-(12*y+2*(f-1)*y-2*y^2+2*(g-1)) =
    (g-1)*y*(10*(g+1)+2*f)-5*g^2*y^3-2*(f*g-1)*y^2+2*(f-1)*(g-1) := by
    unfold deltaLin;ring
  rw [iden]
  have hA : O p 0 (10*(g+1)+2*f) := (by simpa using (number (p:=p) 10).mul_int (g0.add one)
    : O p 0 (10*(g+1))) |>.add (by simpa using (number (p:=p) 2).mul_int f0)
  have hB : O p 3 (5*g^2*y^3) := by simpa using ((number (p:=p) 5).mul_int (g0.pow 2)).int_mul (hy.pow 3)
  have hC : O p 3 (2*(f*g-1)*y^2) := by simpa using ((number (p:=p) 2).int_mul fg).mul (hy.pow 2)
  have hD : O p 3 (2*(f-1)*(g-1)) := by simpa using ((number (p:=p) 2).int_mul ht).mul hg
  exact ((((hg.mul hy).mul_int hA).sub hB).sub hC).add hD

theorem delta_sum {m : ℕ} (hodd : Odd (p^m)) (s1 : O p 3 (QSum (p^m) 1 (p^m)))
    (s2 : O p 3 (QSum (p^m) 2 (p^m))) :
    O p 3 (∑a∈range (p^m),deltaLin (X (p^m) a) (F (p^m) a) (G (p^m) a)) := by
  set M := p^m
  have ht : O p 3 (∑a∈range M, (F M a-1)*X M a) := by
    rw [sum_theta_y,F_full hodd,sub_self,zero_sub];exact s1.neg
  have h := O.sum (range M) _ (fun i hi => delta_approx (X_ord (mem_range.mp hi))
    (prefix_bounds m i (mem_range.mp hi).le).1 (prefix_bounds m i (mem_range.mp hi).le).2.2.1)
  simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,←mul_sum] at h
  have zz : O p 3 (12*(∑ i∈range M, X M i)+2*(∑ i∈range M,(F M i-1)*X M i)-
              2*(∑ i∈range M,X M i^2)+2*(∑i∈range M,(G M i-1))) := by
    apply O.add
    · apply O.sub
      · apply O.add
        · simpa [QSum] using (number (p:=p) 12).int_mul s1
        · simpa using (number (p:=p) 2).int_mul ht
      · simpa [QSum] using (number (p:=p) 2).int_mul s2
    · exact (number (p:=p) 2).int_mul (sum_gamma m s1 s2)
  simp only [sum_sub_distrib] at zz
  convert h.add zz using 1
  dsimp only [M];ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private theorem integral_f {a : ℚ} {e:ℤ} (h : O p e (a-1)) (he : 0≤e) : O p 0 a := by
  convert (h.weaken he).add (O.nat p 1) using 1;push_cast;ring

private theorem delta_B {B y q N f g : ℚ} (hB : O p (-1) B) (hBN : O p 2 (B*N))
   (hy : O p 1 y) (hq : O p 1 q) (hxy : y*q=N) (hf : O p 0 f) (hg : O p 2 (g-1)) :
   O p 3 (B*q^2*deltaLin y f g) := by
  have g0 := integral_f hg (by decide)
  have y0 := hy.weaken (by decide : (0:ℤ)≤1)
  let v := 10*g^2-5*g^2*y^2+2*f*g-2*f*g*y
  have dv : O p 0 v := by
    dsimp [v]
    have a : O p 0 (10*g^2) := (O.nat p 10).mul_int (by simpa using g0.pow 2)
    have b : O p 0 (5*g^2*y^2) := ((O.nat p 5).mul_int (by simpa using g0.pow 2)).mul_int (by simpa using y0.pow 2)
    have c : O p 0 (2*f*g) := ((O.nat p 2).mul_int hf).mul_int g0
    exact ((a.sub b).add c).sub (c.mul_int y0)
  have hγ := ((hB.mul (hq.pow 2)).mul hg).mul_int ((O.nat p 2).mul_int hf)
  have hmain := ((hBN.mul hq).mul_int dv).add hγ
  convert hmain using 1
  · norm_num
  · rw [←hxy];dsimp [v,deltaLin];push_cast;ring

theorem quadratic_shell {m : ℕ} (hr : 1 ≤ m) (ho : Odd (p^m)) (A B : ℚ)
    (hA : O p 0 A) (hB : O p (-1) B) (hBN : O p 2 (B*((p*p^m:ℕ):ℚ)))
    (hJ : ∀ a : ℕ, 0<a → O p 3 (J p (p*a)-A-B*((p*a:ℕ):ℚ)^2))
    (s1 : O p 3 (QSum (p^m) 1 (p^m))) (s2 : O p 3 (QSum (p^m) 2 (p^m))) :
    O p (3*((m:ℤ)+1)+3)
       (((p*p^m:ℕ):ℚ)^2*(∑a∈range (p^m),C (F (p^m) (a+1)) (G (p^m) (a+1))*blockMoment p a 2)
       -4*((p*p^m:ℕ):ℚ)^2*L p 2 (p*p^m)) := by
  set M := p^m
  set N := p*M
  have hN : O p ((m:ℤ)+1) (N:ℚ) := by simpa [N,M,pow_succ',mul_add] using (O.prime p).pow (m+1)
  have gate (a:ℕ) (ha : a∈range M) :
      O p 3 ((J p (p*a)-A)*deltaLin (X M a) (F M a) (G M a)) := by
    by_cases hz:a=0
    · simp [hz,X,F,G,deltaLin]
    have q0 : O p 1 ((p*a:ℕ):ℚ) := by simpa using (O.prime p).mul_int (O.nat p a)
    have hy := X_ord (mem_range.mp ha)
    obtain ⟨ft,_,gt,_⟩ := prefix_bounds m a (mem_range.mp ha).le
    have hf := integral_f ft (by decide)
    have eq : X M a * ((p*a:ℕ):ℚ) = (N:ℚ) := by unfold X N;push_cast;field_simp
    have e := delta_B hB hBN hy q0 eq hf gt
    have dint : O p 0 (deltaLin (X M a) (F M a) (G M a)) := by
      have dd := delta_approx hy ft gt
      have y0 := hy.weaken (by decide : (0:ℤ)≤1)
      have f0 := ft.weaken (by decide : (0:ℤ)≤1)
      have g0 := gt.weaken (by decide : (0:ℤ)≤2)
      have short : O p 0 (12*X M a+2*(F M a-1)*X M a-2*X M a^2+2*(G M a-1)) :=
        ((((O.nat p 12).mul_int y0).add (((O.nat p 2).mul_int f0).mul_int y0)).sub
          ((O.nat p 2).mul_int (by simpa using y0.pow 2))).add ((O.nat p 2).mul_int g0)
      convert (dd.weaken (by decide : (0:ℤ)≤3)).add short using 1;ring
    convert ((hJ a (Nat.pos_of_ne_zero hz)).mul_int dint).add e using 1;ring
  have total := O.sum (range M) _ gate
  simp only [sub_mul,sum_sub_distrib,←mul_sum] at total
  have summ : O p 3 (∑a∈range M, deltaLin (X M a) (F M a) (G M a)*J p (p*a)) := by
    convert total.add (hA.int_mul (delta_sum ho s1 s2)) using 1
    simp only [mul_comm (J p _)];ring
  have bds := prefix_bounds m M le_rfl
  have g3 : O p 3 (G M M-1) := by
    convert (bds.2.2.2.weaken (by decide : (3:ℤ)≤4)).sub s2 using 1;ring
  have c3 : O p 3 (C (F M M) (G M M)-4) := by
    have ef := integral_f bds.1 (by decide)
    have eg := integral_f g3 (by decide)
    have co := ((O.nat p 5).mul_int (eg.add (O.nat p 1))).add ((O.nat p 2).mul_int ef)
    convert g3.mul_int co using 1;unfold C;push_cast;ring
  have j0 : O p 0 (J p N) := by
    have hq := (hN.weaken (by omega : 1≤(m:ℤ)+1)).pow 2
    have mpos : 0<M := pow_pos hp.out.pos _
    have e := ((hJ M mpos).weaken (by decide : (0:ℤ)≤3)).add
      (hA.add ((hB.mul hq).weaken (by decide)))
    convert e using 1;ring
  have cc := (hN.pow 3).mul ((c3.mul_int j0).add summ)
  rw [CX_sum]
  have eq : (N:ℚ)*J p N = L p 2 N := by
    unfold J
    have nz : (N:ℚ)≠0 := by exact_mod_cast Nat.mul_ne_zero hp.out.ne_zero (pow_ne_zero _ hp.out.ne_zero)
    field_simp
  convert cc using 1
  · push_cast;ring
  · change (N:ℚ)^2*((N:ℚ)*_) - 4*(N:ℚ)^2*L p 2 N=_
    rw [←eq];ring
end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

/-- Pairing reciprocal moments at a unit and its complement leaves five powers of q. -/
theorem first_moment_pair (q j : ℚ) (hj : j ≠ 0) (hc : q-j ≠ 0) :
    ((1/j) + 1/(q-j))/2 + q*((1/j)^2 + (1/(q-j))^2)/4
      - q^3*((1/j)^4 + (1/(q-j))^4)/8 =
    -q^5*(q-2*j)^2/(8*j^4*(q-j)^4) := by
  field_simp
  <;> ring

/-- The cubic moment reflection needed in the complete p-block. -/
theorem third_moment_pair (q j : ℚ) (hj : j ≠ 0) (hc : q-j ≠ 0) :
    ((1/j)^3 + (1/(q-j))^3)/2 + 3*q*((1/j)^4 + (1/(q-j))^4)/4 =
    q^3*(10*j^2-10*j*q+3*q^2)/(4*j^4*(q-j)^4) := by
  field_simp
  <;> ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

lemma unitsBelow_mem {p k j : ℕ} :
    j ∈ UnitsBelow p k ↔ j<k ∧ ¬p∣j := by simp [UnitsBelow]

lemma unitsBelow_complement {p k j : ℕ} (hk : p ∣ k) (hj : j ∈ UnitsBelow p k) :
    k-j ∈ UnitsBelow p k := by
  obtain ⟨hj,hu⟩ := unitsBelow_mem.mp hj
  have hpos : j ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  exact unitsBelow_mem.mpr ⟨by omega, fun hd => hu ((Nat.dvd_sub_iff_right hj.le hk).mp hd)⟩

lemma unitsBelow_reflect (p k : ℕ) (hk : p ∣ k) (f : ℕ → ℚ) :
    ∑ j ∈ UnitsBelow p k, f (k-j) = ∑ j ∈ UnitsBelow p k, f j := by
  apply sum_nbij' (fun j => k-j) (fun j => k-j)
  · exact fun _ => unitsBelow_complement hk
  · exact fun _ => unitsBelow_complement hk
  · intro j hj
    have := (unitsBelow_mem.mp hj).1
    omega
  · intro j hj
    have := (unitsBelow_mem.mp hj).1
    omega
  · intro a _
    rfl

lemma unitsBelow_pair (p k : ℕ) (hk : p ∣ k) (f : ℕ → ℚ) :
    ∑ j ∈ UnitsBelow p k, ((f j + f (k-j))/2) = ∑ j ∈ UnitsBelow p k, f j := by
  rw [← sum_div, sum_add_distrib, unitsBelow_reflect _ _ hk]
  ring

lemma L_first_reflection (p k : ℕ) (hk : p ∣ k) :
    L p 1 k + (k:ℚ) * L p 2 k / 2 - (k:ℚ)^3 * L p 4 k / 4 =
      ∑ j ∈ UnitsBelow p k,
        -(k:ℚ)^5 * ((k:ℚ)-2*j)^2 / (8*(j:ℚ)^4*((k:ℚ)-j)^4) := by
  unfold L
  conv_lhs =>
    rw [← unitsBelow_pair p k hk (fun j => ((j:ℚ)⁻¹)^1),
        ← unitsBelow_pair p k hk (fun j => ((j:ℚ)⁻¹)^2),
        ← unitsBelow_pair p k hk (fun j => ((j:ℚ)⁻¹)^4)]
  rw [mul_sum, mul_sum, sum_div, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj, hu⟩ := unitsBelow_mem.mp hj
  have h0 : j ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hc : (k:ℚ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj.ne')
  have he := first_moment_pair k j (by exact_mod_cast h0) hc
  rw [Nat.cast_sub hj.le]
  simp only [pow_one,one_div] at he ⊢
  linarith only [he]

lemma L_third_reflection (p k : ℕ) (hk : p ∣ k) :
    L p 3 k + 3*(k:ℚ)*L p 4 k/2 =
      ∑ j ∈ UnitsBelow p k, (k:ℚ)^3 *
        (10*(j:ℚ)^2-10*j*k+3*(k:ℚ)^2)/(4*(j:ℚ)^4*((k:ℚ)-j)^4) := by
  unfold L
  conv_lhs =>
    rw [← unitsBelow_pair p k hk (fun j => ((j:ℚ)⁻¹)^3),
        ← unitsBelow_pair p k hk (fun j => ((j:ℚ)⁻¹)^4)]
  rw [mul_sum, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj, hu⟩ := unitsBelow_mem.mp hj
  have h0 : j ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hc : (k:ℚ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj.ne')
  have he := third_moment_pair k j (by exact_mod_cast h0) hc
  rw [Nat.cast_sub hj.le]
  simp only [one_div] at he ⊢
  linarith only [he]

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

lemma order_power_zero {p : ℕ} [Fact p.Prime] {x : ℚ} (h : O p 0 x) (d : ℕ) :
    O p 0 (x^d) := by simpa using h.pow d

lemma order_pow_sub {p : ℕ} [Fact p.Prime] {e : ℤ} {x y : ℚ}
    (hx : O p 0 x) (hy : O p 0 y) (hxy : O p e (x-y)) (d : ℕ) :
    O p e (x^d-y^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show x^(d+1)-y^(d+1) = (x-y)*x^d + y*(x^d-y^d) by ring]
    exact (hxy.mul_int (order_power_zero hx d)).add (hy.int_mul ih)

lemma inv_nat_order_sub {p a b : ℕ} [Fact p.Prime] {e : ℤ}
    (ha : ¬p∣a) (hb : ¬p∣b) (h : O p e ((a:ℚ)-b)) :
    O p e ((a:ℚ)⁻¹-(b:ℚ)⁻¹) := by
  have ha0 : (a:ℚ)≠0 := by exact_mod_cast (fun h => ha (h ▸ dvd_zero p) : a ≠ 0)
  have hb0 : (b:ℚ)≠0 := by exact_mod_cast (fun h => hb (h ▸ dvd_zero p) : b ≠ 0)
  rw [show (a:ℚ)⁻¹-(b:ℚ)⁻¹ = -((a:ℚ)-b)*(a:ℚ)⁻¹*(b:ℚ)⁻¹ by field_simp; ring]
  exact (h.neg.mul_int (O.inv_nat a ha)).mul_int (O.inv_nat b hb)

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower

def unitModel (p N M a k : ℕ) : ℚ :=
  let z := (k:ℚ)⁻¹
  let f := F M (a+1)
  let g := G M (a+1)
  let h := L p 1 k
  let l := L p 2 k
  (N:ℚ)^2*z^2*(C f g+(N:ℚ)*(z*D f g-2*f*(g-1)*h)+(N:ℚ)^2*E z h l)

theorem omitted_point {p : ℕ} [hp : Fact p.Prime] (m a s : ℕ) (hm : 1 ≤ m)
    (ha : a<p^m) (hs : 0<s) (hsp : s<p) :
    O p (3*((m:ℤ)+1)+3) (K (X (p^(m+1)) (p*a+s)) (F (p^(m+1)) (p*a+s))
      (G (p^(m+1)) (p*a+s)) - unitModel p (p^(m+1)) (p^m) a (p*a+s)) := by
  let N := p^(m+1)
  let M := p^m
  let k := p*a+s
  have nu : ¬p∣k := by
    dsimp [k];rw [Nat.dvd_add_right (dvd_mul_right p a)]
    exact Nat.not_dvd_of_pos_of_lt hs hsp
  have hu := O.inv_nat k nu
  have hh := L_integral (p:=p) 1 k
  have hl := L_integral (p:=p) 2 k
  have hN : O p ((m:ℤ)+1) (N:ℚ) := by simpa [N] using (O.prime p).pow (m+1)
  have pf := prefix_bounds m (a+1) ha
  have pu := PU_bounds (p:=p) (m+1) k
  have fw : O p (2*((m:ℤ)+1)) (FU p N k-1+(N:ℚ)*L p 1 k) := by simpa [N] using pu.1
  have gw : O p (4*((m:ℤ)+1)) (GU p N k-1+(N:ℚ)^2*L p 2 k) := by simpa [N] using pu.2
  have step := kernel_expand (by omega : 2≤(m:ℤ)+1) hN pf.1 pf.2.2.1 fw gw hu hh hl
  have eqN : N=p*M := pow_succ' p m
  have sf : F N k = F M (a+1)*FU p N k := by
    rw [eqN,F_split hp.out.pos (cutoff_inside hs hsp.le)]
  have sg : G N k = G M (a+1)*GU p N k := by
    rw [eqN,G_split hp.out.pos (cutoff_inside hs hsp.le)]
  have hh1 (A : ℚ) : 1+(A-1)=A := by ring
  have hh2 (A B : ℚ) : 1-A+(B-1+A)=B := by ring
  simp only [hh1,hh2,←sf,←sg] at step
  have coeff := ((hN.pow 2).mul_int (hu.pow 2)).mul step
  convert coeff using 1
  · push_cast;ring
  · change K (X N k) (F N k) (G N k) - unitModel p N M a k = _
    rw [sf,sg]
    simp only [X,unitModel,div_eq_mul_inv,K,Kcore,C,D,E,M]
    ring
end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem mult_error {x y z w : ℚ} {e : ℤ} (hy : O p 0 y) (hz : O p 0 z)
    (hxz : O p e (x-z)) (hyw : O p e (y-w)) : O p e (x*y-z*w) := by
  convert (hxz.mul_int hy).add (hz.int_mul hyw) using 1;ring

theorem unit_at (a : ℕ) {s : ℕ} (hs : 0<s) (hsp : s<p) : ¬p∣p*a+s := by
  rw [Nat.dvd_add_right (dvd_mul_right p a)]
  exact Nat.not_dvd_of_pos_of_lt hs hsp

theorem inv_offset (a : ℕ) {s : ℕ} (hs : 0<s) (hsp : s<p) :
    O p 1 (((p*a+s:ℕ):ℚ)⁻¹-(s:ℚ)⁻¹) := by
  apply inv_nat_order_sub (unit_at a hs hsp) (Nat.not_dvd_of_pos_of_lt hs hsp)
  convert (O.prime p).mul_int (O.nat p a) using 1;push_cast;ring

theorem inv_pow_offset (a d : ℕ) {s : ℕ} (hs : 0<s) (hsp : s<p) :
    O p 1 ((((p*a+s:ℕ):ℚ)⁻¹)^d-((s:ℚ)⁻¹)^d) :=
  order_pow_sub (O.inv_nat _ (unit_at a hs hsp)) (O.inv_nat _ (Nat.not_dvd_of_pos_of_lt hs hsp))
    (inv_offset a hs hsp) d

theorem block_residue (a d : ℕ) : O p 1 (blockMoment p a d-L p d p) := by
  have he := blockMoment_step (p:=p) hp.out.pos 0 d
  simp only [zero_add,mul_one,mul_zero,L,UnitsBelow,range_zero,filter_empty,sum_empty] at he
  change L p d p = blockMoment p 0 d at he
  rw [he]
  unfold blockMoment block
  simp only [mul_zero,zero_add,←sum_sub_distrib]
  apply O.sum
  intro i hi
  exact inv_pow_offset a d (by omega) (by have:=mem_range.mp hi;omega)

theorem L_at_multiple (a d : ℕ) (hb : O p 1 (L p d p)) : O p 1 (L p d (p*a)) := by
  rw [←blockMoment_sum hp.out.pos]
  apply O.sum;intro i hi
  convert (block_residue i d).add hb using 1;ring

theorem L_offset (a d : ℕ) {s : ℕ} (hs : s≤p) (hb : O p 1 (L p d p)) :
    O p 1 (L p d (p*a+s)-L p d s) := by
  have h0 := unit_prefix hp.out.pos 0 s hs (fun j => ((j:ℚ)⁻¹)^d)
  simp only [mul_zero,zero_add,UnitsBelow,range_zero,filter_empty,sum_empty] at h0
  rw [L,unit_prefix hp.out.pos a s hs]
  change O p 1 (L p d (p*a) + _ - ∑j∈UnitsBelow p s,((j:ℚ)⁻¹)^d)
  change (∑j∈UnitsBelow p s,((j:ℚ)⁻¹)^d)=_ at h0
  rw [h0]
  have hdiff : O p 1 (∑i∈range (s-1),((((p*a+(i+1):ℕ):ℚ)⁻¹)^d-(((i+1:ℕ):ℚ)⁻¹)^d)) := by
    apply O.sum;intro i hi
    exact inv_pow_offset a d (by omega) (by have:=mem_range.mp hi;omega)
  rw [sum_sub_distrib] at hdiff
  convert (L_at_multiple a d hb).add hdiff using 1;ring

def crossMoment (p a : ℕ) : ℚ := block p a (fun k => ((k:ℚ)⁻¹)^2*L p 1 k)
def fourthMoment (p a : ℕ) : ℚ := block p a (fun k => ((k:ℚ)⁻¹)^2*E (k:ℚ)⁻¹ (L p 1 k) (L p 2 k))

theorem cross_integral (a : ℕ) : O p 0 (crossMoment p a) := by
  unfold crossMoment block;apply O.sum;intro i hi
  exact (order_power_zero (O.inv_nat _ (unit_at a (by omega) (by have := mem_range.mp hi;omega))) 2).mul_int
    (L_integral 1 _)

theorem cross_offset (a : ℕ) (h1 : O p 1 (L p 1 p)) :
    O p 1 (crossMoment p a-crossMoment p 0) := by
  unfold crossMoment block
  simp only [mul_zero,zero_add,←sum_sub_distrib]
  apply O.sum;intro i hi
  have hs : i+1<p := by have := mem_range.mp hi;omega
  have hz := O.inv_nat (p:=p) (i+1) (Nat.not_dvd_of_pos_of_lt (by omega) hs)
  exact mult_error (L_integral 1 _) (order_power_zero hz 2) (inv_pow_offset a 2 (by omega) hs)
    (L_offset a 1 hs.le h1)

private theorem fourth_eq (p a : ℕ) : fourthMoment p a = block p a (fun k =>
    5*((k:ℚ)⁻¹)^4-4*(((k:ℚ)⁻¹)^3*L p 1 k)-12*(((k:ℚ)⁻¹)^2*L p 2 k)) := by
  unfold fourthMoment E block
  apply sum_congr rfl
  intro k _;ring

theorem fourth_offset (a : ℕ) (h1 : O p 1 (L p 1 p)) (h2 : O p 1 (L p 2 p)) :
    O p 1 (fourthMoment p a - fourthMoment p 0) := by
  rw [fourth_eq,fourth_eq]
  unfold block
  simp only [mul_zero,zero_add,←sum_sub_distrib]
  apply O.sum;intro i hi
  have hs : i+1<p := by have := mem_range.mp hi;omega
  have hi0 : O p 0 (((i+1:ℕ):ℚ)⁻¹) := O.inv_nat _ (Nat.not_dvd_of_pos_of_lt (by omega) hs)
  have dd (v d : ℕ) (hd : O p 1 (L p d p)) := mult_error (L_integral d (p*a+(i+1)))
     (order_power_zero hi0 v) (inv_pow_offset a v (s:=i+1) (by omega) hs) (L_offset a d hs.le hd)
  have h5 : O p 0 5 := by simpa using O.nat p 5
  have h4 : O p 0 4 := by simpa using O.nat p 4
  have h12 : O p 0 12 := by simpa using O.nat p 12
  convert ((h5.int_mul (inv_pow_offset a 4 (by omega) hs)).sub (h4.int_mul (dd 3 1 h1))).sub
    (h12.int_mul (dd 2 2 h2)) using 1;ring

theorem fourth_integral (a : ℕ) : O p 0 (fourthMoment p a) := by
  rw [fourth_eq];unfold block;apply O.sum;intro i hi
  have hs : i+1<p := by have := mem_range.mp hi;omega
  have hz := O.inv_nat (p*a+(i+1)) (unit_at a (by omega) hs)
  exact ((by simpa using O.nat p 5 : O p 0 5).int_mul (order_power_zero hz 4) |>.sub
    ((by simpa using O.nat p 4 : O p 0 4).int_mul ((order_power_zero hz 3).mul_int (L_integral 1 _)))).sub
    ((by simpa using O.nat p 12 : O p 0 12).int_mul ((order_power_zero hz 2).mul_int (L_integral 2 _)))

theorem fourth_total {m : ℕ} (hm : 0 < m) (h1 : O p 1 (L p 1 p)) (h2 : O p 1 (L p 2 p)) :
    O p 1 (∑ a∈range (p^m),fourthMoment p a) := by
  have h := O.sum (range (p^m)) _ (fun a _ => fourth_offset a h1 h2)
  rw [sum_sub_distrib] at h
  have hm1 : O p 1 ((p^m:ℕ):ℚ) := by simpa using ((O.prime p).pow m).weaken (by omega : 1≤(m:ℤ)*1)
  convert h.add (hm1.mul_int (fourth_integral 0)) using 1
  simp

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem cubic_shell {m : ℕ} (hr : 1 ≤ m) (h5 : 5≤p)
    (h1 : O p 1 (L p 1 p)) (full : O p 3 (L p 3 (p*p^m)))
    (c : ℚ) (hc : O p 1 c)
    (shift : ∀ a : ℕ, O p 2 (blockMoment p a 3-c*(2*(a:ℚ)+1)))
    (s1 : O p 3 (QSum (p^m) 1 (p^m))) (s2 : O p 3 (QSum (p^m) 2 (p^m))) :
    O p 3 (∑a∈range (p^m), (D (F (p^m) (a+1)) (G (p^m) (a+1))*blockMoment p a 3
       -2*F (p^m) (a+1)*(G (p^m) (a+1)-1)*crossMoment p a)) := by
  set M := p^m
  set t := fun a => F M (a+1)-1
  set g := fun a => G M (a+1)-1
  set b := fun a => (2*(a:ℚ)+1)
  set l := fun a => blockMoment p a 3
  set h := fun a => crossMoment p a
  have b0 (a : ℕ) : O p 0 (b a) := by dsimp [b];exact_mod_cast O.nat p (2*a+1)
  have i0 (a : ℕ) : O p 1 (l a) := by
    convert ((shift a).weaken (by decide : (1:ℤ)≤2)).add (hc.mul_int (b0 a)) using 1;ring
  have err (a : ℕ) (ha : a∈range M) :
      O p 3 ((D (F M (a+1)) (G M (a+1))*l a-2*F M (a+1)*g a*h a)
       -(-6*l a+4*c*(b a*t a)-2*h 0*g a)) := by
    have ft := (prefix_bounds (p:=p) m (a+1) (mem_range.mp ha)).1
    have gt := (prefix_bounds (p:=p) m (a+1) (mem_range.mp ha)).2.2.1
    have ht : O p 1 (t a) := ft
    have hg : O p 2 (g a) := gt
    have one : O p 0 1 := O.nat p 1
    have fi : O p 0 (F M (a+1)) := by convert (ft.weaken (by decide : (0:ℤ)≤1)).add one using 1;ring
    have gi : O p 0 (G M (a+1)) := by convert (gt.weaken (by decide : (0:ℤ)≤2)).add one using 1;ring
    have htwo : O p 0 2 := O.nat p 2
    have hfour : O p 0 4 := O.nat p 4
    have ten : O p 0 10 := O.nat p 10
    have e1 : O p 3 ((g a*l a)*(-10*(G M (a+1)+1)+2*F M (a+1))) :=
      (hg.mul (i0 a)).mul_int (((ten.neg).mul_int (gi.add one)).add (htwo.mul_int fi))
    have e2 := hfour.int_mul (ht.mul (shift a))
    have e3 := htwo.int_mul ((ht.mul hg).mul_int (cross_integral a))
    have e4 := htwo.int_mul (hg.mul (cross_offset a h1))
    convert ((e1.add e2).sub e3).sub e4 using 1
    dsimp only [D,t,g,b,l,h,M];ring
  have he := O.sum (range M) _ err
  have htS : O p 2 (∑a∈range M,b a*t a) := sum_theta_weight m hr h5 s1
  have hgS : O p 3 (∑a∈range M,g a) := sum_gamma_next m s1 s2
  have hfS : O p 3 (∑a∈range M,l a) := by
    dsimp only [l];rw [blockMoment_sum hp.out.pos];exact full
  have h6 : O p 0 (-6) := (show O p 0 (6:ℚ) from O.nat p 6).neg
  have h4 : O p 0 4 := O.nat p 4
  have h2 : O p 0 2 := O.nat p 2
  have total := ((h6.int_mul hfS).add ((h4.int_mul hc).mul htS)).sub
    ((h2.mul_int (cross_integral 0)).int_mul hgS)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at he
  convert he.add total using 1
  dsimp only [t,g,b,l,h,M]
  rw [sum_sub_distrib];ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private theorem model_block (N M a : ℕ) :
    block p a (unitModel p N M a) =
      (N:ℚ)^2*(C (F M (a+1)) (G M (a+1))*blockMoment p a 2)
      +(N:ℚ)^3*(D (F M (a+1)) (G M (a+1))*blockMoment p a 3
        -2*F M (a+1)*(G M (a+1)-1)*crossMoment p a)
      +(N:ℚ)^4*fourthMoment p a := by
  unfold blockMoment crossMoment fourthMoment block
  simp only [mul_sub,mul_sum]
  rw [←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  unfold unitModel;ring

theorem omitted_shell {m : ℕ} (hr : 1 ≤ m) (h5 : 5≤p) (ho : Odd (p^m))
    (A B c : ℚ) (hA : O p 0 A) (hB : O p (-1) B) (hBN : O p 2 (B*((p*p^m:ℕ):ℚ)))
    (hJ : ∀ a : ℕ, 0<a → O p 3 (J p (p*a)-A-B*((p*a:ℕ):ℚ)^2))
    (h1 : O p 1 (L p 1 p)) (h2 : O p 1 (L p 2 p))
    (full : O p 3 (L p 3 (p*p^m))) (hc : O p 1 c)
    (shift : ∀ a : ℕ, O p 2 (blockMoment p a 3-c*(2*(a:ℚ)+1))) :
    O p (3*((m:ℤ)+1)+3) ((∑a∈range (p^m),block p a (fun k =>
      K (X (p^(m+1)) k) (F (p^(m+1)) k) (G (p^(m+1)) k)))
      -4*((p^(m+1):ℕ):ℚ)^2*L p 2 (p^(m+1))) := by
  let M := p^m
  let N := p^(m+1)
  have s1 := lower_s1 h2 h5 m hr
  have s2 := lower_s2 h2 m hr
  have qd := quadratic_shell hr ho A B hA hB hBN hJ s1 s2
  have cb := cubic_shell hr h5 h1 full c hc shift s1 s2
  have qt := fourth_total (by omega : 0 < m) h1 h2
  have hv : O p ((m:ℤ)+1) (N:ℚ) := by simpa [N] using (O.prime p).pow (m+1)
  have e : O p (3*((m:ℤ)+1)+3) (∑a∈range M,
      (block p a (fun k => K (X N k) (F N k) (G N k)) - block p a (unitModel p N M a))) := by
    apply O.sum
    intro a ha
    unfold block
    rw [←sum_sub_distrib]
    apply O.sum
    intro i hi
    have h : i+1<p := by have := mem_range.mp hi;omega
    exact omitted_point m a (i+1) hr (mem_range.mp ha) (by omega) h
  simp only [model_block,sum_sub_distrib,sum_add_distrib,←mul_sum] at e
  have ordc := (hv.pow 3).mul cb
  have ordt := (hv.pow 4).mul qt
  have ht : O p (3*((m:ℤ)+1)+3) _ := ordt.weaken (by omega)
  have hsum := ((e.add qd).add ordc).add ht
  convert hsum using 1
  dsimp only [M,N] at *
  simp only [pow_succ' p m,sum_sub_distrib,←mul_sum] at *
  ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem second_product {α : Type*} (s : Finset α) (v : α → ℚ) (d : ℤ)
    (hd : 0≤d) (h : ∀i∈s,O p d (v i)) :
    O p (3*d) (2*((∏i∈s,(1-v i))-1+∑i∈s,v i) -
        (∑i∈s,v i)^2+∑i∈s,(v i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀i∈s,O p d (v i) := fun i hi => h i (mem_insert_of_mem hi)
    have hp2 := (prod_approx s v d hd hs).2
    have h3 := (O.nat p 2).int_mul (hp2.mul (h a (mem_insert_self ..)))
    rw [prod_insert ha,sum_insert ha,sum_insert ha]
    convert (ih hs).sub (h3.weaken (by omega : 3*d≤2*d+d)) using 1;push_cast;ring

theorem L4_full {m : ℕ} (hm : 1 ≤ m) : O p 1 (L p 4 (p*p^m)) := by
  have h := O.sum (range (p^m)) _ (fun a _ => block_residue a 4 (p:=p))
  rw [sum_sub_distrib,blockMoment_sum hp.out.pos] at h
  have hM := (O.prime p).pow m
  have hmul := (hM.weaken (by omega : 1≤(m:ℤ)*1)).mul_int (L_integral (p:=p) 4 p)
  convert h.add hmul using 1;simp

private theorem GU_full {m : ℕ} (hm : 1 ≤ m) (h5 : 5≤p)
    (hL : O p ((m:ℤ)+1) (L p 2 (p^(m+1)))) :
    O p (3*((m:ℤ)+1)+3) (GU p (p^(m+1)) (p^(m+1))-1+
      (p:ℚ)^(m+1)*((p:ℚ)^(m+1)*L p 2 (p^(m+1)))) := by
  let r := m+1
  let N := p^r
  have hN : O p ((m:ℤ)+1) (N:ℚ) := by simpa [N,r] using (O.prime p).pow (m+1)
  have h4 : O p 1 (L p 4 N) := by simpa only [N,r,pow_succ' p m] using L4_full (p:=p) hm
  have main := second_product (UnitsBelow p N) (fun i => X N i^2) (2*((m:ℤ)+1)) (by positivity)
    (fun i hi => by simpa [N,r] using (X_unit (M:=m+1) (mem_filter.mp hi).2).pow 2)
  have ss (n : ℕ) : ∑ i ∈ UnitsBelow p N, X N i^n = (N:ℚ)^n*L p n N := by
    simp only [X,div_eq_mul_inv,mul_pow,L,mul_sum]
  simp only [←pow_mul,show (2:ℕ)*2=4 by decide,ss] at main
  change O p _ (2*(GU p N N-1+(N:ℚ)^2*L p 2 N)-_+_) at main
  have s2 := ((hN.pow 2).mul hL).pow 2
  have s4 := (hN.pow 4).mul h4
  have goalOrd : (3:ℤ)*(m+1)+3≤ 3*(2*((m:ℤ)+1)) := by omega
  have err : O p (3*((m:ℤ)+1)+3) (2*(GU p N N-1+(N:ℚ)^2*L p 2 N)) := by
    convert (main.weaken goalOrd).add ((s2.weaken (by omega)).sub (s4.weaken (by omega))) using 1;ring
  have inv := O.inv_nat (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  convert err.mul_int inv using 1
  dsimp [N,r];push_cast;ring

theorem endpoints {m : ℕ} (hm : 1 ≤ m) (h5 : 5≤p)
    (s1 : O p 3 (QSum (p^m) 1 (p^m))) (s2 : O p 3 (QSum (p^m) 2 (p^m)))
    (hL : O p ((m:ℤ)+1) (L p 2 (p^(m+1))))
    (hL1 : O p (2*((m:ℤ)+1)) (L p 1 (p^(m+1)))) :
    O p (3*((m:ℤ)+1)+3) (4*(G (p^(m+1)) (p^(m+1))-G (p^m) (p^m))
       +4*((p^(m+1):ℕ):ℚ)^2*L p 2 (p^(m+1))
       -(QSum (p^(m+1)) 1 (p^(m+1))^2-QSum (p^m) 1 (p^m)^2)) := by
  let M := p^m
  let N := p^(m+1)
  have eqN : N=p*M := pow_succ' p m
  have gn : G N N=G M M*GU p N N := by rw [eqN,G_split hp.out.pos (cutoff_exact hp.out.pos)]
  have sn : QSum N 1 N=QSum M 1 M+(N:ℚ)*L p 1 N := by rw [eqN,Q_split hp.out.pos,pow_one]
  have g3 : O p 3 (G M M-1) := by
    convert ((prefix_bounds m M le_rfl).2.2.2.weaken (by decide : (3:ℤ)≤4)).sub s2 using 1;ring
  have gi : O p 0 (G M M) := by convert (g3.weaken (by decide : (0:ℤ)≤3)).add (O.nat p 1) using 1;push_cast;ring
  have hN : O p ((m:ℤ)+1) (N:ℚ) := by simpa [N] using (O.prime p).pow (m+1)
  have rem : O p (3*((m:ℤ)+1)+3) (GU p N N-1+(N:ℚ)^2*L p 2 N) := by
    convert GU_full hm h5 hL using 1;dsimp [N];push_cast;ring
  have gbv := g3.mul ((hN.pow 2).mul hL)
  have gg : O p (3*((m:ℤ)+1)+3) (G N N-G M M+(N:ℚ)^2*L p 2 N) := by
    rw [gn]
    convert (gi.int_mul rem).sub (gbv.weaken (by omega)) using 1;ring
  have diff := hN.mul hL1
  have ss : O p (3*((m:ℤ)+1)+3) (QSum N 1 N^2-QSum M 1 M^2) := by
    rw [sn]
    have t := (O.nat p 2).int_mul (s1.mul diff)
    have small : O p (3*((m:ℤ)+1)+3) _ := t.weaken (by omega)
    convert small.add ((diff.pow 2).weaken (by omega)) using 1;dsimp only [N,M];push_cast;ring
  convert ((O.nat p 4).int_mul gg).sub ss using 1;dsimp only [N,M];push_cast;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

def WTerm (y g : ℚ) := y^2*(1-y)^2*g^2

theorem W_exact {N : ℕ} (hn : 0<N) :
    (W (N-1):ℚ) = 1+∑ i∈range N, WTerm (X N i) (G N i) := by
  unfold W
  push_cast
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul]
  conv_rhs => arg 2;arg 1;rw [←Nat.sub_add_cancel hn]
  rw [sum_range_succ']
  have eq := sum_congr (s₁:=range (N-1)) rfl (fun i hi => inner_W (N:=N) (i:=i) (by have:=mem_range.mp hi;omega))
  unfold WTerm
  rw [eq]
  simp [X,add_comm]

theorem Z_exact {N : ℕ} (ho : Odd N) :
    (Z N:ℚ)=1+2*G N N + ∑i∈range N,X N i^2*(1+X N i)*F N i*G N i := by
  have hn : 0<N := by obtain ⟨k,h⟩:=ho;omega
  unfold Z
  push_cast;rw [sum_range_succ]
  have split (f:ℕ→ℚ) : ∑i∈range N,f i=(∑i∈range (N-1),f (i+1))+f 0 := by
    conv_lhs => arg 1;rw [←Nat.sub_add_cancel hn]
    rw [sum_range_succ']
  rw [split,split]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul,Nat.choose_self,central ho]
  have eq := sum_congr (s₁:=range (N-1)) rfl (fun i hi => inner_Z (N:=N) (i:=i) (by have:=mem_range.mp hi;omega))
  rw [eq]
  simp [X]
  ring

variable {p : ℕ} [hp : Fact p.Prime]
theorem integral_one {f:ℚ} {e:ℤ} (he : 0≤e) (hf : O p e (f-1)) : O p 0 f := by
  convert (hf.weaken he).add (O.nat p 1) using 1;push_cast;ring

theorem mult_variation {d : ℤ} (hd : 0≤d) {f g : ℚ} (hf : O p d (f-1)) (hg : O p d (g-1)) :
    O p d (f*g-1) := by
  convert (hf.mul_int (integral_one hd hg)).add hg using 1;ring

private theorem W_error {y g : ℚ} (hy : O p 1 y) (hg : O p 2 (g-1)) :
    O p 3 (WTerm y g-y^2) := by
  have hx : O p 1 ((1-y)-1) := by simpa using hy.neg
  have mult := mult_variation (by decide : (0:ℤ)≤1) hx (hg.weaken (by decide))
  have zz := mult_variation (by decide : (0:ℤ)≤1) mult mult
  convert (hy.pow 2).mul zz using 1
  · norm_num
  · unfold WTerm;ring

theorem small_individual {m : ℕ} (hodd : Odd (p^m)) (h2 : O p 3 (QSum (p^m) 2 (p^m))) :
    O p 3 ((W (p^m-1):ℚ)-1) ∧ O p 3 ((Z (p^m):ℚ)-3) := by
  set M := p^m
  have hb := prefix_bounds (p:=p) m M le_rfl
  have gg : O p 3 (G M M-1) := by convert (hb.2.2.2.weaken (by decide : (3:ℤ)≤4)).sub h2 using 1;ring
  have wa := O.sum (range M) _ (fun i hi => W_error (X_ord (mem_range.mp hi)) (prefix_bounds m i (mem_range.mp hi).le).2.2.1)
  have za : O p 3 (∑i∈range M, (X M i^2*(1+X M i)*F M i*G M i-X M i^2)) := by
    apply O.sum;intro i hi
    have hy : O p 1 (X M i) := X_ord (mem_range.mp hi)
    have pf := prefix_bounds (p:=p) m i (mem_range.mp hi).le
    have hyy : O p 1 ((1+X M i)-1) := by simpa using hy
    have uf := mult_variation (by decide : (0:ℤ)≤1) hyy pf.1
    have ug := mult_variation (by decide : (0:ℤ)≤1) uf (pf.2.2.1.weaken (by decide))
    convert (hy.pow 2).mul ug using 1
    · norm_num
    · dsimp only [M];ring
  rw [sum_sub_distrib] at wa za
  constructor
  · rw [W_exact (pow_pos hp.out.pos m)]
    convert wa.add h2 using 1;dsimp only [QSum,M];ring
  · rw [Z_exact hodd]
    convert ((O.nat p 2).int_mul gg).add (za.add h2) using 1;dsimp only [QSum,M];push_cast;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private theorem WG_exact (M : ℕ) :
    (∑a∈range M, G M (a+1)^2*blockMoment p a 2) =
    (p*M:ℕ)*(G M M^2*J p (p*M)+∑a∈range M,(G M a^2*X M a*(2-X M a^2))*J p (p*a)) := by
  have hh (a : ℕ) : blockMoment p a 2=L p 2 (p*(a+1))-L p 2 (p*a) := by rw [blockMoment_step hp.out.pos];ring
  simp only [hh]
  rw [product_parts (fun a => L p 2 (p*a)) (fun a => G M a^2)]
  simp only [Nat.mul_zero,L,UnitsBelow,range_zero,filter_empty,sum_empty,mul_zero,sub_zero]
  change G M M^2*L p 2 (p*M)-∑a∈range M,(G M (a+1)^2-G M a^2)*L p 2 (p*a)=_
  have times (k:ℕ) : (k:ℚ)*J p k = L p 2 k := by
    by_cases h : k=0
    · simp [h,J,L,UnitsBelow]
    · unfold J;field_simp
  have eq (a:ℕ) : (G M (a+1)^2-G M a^2)*L p 2 (p*a) =
      -((p*M:ℕ)*((G M a^2*X M a*(2-X M a^2))*J p (p*a))) := by
    rw [G_next]
    by_cases h : a=0
    · simp [h,X]
    · rw [←times (p*a),X];push_cast;field_simp;ring
  rw [←times (p*M),mul_add,mul_sum]
  simp only [eq,sum_neg_distrib,sub_neg_eq_add]
  ring

theorem W_baseline {m : ℕ} (hm : 1 ≤ m) (hJ : ∀a:ℕ,O p 0 (J p (p*a))) :
    O p (3*((m:ℤ)+1)) ((W (p^(m+1)-1):ℚ)-(W (p^m-1):ℚ)) := by
  set M := p^m
  set N := p^(m+1)
  let r : ℤ := (m:ℤ)+1
  have eqN : N=p*M := pow_succ' p m
  have nr : O p r (N:ℚ) := by simpa [r,N] using (O.prime p).pow (m+1)
  have h0 := nr.weaken (by dsimp [r];omega : 0≤r)
  have gr (a : ℕ) (ha:a≤M) : O p 0 (G M a) :=
    integral_one (by decide : (0:ℤ)≤2) (prefix_bounds m a ha).2.2.1
  have inverse2 (k : ℕ) : O p (2*r) (GU p N k-1) := by
    have u := (PU_bounds (p:=p) (m+1) k).2
    have v := (nr.pow 2).mul_int (L_integral (p:=p) 2 k)
    convert (u.weaken (show 2*r≤4*((m+1:ℕ):ℤ) by dsimp [r];push_cast;omega)).sub v using 1
    dsimp [N];push_cast;ring
  have coeff : O p 0 (∑a∈range M,(G M a^2*X M a*(2-X M a^2))*J p (p*a)) := by
    apply O.sum;intro a ha
    have g := order_power_zero (gr a (mem_range.mp ha).le) 2
    have y := (X_ord (p:=p) (mem_range.mp ha)).weaken (by decide : (0:ℤ)≤1)
    exact (((g.mul_int y).mul_int ((O.nat p 2).sub (order_power_zero y 2))).mul_int (hJ a))
  have bs : O p (3*r) ((N:ℚ)^2*(∑a∈range M,G M (a+1)^2*blockMoment p a 2)) := by
    rw [WG_exact]
    have cc := ((order_power_zero (gr M le_rfl) 2).mul_int (hJ M)).add coeff
    convert (nr.pow 3).mul_int cc using 1
    · norm_num
    · rw [←eqN];ring
  have om (a:ℕ) (ha:a∈range M) : O p (3*r)
      (block p a (fun k => WTerm (X N k) (G N k)) -(N:ℚ)^2*(G M (a+1)^2*blockMoment p a 2)) := by
    unfold blockMoment block;rw [mul_sum,mul_sum];rw [←sum_sub_distrib]
    apply O.sum;intro i hi
    have hs : i+1<p := by have := mem_range.mp hi;omega
    let k := p*a+(i+1)
    have nu := unit_at (p:=p) a (by omega : 0 < i+1) hs
    have z := O.inv_nat _ nu
    have hy : O p r (X N k) := by simpa only [X,k,div_eq_mul_inv] using nr.mul_int z
    have gu := (inverse2 k).weaken (by dsimp [r];omega : r≤2*r)
    have ty : O p r ((1-X N k)-1) := by simpa using hy.neg
    have e := mult_variation (by dsimp [r];omega : 0≤r) ty gu
    have e2 := mult_variation (by dsimp [r];omega : 0≤r) e e
    have eqg : G N k=G M (a+1)*GU p N k := by rw [eqN,G_split hp.out.pos (cutoff_inside (by omega : 0 < i+1) hs.le)]
    have hgg := ((hy.pow 2).mul e2).mul_int (order_power_zero (gr (a+1) (mem_range.mp ha)) 2)
    change O p (3*r) (WTerm (X N k) (G N k) - _)
    rw [eqg]
    convert hgg using 1
    · push_cast;ring
    · dsimp only [WTerm,X,k,div_eq_mul_inv];ring
  have ret (a:ℕ) (ha:a∈range M) : O p (3*r)
      (WTerm (X N (p*a)) (G N (p*a))-WTerm (X M a) (G M a)) := by
    have eg : G N (p*a)=G M a*GU p N (p*a) := by rw [eqN,G_split hp.out.pos (cutoff_exact hp.out.pos)]
    have ey : X N (p*a)=X M a := by rw [eqN,X_scale hp.out.pos]
    rw [eg,ey]
    by_cases az : a=0
    · simp [az,WTerm,X]
    have y := (X_ord (p:=p) (mem_range.mp ha)).weaken (by decide : (0:ℤ)≤1)
    have rem := (PU_bounds (p:=p) (m+1) (p*a)).2
    have qnz : ((p*a:ℕ):ℚ)≠0 := by exact_mod_cast Nat.mul_ne_zero hp.out.ne_zero az
    have eqxy : X M a*((p*a:ℕ):ℚ)=(N:ℚ) := by rw [eqN,X];push_cast;field_simp
    have eqJ : ((p*a:ℕ):ℚ)*J p (p*a)=L p 2 (p*a) := by unfold J;field_simp
    have rem' : O p (3*r) (X M a^2*(GU p N (p*a)-1)) := by
      have hh := (order_power_zero y 2).int_mul (rem.weaken (show 3*r≤4*((m+1:ℕ):ℤ) by dsimp [r];push_cast;omega))
      have ll := (nr.pow 3).mul_int (y.mul_int (hJ a))
      convert hh.sub ll using 1
      dsimp only [N] at *;push_cast at *
      rw [←eqJ,←eqxy];ring
    have u := integral_one (by dsimp [r];omega : 0≤2*r) (inverse2 (p*a))
    have zz := rem'.mul_int ((order_power_zero ((O.nat p 1).sub y) 2).mul_int
      ((order_power_zero (gr a (mem_range.mp ha).le) 2).mul_int (u.add (O.nat p 1))))
    convert zz using 1;unfold WTerm;push_cast;ring
  rw [W_exact (pow_pos hp.out.pos _),W_exact (pow_pos hp.out.pos _)]
  change O p (3*r) ((1+∑i∈range N,WTerm (X N i) (G N i))-(1+∑i∈range M,WTerm (X M i) (G M i)))
  have all := all_blocks hp.out.pos M (fun k => WTerm (X N k) (G N k))
  rw [←eqN] at all
  rw [all]
  have rr := O.sum (range M) _ ret
  have oo := O.sum (range M) _ om
  simp only [sum_sub_distrib,←mul_sum] at rr oo
  convert (rr.add oo).add bs using 1;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
private def divided (a b : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => a^n+b*divided a b n
private theorem pow_diff (a b : ℚ) (n : ℕ) : a^n-b^n=(a-b)*divided a b n := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided,pow_succ,pow_succ]
    linear_combination b*ih

variable {p : ℕ} [hp : Fact p.Prime]
private theorem di_int {a b : ℚ} (ha : O p 0 a) (hb : O p 0 b) (n : ℕ) : O p 0 (divided a b n) := by
  induction n with
  | zero => simp [divided]
  | succ n ih => exact (order_power_zero ha n).add (hb.mul_int ih)

private theorem di_err {a b c : ℚ} (ha : O p 0 a) (hb : O p 0 b) (hc : O p 0 c)
    (aa : O p 3 (a-c)) (bb : O p 3 (b-c)) (n : ℕ) : O p 3 (divided a b n-divided c c n) := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    convert (order_pow_sub ha hc aa n).add (mult_error (di_int ha hb n) hc bb ih) using 1
    rw [divided,divided];ring

theorem nonlinear {j:ℤ} (hj : 3≤j) (h5 : 5≤p) {w old z prev : ℚ}
    (base : O p j (w-old)) (nw : O p 3 (old-1)) (nz : O p 3 (prev-3))
    (linear : O p (j+3) (5*(w-old)+2*(z-prev))) :
    O p (j+3) (w^5*z^6-old^5*prev^6) := by
  have h2 : O p 0 2 := O.nat p 2
  have h5' : O p 0 5 := O.nat p 5
  have h3 : O p 0 3 := O.nat p 3
  have h1 : O p 0 1 := O.nat p 1
  have dz : O p j (z-prev) := by
    have h := (linear.weaken (by omega : j≤j+3)).sub (h5'.int_mul base)
    have u := O.inv_nat (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    convert h.mul_int u using 1;push_cast;ring
  have ww : O p 3 (w-1) := by convert (base.weaken hj).add nw using 1;ring
  have zz : O p 3 (z-3) := by convert (dz.weaken hj).add nz using 1;ring
  have wi := integral_one (by decide : (0:ℤ)≤3) ww
  have oi := integral_one (by decide : (0:ℤ)≤3) nw
  have zi : O p 0 z := by convert (zz.weaken (by decide : (0:ℤ)≤3)).add h3 using 1;ring
  have pi : O p 0 prev := by convert (nz.weaken (by decide : (0:ℤ)≤3)).add h3 using 1;ring
  have cw := mult_error (order_power_zero zi 6) (di_int h1 h1 5) (di_err wi oi h1 ww nw 5)
    (order_pow_sub zi h3 zz 6)
  have cz := mult_error (di_int zi pi 6) (order_power_zero h1 5) (order_pow_sub oi h1 nw 5)
    (di_err zi pi h3 zz nz 6)
  norm_num [divided] at cw cz
  have total := (((O.nat p 729).int_mul linear).add (base.mul cw)).add (dz.mul cz)
  convert total using 1
  push_cast
  have hW := pow_diff w old 5
  have hZ := pow_diff z prev 6
  simp only [divided,pow_zero] at hW hZ
  linear_combination z^6*hW+old^5*hZ

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower

theorem five_square : (5*W (25-1)+2*Z 25 ≡ 5*W (5-1)+2*Z 5 [MOD 5^9]) ∧
    (W (25-1)^5*Z 25^6 ≡ W (5-1)^5*Z 5^6 [MOD 5^9]) := by
  have hw : W 24=10258527782126040976126514552283001 := by
    simp only [W,Nat.choose_eq_fast_choose]
    decide +kernel
  have hz : Z 25=1863199580733462135011253 := by
    simp only [Z,Nat.choose_eq_fast_choose]
    decide +kernel
  have hw' : W 4=33001 := by decide +kernel
  have hz' : Z 5=11253 := by decide +kernel
  change (5*W 24+2*Z 25 ≡ 5*W 4+2*Z 5 [MOD 5^9]) ∧
    (W 24^5*Z 25^6 ≡ W 4^5*Z 5^6 [MOD 5^9])
  rw [hw,hz,hw',hz']
  decide +kernel

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem tower_from_local {m : ℕ} (hr : 1 ≤ m) (h5 : 5≤p)
    (A B c : ℚ) (hA : O p 0 A) (hB : O p (-1) B) (hBN : O p 2 (B*((p*p^m:ℕ):ℚ)))
    (hJ : ∀ a : ℕ, 0<a → O p 3 (J p (p*a)-A-B*((p*a:ℕ):ℚ)^2))
    (h1 : O p 1 (L p 1 p)) (h2 : O p 1 (L p 2 p))
    (full : O p 3 (L p 3 (p*p^m))) (hc : O p 1 c)
    (shift : ∀ a : ℕ, O p 2 (blockMoment p a 3-c*(2*(a:ℚ)+1)))
    (hL1 : O p (2*((m:ℤ)+1)) (L p 1 (p^(m+1))))
    (retained : O p (3*((m:ℤ)+1)+3) (∑ a∈range (p^m), (K (X (p^(m+1)) (p*a))
      (F (p^(m+1)) (p*a)) (G (p^(m+1)) (p*a)) - K (X (p^m) a) (F (p^m) a) (G (p^m) a)))) :
    (5*W (p^(m+1)-1)+2*Z (p^(m+1)) ≡ 5*W (p^m-1)+2*Z (p^m) [MOD p^(3*(m+1)+3)]) ∧
    (W (p^(m+1)-1)^5*Z (p^(m+1))^6 ≡ W (p^m-1)^5*Z (p^m)^6 [MOD p^(3*(m+1)+3)]) := by
  set N := p^(m+1)
  set M := p^m
  have eqN : N=p*M := pow_succ' p m
  have oddp := hp.out.odd_of_ne_two (by omega)
  have oddM : Odd M := oddp.pow
  have oddN : Odd N := oddp.pow
  have nval : O p ((m:ℤ)+1) (N:ℚ) := by simpa [N] using (O.prime p).pow (m+1)
  have ints (k:ℕ) : O p 0 (J p (p*k)) := by
    by_cases hk : k=0
    · simp [hk,J]
    have q := (O.prime p).mul_int (O.nat p k)
    have q2 := hB.mul (q.pow 2)
    have terms := ((hJ k (Nat.pos_of_ne_zero hk)).weaken (by decide : (0:ℤ)≤3)).add
      (hA.add (q2.weaken (by decide)))
    convert terms using 1;push_cast;ring
  have L2 : O p ((m:ℤ)+1) (L p 2 N) := by
    have hi : O p 0 (J p N) := eqN ▸ ints M
    have hn : (N:ℚ)≠0 := by dsimp [N];exact_mod_cast pow_ne_zero _ hp.out.ne_zero
    convert nval.mul_int hi using 1;unfold J;field_simp
  have small1 := lower_s1 h2 h5 m hr
  have small2 := lower_s2 h2 m hr
  have ep := endpoints hr h5 small1 small2 L2 hL1
  have om := omitted_shell hr h5 oddM A B c hA hB hBN hJ h1 h2 full hc shift
  have all := all_blocks hp.out.pos M (fun k => K (X N k) (F N k) (G N k))
  rw [←eqN] at all
  have diff : O p (3*((m:ℤ)+1)+3) ((5*(W (N-1):ℚ)+2*(Z N:ℚ))-(5*(W (M-1):ℚ)+2*(Z M:ℚ))) := by
    rw [transformed oddN,transformed oddM,all,sum_sub_distrib] at *
    convert (ep.add om).add retained using 1;dsimp only [N,M];ring
  have hs := small_individual oddM small2
  have wb := W_baseline hr ints
  have lin : O p (3*((m:ℤ)+1)+3)
      (5*((W (N-1):ℚ)-W (M-1))+2*((Z N:ℚ)-Z M)) := by convert diff using 1;ring
  have nr := nonlinear (by omega : 3≤3*((m:ℤ)+1)) h5 wb hs.1 hs.2 lin
  constructor
  · apply O.nat_congr (p:=p)
    push_cast;exact diff
  · apply O.nat_congr (p:=p)
    push_cast;exact nr

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower

/-- Exact normalized change of the transformed summand. Put n=yq. -/
def normalizedK (y q f g u v : ℚ) : ℚ :=
  5*(1-y)^2*g^2*(2*y*v+y^3*q^3*v^2) + 4*y*f*u
  +2*(1+y)*f*((g-1)*u+g*y*v+g*y^2*q^3*u*v)

theorem normalize_K {n y q f g u v : ℚ} (he : y*q=n) :
    K y (f*(1+n*q^2*u)) (g*(1+n^2*q*v))-K y f g=n^3*normalizedK y q f g u v := by
  rw [←he];unfold K normalizedK;ring

variable {p : ℕ} [Fact p.Prime]
theorem normalizedK_approx {y q f g u v A : ℚ}
    (hy : O p 1 y) (hq : O p 1 q) (ft : O p 1 (f-1)) (gt : O p 2 (g-1))
    (hu : O p 0 u) (hv : O p 0 v) (ha : O p 0 A)
    (vq : O p 3 (y*(v+A))) (uy : O p 3 (y*(2*u-A*(1-y))))
    (ug : O p 3 ((g-1)*(2*u-A*(1-y)))) :
    O p 3 (normalizedK y q f g u v - A*(-10*y+16*y^2+(g-1))) := by
  have y0 := hy.weaken (by decide : (0:ℤ)≤1)
  have q0 := hq.weaken (by decide : (0:ℤ)≤1)
  have fi := integral_one (by decide : (0:ℤ)≤1) ft
  have gi := integral_one (by decide : (0:ℤ)≤2) gt
  have one : O p 0 1 := O.nat p 1
  have minus := one.sub y0
  have plus := one.add y0
  have g2 := order_power_zero gi 2
  have e1 := (hq.pow 3).mul_int ((((O.nat p 5).mul_int (order_power_zero minus 2)).mul_int g2).mul_int
    ((order_power_zero y0 3).mul_int (order_power_zero hv 2)))
  have e2 := (hq.pow 3).mul_int (((((O.nat p 2).mul_int plus).mul_int fi).mul_int gi).mul_int
    (((order_power_zero y0 2).mul_int hu).mul_int hv))
  have errv := vq.mul_int ((((O.nat p 10).mul_int (order_power_zero minus 2)).mul_int g2).add
    ((((O.nat p 2).mul_int plus).mul_int fi).mul_int gi))
  have erru := ((uy.mul_int ((O.nat p 2).mul_int fi)).add (ug.mul_int (plus.mul_int fi)))
  let pp := -y*(10*(1-y)^2*g^2+2*(1+y)*f*g)+f*(1-y)*(2*y+(1+y)*(g-1))
  have approx : O p 3 (normalizedK y q f g u v - A*pp) := by
    convert (((e1.add e2).add errv).add erru) using 1
    · norm_num
    · dsimp [normalizedK,pp];push_cast;ring
  have d2 : O p 2 (f*g-1-(f-1)) := by convert fi.int_mul gt using 1;ring
  have dg := gt.mul_int (gi.add one)
  have fg := mult_variation (by decide : (0:ℤ)≤1) ft (gt.weaken (by decide))
  have dfg : O p 2 (f*g-f) := by convert fi.int_mul gt using 1;ring
  have efg : O p 3 ((f*g-f)*y) := dfg.mul hy
  have gg1 : O p 2 (g^2-1) := by convert dg using 1;ring
  have term1 := (gg1.mul hy).mul_int ((O.nat p 10).mul_int (order_power_zero minus 2))
  have term2 := (hy.pow 3).mul_int (O.nat p 10)
  have term3 := efg.mul_int ((O.nat p 2).mul_int plus)
  have term4 := (ft.mul (hy.pow 2)).mul_int (O.nat p 4)
  have term5 := ft.mul gt
  have term6 := ((hy.pow 2).mul gt).mul_int fi
  have delta : O p 3 (pp-(-10*y+16*y^2+(g-1))) := by
    have terms := (((((term1.neg.sub term2).sub term3).sub term4).add term5).sub
      (term6.weaken (by decide : (3:ℤ)≤2*1+2)))
    convert terms using 1;dsimp [pp];push_cast;ring
  convert approx.add (ha.int_mul delta) using 1;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem half_unit (h5 : 5≤p) : O p 0 (1/2:ℚ) := by
  simpa [one_div] using O.inv_nat (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

theorem cube_reflection (k : ℕ) (hk : p∣k) (h5 : 5≤p) {e : ℤ} (hv : O p e (k:ℚ)) :
    O p (3*e) (L p 3 k + 3*(k:ℚ)*L p 4 k/2) := by
  rw [L_third_reflection p k hk]
  apply O.sum
  intro j hj
  obtain ⟨js,ju⟩ := unitsBelow_mem.mp hj
  have cu := (unitsBelow_mem.mp (unitsBelow_complement hk hj)).2
  have ji := O.inv_nat j ju
  have ci := O.inv_nat (k-j) cu
  have kt := O.nat p k
  have jt := O.nat p j
  have four : O p 0 (4:ℚ)⁻¹ := by
    simpa using O.inv_nat (p:=p) 4 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have numerator := (((O.nat p 10).mul_int (order_power_zero jt 2)).sub
    (((O.nat p 10).mul_int jt).mul_int kt)).add ((O.nat p 3).mul_int (order_power_zero kt 2))
  have frac := ((numerator.mul_int four).mul_int (order_power_zero ji 4)).mul_int (order_power_zero ci 4)
  convert (hv.pow 3).mul_int frac using 1
  · norm_num
  · rw [Nat.cast_sub js.le]
    have hne : (k:ℚ)-(j:ℚ)≠0 := sub_ne_zero.mpr (by exact_mod_cast js.ne')
    have jnz : (j:ℚ)≠0 := by exact_mod_cast (fun h => ju (h ▸ dvd_zero p) : j≠0)
    field_simp;ring

private theorem local_shift (a : ℕ) :
    O p 2 (blockMoment p a 3 - L p 3 p + 3*((p*a:ℕ):ℚ)*L p 4 p) := by
  have hp0 (d:ℕ) : L p d p=blockMoment p 0 d := by
    have E := blockMoment_step (p:=p) hp.out.pos 0 d
    simpa [L,UnitsBelow] using E
  rw [hp0,hp0]
  unfold blockMoment block
  simp only [mul_zero,zero_add,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply O.sum
  intro i hi
  have hs : i+1<p := by have := mem_range.mp hi;omega
  have hs0 : 0 < i+1 := by omega
  let z := ((i+1:ℕ):ℚ)⁻¹
  let v := ((p*a+(i+1):ℕ):ℚ)⁻¹
  let t : ℚ := (p*a:ℕ)
  have hz : O p 0 z := O.inv_nat _ (Nat.not_dvd_of_pos_of_lt hs0 hs)
  have hv : O p 0 v := O.inv_nat _ (unit_at a hs0 hs)
  have ht : O p 1 t := by simpa [t] using (O.prime p).mul_int (O.nat p a)
  have dz : O p 1 (z-v) := by simpa only [neg_sub] using (inv_offset a hs0 hs).neg
  have co := ((hz.mul_int (order_power_zero hv 2)).add
      (((O.nat p 2).mul_int (order_power_zero hz 2)).mul_int hv)).add
      ((O.nat p 3).mul_int (order_power_zero hz 3))
  have eq : v-z = -t*z*v := by dsimp [v,z,t];push_cast;field_simp;ring
  change O p 2 (v^3-z^3+3*t*z^4)
  convert (ht.mul dz).mul_int co using 1
  · norm_num
  · push_cast
    linear_combination (v^2+v*z+z^2)*eq

def cubicConstant (p : ℕ) : ℚ := -3*(p:ℚ)*L p 4 p/2

theorem cubic_moments (h5 : 5≤p) (m : ℕ) (hm : 1 ≤ m) :
    O p 1 (cubicConstant p) ∧ O p 3 (L p 3 (p*p^m)) ∧
    ∀a:ℕ,O p 2 (blockMoment p a 3-cubicConstant p*(2*(a:ℚ)+1)) := by
  let c := cubicConstant p
  have hu := half_unit (p:=p) h5
  have neg3 : O p 0 (-3) := (show O p 0 (3:ℚ) from O.nat p 3).neg
  have hc : O p 1 c := by
    convert (((neg3.int_mul (O.prime p)).mul_int (L_integral 4 p)).mul_int hu) using 1
    dsimp [c,cubicConstant];ring
  have hprim := cube_reflection p (dvd_refl p) h5 (O.prime p)
  have pos : O p ((m:ℤ)+1) ((p*p^m:ℕ):ℚ) := by simpa [add_comm] using (O.prime p).mul ((O.prime p).pow m)
  have hwhole := cube_reflection (p*p^m) (dvd_mul_right ..) h5 pos
  refine ⟨hc,?_,?_⟩
  · have h4 := L4_full hm (p:=p)
    have correction := (((O.nat p 3).int_mul pos).mul h4).mul_int hu
    convert (hwhole.weaken (by omega : (3:ℤ)≤3*(m+1))).sub (correction.weaken (by omega)) using 1
    push_cast;ring
  · intro a
    have h := local_shift (p:=p) a
    convert h.add (hprim.weaken (by decide : (2:ℤ)≤3*1)) using 1
    unfold cubicConstant;push_cast;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
variable {p : ℕ} [Fact p.Prime]

theorem retained_control (h5 : 5≤p) {n y q f g u v j l A B : ℚ}
    (ny : n=y*q) (hy : O p 1 y) (hq : O p 1 q)
    (ft : O p 1 (f-1)) (gt : O p 2 (g-1))
    (ha : O p 0 A) (hb : O p (-1) B) (hbn : O p 2 (B*n))
    (hj : O p 3 (j-A-B*q^2)) (hl : O p 3 (l+A/2+B*q^2/4))
    (gu : O p 3 (v+j)) (fu : O p 2 (2*u+2*l-n*q^2*l^2+y*j)) :
    O p 3 (normalizedK y q f g u v - A*(-10*y+16*y^2+(g-1))) := by
  have one : O p 0 (1:ℚ) := O.nat p 1
  have two : O p 0 (2:ℚ) := O.nat p 2
  have half := half_unit (p:=p) h5
  have cap : O p 1 (B*q^2) := hb.mul (hq.pow 2)
  have b0 := cap.weaken (by decide : (0:ℤ)≤1)
  have y0 := hy.weaken (by decide : (0:ℤ)≤1)
  have l0 : O p 0 l := by
    convert ((hl.weaken (by decide : (0:ℤ)≤3)).sub (ha.mul_int half)).sub
      (b0.mul_int (order_power_zero half 2)) using 1 <;> ring
  have n0 : O p 0 n := by simpa only [ny] using (hy.mul hq).weaken (by decide)
  have v3 : O p 3 (v+A+B*q^2) := by convert gu.sub hj using 1 <;> ring
  have vi : O p 0 v := by convert ((v3.weaken (by decide : (0:ℤ)≤3)).sub ha).sub b0 using 1 <;> ring
  have t1 := (hq.pow 2).mul_int (n0.mul_int (order_power_zero l0 2))
  have err : O p 2 (2*u-A*(1-y)-B*q^2*(1/2-y)) := by
    convert (((fu.add t1).sub (two.int_mul (hl.weaken (by decide : (2:ℤ)≤3)))).sub
      (y0.int_mul (hj.weaken (by decide : (2:ℤ)≤3)))) using 1;push_cast;ring
  have ui : O p 0 u := by
    convert (((err.weaken (by decide : (0:ℤ)≤2)).add (ha.mul_int (one.sub y0))).add
      (b0.mul_int (half.sub y0))).mul_int half using 1 <;> ring
  have cancel : O p 3 (y*(B*q^2)) := by rw [ny] at hbn;convert hbn.mul hq using 1 <;> ring
  apply normalizedK_approx hy hq ft gt ui vi ha
  · convert ((v3.mul_int y0).sub cancel) using 1 <;> ring
  · convert (hy.mul err).add (cancel.mul_int (half.sub y0)) using 1 <;> ring
  · convert ((gt.mul err).weaken (by decide : (3:ℤ)≤2+2)).add
      ((gt.mul cap).mul_int (half.sub y0)) using 1 <;> ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
variable {p : ℕ} [hp : Fact p.Prime]
open Finset

def normalizedF (p N q : ℕ) := (FU p N q-1)/((N:ℚ)*(q:ℚ)^2)
def normalizedG (p N q : ℕ) := (GU p N q-1)/((N:ℚ)^2*q)

theorem retained_product_orders (r q : ℕ) (hr : 2≤r) (hqpos : 0<q) (hlt : q<p^r) :
    let N := p^r
    let n : ℚ := N
    let Q : ℚ := q
    let l := L p 1 q / Q^2
    let y := n/Q
    O p 3 (normalizedG p N q+J p q) ∧
    O p 2 (2*normalizedF p N q+2*l-n*Q^2*l^2+y*J p q) := by
  let N := p^r
  let n : ℚ := N
  let Q : ℚ := q
  let b := padicValRat p Q
  have bnat : b=(padicValNat p q:ℤ) := by rw [show b=padicValRat p (q:ℚ) by rfl,padicValRat.of_nat]
  have leq : p^(padicValNat p q) ≤ q := Nat.le_of_dvd hqpos pow_padicValNat_dvd
  have bsmall : padicValNat p q<r := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp (leq.trans_lt hlt)
  have b_lt : b<(r:ℤ) := by rw [bnat];exact_mod_cast bsmall
  have ne : n ≠ 0 := by dsimp [n,N];exact_mod_cast pow_ne_zero _ hp.out.ne_zero
  have qe : Q ≠ 0 := by dsimp [Q];exact_mod_cast hqpos.ne'
  have valN : padicValRat p n = r := by simp [n,N,padicValRat.pow,padicValRat.self hp.out.one_lt]
  have h2 : O p (4*(r:ℤ)) (GU p N q-1+n^2*L p 2 q) := by simpa [n,N] using (PU_bounds (p:=p) r q).2
  have h2n := ((h2.scale_inv ne).scale_inv ne).scale_inv qe
  rw [valN] at h2n
  have h2final : O p 3 (normalizedG p N q+J p q) := by
    convert h2n.weaken (by change 3≤4*(r:ℤ)-r-r-b;omega) using 1
    change (GU p N q-1)/(n^2*Q)+ L p 2 q/Q = _
    field_simp
  have hh (i : ℕ) (hi : i∈UnitsBelow p q) : O p (r:ℤ) (X N i) := X_unit (mem_filter.mp hi).2
  have s := second_product (UnitsBelow p q) (X N) r (by positivity) hh
  have hs (t : ℕ) : ∑i∈UnitsBelow p q,X N i^t = n^t*L p t q := by
    simp only [X,n,div_eq_mul_inv,mul_pow,L,mul_sum]
  change O p _ (2*(FU p N q-1+∑i∈UnitsBelow p q,X N i) - (∑i∈UnitsBelow p q,X N i)^2+
      ∑i∈UnitsBelow p q,X N i^2) at s
  have hs1 : ∑i∈UnitsBelow p q,X N i = n*L p 1 q := by simpa only [pow_one] using hs 1
  rw [hs1,hs] at s
  have sn := ((s.scale_inv ne).scale_inv qe).scale_inv qe
  rw [valN] at sn
  refine ⟨h2final,?_⟩
  convert sn.weaken (by change (2:ℤ)≤3*r-r-b-b;omega) using 1
  change 2*((FU p N q-1)/(n*Q^2))+2*(L p 1 q/Q^2)-n*Q^2*(L p 1 q/Q^2)^2+(n/Q)*(L p 2 q/Q) = _
  field_simp

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem retained_all {m : ℕ} (hm : 1 ≤ m) (h5 : 5≤p) (A B : ℚ)
    (ha : O p 0 A) (hb : O p (-1) B) (hBN : O p 2 (B*((p*p^m:ℕ):ℚ)))
    (hJ : ∀a:ℕ,0<a → O p 3 (J p (p*a)-A-B*((p*a:ℕ):ℚ)^2))
    (hL : ∀a:ℕ,0<a → O p 3 (L p 1 (p*a)/((p*a:ℕ):ℚ)^2+A/2+B*((p*a:ℕ):ℚ)^2/4))
    (s1 : O p 3 (QSum (p^m) 1 (p^m))) (s2 : O p 3 (QSum (p^m) 2 (p^m))) :
    O p (3*((m:ℤ)+1)+3) (∑ a∈range (p^m), (K (X (p^(m+1)) (p*a))
      (F (p^(m+1)) (p*a)) (G (p^(m+1)) (p*a)) - K (X (p^m) a) (F (p^m) a) (G (p^m) a))) := by
  let M := p^m
  let N := p^(m+1)
  let n : ℚ := N
  have eqn : N=p*M := pow_succ' p m
  have ne : n ≠ 0 := by dsimp [n,N];exact_mod_cast pow_ne_zero _ hp.out.ne_zero
  have no : O p ((m:ℤ)+1) n := by simpa [n,N] using (O.prime p).pow (m+1)
  let coef := fun a:ℕ => -10*X M a+16*(X M a)^2+(G M a-1)
  let old := fun a:ℕ => K (X M a) (F M a) (G M a)
  let new := fun a:ℕ => K (X N (p*a)) (F N (p*a)) (G N (p*a))
  have point (a:ℕ) (am : a<M) :
      O p (3*((m:ℤ)+1)+3) ((new a-old a)-n^3*A*coef a) := by
    by_cases a0 : a=0
    · simp [a0,new,old,X,F,G,K,coef]
    let q := p*a
    let Q : ℚ := q
    let y := X M a
    let f := F M a
    let g := G M a
    let u := normalizedF p N q
    let v := normalizedG p N q
    have qpos : 0<q := Nat.mul_pos hp.out.pos (Nat.pos_of_ne_zero a0)
    have qe : Q≠0 := by dsimp [Q];exact_mod_cast qpos.ne'
    have qsmall : q<N := eqn ▸ (Nat.mul_lt_mul_of_pos_left am hp.out.pos)
    have ny : n=y*Q := by dsimp [n,y,Q,q,X];rw [eqn];push_cast;field_simp
    have qo : O p 1 Q := by simpa [Q,q] using (O.prime p).mul_int (O.nat p a)
    have hbn' : O p 2 (B*n) := by simpa only [n,eqn,M] using hBN
    have dy : X N q=y := by rw [eqn];exact X_scale hp.out.pos
    have splits := F_split (M:=M) hp.out.pos (cutoff_exact (a:=a) hp.out.pos)
    have splitg := G_split (M:=M) hp.out.pos (cutoff_exact (a:=a) hp.out.pos)
    have fe : F N q=f*(1+n*Q^2*u) := by
      change F N q = F M a*(1+n*Q^2*((FU p N q-1)/(n*Q^2)))
      rw [show F N q=F M a*FU p N q by simpa only [q,←eqn] using splits]
      field_simp;ring
    have ge : G N q=g*(1+n^2*Q*v) := by
      change G N q = G M a*(1+n^2*Q*((GU p N q-1)/(n^2*Q)))
      rw [show G N q=G M a*GU p N q by simpa only [q,←eqn] using splitg]
      field_simp;ring
    have eq : new a-old a=n^3*normalizedK y Q f g u v := by
      change K (X N q) (F N q) (G N q)-K y f g=_
      rw [dy,fe,ge,normalize_K ny.symm]
    have pref := prefix_bounds (p:=p) m a am.le
    have prod := retained_product_orders (p:=p) (m+1) q (by omega) qpos qsmall
    have fixy : n/Q=y := by rw [ny];field_simp
    have hsprod : O p 2 (2*u+2*(L p 1 q/Q^2)-n*Q^2*(L p 1 q/Q^2)^2+
        y*J p q) := by
      rw [←fixy];exact prod.2
    have scalar := retained_control h5 ny (X_ord am) qo pref.1 pref.2.2.1 ha hb hbn'
      (hJ a (Nat.pos_of_ne_zero a0)) (hL a (Nat.pos_of_ne_zero a0)) prod.1 hsprod
    rw [eq]
    convert (no.pow 3).mul scalar using 1
    · norm_num
    · dsimp only [coef,y,g];ring
  have csum : O p 3 (∑a∈range M,coef a) := by
    have gam := sum_gamma m s1 s2
    have c : ∑a∈range M, coef a =
        -10*QSum M 1 M+16*QSum M 2 M+∑a∈range M,(G M a-1) := by
      simp only [coef,QSum,pow_one,mul_sum,sum_add_distrib]
    rw [c]
    exact (((O.nat p 10).neg.int_mul s1).add ((O.nat p 16).int_mul s2)).add gam
  have es := O.sum (range M) _ (fun i hi => point i (mem_range.mp hi))
  rw [sum_sub_distrib,←mul_sum] at es
  have cs := (no.pow 3).mul (ha.int_mul csum)
  change O p _ (∑a∈range M,(new a-old a))
  convert es.add cs using 1;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset

private def doubleResidue (p j : ℕ) := if 2*j<p then 2*j else 2*j-p
private def halveResidue (p j : ℕ) := if j%2=0 then j/2 else (j+p)/2

private lemma field_unit_mem {p j : ℕ} : j∈UnitsBelow p p ↔ 0<j ∧ j<p := by
  rw [unitsBelow_mem]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨Nat.pos_of_ne_zero (fun h => hn (h ▸ dvd_zero _)),h⟩
  · rintro ⟨h,k⟩
    exact ⟨k,fun d => k.not_ge (Nat.le_of_dvd h d)⟩

lemma field_sum_double (p : ℕ) (hp : p%2=1) (f : ℕ → ℚ) :
    ∑ j ∈ UnitsBelow p p, f (doubleResidue p j) = ∑ j ∈ UnitsBelow p p, f j := by
  apply sum_nbij' (doubleResidue p) (halveResidue p)
  · intro j hj
    rw [field_unit_mem] at hj ⊢
    unfold doubleResidue
    split <;> omega
  · intro j hj
    rw [field_unit_mem] at hj ⊢
    unfold halveResidue
    split <;> omega
  · intro j hj
    rw [field_unit_mem] at hj
    unfold halveResidue doubleResidue
    split_ifs <;> omega
  · intro j hj
    rw [field_unit_mem] at hj
    unfold doubleResidue halveResidue
    split_ifs <;> omega
  · intros
    rfl

lemma field_moment_bound (p d : ℕ) [hp : Fact p.Prime] (hp5 : 5≤p)
    (hu : ¬p∣2^d-1) : O p 1 (L p d p) := by
  have hpodd : p%2=1 := by obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega); omega
  have hp2 : ¬p∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  let f : ℕ → ℚ := fun j => ((j:ℚ)⁻¹)^d
  have hterm (j : ℕ) (hj : j∈UnitsBelow p p) :
      O p 1 ((2:ℚ)^d * f (doubleResidue p j) - f j) := by
    have hju := (unitsBelow_mem.mp hj).2
    have h2j : ¬p∣2*j := fun h => (hp.out.dvd_mul.mp h).elim hp2 hju
    have hr : doubleResidue p j ∈ UnitsBelow p p := by
      rw [field_unit_mem] at hj ⊢
      unfold doubleResidue
      split <;> omega
    have hh : O p 1 (((2*j:ℕ):ℚ) - (doubleResidue p j:ℚ)) := by
      unfold doubleResidue
      split_ifs with h
      · simp
      · rw [Nat.cast_sub (by omega)]
        simpa using O.prime p
    have hi := inv_nat_order_sub h2j (unitsBelow_mem.mp hr).2 hh
    have hd := order_pow_sub (O.inv_nat (2*j) h2j) (O.inv_nat _ (unitsBelow_mem.mp hr).2) hi d
    have ht := (order_power_zero (O.nat p 2) d).int_mul hd.neg
    convert ht using 1
    unfold f
    push_cast
    rw [mul_inv_rev, mul_pow]
    push_cast
    ring_nf
    rw [mul_assoc]
    have he : (1/2:ℚ)^d *2^d=1 := by rw [← mul_pow];norm_num
    rw [he,mul_one]
  have hs := O.sum (UnitsBelow p p) _ hterm
  rw [sum_sub_distrib, ← mul_sum, field_sum_double _ hpodd] at hs
  change O p 1 ((2:ℚ)^d * L p d p - L p d p) at hs
  have h1 : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have hc : (((2^d-1:ℕ):ℚ)) = (2:ℚ)^d-1 := by push_cast [Nat.cast_sub h1]; rfl
  have hne : (((2^d-1:ℕ):ℚ)) ≠ 0 := by
    exact_mod_cast (fun h => hu (h ▸ dvd_zero p) : 2^d-1 ≠ 0)
  have ht := hs.mul_int (O.inv_nat _ hu)
  rw [← sub_one_mul, ← hc, mul_right_comm, mul_inv_cancel₀ hne, one_mul] at ht
  exact ht

end OMA.S_oeis_a357959.Tower

open Finset
namespace OMA.S_oeis_a357959.Tower
variable {p : ℕ} [hp : Fact p.Prime]

theorem unit_block_partition {q : ℕ} (hq : p∣q) (A d : ℕ) :
    L p d (q*A) = ∑i∈range A,∑j∈UnitsBelow p q, (((q*i+j:ℕ):ℚ)⁻¹)^d := by
  unfold L UnitsBelow
  simp only [sum_filter]
  rw [block_sum]
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  have hu := dvd_mul_of_dvd_left hq i
  simp only [Nat.dvd_add_right hu]

private theorem invs {q i j : ℕ} (hq:p∣q) (hj:¬p∣j) :
    let u := (j:ℚ)⁻¹
    let w := ((q*i+j:ℕ):ℚ)⁻¹
    let t := (q*i:ℕ)
    u = w*(1+(t:ℚ)*u) ∧ O p 0 u ∧ O p 0 w := by
  dsimp only
  have hd : ¬p∣q*i+j := by rw [Nat.dvd_add_right (dvd_mul_of_dvd_left hq i)];exact hj
  refine ⟨?_,O.inv_nat j hj,O.inv_nat _ hd⟩
  have j0 : (j:ℚ)≠0 := by exact_mod_cast (fun h => hj (h ▸ dvd_zero p) : j≠0)
  have t0 : ((q*i+j:ℕ):ℚ)≠0 := by exact_mod_cast (fun h => hd (h ▸ dvd_zero p) : q*i+j≠0)
  field_simp;push_cast;ring

private theorem taylorAux {q i j : ℕ} (hq:p∣q) (hj:¬p∣j) (e:ℤ) (he : 0≤e) (hv : O p e (q:ℚ)) :
    let u := (j:ℚ)⁻¹
    let w := ((q*i+j:ℕ):ℚ)⁻¹
    let t : ℚ := (q*i:ℕ)
    let z := t*u
    O p (4*e) (w^2-u^2*(1-2*z+3*z^2-4*z^3)) ∧
    O p (5*e) (w^2-u^2*(1-2*z+3*z^2-4*z^3+5*z^4)) ∧
    O p (2*e) (w^4-u^4*(1-4*z)) := by
  obtain ⟨eq,hu,hw⟩ := invs (i:=i) hq hj
  let u := (j:ℚ)⁻¹
  let w := ((q*i+j:ℕ):ℚ)⁻¹
  let t : ℚ := (q*i:ℕ)
  let z := t*u
  have ht : O p e t := by simpa [t] using hv.mul_int (O.nat p i)
  have hz : O p e z := ht.mul_int hu
  have z0 := hz.weaken he
  change u = w*(1+z) at eq
  change O p (4*e) (w^2-u^2*(1-2*z+3*z^2-4*z^3)) ∧
    O p (5*e) (w^2-u^2*(1-2*z+3*z^2-4*z^3+5*z^4)) ∧ O p (2*e) (w^4-u^4*(1-4*z))
  change O p 0 w at hw
  rw [eq]
  constructor
  · have hh := (hz.pow 4).mul_int (((O.nat p 5).add ((O.nat p 4).mul_int z0)).mul_int (order_power_zero hw 2))
    convert hh using 1 <;> norm_num <;> ring
  constructor
  · have hh := (hz.pow 5).mul_int (((O.nat p 6).add ((O.nat p 5).mul_int z0)).mul_int (order_power_zero hw 2))
    convert hh.neg using 1 <;> norm_num <;> ring
  · have a := ((O.nat p 10).add ((O.nat p 20).mul_int z0)).add
        ((O.nat p 15).mul_int (order_power_zero z0 2))
    have b := a.add ((O.nat p 4).mul_int (order_power_zero z0 3))
    convert (hz.pow 2).mul_int (b.mul_int (order_power_zero hw 4)) using 1 <;> norm_num <;> ring

def powerSum (A d : ℕ) : ℚ := ∑ i ∈ range A,(i:ℚ)^d

theorem unit_taylor {q : ℕ} (hq : p∣q) (a : ℕ) (e : ℤ) (he : 0≤e) (hv : O p e (q:ℚ)) :
    let q' : ℚ := q
    let t := fun d k => q'^d * powerSum a d * L p k q
    O p (4*e) (L p 2 (q*a)-(t 0 2-2*t 1 3+3*t 2 4-4*t 3 5)) ∧
    O p (5*e) (L p 2 (q*a)-(t 0 2-2*t 1 3+3*t 2 4-4*t 3 5+5*t 4 6)) ∧
    O p (2*e) (L p 4 (q*a)-(t 0 4-4*t 1 5)) := by
  let u := fun j:ℕ => (j:ℚ)⁻¹
  let w := fun i j:ℕ => ((q*i+j:ℕ):ℚ)⁻¹
  let z := fun i j:ℕ => ((q*i:ℕ):ℚ)*u j
  have tp (i : ℕ) (j:ℕ) (hj : j∈UnitsBelow p q) := taylorAux (i:=i) hq (mem_filter.mp hj).2 e he hv
  have eig (d b : ℕ) (a0 : ℚ) :
      (∑i∈range a,∑j∈UnitsBelow p q, a0*(u j)^b*(z i j)^d) =
        a0*((q:ℚ)^d*powerSum a d*L p (b+d) q) := by
    dsimp [u,z,powerSum,L]
    simp only [mul_sum,sum_mul,mul_pow,pow_add,Nat.cast_mul]
    rw [sum_comm (s:=UnitsBelow p q) (t:=range a)]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  have hA := O.sum (range a) _ (fun i _ => O.sum (UnitsBelow p q) _ (fun j hj => (tp i j hj).1))
  have hB := O.sum (range a) _ (fun i _ => O.sum (UnitsBelow p q) _ (fun j hj => (tp i j hj).2.1))
  have hC := O.sum (range a) _ (fun i _ => O.sum (UnitsBelow p q) _ (fun j hj => (tp i j hj).2.2))
  dsimp only
  have tr (b d : ℕ) (a0 : ℚ) : (∑i∈range a,∑j∈UnitsBelow p q,a0*(u j)^b*(z i j)^d) =
      a0*((q:ℚ)^d*powerSum a d*L p (b+d) q) := eig d b a0
  have ee (b d : ℕ) (a0 : ℚ) : a0*((q:ℚ)^d*powerSum a d*L p (b+d) q) =
      (∑i∈range a,∑j∈UnitsBelow p q,a0*(u j)^b*(z i j)^d) := (tr b d a0).symm
  have e0 (b : ℕ) : (q:ℚ)^0*powerSum a 0*L p b q = ∑i∈range a,∑j∈UnitsBelow p q,(u j)^b := by
    simpa only [pow_zero,mul_one,one_mul,Nat.add_zero] using ee b 0 1
  have e1 (b : ℕ) (d:ℕ) (c:ℚ) : c*((q:ℚ)^d*powerSum a d*L p (b+d) q) =
      ∑i∈range a,∑j∈UnitsBelow p q,c*(u j)^b*(z i j)^d := ee b d c
  have sA (i j : ℕ) :
      (u j)^2*(1-2*z i j+3*z i j^2-4*z i j^3) =
        (u j)^2-2*(u j)^2*z i j^1+3*(u j)^2*z i j^2-4*(u j)^2*z i j^3 := by ring
  have sB (i j : ℕ) :
      (u j)^2*(1-2*z i j+3*z i j^2-4*z i j^3+5*z i j^4) =
        (u j)^2-2*(u j)^2*z i j^1+3*(u j)^2*z i j^2-4*(u j)^2*z i j^3+5*(u j)^2*z i j^4 := by ring
  have sC (i j : ℕ) : (u j)^4*(1-4*z i j)=(u j)^4-4*(u j)^4*z i j^1 := by ring
  change O p (4*e) (∑i∈range a,∑j∈UnitsBelow p q, ((w i j)^2-(u j)^2*(1-2*z i j+3*z i j^2-4*z i j^3))) at hA
  change O p (5*e) (∑i∈range a,∑j∈UnitsBelow p q, ((w i j)^2-(u j)^2*(1-2*z i j+3*z i j^2-4*z i j^3+5*z i j^4))) at hB
  change O p (2*e) (∑i∈range a,∑j∈UnitsBelow p q, ((w i j)^4-(u j)^4*(1-4*z i j))) at hC
  rw [unit_block_partition hq a 2,unit_block_partition hq a 4,e0 2,e0 4,
    e1 2 1 2,e1 2 2 3,e1 2 3 4,e1 2 4 5,e1 4 1 4]
  simp only [sA,sB,sC,sum_sub_distrib,sum_add_distrib] at hA hB hC
  exact ⟨hA,hB,hC⟩

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
theorem powerSum_0 (a : ℕ) : powerSum a 0 = a := by
  induction a with
  | zero => norm_num [powerSum]
  | succ a ih =>
    rw [show powerSum (a+1) 0 = powerSum a 0+(a:ℚ)^0 by simp [powerSum,sum_range_succ],ih]
    push_cast
    ring

theorem powerSum_1 (a : ℕ) : powerSum a 1 = (a:ℚ)*(a-1)/2 := by
  induction a with
  | zero => norm_num [powerSum]
  | succ a ih =>
    rw [show powerSum (a+1) 1 = powerSum a 1+(a:ℚ)^1 by simp [powerSum,sum_range_succ],ih]
    push_cast
    ring

theorem powerSum_2 (a : ℕ) : powerSum a 2 = (a:ℚ)*(a-1)*(2*a-1)/6 := by
  induction a with
  | zero => norm_num [powerSum]
  | succ a ih =>
    rw [show powerSum (a+1) 2 = powerSum a 2+(a:ℚ)^2 by simp [powerSum,sum_range_succ],ih]
    push_cast
    ring

theorem powerSum_3 (a : ℕ) : powerSum a 3 = (a:ℚ)^2*(a-1)^2/4 := by
  induction a with
  | zero => norm_num [powerSum]
  | succ a ih =>
    rw [show powerSum (a+1) 3 = powerSum a 3+(a:ℚ)^3 by simp [powerSum,sum_range_succ],ih]
    push_cast
    ring

theorem powerSum_4 (a : ℕ) : powerSum a 4 = (a:ℚ)*(a-1)*(2*a-1)*(3*a^2-3*a-1)/30 := by
  induction a with
  | zero => norm_num [powerSum]
  | succ a ih =>
    rw [show powerSum (a+1) 4 = powerSum a 4+(a:ℚ)^4 by simp [powerSum,sum_range_succ],ih]
    push_cast
    ring
end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

def momentA (p : ℕ) := L p 2 p / p - (p:ℚ)*L p 4 p
def momentB (p : ℕ) := L p 4 p / p

theorem first_field (h5 : 5≤p) : O p 1 (L p 1 p) ∧ O p 1 (L p 2 p) := by
  constructor
  · apply field_moment_bound _ _ h5
    change ¬p∣1
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · apply field_moment_bound _ _ h5
    norm_num;exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem field_five (h5 : 5≤p) : O p 1 (L p 5 p) := by
  by_cases h : p=31
  · subst p
    unfold O
    decide +kernel
  · apply field_moment_bound _ _ h5
    change ¬p∣31
    intro hd
    exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 31)).mp hd)

theorem fourth_field (h5 : 5≤p) (h7 : 7≤p) : O p 1 (L p 4 p) := by
  apply field_moment_bound _ _ h5
  change ¬p∣3*5
  intro hh
  rcases hp.out.dvd_mul.mp hh with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem sum_integral (a d : ℕ) : O p 0 (powerSum a d) :=
  O.sum _ _ (fun i _ => order_power_zero (O.nat p i) d)

theorem momentA_int (h5 : 5≤p) : O p 0 (momentA p) := by
  have h := (first_field (p:=p) h5).2.scale_inv (by exact_mod_cast hp.out.ne_zero : (p:ℚ)≠0)
  rw [padicValRat.self hp.out.one_lt] at h
  exact (h.weaken (by decide)).sub ((O.nat p p).mul_int (L_integral 4 p))

theorem momentB_order : O p (-1) (momentB p) := by
  have h := (L_integral (p:=p) 4 p).scale_inv (by exact_mod_cast hp.out.ne_zero : (p:ℚ)≠0)
  simpa [momentB,padicValRat.self hp.out.one_lt] using h

theorem L4_translate (h5 : 5≤p) (a : ℕ) :
    O p 2 (L p 4 (p*a) - (a:ℚ)*L p 4 p) := by
  have h := (unit_taylor (dvd_refl p) a 1 (by decide) (O.prime p)).2.2
  dsimp only at h
  rw [powerSum_0,pow_zero,one_mul,pow_one] at h
  have t := (((O.nat p 4).int_mul (O.prime p)).mul_int (sum_integral a 1)).mul (field_five h5)
  convert h.sub t using 1;push_cast;ring

theorem moment_base (h5 : 5≤p) {a : ℕ} (hu : ¬p∣a) :
    O p 3 (J p (p*a)-momentA p-momentB p*((p*a:ℕ):ℚ)^2) := by
  have ht := (unit_taylor (dvd_refl p) a 1 (by decide) (O.prime p)).1
  have c := cube_reflection p (dvd_refl p) h5 (O.prime p)
  have d := (((O.nat p 2).int_mul (O.prime p)).mul_int (sum_integral a 1)).mul c
  have t := (((O.nat p 4).int_mul ((O.prime p).pow 3)).mul_int (sum_integral a 3)).mul (field_five h5)
  have eq : O p 4 (L p 2 (p*a)-((a:ℚ)*L p 2 p+(p:ℚ)^2*a*((a:ℚ)^2-1)*L p 4 p)) := by
    dsimp only at ht
    convert (ht.sub d).sub t using 1
    · norm_num
    · simp only [powerSum_0,powerSum_1,powerSum_2,powerSum_3]
      push_cast;ring
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  have a0 : (a:ℚ)≠0 := by exact_mod_cast (fun hh => hu (hh ▸ dvd_zero _) : a ≠ 0)
  have hh := (eq.scale_inv p0).mul_int (O.inv_nat _ hu)
  rw [padicValRat.self hp.out.one_lt] at hh
  convert hh using 1
  · norm_num
  · unfold J momentA momentB
    push_cast;field_simp;ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
variable {p : ℕ} [hp : Fact p.Prime]

private theorem sixth_unit (h5 : 5≤p) : O p 0 (1/6:ℚ) := by
  have h : ¬p∣2*3 := by
    intro d;rcases hp.out.dvd_mul.mp d with v|v <;> have := Nat.le_of_dvd (by decide) v <;> omega
  simpa [one_div] using O.inv_nat 6 h

theorem moment_lift (h5 : 5≤p) (a : ℕ) (ha : a≠0) :
    let q := p*a
    O p 3 (J p (q*p) - J p q - ((p:ℚ)^2-1)*momentB p*(q:ℚ)^2) := by
  let q := p*a
  let b := padicValRat p (q:ℚ)
  have q0 : (q:ℚ)≠0 := by exact_mod_cast mul_ne_zero hp.out.ne_zero ha
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  have qdvd : p∣q := dvd_mul_right ..
  have qo : O p b (q:ℚ) := Or.inr le_rfl
  have q1 : O p 1 (q:ℚ) := by simpa [q] using (O.prime p).mul_int (O.nat p a)
  have b1 : 1≤b := q1.resolve_left q0
  let P : ℚ := p
  let Q : ℚ := q
  have pt : O p 0 P := O.nat p p
  have qt : O p 0 Q := O.nat p q
  have one : O p 0 (1:ℚ) := O.nat p 1
  have two : O p 0 (2:ℚ) := O.nat p 2
  have three : O p 0 (3:ℚ) := O.nat p 3
  have pm := pt.sub one
  have h := (unit_taylor qdvd p b (by omega) qo).2.1
  dsimp only at h
  have ht := (h.scale_inv p0).scale_inv q0
  rw [padicValRat.self hp.out.one_lt] at ht
  have t3 := ((O.prime p).mul ((qo.pow 2))).mul_int ((order_power_zero pm 2).mul_int (L_integral 5 q))
  have c4 := ((pm.mul_int ((two.mul_int pt).sub one)).mul_int ((((three.mul_int pt).mul_int pt).sub (three.mul_int pt)).sub one)).mul_int (sixth_unit h5)
  have t4 := (qo.pow 3).mul_int (c4.mul_int (L_integral 6 q))
  have c := cube_reflection q qdvd h5 qo
  have l4 := L4_translate (p:=p) h5 a
  have ql := (q1.mul l4).mul_int ((order_power_zero pt 2).sub one)
  change O p 3 (J p (q*p)-J p q-((p:ℚ)^2-1)*momentB p*(q:ℚ)^2)
  have t := ((((ht.weaken (by change (3:ℤ)≤5*b-1-b;omega)).sub
    (t3.weaken (by omega))).add (t4.weaken (by omega))).sub (pm.int_mul (c.weaken (by omega)))).add
    (ql.weaken (by decide : (3:ℤ)≤1+2))
  convert t using 1
  unfold J momentB
  simp only [powerSum_0,powerSum_1,powerSum_2,powerSum_3,powerSum_4]
  dsimp only [P,Q]
  push_cast
  have qa : (q:ℚ) = (p:ℚ)*a := by simp [q]
  field_simp
  dsimp only [q] at *
  push_cast
  ring

theorem uniform_J (h5 : 5≤p) (a : ℕ) (ha : 0<a) :
    O p 3 (J p (p*a)-momentA p-momentB p*((p*a:ℕ):ℚ)^2) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hd : p∣a
    · obtain ⟨s,rfl⟩ := hd
      have hs : 0<s := Nat.pos_of_mul_pos_left ha
      have hlt : s<p*s := by
        calc s = 1*s := by simp
             _ < p*s := Nat.mul_lt_mul_of_pos_right hp.out.one_lt hs
      have old := ih s hlt hs
      have next := moment_lift (p:=p) h5 s hs.ne'
      dsimp only at next
      rw [mul_comm (p*s) p] at next
      convert next.add old using 1;push_cast;ring
    · exact moment_base h5 hd

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem first_reflection (k : ℕ) (hk : p∣k) (h5 : 5≤p)
    {e : ℤ} (hv : O p e (k:ℚ)) :
    O p (5*e) (L p 1 k + (k:ℚ)*L p 2 k/2 - (k:ℚ)^3 * L p 4 k/4) := by
  rw [L_first_reflection p k hk]
  apply O.sum
  intro j hj
  obtain ⟨js,ju⟩ := unitsBelow_mem.mp hj
  have ji := O.inv_nat j ju
  have ci := O.inv_nat (k-j) (unitsBelow_mem.mp (unitsBelow_complement hk hj)).2
  have num := order_power_zero ((O.nat p k).sub ((O.nat p 2).mul_int (O.nat p j))) 2
  have frac := (((num.neg.mul_int (order_power_zero (half_unit (p:=p) h5) 3)).mul_int
    (order_power_zero ji 4)).mul_int (order_power_zero ci 4))
  convert (hv.pow 5).mul_int frac using 1
  · norm_num
  · rw [Nat.cast_sub js.le]
    have hne : (k:ℚ)-(j:ℚ)≠0 := sub_ne_zero.mpr (by exact_mod_cast js.ne')
    have jnz : (j:ℚ)≠0 := by exact_mod_cast (fun h => ju (h ▸ dvd_zero p) : j≠0)
    field_simp
    ring

theorem uniform_L1 (h5 : 5≤p) (a : ℕ) (ha : 0<a) :
    O p 3 (L p 1 (p*a)/((p*a:ℕ):ℚ)^2+momentA p/2+momentB p*((p*a:ℕ):ℚ)^2/4) := by
  let q := p*a
  let b := padicValRat p (q:ℚ)
  have q0 : (q:ℚ)≠0 := by exact_mod_cast mul_ne_zero hp.out.ne_zero ha.ne'
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  have qo : O p b (q:ℚ) := Or.inr le_rfl
  have q1 : O p 1 (q:ℚ) := by simpa [q] using (O.prime p).mul_int (O.nat p a)
  have b1 : 1≤b := q1.resolve_left q0
  have fr := first_reflection q (dvd_mul_right ..) h5 qo
  have base := ((fr.scale_inv q0).scale_inv q0).weaken (show (3:ℤ)≤5*b-b-b by omega)
  have uj := (uniform_J (p:=p) h5 a ha).mul_int (half_unit (p:=p) h5)
  have shift := (q1.mul (L4_translate (p:=p) h5 a)).mul_int (order_power_zero (half_unit (p:=p) h5) 2)
  convert (base.sub uj).add shift using 1
  unfold J momentB
  dsimp only [q]
  push_cast at q0 ⊢
  field_simp
  ring

theorem whole_L1 (h5 : 5≤p) (m : ℕ) :
    O p (2*((m:ℤ)+1)) (L p 1 (p^(m+1))) := by
  let q := p*p^m
  have q0 : (q:ℚ)≠0 := by exact_mod_cast mul_ne_zero hp.out.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have qo : O p ((m:ℤ)+1) (q:ℚ) := by simpa [q,add_comm] using (O.prime p).mul ((O.prime p).pow m)
  have hj := uniform_L1 (p:=p) h5 (p^m) (pow_pos hp.out.pos _)
  have a := (momentA_int (p:=p) h5).mul_int (half_unit (p:=p) h5)
  have b := ((momentB_order (p:=p)).mul (qo.pow 2)).mul_int (order_power_zero (half_unit (p:=p) h5) 2)
  have rem := (((hj.weaken (by decide : (0:ℤ)≤3)).sub a).sub (b.weaken (by omega)))
  rw [pow_succ' p m]
  convert (qo.pow 2).mul_int rem using 1
  · norm_num
  · change L p 1 q = (q:ℚ)^2 * (L p 1 q/(q:ℚ)^2+momentA p/2+momentB p*(q:ℚ)^2/4-momentA p*(1/2)-momentB p*(q:ℚ)^2*(1/2)^2)
    field_simp
    ring

end OMA.S_oeis_a357959.Tower

namespace OMA.S_oeis_a357959.Tower

theorem higher (p r : ℕ) (hp : p.Prime) (h5 : 5≤p) (hr : 2≤r) :
    (5*W (p^r-1)+2*Z (p^r) ≡ 5*W (p^(r-1)-1)+2*Z (p^(r-1)) [MOD p^(3*r+3)]) ∧
    (W (p^r-1)^5*Z (p^r)^6 ≡ W (p^(r-1)-1)^5*Z (p^(r-1))^6 [MOD p^(3*r+3)]) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  have hm : 1 ≤ m := by omega
  by_cases exc : p=5 ∧ m=1
  · obtain ⟨rfl,rfl⟩ := exc;exact five_square
  let _ : Fact p.Prime := ⟨hp⟩
  have nr : O p ((m:ℤ)+1) ((p*p^m:ℕ):ℚ) := by
    simpa [add_comm] using (O.prime p).mul ((O.prime p).pow m)
  have hbn : O p 2 (momentB p*((p*p^m:ℕ):ℚ)) := by
    by_cases h : 7 ≤ p
    · have one := (fourth_field (p:=p) h5 h).scale_inv (by exact_mod_cast hp.ne_zero : (p:ℚ)≠0)
      rw [padicValRat.self hp.one_lt] at one
      exact (one.int_mul nr).weaken (by omega)
    · have hn : p≠6 := by rintro rfl;norm_num at hp
      have pf : p=5 := by omega
      exact ((momentB_order (p:=p)).mul nr).weaken (by omega)
  obtain ⟨h1,h2⟩ := first_field (p:=p) h5
  obtain ⟨hc,full,shift⟩ := cubic_moments (p:=p) h5 m hm
  have ret := retained_all hm h5 _ _ (momentA_int (p:=p) h5) momentB_order hbn
    (uniform_J h5) (uniform_L1 h5) (lower_s1 h2 h5 m hm) (lower_s2 h2 m hm)
  exact tower_from_local hm h5 _ _ _ (momentA_int (p:=p) h5) momentB_order hbn
    (uniform_J h5) h1 h2 full hc shift (whole_L1 h5 m) ret

end OMA.S_oeis_a357959.Tower

theorem OMA.solution : type_of% @OMA.S_oeis_a357959.main :=
  ⟨OMA.S_oeis_a357959.prime_congruences, OMA.S_oeis_a357959.Tower.higher⟩
