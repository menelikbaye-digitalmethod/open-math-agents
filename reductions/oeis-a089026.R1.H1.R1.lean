import OMAReductions.R_oeis_a089026_R1

/-!
The central and terminal first digits are governed by the same order-five
Wolstenholme binomial congruence. Meštrović, Congruences for Wolstenholme
primes (arXiv:1108.4178), Lemma 2(3), gives the endpoint congruence.
The proof below derives it by pairing complementary factors. A second
pairing of even and odd indices transfers the obstruction to the central
digit. All congruences are proved in the residue rings used here.
-/
namespace OMA.R_oeis_a089026_R1_H1_R1

open OMA.S_oeis_a089026
open Finset

private theorem unit_digit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hlt : i < p) (n : ℕ) :
    IsUnit (i : ZMod (p^n)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le.mpr hlt) (Nat.le_of_dvd hi h))).pow_right n

private theorem pair_sum {A : Type*} [AddCommMonoid A] (h : ℕ) (f : ℕ → A) :
    ∑ k ∈ range (2*h), f (k+1) = ∑ j ∈ range h, (f (j+1) + f (2*h-j)) := by
  rw [two_mul, sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun k => f (h+k+1)) h]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  congr 1; omega

private theorem pair_prod {A : Type*} [CommMonoid A] (h : ℕ) (f : ℕ → A) :
    ∏ k ∈ range (2*h), f (k+1) = ∏ j ∈ range h, (f (j+1) * f (2*h-j)) := by
  rw [two_mul, prod_range_add, prod_mul_distrib]
  congr 1
  rw [← prod_range_reflect (fun k => f (h+k+1)) h]
  apply prod_congr rfl
  intro j hj
  simp only [mem_range] at hj
  congr 1; omega

private theorem half_field {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (k : ℕ) (hk : k=2 ∨ k=4) :
    ∑ j ∈ range (p/2), ((((j+1 : ℕ) : ZMod p)⁻¹)^k) = 0 := by
  have odd := Nat.two_mul_div_two_add_one_of_odd (Fact.out (p := p.Prime) |>.odd_of_ne_two (by omega))
  have nonzero : k ≠ 0 := by omega
  have sum0 : ∑ i ∈ range p, ((i : ZMod p)⁻¹)^k = 0 := by
    calc
      _ = ∑ x : ZMod p, (x⁻¹)^k := by
        apply sum_bij' (s := range p) (t := univ) (fun (i : ℕ) _ => (i : ZMod p))
          (fun (x : ZMod p) _ => x.val)
        · simp
        · exact fun x _ => mem_range.mpr x.val_lt
        · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
        · exact fun x _ => ZMod.natCast_zmod_val x
        · intros; rfl
      _ = ∑ x : ZMod p, x^k := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^k)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  have h0 : ∑ j ∈ range (2*(p/2)), ((((j+1 : ℕ) : ZMod p)⁻¹)^k) = 0 := by
    have lens : range p = range (2*(p/2)+1) := congrArg range odd.symm
    rw [lens, sum_range_succ'] at sum0
    simpa only [Nat.cast_zero,inv_zero,zero_pow nonzero,add_zero] using sum0
  rw [pair_sum _ (fun i : ℕ => ((i : ZMod p)⁻¹)^k), sum_add_distrib] at h0
  have opposite : ∑ j ∈ range (p/2), (((2*(p/2)-j : ℕ) : ZMod p)⁻¹)^k =
      ∑ j ∈ range (p/2), (((j+1 : ℕ) : ZMod p)⁻¹)^k := by
    apply sum_congr rfl
    intro j hj
    have hlt := mem_range.mp hj
    have eq : ((2*(p/2)-j : ℕ) : ZMod p) = -((j+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show 2*(p/2)-j+(j+1)=p by omega, ZMod.natCast_self]
    rw [eq, inv_neg]
    rcases hk with rfl | rfl <;> ring
  rw [opposite, ← two_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h)))

private theorem high_zero {p : ℕ} [Fact p.Prime] {z : ZMod (p^5)}
    (h : (ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)) z = 0) :
    (p : ZMod (p^5))^4*z=0 := by
  have eq := ZMod.natCast_zmod_val z
  rw [← eq, map_natCast] at h
  obtain ⟨v,hv⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [← eq,hv,Nat.cast_mul,← mul_assoc,← pow_succ,← Nat.cast_pow,ZMod.natCast_self,zero_mul]

private theorem expand_product {A : Type*} [CommRing A] (P : A) (nil : P^5=0)
    (t : ℕ → A) (n : ℕ) :
    ∏ i ∈ range n, (1+2*P^2*t i) =
      1+2*P^2*(∑ i ∈ range n, t i) +
        2*P^4*((∑ i ∈ range n, t i)^2 - ∑ i ∈ range n, (t i)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,sum_range_succ,sum_range_succ]
    linear_combination 4*P*t n*((∑ i ∈ range n, t i)^2 - ∑ i ∈ range n, (t i)^2)*nil

/-- Meštrović, Lemma 2(3), proved here in the residue ring modulo p⁵. -/
private theorem central_choose_congruence {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (((2*p-1).choose (p-1) : ℕ) : ZMod (p^5)) =
      1 - (p : ZMod (p^5))^2 * ∑ k ∈ range (p-1), (((k+1 : ℕ) : ZMod (p^5))⁻¹)^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P : ZMod (p^5) := p
  let h := p/2
  have odd : 2*h+1=p := Nat.two_mul_div_two_add_one_of_odd (hp.odd_of_ne_two (by omega))
  have len : p-1=2*h := by omega
  let x (j : ℕ) : ZMod (p^5) := j+1
  let y (j : ℕ) : ZMod (p^5) := (2*h-j : ℕ)
  let t (j : ℕ) := (x j)⁻¹*(y j)⁻¹
  have ux (j : ℕ) (hj : j<h) : IsUnit (x j) := by
    simpa only [x,Nat.cast_add,Nat.cast_one] using unit_digit hp (i := j+1) (by omega) (by omega) 5
  have uy (j : ℕ) (hj : j<h) : IsUnit (y j) := unit_digit hp (by omega) (by omega) 5
  have xy (j : ℕ) (hj : j<h) : x j + y j=P := by
    dsimp [x,y,P]
    rw [← Nat.cast_one (R := ZMod (p^5)), ← Nat.cast_add, ← Nat.cast_add]
    congr 1; omega
  let red := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  have redt (j : ℕ) (hj : j<h) : red (t j) = -(((j+1 : ℕ) : ZMod p)⁻¹)^2 := by
    have xinv := congrArg red (ZMod.inv_mul_of_unit _ (ux j hj))
    have yinv := congrArg red (ZMod.inv_mul_of_unit _ (uy j hj))
    have hs := congrArg red (xy j hj)
    have rx : red (x j) = ((j+1 : ℕ) : ZMod p) := by simp [x,red]
    have rp : red P=0 := by simp [P,red]
    rw [map_add,rx,rp] at hs
    have ry : red (y j) = -((j+1 : ℕ) : ZMod p) := by linear_combination hs
    rw [map_mul,rx,map_one] at xinv
    rw [map_mul,ry,map_one] at yinv
    have rix : red ((x j)⁻¹) = (((j+1 : ℕ) : ZMod p)⁻¹) := (eq_inv_of_mul_eq_one_left xinv)
    have riy : red ((y j)⁻¹) = -(((j+1 : ℕ) : ZMod p)⁻¹) := by
      simpa only [inv_neg] using eq_inv_of_mul_eq_one_left yinv
    dsimp only [t]
    rw [map_mul,rix,riy]
    ring
  let S := ∑ j ∈ range h, t j
  let T := ∑ j ∈ range h, (t j)^2
  have rS : red S=0 := by
    dsimp only [S]
    rw [map_sum]
    calc
      _ = ∑ j ∈ range h, -(((j+1 : ℕ) : ZMod p)⁻¹)^2 :=
        sum_congr rfl (fun j hj => redt j (mem_range.mp hj))
      _ = 0 := by rw [sum_neg_distrib, half_field h7 2 (Or.inl rfl), neg_zero]
  have rT : red T=0 := by
    dsimp only [T]
    rw [map_sum]
    calc
      _ = ∑ j ∈ range h, (((j+1 : ℕ) : ZMod p)⁻¹)^4 := by
        apply sum_congr rfl
        intro j hj
        rw [map_pow, redt j (mem_range.mp hj)]
        ring
      _ = 0 := half_field h7 4 (Or.inr rfl)
  have nil : P^5=0 := by dsimp [P]; rw [← Nat.cast_pow,ZMod.natCast_self]
  have vanished : P^4*(S^2-T)=0 :=
    high_zero (p := p) (z := S^2-T) (by change red (S^2-T) = 0; rw [map_sub,map_pow,rS,rT]; ring)
  have tzero : P^4*T=0 := high_zero rT
  have pair1 (j : ℕ) (hj : j<h) :
      (1+P*(x j)⁻¹)*(1+P*(y j)⁻¹) = 1+2*P^2*t j := by
    have xx := ZMod.inv_mul_of_unit _ (ux j hj)
    have yy := ZMod.inv_mul_of_unit _ (uy j hj)
    rw [← xy j hj]
    dsimp only [t]
    linear_combination (y j+x j)*(y j)⁻¹*(-xx) + (y j+x j)*(x j)⁻¹*(-yy)
  have pair2 (j : ℕ) (hj : j<h) :
      (x j)⁻¹^2+(y j)⁻¹^2=P^2*(t j)^2-2*t j := by
    have xx := ZMod.inv_mul_of_unit _ (ux j hj)
    have yy := ZMod.inv_mul_of_unit _ (uy j hj)
    rw [← xy j hj]
    dsimp only [t]
    linear_combination - (y j)⁻¹^2*((x j)⁻¹*x j+1)*xx -
      (x j)⁻¹^2*((y j)⁻¹*y j+1)*yy - 2*(x j)⁻¹*(y j)⁻¹*((y j)⁻¹*y j*xx+yy)
  have binprod : (((2*p-1).choose (p-1) : ℕ) : ZMod (p^5)) =
      ∏ i ∈ range (p-1), (1+P*(((i+1 : ℕ) : ZMod (p^5))⁻¹)) := by
    let D : ZMod (p^5) := ((p-1).factorial : ℕ)
    have dprod : D = ∏ i ∈ range (p-1), ((i+1 : ℕ) : ZMod (p^5)) := by
      dsimp [D]
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    have unitD : IsUnit D := by
      exact (ZMod.isUnit_iff_coprime _ _).mpr
        ((hp.coprime_factorial_of_lt (by omega : p-1<p)).symm.pow_right 5)
    apply unitD.mul_left_inj.mp
    rw [dprod, ← prod_mul_distrib]
    calc
      _ = ∏ i ∈ range (p-1), ((p+1+i : ℕ) : ZMod (p^5)) := by
        rw [← dprod]
        dsimp [D]
        have eq := Nat.ascFactorial_eq_factorial_mul_choose p (p-1)
        rw [Nat.ascFactorial_eq_prod_range, show p+(p-1)=2*p-1 by omega, mul_comm] at eq
        simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod (p^5))) eq.symm
      _ = _ := by
        apply prod_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have u := ZMod.inv_mul_of_unit _ (unit_digit hp (i := i+1) (by omega) (by omega) 5)
        dsimp only [P]
        push_cast at u ⊢
        linear_combination -(p : ZMod (p^5))*u
  rw [binprod,len,pair_prod _ (fun i : ℕ => 1+P*(i : ZMod (p^5))⁻¹),
    pair_sum _ (fun i : ℕ => (i : ZMod (p^5))⁻¹^2)]
  change (∏ j ∈ range h, ((1+P*((j+1 : ℕ) : ZMod (p^5))⁻¹)*(1+P*(y j)⁻¹))) =
      1 - P^2 * ∑ j ∈ range h, ((((j+1 : ℕ) : ZMod (p^5))⁻¹)^2+(y j)⁻¹^2)
  simp only [Nat.cast_add,Nat.cast_one]
  have pr := prod_congr (s₁ := range h) rfl (fun j hj => pair1 j (mem_range.mp hj))
  have su := sum_congr (s₁ := range h) rfl (fun j hj => pair2 j (mem_range.mp hj))
  change (∏ j ∈ range h, ((1+P*(x j)⁻¹)*(1+P*(y j)⁻¹))) =
      1-P^2*(∑ j ∈ range h, ((x j)⁻¹^2+(y j)⁻¹^2))
  rw [pr,su,expand_product P nil,sum_sub_distrib,← mul_sum,← mul_sum]
  change 1+2*P^2*S+2*P^4*(S^2-T)=1-P^2*(P^2*T-2*S)
  linear_combination 2*vanished + tzero

private theorem cube_iff_weighted_zero {p n : ℕ} (hp : p.Prime) (hlt : n < p) :
    p^3 ∣ wolstenholme n ↔
    (p : ZMod (p^5))^2 * ∑ k ∈ range n, ((((k+1 : ℕ) : ZMod (p^5))⁻¹)^2) = 0 := by
  let D := n.factorial
  let A := ∑ k ∈ range n, (D/(k+1))^2
  let H := ∑ k ∈ range n, (1 : ℚ)/((k+1 : ℕ) : ℚ)^2
  have cancel (k : ℕ) (hk : k ∈ range n) : D/(k+1)*(k+1)=D :=
    Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (mem_range.mp hk))
  have hclear : H * (D : ℚ)^2 = A := by
    dsimp only [H,A]
    rw [sum_mul,Nat.cast_sum]
    apply sum_congr rfl
    intro k hk
    have hu : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hd : ((D / (k+1) : ℕ) : ℚ) * ((k+1 : ℕ) : ℚ) = D := by exact_mod_cast cancel k hk
    rw [← hd,Nat.cast_pow,mul_pow]
    field_simp
  have hq : H=(A : ℚ)/((D^2 : ℕ) : ℚ) := by
    apply (eq_div_iff (by dsimp [D]; positivity)).mpr
    simpa using hclear
  have he : wolstenholme n=H.num.natAbs := by
    unfold wolstenholme
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [H,Nat.add_comm]
  have res : (A : ZMod (p^5)) = (∑ k ∈ range n, (((k+1 : ℕ) : ZMod (p^5))⁻¹)^2)*(D : ZMod (p^5))^2 := by
    dsimp only [A]
    rw [Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro k hk
    have hd : ((D/(k+1) : ℕ) : ZMod (p^5)) * ((k+1 : ℕ) : ZMod (p^5))=D := by
      simpa only [Nat.cast_mul] using congrArg (fun z : ℕ => (z : ZMod (p^5))) (cancel k hk)
    have hu := unit_digit hp (i := k+1) (by omega) (by have := mem_range.mp hk; omega) 5
    rw [Nat.cast_pow,← mul_pow,← hd, mul_left_comm, ZMod.inv_mul_of_unit _ hu,mul_one]
  have uD : IsUnit (D : ZMod (p^5)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_factorial_of_lt hlt).symm.pow_right 5)
  constructor
  · intro hcube
    rw [he,hq,Rat.natCast_div_eq_divInt] at hcube
    have hA : p^3 ∣ A := hcube.trans (by
      simpa using Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (A : ℤ) (by dsimp [D]; positivity : ((D^2 : ℕ) : ℤ) ≠ 0)))
    apply (uD.pow 2).mul_left_inj.mp
    rw [mul_assoc,←res,zero_mul]
    obtain ⟨v,hv⟩ := hA
    rw [hv,Nat.cast_mul,Nat.cast_pow,←mul_assoc,←pow_add]
    norm_num [←Nat.cast_pow,ZMod.natCast_self]
  · intro hz
    have modA : ((p^2*A : ℕ) : ZMod (p^5)) = 0 := by
      rw [Nat.cast_mul,Nat.cast_pow,res,←mul_assoc,hz,zero_mul]
    have d := (ZMod.natCast_eq_zero_iff _ _).mp modA
    have da := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2)
      (show p^2*p^3 ∣ p^2*A by simpa only [←pow_add] using d)
    have cross : H.num*(D : ℤ)^2=(A : ℤ)*H.den := by
      have eq : (H.num : ℚ)*(D : ℚ)^2=(A : ℚ)*H.den := by
        rw [← Rat.mul_den_eq_num,← hclear]
        ring
      exact_mod_cast eq
    have crossN : H.num.natAbs*D^2=A*H.den := by
      simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs cross
    rw [he]
    apply (((hp.coprime_factorial_of_lt hlt).pow_left 3).pow_right 2).dvd_of_dvd_mul_right
    change p^3 ∣ H.num.natAbs*D^2
    rw [crossN]
    exact dvd_mul_of_dvd_left da _

private theorem odd_pairs {A : Type*} [AddCommMonoid A] (h : ℕ) (f : ℕ → A) :
    ∑ k ∈ range (2*h), f (k+1) =
      ∑ j ∈ range h, (f (2*(j+1))+f (2*h+1-2*(j+1))) := by
  have adjacent (n : ℕ) : ∑ k ∈ range (2*n), f (k+1) =
      ∑ j ∈ range n, (f (2*(j+1))+f (2*j+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
      rw [show 2*(n+1)=2*n+1+1 by omega]
      ac_rfl
  rw [adjacent,sum_add_distrib,sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun j => f (2*j+1)) h]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  congr 1; omega

private theorem reflected_term {p : ℕ} (P x y : ZMod (p^5)) (nil : P^5=0)
    (ux : IsUnit x) (uy : IsUnit y) (eq : y=P-x) :
    P^2*y⁻¹^2=P^2*x⁻¹^2+2*P^3*x⁻¹^3+3*P^4*x⁻¹^4 := by
  let v := x⁻¹
  have xv : x*v=1 := ZMod.mul_inv_of_unit _ ux
  apply (uy.pow 2).mul_left_inj.mp
  calc
    _ = P^2 := by rw [mul_assoc,←mul_pow,ZMod.inv_mul_of_unit _ uy]; simp
    _ = P^2*(x*v)^2+2*P^3*v*(x*v)*(x*v-1)+P^4*v^2*(1-4*(x*v)+3*(x*v)^2)
          +P^5*(2*v^3-6*x*v^4+3*P*v^4) := by rw [xv,nil]; ring
    _ = _ := by rw [eq]; dsimp [v]; ring

/-- Weighted half/full congruence: 2 H_half = 7 H_full modulo p³. -/
private theorem half_full {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    14 * ((p : ZMod (p^5))^2 * ∑ k ∈ range (p-1), (((k+1 : ℕ) : ZMod (p^5))⁻¹)^2) =
    4 * ((p : ZMod (p^5))^2 * ∑ k ∈ range (p/2), (((k+1 : ℕ) : ZMod (p^5))⁻¹)^2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let h := p/2
  let P : ZMod (p^5) := p
  let term (k : ℕ) := P^2 * (k : ZMod (p^5))⁻¹^2
  have odd : 2*h+1=p := Nat.two_mul_div_two_add_one_of_odd (hp.odd_of_ne_two (by omega))
  have len : p-1=2*h := by omega
  have nil : P^5=0 := by dsimp [P]; rw [← Nat.cast_pow,ZMod.natCast_self]
  have refl (k : ℕ) (hk : 0<k) (hlt : k<p) :
      term (p-k) = term k+2*P^3*(k : ZMod (p^5))⁻¹^3+3*P^4*(k : ZMod (p^5))⁻¹^4 := by
    apply reflected_term P _ _ nil (unit_digit hp hk hlt _) (unit_digit hp (by omega) (by omega) _)
    exact Nat.cast_sub (by omega)
  have each (j : ℕ) (hj : j<h) :
      16*(term (2*(j+1))+term (2*h+1-2*(j+1))) -
        2*(term (j+1)+term (2*h-j)) =
      4*term (j+1)-3*P^4*((j+1 : ℕ) : ZMod (p^5))⁻¹^4 := by
    rw [odd, show 2*h-j=p-(j+1) by omega, refl _ (by omega) (by omega), refl _ (by omega) (by omega)]
    let x : ZMod (p^5) := (j+1 : ℕ)
    let y : ZMod (p^5) := (2*(j+1) : ℕ)
    have xy : y=2*x := by simp [x,y]
    have ux := unit_digit hp (i := j+1) (by omega) (by omega) 5
    have uy := unit_digit hp (i := 2*(j+1)) (by omega) (by omega) 5
    have halves : x⁻¹=2*y⁻¹ := by
      apply ux.mul_left_inj.mp
      change x⁻¹*x=2*y⁻¹*x
      rw [ZMod.inv_mul_of_unit _ ux, mul_right_comm,←xy,ZMod.mul_inv_of_unit _ uy]
    dsimp only [term]
    change 16*(P^2*y⁻¹^2+(P^2*y⁻¹^2+2*P^3*y⁻¹^3+3*P^4*y⁻¹^4)) -
      2*(P^2*x⁻¹^2+(P^2*x⁻¹^2+2*P^3*x⁻¹^3+3*P^4*x⁻¹^4)) =
      4*(P^2*x⁻¹^2)-3*P^4*x⁻¹^4
    rw [halves]
    ring
  let red := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  have fourth : P^4 * (∑ j ∈ range h, (((j+1 : ℕ) : ZMod (p^5))⁻¹)^4) = 0 := by
    apply high_zero (p := p)
    change red _ = 0
    rw [map_sum]
    calc
      _ = ∑ j ∈ range h, (((j+1 : ℕ) : ZMod p)⁻¹)^4 := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have u := ZMod.inv_mul_of_unit _ (unit_digit hp (i := j+1) (by omega) (by omega) 5)
        have hu := congrArg red u
        rw [map_mul,map_natCast,map_one] at hu
        rw [map_pow,eq_inv_of_mul_eq_one_left hu]
      _ = 0 := half_field h7 4 (Or.inr rfl)
  have s := sum_congr (s₁ := range h) rfl (fun j hj => each j (mem_range.mp hj))
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,
      ←odd_pairs h term,←pair_sum h term] at s
  have weights (n : ℕ) : (p : ZMod (p^5))^2 * (∑ k ∈ range n, (((k+1 : ℕ) : ZMod (p^5))⁻¹)^2) =
      ∑ k ∈ range n, term (k+1) := by rw [mul_sum]
  rw [weights,weights,len]
  change 14 * (∑ k ∈ range (2*h), term (k+1)) = 4*(∑ k ∈ range h, term (k+1))
  have quart : (∑ j ∈ range h, 3*P^4*((j+1 : ℕ) : ZMod (p^5))⁻¹^4) =
      3*P^4*∑ j ∈ range h, ((j+1 : ℕ) : ZMod (p^5))⁻¹^4 := by rw [mul_sum]
  rw [quart] at s
  change 16*(∑ k ∈ range (2*h), term (k+1)) - 2*(∑ k ∈ range (2*h), term (k+1)) =
      4*((p : ZMod (p^5))^2*∑ j ∈ range h, (((j+1 : ℕ) : ZMod (p^5))⁻¹)^2) -
        3*P^4*∑ j ∈ range h, (((j+1 : ℕ) : ZMod (p^5))⁻¹)^4 at s
  rw [weights h] at s
  linear_combination s - 3*fourth

/-- The endpoint obstruction is exactly the order-five binomial congruence. -/
theorem endpoint_iff_binomial {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    p^3 ∣ wolstenholme (p-1) ↔ (2*p-1).choose (p-1) ≡ 1 [MOD p^5] := by
  rw [cube_iff_weighted_zero hp (by omega), ← ZMod.natCast_eq_natCast_iff, Nat.cast_one,
    central_choose_congruence hp h7]
  constructor
  · intro h; rw [h,sub_zero]
  · intro h; linear_combination -h

/-- For p>7, the middle and last first digits have simultaneous cube divisibility. -/
theorem central_iff_endpoint {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    p^3 ∣ wolstenholme (p/2) ↔ p^3 ∣ wolstenholme (p-1) := by
  rw [cube_iff_weighted_zero hp (by omega),cube_iff_weighted_zero hp (by omega)]
  have half := half_full hp (by omega)
  have u14 : IsUnit (14 : ZMod (p^5)) := by
    apply (ZMod.isUnit_iff_coprime 14 _).mpr
    apply Nat.Coprime.pow_right
    apply Nat.coprime_comm.mp
    apply hp.coprime_iff_not_dvd.mpr
    intro hv
    rcases hp.dvd_mul.mp (show p ∣ 2*7 by exact hv) with h | h
    · have := Nat.le_of_dvd (by decide : 0<2) h; omega
    · have := Nat.le_of_dvd (by decide : 0<7) h; omega
  have u4 : IsUnit (4 : ZMod (p^5)) := unit_digit hp (i := 4) (by decide) (by omega) 5
  constructor
  · intro h
    rw [h,mul_zero] at half
    exact u14.mul_right_inj.mp (half.trans (mul_zero _).symm)
  · intro h
    rw [h,mul_zero] at half
    exact u4.mul_right_inj.mp (half.symm.trans (mul_zero _).symm)

/-- No prime above seven satisfies the order-five Wolstenholme congruence. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p →
  ¬ (2*p-1).choose (p-1) ≡ 1 [MOD p^5]

/-- The remaining first digits exclude the central and final positions. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 < p → ∀ r : ℕ,
  0 < r → r < p-1 → 2*r+1 ≠ p → ¬ p^3 ∣ wolstenholme r

theorem main : H1 → H2 → OMA.R_oeis_a089026_R1.H1 := by
  intro hW interior p hp hp3 r hr hlt hd
  by_cases h7 : 7 < p
  · have odd := Nat.two_mul_div_two_add_one_of_odd (hp.odd_of_ne_two (by omega))
    by_cases last : r=p-1
    · subst r
      exact hW p hp h7 ((endpoint_iff_binomial hp (by omega)).mp hd)
    · by_cases middle : 2*r+1=p
      · have hr' : r=p/2 := by omega
        subst r
        exact hW p hp h7 ((endpoint_iff_binomial hp (by omega)).mp ((central_iff_endpoint hp h7).mp hd))
      · exact interior p hp h7 r hr (by omega) middle hd
  · have bound : ∀ p : Fin 8, p.val.Prime → 3 < p.val → ∀ r : Fin 8,
        0 < r.val → r.val < p.val → ¬ p.val^3 ∣ wolstenholme r.val := by decide +kernel
    exact bound ⟨p,by omega⟩ hp hp3 ⟨r,by omega⟩ hr hlt hd

end OMA.R_oeis_a089026_R1_H1_R1
