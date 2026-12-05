import OMAStatements.S_mse_2730611
import Mathlib

/-! STATUS: NEW

A counterexample to Pedja's proposed Fibonacci-polynomial primality test
(Math Stack Exchange 2730611, April 2018). Mike Earnest gave the prime
direction in the original discussion. The first moments of Fibonacci
polynomials over finite fields are studied in Fernando and Rashid (2017),
section 5, https://arxiv.org/abs/1712.07723.

The field moment at each prime factor is computed by a formal generating
function, whose two geometric-series factors reduce coefficient extraction
to a signed arithmetic progression. The interval of the original sum
consists of whole residue blocks. Combining three local calculations
proves the composite passes the original test.
Paper and independent direct evaluator:
https://github.com/Mapika/open-math-agents/tree/02ad6116f2ba7b68b264934633c218958e6f5f06/research/fibonacci-polynomial-counterexample
-/

namespace FibMoment
open OMA.S_mse_2730611 PowerSeries

noncomputable abbrev value (p n : ℕ) (x : ZMod p) := (fibPoly n).eval₂ (Int.castRingHom (ZMod p)) x

noncomputable def series (p : ℕ) (x : ZMod p) : PowerSeries (ZMod p) :=
  PowerSeries.mk (fun i => value p (i+1) x)

private theorem value_rec (p i) (x : ZMod p) :
    value p (i+2) x = x*value p (i+1) x + value p i x := by
  simp [value, fibPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul]

private theorem series_rec (p) (x : ZMod p) :
    ((1-X^2) - C x * X) * series p x = 1 := by
  let f := series p x
  change ((1-X^2) - C x*X)*f = 1
  have e : ((1-X^2)-C x*X)*f = f-X^2*f-C x*(X*f) := by ring
  rw [e]
  ext n
  simp only [map_sub,coeff_C_mul]
  cases n with
  | zero => simp [f,series,value,fibPoly]
  | succ n =>
    rw [coeff_succ_X_mul]
    cases n with
    | zero => simp [coeff_X_pow_mul',f,series,value,fibPoly]
    | succ n =>
      simp only [coeff_X_pow_mul',show 2 ≤ n+1+1 by omega,if_true,show n+1+1-2=n by omega,
        f,series,coeff_mk,coeff_one,Nat.succ_ne_zero,if_false]
      rw [value_rec p (n+1)]
      ring

private theorem sum_top (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (∑ x : ZMod p, x^(p-1)) = -1 := by
  have h (x : ZMod p) : x^(p-1) = if x = 0 then 0 else 1 := by
    split_ifs with hx
    · subst x; exact zero_pow (by omega)
    · exact ZMod.pow_card_sub_one_eq_one hx
  simp_rw [h]
  rw [Finset.sum_ite]
  simp [Finset.filter_ne', ZMod.card, Nat.cast_sub (show 1 ≤ p by omega)]

private abbrev PS (p : ℕ) := PowerSeries (ZMod p)

private noncomputable def geom (p : ℕ) (x : ZMod p) (A : PS p) :=
  ∑ i ∈ Finset.range p, (C x*X)^i * A^(p-1-i)

private theorem clear_one (p : ℕ) [Fact p.Prime] (hp : 2 < p) (x : ZMod p) :
    ((1-X^2 : PS p)^p - (1-X^2)*X^(p-1)) * series p x =
      geom p x (1-X^2) - X^(p-1) := by
  let A : PS p := 1-X^2
  let B : PS p := C x*X
  let S := geom p x A
  have g : S*(B-A)=B^p-A^p := geom_sum₂_mul B A p
  have b : B^p=B*X^(p-1) := by
    dsimp [B]
    rw [mul_pow,← map_pow, ZMod.pow_card, mul_assoc, ← pow_succ']
    congr 2
    omega
  have d : A^p-A*X^(p-1) = (S-X^(p-1))*(A-B) := by
    linear_combination (norm := ring) g + b
  change (A^p-A*X^(p-1))*series p x = S-X^(p-1)
  rw [d,mul_assoc,show (A-B)*series p x=1 from series_rec p x,mul_one]

private theorem sum_geom (p : ℕ) [Fact p.Prime] (hp : 2 < p) (A : PS p) :
    (∑ x, geom p x A) = -X^(p-1) := by
  simp only [geom,mul_pow,← map_pow]
  rw [Finset.sum_comm]
  have h (i) : (∑ x : ZMod p, C (x^i) * X^i * A^(p-1-i)) =
      C (∑ x : ZMod p, x^i) * X^i * A^(p-1-i) := by
    rw [← Finset.sum_mul,← Finset.sum_mul,map_sum]
  simp_rw [h]
  rw [Finset.sum_eq_single (p-1)]
  · simp [sum_top p hp]
  · intro i hi hne
    have hi' : i < Fintype.card (ZMod p) - 1 := by
      rw [ZMod.card]; have := Finset.mem_range.mp hi; omega
    rw [FiniteField.sum_pow_lt_card_sub_one _ _ hi']; simp
  · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem spectral (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ((1-X^(p-1))*(1+X^(p+1)) : PS p) * (∑ x : ZMod p, series p x) = -X^(p-1) := by
  let : CharP (PS p) p := charP_of_injective_ringHom (f := (C : ZMod p →+* PS p)) C_injective p
  have d : ((1-X^2 : PS p)^p-(1-X^2)*X^(p-1)) = (1-X^(p-1))*(1+X^(p+1)) := by
    rw [sub_pow_char,one_pow,← pow_mul]
    have e1 : (X : PS p)^2 * X^(p-1) = X^(p+1) := by rw [←pow_add]; congr 1; omega
    have e2 : (X : PS p)^(p-1) * X^(p+1) = X^(2*p) := by rw [←pow_add]; congr 1; omega
    linear_combination (norm := ring) e1 + e2
  rw [← d,Finset.mul_sum]
  simp_rw [clear_one p hp]
  rw [Finset.sum_sub_distrib,sum_geom p hp]
  simp [ZMod.card, nsmul_eq_mul]

end FibMoment

namespace FibMoment
open PowerSeries

private def term (p a b m j : ℕ) : ZMod p :=
  if a ∣ m-b*j then (-1 : ZMod p)^j else 0

private noncomputable def coef (p a b m : ℕ) : ZMod p :=
  ∑ j ∈ Finset.range (m/b+1), term p a b m j

private theorem shift_term (p a b m j : ℕ) :
    term p a b (m+b) (j+1) = -term p a b m j := by
  simp only [term,Nat.mul_succ,show m+b-(b*j+b)=m-b*j by omega,pow_succ]
  split_ifs <;> ring

private theorem shift_coef (p a b m : ℕ) (hb : 0 < b) :
    coef p a b (m+b) + coef p a b m = if a ∣ m+b then 1 else 0 := by
  unfold coef
  rw [Nat.add_div_right _ hb,Finset.sum_range_succ']
  simp_rw [shift_term]
  rw [Finset.sum_neg_distrib]
  simp only [term,Nat.mul_zero,Nat.sub_zero,pow_zero]
  abel

private noncomputable def axis (p a : ℕ) : PowerSeries (ZMod p) :=
  mk (fun m => if a ∣ m then 1 else 0)

private noncomputable def plane (p a b : ℕ) : PowerSeries (ZMod p) :=
  mk (coef p a b)

private theorem plane_step (p a b : ℕ) (hb : 0 < b) :
    (1+X^b)*plane p a b = axis p a := by
  rw [add_mul,one_mul]; ext n
  rw [map_add,coeff_X_pow_mul']
  simp only [plane,axis,coeff_mk]
  by_cases h : b ≤ n
  · obtain ⟨t,rfl⟩ : ∃ t,n=t+b := ⟨n-b,by omega⟩
    simpa using shift_coef p a b t hb
  · have e : n / b = 0 := Nat.div_eq_of_lt (by omega)
    simp [h,coef,e,term]

private theorem axis_step (p a : ℕ) (ha : 0 < a) :
    (1-X^a)*axis p a = 1 := by
  rw [sub_mul,one_mul]; ext n
  rw [map_sub,coeff_X_pow_mul']
  simp only [axis,coeff_mk,coeff_one]
  by_cases h : a ≤ n
  · obtain ⟨t,rfl⟩ : ∃ t,n=t+a := ⟨n-a,by omega⟩
    simp [ha.ne']
  · by_cases e : n=0
    · simp [e,ha.ne']
    · have nd : ¬a ∣ n := fun hd => h (Nat.le_of_dvd (by omega) hd)
      simp [h,nd,e]

theorem field_sum (p n : ℕ) [Fact p.Prime] (hp : 2 < p) (hn : p ≤ n) :
    (∑ x : ZMod p, (OMA.S_mse_2730611.fibPoly n).eval₂ (Int.castRingHom (ZMod p)) x) =
      -∑ j ∈ Finset.range ((n-p)/(p+1)+1),
        if (p-1) ∣ (n-p)-(p+1)*j then (-1 : ZMod p)^j else 0 := by
  let P := plane p (p-1) (p+1)
  let D : PowerSeries (ZMod p) := (1-X^(p-1))*(1+X^(p+1))
  have dp : D*P = 1 := by
    dsimp [D,P]
    rw [mul_assoc,plane_step _ _ _ (by omega),axis_step _ _ (by omega)]
  have eqs : (∑ x : ZMod p, series p x) = -(X^(p-1)*P) := by
    calc
      _ = ((∑ x : ZMod p, series p x) * D)*P := by rw [mul_assoc,dp,mul_one]
      _ = _ := by rw [mul_comm _ D,show D*(∑ x : ZMod p, series p x) = -X^(p-1) from spectral p hp]; ring
  have h := congrArg (coeff (n-1)) eqs
  simp only [map_sum,series,coeff_mk,map_neg,coeff_X_pow_mul',show p-1 ≤ n-1 by omega,if_true,
    show n-1-(p-1)=n-p by omega,show n-1+1=n by omega,P,plane,coef,term] at h
  exact h

end FibMoment

namespace FibCounter
open OMA.S_mse_2730611
private theorem casting (p n k : ℕ) : (((fibPoly n).eval (k : ℤ) : ℤ) : ZMod p) = FibMoment.value p n k := by
  simpa [FibMoment.value] using (Polynomial.eval₂_hom (p := fibPoly n) (Int.castRingHom (ZMod p)) (k : ℤ)).symm

private theorem sum_block (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) :
    ∑ k ∈ Finset.range p, f k = ∑ x : ZMod p, f x := by
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i => i.val
      invFun := fun x => ⟨x.val,ZMod.val_lt x⟩
      left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
      right_inv := fun x => ZMod.natCast_zmod_val x }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem blocks (p n m : ℕ) [NeZero p] :
    ((∑ k ∈ Finset.range (m*p), (fibPoly n).eval (k:ℤ) : ℤ) : ZMod p) =
      (m : ZMod p) * ∑ x : ZMod p, FibMoment.value p n x := by
  push_cast
  simp only [casting]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
    rw [sum_block]
    push_cast
    ring

private theorem alt_even {R : Type*} [Ring R] (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), (-1:R)^i = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,pow_succ]
    simp

private theorem alt_odd {R : Type*} [Ring R] (k : ℕ) :
    ∑ i ∈ Finset.range (2*k+1), (-1:R)^i = 1 := by
  rw [Finset.sum_range_succ,alt_even,even_two_mul k |>.neg_one_pow]
  simp

private noncomputable def total (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (fibPoly n).eval (k:ℤ)

set_option maxRecDepth 8192 in
private theorem progress19739 :
    (∑ j ∈ Finset.range 635858724206, if 19738 ∣ 12551851215825714-19740*j then (-1:ZMod 19739)^j else 0) =
      ∑ k ∈ Finset.range 64429905, (-1:ZMod 19739)^(1267+9869*k) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun k _ => 1267+9869*k)
  · intro k hk
    have := Finset.mem_range.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    exact ⟨635923154110-(1267+9869*k)-k, by omega⟩
  · intro k₁ _ k₂ _ he
    omega
  · intro j hj
    obtain ⟨hj, t,ht⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj
    clear hj
    have leProd : 19740*j ≤ 12551851215825714 := by omega
    have eqProd : 19738*t + 19740*j = 12551851215825714 := by
      rw [← ht,Nat.sub_add_cancel leProd]
    have sumLe : j+t ≤ 635923154110 := by
      by_contra! hn
      linarith only [Nat.succ_le_of_lt hn, eqProd]
    let k := 635923154110-(j+t)
    have eqK : k+(j+t)=635923154110 := Nat.sub_add_cancel sumLe
    have image : 1267+9869*k=j := by linarith only [eqProd,eqK]
    have upper (u v : ℕ) (hm : 1267+9869*v=u) (hu : u < 635858724206) : v < 64429905 := by
      by_contra! hv
      have hl := Nat.mul_le_mul_left 9869 hv
      linarith only [hl,hu,hm]
    exact ⟨k,Finset.mem_range.mpr (upper j k image hj'),image⟩
  · intro k hk
    rfl

private theorem field19739 : (∑ x : ZMod 19739, FibMoment.value 19739 12551851215845453 x) = -(-1 : ZMod 19739) := by
  let : Fact (Nat.Prime 19739) := ⟨by norm_num⟩
  have hh := FibMoment.field_sum 19739 12551851215845453 (by decide) (by decide)
  change _ = - (∑ j ∈ Finset.range 635858724206, if 19738 ∣ 12551851215825714-19740*j then (-1:ZMod 19739)^j else 0) at hh
  rw [hh,progress19739]
  apply congrArg Neg.neg
  simp only [pow_add,pow_mul]
  rw [show (-1:ZMod 19739)^1267 = -1 by norm_num,
      show (-1:ZMod 19739)^9869 = -1 by norm_num]
  simp only [neg_one_mul,Finset.sum_neg_distrib]
  rw [show 64429905 = 2*32214952+1 by decide,alt_odd]

private theorem local19739 : total 12551851215845453 ≡ -1 [ZMOD 19739] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 19739).mp
  have hh := blocks 19739 12551851215845453 635890937527
  change ((total 12551851215845453 : ℤ) : ZMod 19739) = _ at hh
  rw [hh,field19739]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem progress20051 :
    (∑ j ∈ Finset.range 625965051657, if 20050 ∣ 12551851215825402-20052*j then (-1:ZMod 20051)^j else 0) =
      ∑ k ∈ Finset.range 62440405, (-1:ZMod 20051)^(1176+10025*k) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun k _ => 1176+10025*k)
  · intro k hk
    have := Finset.mem_range.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    exact ⟨626027492061-(1176+10025*k)-k, by omega⟩
  · intro k₁ _ k₂ _ he
    omega
  · intro j hj
    obtain ⟨hj, t,ht⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj
    clear hj
    have leProd : 20052*j ≤ 12551851215825402 := by omega
    have eqProd : 20050*t + 20052*j = 12551851215825402 := by
      rw [← ht,Nat.sub_add_cancel leProd]
    have sumLe : j+t ≤ 626027492061 := by
      by_contra! hn
      linarith only [Nat.succ_le_of_lt hn, eqProd]
    let k := 626027492061-(j+t)
    have eqK : k+(j+t)=626027492061 := Nat.sub_add_cancel sumLe
    have image : 1176+10025*k=j := by linarith only [eqProd,eqK]
    have upper (u v : ℕ) (hm : 1176+10025*v=u) (hu : u < 625965051657) : v < 62440405 := by
      by_contra! hv
      have hl := Nat.mul_le_mul_left 10025 hv
      linarith only [hl,hu,hm]
    exact ⟨k,Finset.mem_range.mpr (upper j k image hj'),image⟩
  · intro k hk
    rfl

private theorem field20051 : (∑ x : ZMod 20051, FibMoment.value 20051 12551851215845453 x) = -(1 : ZMod 20051) := by
  let : Fact (Nat.Prime 20051) := ⟨by norm_num⟩
  have hh := FibMoment.field_sum 20051 12551851215845453 (by decide) (by decide)
  change _ = - (∑ j ∈ Finset.range 625965051657, if 20050 ∣ 12551851215825402-20052*j then (-1:ZMod 20051)^j else 0) at hh
  rw [hh,progress20051]
  apply congrArg Neg.neg
  simp only [pow_add,pow_mul]
  rw [show (-1:ZMod 20051)^1176 = 1 by norm_num,
      show (-1:ZMod 20051)^10025 = -1 by norm_num]
  simp only [one_mul]
  rw [show 62440405 = 2*31220202+1 by decide,alt_odd]

private theorem local20051 : total 12551851215845453 ≡ -1 [ZMOD 20051] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 20051).mp
  have hh := blocks 20051 12551851215845453 625996270303
  change ((total 12551851215845453 : ℤ) : ZMod 20051) = _ at hh
  rw [hh,field20051]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem progress31713677 :
    (∑ j ∈ Finset.range 395786676, if 31713676 ∣ 12551851184131776-31713678*j then (-1:ZMod 31713677)^j else 0) =
      ∑ k ∈ Finset.range 25, (-1:ZMod 31713677)^(7611288+15856838*k) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun k _ => 7611288+15856838*k)
  · intro k hk
    have := Finset.mem_range.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    exact ⟨395786700-(7611288+15856838*k)-k, by omega⟩
  · intro k₁ _ k₂ _ he
    omega
  · intro j hj
    obtain ⟨hj, t,ht⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj
    clear hj
    have leProd : 31713678*j ≤ 12551851184131776 := by omega
    have eqProd : 31713676*t + 31713678*j = 12551851184131776 := by
      rw [← ht,Nat.sub_add_cancel leProd]
    have sumLe : j+t ≤ 395786700 := by
      by_contra! hn
      linarith only [Nat.succ_le_of_lt hn, eqProd]
    let k := 395786700-(j+t)
    have eqK : k+(j+t)=395786700 := Nat.sub_add_cancel sumLe
    have image : 7611288+15856838*k=j := by linarith only [eqProd,eqK]
    have upper (u v : ℕ) (hm : 7611288+15856838*v=u) (hu : u < 395786676) : v < 25 := by
      by_contra! hv
      have hl := Nat.mul_le_mul_left 15856838 hv
      linarith only [hl,hu,hm]
    exact ⟨k,Finset.mem_range.mpr (upper j k image hj'),image⟩
  · intro k hk
    rfl

private theorem field31713677 : (∑ x : ZMod 31713677, FibMoment.value 31713677 12551851215845453 x) = -(25 : ZMod 31713677) := by
  let : Fact (Nat.Prime 31713677) := ⟨by norm_num⟩
  have hh := FibMoment.field_sum 31713677 12551851215845453 (by decide) (by decide)
  change _ = - (∑ j ∈ Finset.range 395786676, if 31713676 ∣ 12551851184131776-31713678*j then (-1:ZMod 31713677)^j else 0) at hh
  rw [hh,progress31713677]
  apply congrArg Neg.neg
  simp only [pow_add,pow_mul]
  rw [show (-1:ZMod 31713677)^7611288 = 1 by norm_num,
      show (-1:ZMod 31713677)^15856838 = 1 by norm_num]
  simp

private theorem local31713677 : total 12551851215845453 ≡ -1 [ZMOD 31713677] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 31713677).mp
  have hh := blocks 31713677 12551851215845453 395786689
  change ((total 12551851215845453 : ℤ) : ZMod 31713677) = _ at hh
  rw [hh,field31713677]
  decide +kernel

theorem refutation : ¬ (type_of% @OMA.S_mse_2730611.main) := by
  intro h
  have a := (Int.modEq_and_modEq_iff_modEq_mul (m := 19739) (n := 20051) (by decide)).mp ⟨local19739,local20051⟩
  have b := (Int.modEq_and_modEq_iff_modEq_mul (m := 19739*20051) (n := 31713677) (by decide)).mp ⟨a,local31713677⟩
  have prim := (h 12551851215845453 (by decide)).mpr b
  exact (Nat.not_prime_of_dvd_of_lt (m := 19739) (by decide) (by decide) (by decide)) prim
end FibCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2730611.main) := FibCounter.refutation
