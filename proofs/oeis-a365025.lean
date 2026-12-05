import OMAStatements.S_oeis_a365025

-- Problem: oeis-a365025
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a365025.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A365025

open Finset

def scGood (p e : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ ((p : ℚ)⁻¹)^e

def scF (p i : ℕ) : ℚ := if p ∣ i then 0 else ((i : ℚ)⁻¹)^2

def scH (p L : ℕ) : ℚ := ∑ i ∈ range L, scF p (i+1)

def scQ (p : ℕ) (X : ℚ) (L : ℕ) : ℚ :=
  ∏ i ∈ range L, if p ∣ i+1 then 1 else (1 + X / ((i+1 : ℕ) : ℚ))

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem scZero (e : ℕ) : scGood p e 0 := by
  unfold scGood
  rw [padicNorm.zero]
  positivity

theorem scAdd {e : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p e b) :
    scGood p e (a+b) := padicNorm.nonarchimedean.trans (max_le ha hb)

theorem scSub {e : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p e b) :
    scGood p e (a-b) := padicNorm.sub.trans (max_le ha hb)

theorem scMul {e f : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p f b) :
    scGood p (e+f) (a*b) := by
  unfold scGood at *
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

theorem scMulInt {e : ℕ} {a : ℚ} (ha : scGood p e a) (b : ℤ) :
    scGood p e ((b : ℚ)*a) := by
  have hb : scGood p 0 b := by simpa [scGood] using (padicNorm.of_int (p := p) b)
  simpa using scMul hb ha

theorem scOfInt {e : ℕ} {z : ℤ} : scGood p e z ↔ (p : ℤ)^e ∣ z := by
  simpa [scGood, zpow_neg, inv_pow] using (padicNorm.dvd_iff_norm_le (p := p) (n := e) (z := z)).symm

theorem scNat {e i : ℕ} (h : p^e ∣ i) : scGood p e i := by
  apply (scOfInt (z := (i : ℤ))).mpr
  exact_mod_cast h

theorem scWeak {e f : ℕ} {x : ℚ} (h : scGood p e x) (hf : f ≤ e) : scGood p f x := by
  apply le_trans h
  apply pow_le_pow_of_le_one (by positivity) _ hf
  rw [inv_le_one₀ (by exact_mod_cast hp.out.pos)]
  exact_mod_cast hp.out.one_le

theorem scSum {α : Type*} {s : Finset α} {u : α → ℚ} {e : ℕ}
    (h : ∀ i ∈ s, scGood p e (u i)) : scGood p e (∑ i ∈ s, u i) :=
  padicNorm.sum_le' h (by positivity)

theorem scF_zeroGood (i : ℕ) : scGood p 0 (scF p i) := by
  by_cases hi : p ∣ i
  · simpa [scF, hi] using (scZero 0 (p := p))
  · have h := (padicNorm.nat_eq_one_iff (p := p) i).mpr hi
    simp only [scGood, scF, if_neg hi, inv_eq_one_div, pow_two, padicNorm.div,
      padicNorm.mul, padicNorm.one, h, div_one, one_mul, pow_zero, le_refl]

theorem scF_congr {e a b : ℕ} (he : 0<e) (h : a ≡ b [MOD p^e]) :
    scGood p e (scF p a - scF p b) := by
  have hd := h.dvd_iff (dvd_pow_self p he.ne')
  by_cases ha : p ∣ a
  · simpa [scF, ha, hd.mp ha] using (scZero e (p := p))
  have hb := mt hd.mpr ha
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (fun hz : a=0 => ha (by simp [hz]))
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (fun hz : b=0 => hb (by simp [hz]))
  have hj : scGood p e (((b:ℤ)-(a:ℤ) : ℤ) : ℚ) := by
    apply scOfInt.mpr
    simpa using h.dvd
  push_cast at hj
  have hsum : scGood p 0 ((b:ℚ)+a) := by
    simpa [scGood] using (padicNorm.of_nat (p := p) (b+a))
  have hnum : scGood p e (((b:ℚ)-a)*(b+a)) := by simpa using scMul hj hsum
  have da := (padicNorm.nat_eq_one_iff (p := p) a).mpr ha
  have db := (padicNorm.nat_eq_one_iff (p := p) b).mpr hb
  rw [scF, scF, if_neg ha, if_neg hb]
  rw [show ((a : ℚ)⁻¹)^2 - ((b : ℚ)⁻¹)^2 =
    (((b:ℚ)-a)*(b+a)) / ((a:ℚ)*a*b*b) by field_simp; ring]
  simpa only [scGood, padicNorm.div, padicNorm.mul, da, db, mul_one, div_one] using hnum

theorem scF_double (h5 : 5≤p) (i : ℕ) : 4 * scF p (2*i) = scF p i := by
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  by_cases h : p ∣ i
  · simp [scF, h, dvd_mul_of_dvd_right h 2]
  · have hh : ¬p ∣ 2*i := fun hd => (hp.out.dvd_mul.mp hd).elim h2 h
    simp only [scF, if_neg h, if_neg hh, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
    ring_nf

/-- Multiplication by two permutes residue classes and scales inverse squares by one fourth. -/
theorem scH_block {e : ℕ} (h5 : 5 ≤ p) (he : 0<e) :
    scGood p e (∑ i ∈ range (p^e), scF p i) := by
  let q := p^e
  let : NeZero q := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f := fun x : ZMod q => scF p x.val
  have h2 : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp.out he).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let u := h2.unit
  have hu : (u : ZMod q) = 2 := h2.unit_spec
  have hpair (x : ZMod q) : scGood p e (4*f (u.mulLeft x)-f x) := by
    have hc : (u.mulLeft x).val ≡ 2*x.val [MOD p^e] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
      rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val]
      change (u : ZMod q)*x = _
      rw [hu, Nat.cast_ofNat]
    have h := scMulInt (scF_congr he hc) 4
    change scGood p e (4 * (scF p (u.mulLeft x).val - scF p (2*x.val))) at h
    simpa only [mul_sub, scF_double h5] using h
  have hall := scSum (s := univ) (fun i _ => hpair i)
  rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp] at hall
  rw [show (4:ℚ)*(∑ x, f x)-(∑ x, f x) = 3*(∑ x, f x) by ring] at hall
  have h3 : padicNorm p 3 = 1 :=
    (padicNorm.nat_eq_one_iff (p := p) 3).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hh : scGood p e (∑ x, f x) := by simpa only [scGood, padicNorm.mul, h3, one_mul] using hall
  let v : Fin q ≃ ZMod q :=
    { toFun := fun i => (i.val : ZMod q)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  change scGood p e (∑ i ∈ range q, scF p i)
  rw [← Fin.sum_univ_eq_sum_range, ← v.sum_comp f] at *
  simpa [v, f, Nat.mod_eq_of_lt, Fin.isLt] using hh

theorem scH_good {e L : ℕ} (h5 : 5 ≤ p) (hd : p^e ∣ L) :
    scGood p e (scH p L) := by
  rcases eq_or_ne e 0 with rfl | he
  · exact scSum fun i _ => scF_zeroGood (i+1)
  have he' : 0 < e := Nat.pos_of_ne_zero he
  obtain ⟨m,rfl⟩ := hd
  have base := scH_block h5 he'
  have full (m : ℕ) : scGood p e (∑ i ∈ range (p^e*m), scF p i) := by
    induction m with
    | zero => simpa using scZero e (p := p)
    | succ m hm =>
      rw [Nat.mul_succ, sum_range_add]
      apply scAdd hm
      have hsum := scSum (s := range (p^e)) (fun i _ => scF_congr (p := p) he'
        (show p^e*m+i ≡ i [MOD p^e] by simp [Nat.ModEq]))
      rw [sum_sub_distrib] at hsum
      convert scAdd hsum base using 1
      all_goals ring
  have hpL : p ∣ p^e*m := dvd_mul_of_dvd_left (dvd_pow_self p he) m
  have shift := sum_range_succ' (scF p) (p^e*m)
  rw [sum_range_succ] at shift
  simp only [show scF p (p^e*m) = 0 by simp [scF, hpL],
    show scF p 0 = 0 by simp [scF], add_zero] at shift
  unfold scH
  rw [← shift]
  exact full m


def scU (p i : ℕ) : ℚ := if p ∣ i then 0 else (i : ℚ)⁻¹

theorem scU_zeroGood (i : ℕ) : scGood p 0 (scU p i) := by
  by_cases hi : p ∣ i
  · simpa [scU, hi] using scZero 0 (p := p)
  · have h := (padicNorm.nat_eq_one_iff (p := p) i).mpr hi
    simp only [scGood, scU, if_neg hi, inv_eq_one_div, padicNorm.div, padicNorm.one, h,
      div_one, pow_zero, le_refl]

omit hp in
theorem scU_sq (i : ℕ) : (scU p i)^2 = scF p i := by
  by_cases h : p ∣ i <;> simp [scU, scF, h]

omit hp in
theorem scQ_expand (X : ℚ) (L : ℕ) :
    scQ p X L = ∏ i ∈ range L, (1+X*scU p (i+1)) := by
  apply prod_congr rfl
  intro i hi
  by_cases h : p ∣ i+1 <;> simp [scU, h, div_eq_mul_inv]

theorem scProdFst {A : ℚ} {d m : ℕ} (hA : scGood p d A)
    (f : ℕ → ℚ) (hf : ∀ i < m, scGood p 0 (f i)) :
    scGood p d ((∏ i ∈ range m, (1+A*f i))-1) := by
  induction m with
  | zero => simpa using scZero d (p := p)
  | succ m ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    let P := ∏ i ∈ range m, (1+A*f i)
    change scGood p d (P-1) at hprev
    have hone : scGood p 0 1 := by simp only [scGood, padicNorm.one, pow_zero, le_refl]
    have hP0 := scAdd (scWeak hprev (Nat.zero_le _)) hone
    rw [sub_add_cancel] at hP0
    have hAf : scGood p d (A*f m) := by simpa using scMul hA (hf m (by omega))
    have ht : scGood p d ((A*f m)*P) := by simpa using scMul hAf hP0
    rw [prod_range_succ]
    change scGood p d (P*(1+A*f m)-1)
    convert scAdd hprev ht using 1
    all_goals ring

theorem scProdSnd {A : ℚ} {d m : ℕ} (hA : scGood p d A)
    (f : ℕ → ℚ) (hf : ∀ i < m, scGood p 0 (f i)) :
    scGood p (d+d) (((∏ i ∈ range m, (1+A*f i))-1) - A*(∑ i ∈ range m, f i)) := by
  induction m with
  | zero => simpa using scZero (d+d) (p := p)
  | succ m ih =>
    have hprefix := fun i (hi : i < m) => hf i (by omega)
    have herr := ih hprefix
    have hprev := scProdFst hA f hprefix
    have hAf : scGood p d (A*f m) := by simpa using scMul hA (hf m (by omega))
    have htot := scAdd herr (scMul hprev hAf)
    rw [prod_range_succ, sum_range_succ]
    convert htot using 1
    all_goals ring

omit hp in
theorem scU_pair {L i : ℕ} (hL : p ∣ L) (hi : i ≤ L) :
    scU p i + scU p (L-i) = (L:ℚ)*scU p i*scU p (L-i) := by
  have hd : p ∣ L-i ↔ p ∣ i := by
    constructor
    · intro h
      have ht := Nat.dvd_sub hL h
      rwa [Nat.sub_sub_self hi] at ht
    · exact Nat.dvd_sub hL
  by_cases h : p ∣ i
  · simp [scU, h, hd.mpr h]
  have h' := mt hd.mp h
  have ha : (i:ℚ) ≠ 0 := by exact_mod_cast (fun hz : i=0 => h (by simp [hz]))
  have hb : ((L-i : ℕ):ℚ) ≠ 0 := by exact_mod_cast (fun hz : L-i=0 => h' (by simp [hz]))
  simp only [scU, if_neg h, if_neg h']
  field_simp
  push_cast [Nat.cast_sub hi]
  ring

omit hp in
/-- Reflect unit indices in the endpoint before expanding the product. -/
theorem scReflection {L : ℕ} (hL : p ∣ L) (X : ℚ) :
    (scQ p X L)^2 = ∏ i ∈ range L,
      (1+X*((L:ℚ)+X)*(scU p (i+1)*scU p (L-(i+1)))) := by
  cases L with
  | zero => simp [scQ]
  | succ l =>
    rw [scQ_expand, prod_range_succ, prod_range_succ]
    simp only [show scU p (l+1) = 0 by simp [scU, hL], mul_zero, add_zero,
      zero_mul, mul_one]
    let f := fun i : ℕ => 1+X*scU p (i+1)
    have hrev : (∏ i ∈ range l, f i) = ∏ i ∈ range l, f (l-1-i) :=
      (prod_range_reflect f l).symm
    change (∏ i ∈ range l, f i)^2 = _
    rw [pow_two]
    conv_lhs => rhs; rw [hrev]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hidx : l-1-i+1 = l+1-(i+1) := by omega
    dsimp only [f]
    rw [hidx]
    have hpair := scU_pair (p := p) hL (i := i+1) (by omega)
    linear_combination X*hpair

theorem scUnitStrip {y : ℚ} {e : ℕ} (h5 : 5≤p) (h1 : scGood p 1 (y-1))
    (hs : scGood p e (y^2-1)) : scGood p e (y-1) := by
  have hn2 : padicNorm p 2 = 1 :=
    (padicNorm.nat_eq_one_iff (p := p) 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hlt : padicNorm p (y-1) < 1 := by
    apply lt_of_le_of_lt h1
    rw [pow_one, inv_lt_one₀ (by exact_mod_cast hp.out.pos)]
    exact_mod_cast hp.out.one_lt
  have hunit : padicNorm p (y+1)=1 := by
    rw [show y+1=(y-1)+2 by ring, padicNorm.add_eq_max_of_ne (by rw [hn2]; exact ne_of_lt hlt),
      hn2, max_eq_right hlt.le]
  rw [show y^2-1=(y-1)*(y+1) by ring, scGood, padicNorm.mul, hunit, mul_one] at hs
  exact hs

theorem scQ_good {r t L : ℕ} (h5 : 5 ≤ p) (ht : 0 < t) (htr : t ≤ r)
    (hd : p^t ∣ L) (X : ℚ) (hX : scGood p r X) :
    scGood p (r+2*t) (scQ p X L - 1) := by
  let A := X*((L:ℚ)+X)
  let f := fun i : ℕ => scU p (i+1)*scU p (L-(i+1))
  have hL := scNat hd
  have hLp : p ∣ L := (dvd_pow_self p ht.ne').trans hd
  have hA : scGood p (r+t) A := scMul hX (scAdd hL (scWeak hX htr))
  have hf (i : ℕ) : scGood p 0 (f i) := by
    exact scMul (scU_zeroGood (i+1)) (scU_zeroGood (L-(i+1)))
  have hpair (i : ℕ) (hi : i ∈ range L) : scGood p t (f i + scF p (i+1)) := by
    have hi' := mem_range.mp hi
    have hh := scU_pair (p := p) hLp (i := i+1) (by omega)
    have hm : scGood p t (((L:ℚ)*(f i))*scU p (i+1)) := by
      simpa using scMul (scMul hL (hf i)) (scU_zeroGood (i+1))
    rw [← scU_sq]
    have heq : f i + (scU p (i+1))^2 = ((L:ℚ)*(f i))*scU p (i+1) := by
      dsimp [f]
      linear_combination scU p (i+1)*hh
    rwa [heq]
  have hfs := scSum hpair
  rw [sum_add_distrib] at hfs
  have hsum : scGood p t (∑ i ∈ range L, f i) := by
    have hs := scSub hfs (scH_good h5 hd)
    simpa only [scH, add_sub_cancel_right] using hs
  have he1 := scProdSnd (m := L) hA f (fun i _ => hf i)
  have he2 := scMul hA hsum
  have hQ : scGood p (r+2*t) ((scQ p X L)^2-1) := by
    rw [scReflection hLp X]
    have hz := scAdd (scWeak he1 (show r+2*t ≤ (r+t)+(r+t) by omega))
      (scWeak he2 (show r+2*t ≤ (r+t)+t by omega))
    simpa only [sub_add_cancel] using hz
  apply scUnitStrip h5 _ hQ
  rw [scQ_expand]
  exact scWeak (scProdFst hX _ (fun i _ => scU_zeroGood (i+1))) (by omega)

def fullProduct (x : ℚ) (l : ℕ) : ℚ := ∏ i ∈ range l, (1+x/(i:ℚ))

theorem positiveProduct (n l : ℕ) :
    fullProduct n (l+1) = ((n+l).choose l : ℚ) := by
  induction l with
  | zero => simp [fullProduct]
  | succ l ih =>
    rw [fullProduct, prod_range_succ]
    change fullProduct n (l+1) * _ = _
    rw [ih, ← Nat.add_assoc]
    have he : (((n+l+1).choose (l+1) : ℕ) : ℚ)*((l:ℚ)+1) =
        ((n:ℚ)+l+1)*((n+l).choose l : ℚ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (n+l) l).symm
    push_cast
    field_simp
    linear_combination -he

theorem multipleProd {R : Type*} [CommMonoid R] (p m : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∏ i ∈ range (p*m), (if p ∣ i then f i else 1)) = ∏ j ∈ range m, f (p*j) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let p := q+1
  change (∏ i ∈ range (p*m), (if p ∣ i then f i else 1)) = ∏ j ∈ range m, f (p*j)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, prod_range_add, ih]
    conv_rhs => rw [prod_range_succ]
    congr 1
    rw [show p=q+1 by rfl, prod_range_succ']
    have e : (∏ i ∈ range q, (if p ∣ p*m+(i+1) then f (p*m+(i+1)) else 1)) = 1 := by
      apply prod_eq_one
      intro i hi
      have hi' := mem_range.mp hi
      have hnd : ¬ p ∣ i+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by dsimp [p]; omega)
      simp only [Nat.dvd_add_right (dvd_mul_right p m), if_neg hnd]
    change (∏ i ∈ range q, (if p ∣ p*m+(i+1) then f (p*m+(i+1)) else 1)) * _ = f (p*m)
    rw [e,one_mul]
    simp [p]

theorem scaleProduct {p : ℕ} (hp : 0 < p) (x : ℚ) (j : ℕ) :
    fullProduct ((p:ℚ)*x) (p*j) = fullProduct x j * scQ p ((p:ℚ)*x) (p*j) := by
  let f (i : ℕ) := 1+(p:ℚ)*x/i
  have a := multipleProd p j hp f
  have split : fullProduct ((p:ℚ)*x) (p*j) =
      (∏ i ∈ range (p*j), (if p ∣ i then f i else 1)) *
      (∏ i ∈ range (p*j), (if p ∣ i then 1 else f i)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : p ∣ i <;> simp [h,f]
  rw [split,a]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [f, mul_div_mul_left, (by positivity : (p:ℚ) ≠ 0)]
  · let g (i : ℕ) := if p ∣ i then (1:ℚ) else f i
    have e := prod_range_succ' g (p*j)
    rw [prod_range_succ] at e
    have hz : g 0 = 1 := by simp [g]
    have hm : g (p*j) = 1 := by simp [g]
    rw [hz,hm,mul_one,mul_one] at e
    simpa [g,f,scQ] using e

theorem vb_int (z : ℤ) : scGood p 0 z := by simpa [scGood] using padicNorm.of_int (p := p) z

theorem vb_mul0 {a : ℕ} {x y : ℚ} (h : scGood p a x) (g : scGood p 0 y) :
    scGood p a (x*y) := by simpa using scMul h g

omit hp in
theorem vb_neg {a : ℕ} {x : ℚ} (h : scGood p a x) : scGood p a (-x) := by simpa [scGood] using h

omit hp in
theorem normIndex {k : ℕ} (hk : 0 < k) :
    padicNorm p (k:ℚ) = (p:ℚ)⁻¹^(padicValNat p k) := by
  rw [padicNorm.eq_zpow_of_nonzero (by positivity : (k:ℚ) ≠ 0)]
  simp [padicValRat.of_nat,zpow_neg,inv_pow]

theorem alignPair {x y : ℚ} {d : ℕ} (hx : scGood p d (x-1)) (hy : scGood p d (y-1)) :
    scGood p d (x*y-1) := by
  have h1 : scGood p 0 1 := by simp only [scGood, padicNorm.one, pow_zero, le_refl]
  have hy0 := scAdd (scWeak hy (Nat.zero_le _)) h1
  rw [sub_add_cancel] at hy0
  have hterm : scGood p d ((x-1)*y) := by simpa using scMul hx hy0
  convert scAdd hterm hy using 1
  all_goals ring


def binWeight (M u : ℕ) : ℚ := ((M+u).choose u : ℕ)
def hCoeff (M u : ℕ) : ℚ := ((M-1+u).choose u : ℕ)

theorem natGood (a : ℕ) : scGood p 0 a := scNat (by simp)
theorem weightGood (M u : ℕ) : scGood p 0 (binWeight M u) := natGood _
theorem coeffGood (M u : ℕ) : scGood p 0 (hCoeff M u) := natGood _

theorem weightStep (M u : ℕ) :
    binWeight M (u+1) - binWeight M u = ((M:ℚ)/(u+1))*binWeight M u := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (M+u) u)
  push_cast at h
  unfold binWeight
  rw [← Nat.add_assoc]
  field_simp
  linear_combination -h

theorem coeffProd {M u : ℕ} (hM : 0 < M) (hu : 0 < u) :
    hCoeff M u = ((M:ℚ)/u)*fullProduct M u := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [positiveProduct, hCoeff, show M-1+(i+1)=M+i by omega]
  have h := Nat.choose_succ_right_eq (M+i) i
  rw [show M+i-i = M by omega] at h
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h' ⊢
  field_simp
  linear_combination h'

theorem coeffDen {M : ℕ} (hM : 0 < M) (u : ℕ) :
    hCoeff M u * ((M:ℚ)+u) = M * binWeight M u := by
  cases u with
  | zero => simp [hCoeff, binWeight]
  | succ i =>
    rw [coeffProd hM (by omega), positiveProduct]
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (M+i) i)
    push_cast at h ⊢
    unfold binWeight
    rw [← Nat.add_assoc]
    field_simp
    linear_combination h

theorem scaleCoeff {M : ℕ} (hM : 0 < M) (u : ℕ) :
    hCoeff (p*M) (p*u) = hCoeff M u * scQ p ((p*M:ℕ):ℚ) (p*u) := by
  rcases u with _ | i
  · simp [hCoeff, scQ]
  · have hpu := Nat.mul_pos hp.out.pos (Nat.zero_lt_succ i)
    rw [coeffProd (Nat.mul_pos hp.out.pos hM) hpu, coeffProd hM (Nat.zero_lt_succ i)]
    push_cast
    rw [scaleProduct hp.out.pos, mul_div_mul_left _ _ (by exact_mod_cast hp.out.ne_zero : (p:ℚ) ≠ 0)]
    ring

theorem ratioGood {M i R : ℕ} (hv : scGood p R M) (hi : 0 < i)
    (hle : padicValNat p i ≤ R) : scGood p (R-padicValNat p i) ((M:ℚ)/i) := by
  unfold scGood
  rw [padicNorm.div, normIndex hi, div_le_iff₀ (by have := hp.out.pos; positivity),
    ← pow_add, Nat.sub_add_cancel hle]
  exact hv

theorem coeffGain {M i R d : ℕ} (hM : 0 < M) (hi : 0 < i) (hv : scGood p R M)
    (hd : padicValNat p i = d) (hle : d ≤ R) : scGood p (R-d) (hCoeff M i) := by
  rw [coeffProd hM hi]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [positiveProduct, ← hd]
  exact vb_mul0 (ratioGood hv (by omega) (hd.trans_le hle)) (natGood _)

theorem scaleProductSucc {p : ℕ} (hp : 0 < p) (x : ℚ) (j : ℕ) :
    fullProduct ((p:ℚ)*x) (p*j+1) = fullProduct x (j+1) * scQ p ((p:ℚ)*x) (p*j) := by
  simp only [fullProduct,prod_range_succ]
  change fullProduct ((p:ℚ)*x) (p*j) * _ = fullProduct x j * _ * _
  rw [scaleProduct hp]
  simp only [Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (p:ℚ) ≠ 0)]
  ring


theorem scaleWeight (M u : ℕ) :
    binWeight (p*M) (p*u) = binWeight M u * scQ p ((p*M:ℕ):ℚ) (p*u) := by
  unfold binWeight
  rw [← positiveProduct, ← positiveProduct]
  push_cast
  exact scaleProductSucc hp.out.pos (M:ℚ) u

end A365025

namespace A365025

open Finset
open OMA.S_oeis_a365025 (T)

def upperGap (n K j : ℕ) := (n+1)*K+j
def lowerIndex (n K j : ℕ) := n*K-j

def rowTerm (n K j : ℕ) : ℚ :=
  binWeight (upperGap n K j) (lowerIndex n K j) ^ 2 * hCoeff K j

theorem topIdentity {n K j : ℕ} (hj : j ≤ n*K) :
    upperGap n K j + lowerIndex n K j = (2*n+1)*K := by
  have h := Nat.sub_add_cancel hj
  unfold upperGap lowerIndex
  rw [show (2*n+1)*K = (n+1)*K+n*K by ring]
  omega

theorem rowSum {n K : ℕ} (hK : 0<K) :
    (T n K : ℚ) = ∑ j ∈ range (n*K+1), rowTerm n K j := by
  unfold T
  push_cast
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [rowTerm, binWeight, topIdentity (by omega : j ≤ n*K)]
  simp only [hCoeff, lowerIndex, show K-1+j=K+j-1 by omega]

theorem chooseIndex (a b : ℕ) (ha : 0<a) :
    ∃ w : ℕ, b*a.choose b = a*w := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  cases b with
  | zero => exact ⟨0, by simp⟩
  | succ b =>
    refine ⟨a.choose b, ?_⟩
    simpa only [Nat.succ_eq_add_one, Nat.mul_comm] using (Nat.add_one_mul_choose_eq a b).symm

variable {p : ℕ} [hp : Fact p.Prime]

theorem firstGain {n K j r : ℕ} (hK : 0<K) (hj : 0<j) (hjn : j ≤ n*K)
    (hd : p^r ∣ K) (hv : padicValNat p j ≤ r) :
    scGood p (r-padicValNat p j) (binWeight (upperGap n K j) (lowerIndex n K j)) := by
  let b := lowerIndex n K j
  let a := (2*n+1)*K
  let c := a.choose b
  obtain ⟨w, hw⟩ := chooseIndex a b (by dsimp [a]; positivity)
  have hb : b+j=n*K := Nat.sub_add_cancel hjn
  have hbq := congrArg (Nat.cast : ℕ → ℚ) hb
  have hw' : b*c = ((2*n+1)*K)*w := hw
  have hwq := congrArg (Nat.cast : ℕ → ℚ) hw'
  push_cast at hbq hwq
  have hz : (j:ℚ) ≠ 0 := by positivity
  have heq : (c:ℚ) = ((K:ℚ)/j)*((n:ℚ)*c-(2*n+1)*w) := by
    field_simp
    linear_combination (c:ℚ)*hbq - hwq
  simp only [binWeight, topIdentity hjn]
  change scGood p _ (c:ℚ)
  rw [heq]
  apply vb_mul0 (ratioGood (scNat hd) hj hv)
  have hn := scSub (scMul (natGood (p:=p) n) (natGood (p:=p) c))
    (scMul (natGood (p:=p) (2*n+1)) (natGood (p:=p) w))
  push_cast at hn
  exact hn

theorem termGain {n K j r : ℕ} (hK : 0<K) (hj : 0<j) (hjn : j ≤ n*K)
    (hd : p^r ∣ K) (hv : padicValNat p j ≤ r) :
    scGood p (3*(r-padicValNat p j)) (rowTerm n K j) := by
  have f := firstGain hK hj hjn hd hv
  have g := coeffGain hK hj (scNat hd) rfl hv
  simpa only [rowTerm, sq, show 3*(r-padicValNat p j) =
    (r-padicValNat p j)+(r-padicValNat p j)+(r-padicValNat p j) by omega] using scMul (scMul f f) g

theorem termIntegral (n K j : ℕ) : scGood p 0 (rowTerm n K j) := by
  have f := weightGood (p:=p) (upperGap n K j) (lowerIndex n K j)
  simpa only [rowTerm, sq, Nat.zero_add] using scMul (scMul f f) (coeffGood K j)

def correction (p n K j : ℕ) : ℚ :=
  scQ p ((p*upperGap n K j:ℕ):ℚ) (p*lowerIndex n K j) ^ 2 *
    scQ p ((p*K:ℕ):ℚ) (p*j)

theorem termScaling {n K j : ℕ} (hK : 0<K) :
    rowTerm n (p*K) (p*j) = rowTerm n K j * correction p n K j := by
  have d : upperGap n (p*K) (p*j) = p*upperGap n K j := by unfold upperGap; ring
  have b : lowerIndex n (p*K) (p*j) = p*lowerIndex n K j := by
    unfold lowerIndex
    rw [Nat.mul_sub, show n*(p*K)=p*(n*K) by ring]
  simp only [rowTerm, correction, d, b, scaleWeight (p:=p), scaleCoeff hK]
  ring

theorem correctionGood {n K j e : ℕ} (h5 : 5≤p) (hK : p^e ∣ K) (hj : p^e ∣ j) :
    scGood p (3*(e+1)) (correction p n K j - 1) := by
  have liftDvd {x : ℕ} (hx : p^e ∣ x) : p^(e+1) ∣ p*x := by
    rw [pow_succ']; exact Nat.mul_dvd_mul_left p hx
  have d : p^e ∣ upperGap n K j := dvd_add (dvd_mul_of_dvd_right hK _) hj
  have b : p^e ∣ lowerIndex n K j := Nat.dvd_sub (dvd_mul_of_dvd_right hK _) hj
  have unit {D L : ℕ} (hd : p^e ∣ D) (hl : p^e ∣ L) :
      scGood p (3*(e+1)) (scQ p ((p*D:ℕ):ℚ) (p*L)-1) := by
    exact scWeak (scQ_good h5 (Nat.succ_pos e) le_rfl (liftDvd hl) _ (scNat (liftDvd hd))) (by omega)
  have f := unit d b
  simpa only [correction, sq] using alignPair (alignPair f f) (unit hK hj)

theorem alignedTerm {n K j r : ℕ} (h5 : 5≤p) (hK : 0<K) (hd : p^r ∣ K)
    (hj : j ≤ n*K) :
    scGood p (3*(r+1)) (rowTerm n (p*K) (p*j) - rowTerm n K j) := by
  rw [termScaling hK, show rowTerm n K j * correction p n K j - rowTerm n K j =
      (correction p n K j - 1)*rowTerm n K j by ring]
  by_cases h : p^r ∣ j
  · exact vb_mul0 (correctionGood h5 hd h) (termIntegral n K j)
  have hj0 : j ≠ 0 := fun hz => h (by simp [hz])
  let e := padicValNat p j
  have he : e<r := lt_of_not_ge (mt (padicValNat_dvd_iff_le hj0).mpr h)
  have hcor := correctionGood (n:=n) h5 ((pow_dvd_pow p he.le).trans hd)
    (show p^e ∣ j from pow_padicValNat_dvd)
  have hgain := termGain hK (Nat.pos_of_ne_zero hj0) hj hd he.le
  apply scWeak (scMul hcor hgain)
  change 3*(r+1) ≤ 3*(e+1)+3*(r-e)
  omega

theorem splitRow {p N : ℕ} (hp : 0<p) (f : ℕ → ℚ) :
    ∑ j ∈ range (p*N+1), f j =
      (∑ j ∈ range (p*N+1), if p ∣ j then 0 else f j) +
      ∑ j ∈ range (N+1), f (p*j) := by
  have bound (j : ℕ) : p*j < p*N+1 ↔ j < N+1 := by
    simpa only [Nat.lt_succ_iff] using (Nat.mul_le_mul_left_iff hp : p*j ≤ p*N ↔ j ≤ N)
  have hmult : (∑ j ∈ range (N+1), f (p*j)) =
      ∑ j ∈ (range (p*N+1)).filter (p ∣ ·), f j := by
    apply sum_bij (fun j _ => p*j)
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr ((bound j).mpr (mem_range.mp hj)), dvd_mul_right _ _⟩
    · intro i hi j hj h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro j hj
      obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
      exact ⟨i, mem_range.mpr ((bound i).mp (mem_range.mp hj)), rfl⟩
    · intro i hi
      rfl
  rw [hmult, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : p ∣ j <;> simp [h]

theorem rowCongruence {n K r : ℕ} (h5 : 5≤p) (hK : 0<K) (hd : p^r ∣ K) :
    T n (p*K) ≡ T n K [MOD p^(3*(r+1))] := by
  have hbig := Nat.mul_pos hp.out.pos hK
  have hdbig : p^(r+1) ∣ p*K := by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hd
  have hb : n*(p*K)=p*(n*K) := by ring
  have hu : scGood p (3*(r+1)) (∑ j ∈ range (p*(n*K)+1),
      if p ∣ j then 0 else rowTerm n (p*K) j) := by
    apply scSum
    intro j hj
    by_cases h : p ∣ j
    · simpa only [if_pos h] using (scZero (p:=p) (3*(r+1)))
    rw [if_neg h]
    have hj0 : j ≠ 0 := fun hz => h (by simp [hz])
    have hjn : j ≤ n*(p*K) := by rw [hb]; exact Nat.le_of_lt_succ (mem_range.mp hj)
    have hv := padicValNat.eq_zero_of_not_dvd h
    simpa only [hv, Nat.sub_zero] using
      (termGain hbig (Nat.pos_of_ne_zero hj0) hjn hdbig (by rw [hv]; omega))
  have hdiff : scGood p (3*(r+1)) ((T n (p*K):ℚ) - (T n K:ℚ)) := by
    rw [rowSum hbig, rowSum hK, hb, splitRow hp.out.pos, add_sub_assoc, ← sum_sub_distrib]
    apply scAdd hu
    apply scSum
    intro j hj
    exact alignedTerm h5 hK hd (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz : (p:ℤ)^(3*(r+1)) ∣ (T n (p*K):ℤ) - (T n K:ℤ) := by
    apply scOfInt.mp
    push_cast
    exact hdiff
  apply Nat.modEq_iff_dvd.mpr
  rw [Nat.cast_pow]
  simpa only [neg_sub] using (dvd_neg.mpr hz)

end A365025

theorem OMA.solution : type_of% @OMA.S_oeis_a365025.main := by
  intro n p hp h5 m r hm hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hK : 0 < m*p^s := Nat.mul_pos hm (pow_pos hp.pos s)
  have hd : p^s ∣ m*p^s := dvd_mul_left _ _
  rw [show m*p^(s+1)=p*(m*p^s) by rw [pow_succ]; ring]
  exact A365025.rowCongruence h5 hK hd

