import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib


-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @carterleffen

/-!
# Distinct-rational collisions and first-tag failure

In a search bin, two distinct admissible rationals can agree with the same residue only at primes dividing their cross-determinant. The prime number theorem makes this intersection small relative to the whole bin. The second hypothesis uses this local input in the weighted selection of the first tag.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ C x : ℝ, 0≤C → 0<x → x≤1 → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lo := fun i : ℕ => w*exp (i*δl)
  let J := fun i : ℕ => Nat.primesLE ⌊w*exp ((i+1)*δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  ∀ a : ℕ → ℕ,
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  ∀ i : ℕ, exp (w^((1:ℝ)/4)*log w)≤lo i → ∀ r s : ℚ, ht r → ht s → r≠s →
    w^2*(((J i).filter (fun p => al r p ∧ al s p)).card:ℝ)≤(J i).card

def H2 : Prop := ∀ k δ d C c x : ℝ, 3≤k → 0<δ → 0<d → d≤1/4 → 0≤C → 1≤c →
 0<x → x≤1 → 2*c*x≤1 → ∀ N : ℕ, ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lo := fun i : ℕ => w*exp (i*δl); let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  let J := fun i : ℕ => Nat.primesLE ⌊w*exp ((i+1)*δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  let search := fun p : ℕ => exp (w^((1:ℝ)/4)*log w)≤lo (lab p)
  let reg := fun u : Finset ℕ => (u.card:ℝ)≤c*log B ∧
    (∀ p∈u,Even (u.filter (p≤·)).card → max (2*e p) (e p+2)+20*c*x<g (u.filter (p≤·))) ∧
    ∀ p∈u,search p → (u.filter (fun q => lab q=lab p)).card=1
  ∀ a : ℕ → ℕ,
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  let own := fun (i : ℕ) (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2) ∧ (1-d)*((J i).card:ℝ)≤((J i).filter (al r)).card
  let tg := fun (p : ℕ) (r : ℚ) => search p ∧
    own (lab p) r ∧ (∀ r',own (lab p) r' → r≤r') ∧ al r p
  let tag := fun (u : Finset ℕ) (r : ℚ) => ∃ p∈u,tg p r ∧ ∀ q∈u,p<q → ∀ r',¬tg q r'
  ∀ V : Multiset ℕ → Finset ℚ, (∀ t,(V t).card≤N ∧ ∀ r∈V t,ht r) →
  let bad := fun u : Finset ℕ => ∃ r∈V (u.val.map lab),(∀ p∈u,C<e p → al r p) ∧ ¬tag u r
  (∀ i : ℕ, exp (w^((1:ℝ)/4)*log w)≤lo i → ∀ r s : ℚ, ht r → ht s → r≠s →
    w^2*(((J i).filter (fun p => al r p ∧ al s p)).card:ℝ)≤(J i).card) →
  B^2*(∑ u∈T.filter (fun u => g u≤k ∧ reg u ∧ bad u),(D u)⁻¹)≤δ

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro collide rates k δ d C c x hk hd hη hη' hC hc hx hx1 hcx N
  filter_upwards [collide C x hC hx hx1,rates k δ d C c x hk hd hη hη' hC hc hx hx1 hcx N]
    with z hp htag
  dsimp only
  intro a V hV
  exact htag a V hV (hp a)
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

section Child1

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @carterleffen

/-
# Collisions of bounded-height rationals in a search bin

Every prime aligning two distinct rationals divides their nonzero determinant. Its height bounds their total number. Prime number theorem estimates for each search bin provide a lower bound for all the available primes.
-/
section kitPNT

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring


end pnt
end OMAPNT
end kitPNT

namespace SearchCollision
open Filter Finset Real Topology
open scoped Classical

noncomputable def primeBin (R xi : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊

theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,hprime⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨hprime,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! hlow
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr hlow,hprime⟩)
  · rintro ⟨hprime,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,hprime⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)

theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),hprime⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) hsub)

theorem primeBin_log_sum_upper {R xi : ℝ} (hR : 2 ≤ R) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (∑ p ∈ primeBin R xi,Real.log p) ≤ (primeBin R xi).card*(2*Real.log R) := by
  have hR0 : 0 < R := by linarith
  have hupper : (1+xi)*R ≤ R^2 := by nlinarith
  have hb0 : 0 < (1+xi)*R := by positivity
  have hlog : Real.log ((1+xi)*R) ≤ 2*Real.log R := by
    have h := Real.log_le_log hb0 hupper
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _p ∈ primeBin R xi,2*Real.log R := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime,_,hhi⟩ := (mem_primeBin hR0.le hxi p).mp hp
      exact (Real.log_le_log (by exact_mod_cast hprime.pos) hhi).trans hlog
    _ = _ := by simp

theorem primeBin_log_sum_lower {R xi : ℝ} (hR : 0 < R) (hxi : 0 ≤ xi) :
    (primeBin R xi).card*Real.log R ≤ ∑ p ∈ primeBin R xi,Real.log p := by
  calc
    _ = ∑ _p ∈ primeBin R xi,Real.log R := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hR ((mem_primeBin hR.le hxi p).mp hp).2.1.le

noncomputable def aligns (a : ℕ → ℤ) (q : ℚ) (p : ℕ) : Prop :=
  (q.den : ZMod p) * (a p : ZMod p) = (q.num : ZMod p)

def determinant (q r : ℚ) : ℤ := q.num*(r.den : ℤ)-r.num*(q.den : ℤ)

theorem determinant_ne_zero {q r : ℚ} (hqr : q ≠ r) : determinant q r ≠ 0 := by
  intro h
  apply hqr
  apply Rat.eq_iff_mul_eq_mul.mpr
  exact sub_eq_zero.mp h

theorem common_alignment_dvd (a : ℕ → ℤ) (q r : ℚ) (p : ℕ)
    (hq : aligns a q p) (hr : aligns a r p) : (p : ℤ) ∣ determinant q r := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have he : ((determinant q r : ℤ) : ZMod p) =
      (q.num : ZMod p)*(r.den : ZMod p)-(r.num : ZMod p)*(q.den : ZMod p) := by
    simp only [determinant,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [he,← hq,← hr]
  ring

noncomputable def commonAligners (P : Finset ℕ) (a : ℕ → ℤ) (q r : ℚ) : Finset ℕ :=
  P.filter (fun p => aligns a q p ∧ aligns a r p)

theorem common_prime_product_dvd (P : Finset ℕ) (a : ℕ → ℤ) {q r : ℚ}
    (hqr : q ≠ r) (hP : ∀ p ∈ P,p.Prime) :
    (∏ p ∈ commonAligners P a q r,p) ∣ (determinant q r).natAbs := by
  have hn := Int.natAbs_ne_zero.mpr (determinant_ne_zero hqr)
  have hsub : commonAligners P a q r ⊆ (determinant q r).natAbs.primeFactors := by
    intro p hp
    obtain ⟨hpP,hq,hr⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hpP,Int.natCast_dvd.mp (common_alignment_dvd a q r p hq hr),hn⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)

theorem common_primes_power_height_bound (P : Finset ℕ) (a : ℕ → ℤ) {q r : ℚ}
    (hqr : q ≠ r) (hP : ∀ p ∈ P,p.Prime) {z α C : ℝ}
    (hz : 1 < z) (hα : 0 < α) (hlarge : ∀ p ∈ P,z^α ≤ (p : ℝ))
    (hheight : ((determinant q r).natAbs : ℝ) ≤ z^C) :
    ((commonAligners P a q r).card : ℝ) ≤ C/α := by
  have hprod : (∏ p ∈ commonAligners P a q r,p) ≤ (determinant q r).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (determinant_ne_zero hqr)))
      (common_prime_product_dvd P a hqr hP)
  have hpow : z^(α*((commonAligners P a q r).card : ℝ)) ≤ z^C := by
    calc
      _ = ∏ _p ∈ commonAligners P a q r,z^α := by
        rw [Finset.prod_const,Real.rpow_mul_natCast (by linarith : 0 ≤ z)]
      _ ≤ ∏ p ∈ commonAligners P a q r,(p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (by linarith) _)
          (fun p hp => hlarge p (Finset.mem_filter.mp hp).1)
      _ = ((∏ p ∈ commonAligners P a q r,p : ℕ) : ℝ) := by simp
      _ ≤ ((determinant q r).natAbs : ℝ) := by exact_mod_cast hprod
      _ ≤ _ := hheight
  have h := (Real.rpow_le_rpow_left_iff hz).mp hpow
  apply (le_div_iff₀ hα).mpr
  nlinarith only [h]

def eligible (Y w Cs : ℝ) (q : ℚ) : Prop :=
  (q.den:ℝ) ≤ w^Cs ∧ (q.num.natAbs:ℝ) ≤ Y*w^(Cs+2)

theorem eligible_determinant_height {Y w Cs : ℝ} (hY : 0 ≤ Y) (hw : 1 < w)
    (q r : ℚ) (hq : eligible Y w Cs q) (hr : eligible Y w Cs r) :
    ((determinant q r).natAbs:ℝ) ≤ 2*Y*w^(2*Cs+2) := by
  have hw0 : 0 < w := zero_lt_one.trans hw
  have hnat : (determinant q r).natAbs ≤ q.num.natAbs*r.den+r.num.natAbs*q.den := by
    simpa only [determinant,Int.natAbs_mul,Int.natAbs_natCast] using
      (Int.natAbs_sub_le (q.num*(r.den:ℤ)) (r.num*(q.den:ℤ)))
  have hh : ((determinant q r).natAbs:ℝ) ≤
      (q.num.natAbs:ℝ)*(r.den:ℝ)+(r.num.natAbs:ℝ)*(q.den:ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ _ := hh
    _ ≤ (Y*w^(Cs+2))*w^Cs+(Y*w^(Cs+2))*w^Cs :=
      add_le_add (mul_le_mul hq.2 hr.1 (Nat.cast_nonneg _) (by positivity))
        (mul_le_mul hr.2 hq.1 (Nat.cast_nonneg _) (by positivity))
    _ = 2*Y*(w^(Cs+2)*w^Cs) := by ring
    _ = _ := by rw [← Real.rpow_add hw0]; congr 2; ring

theorem height_exp_square {Y w Cs : ℝ} (_hY : 0 ≤ Y) (hw : 1 ≤ w) (hCs : 0 ≤ Cs)
    (hlarge : 2*Cs+3 ≤ w) (hYup : Y ≤ Real.exp (w^2)) :
    2*Y*w^(2*Cs+2) ≤ Real.exp (2*w^2) := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hA : 0 ≤ 2*Cs+2 := by linarith
  have hlog : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw0).trans (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hh := mul_le_mul_of_nonneg_left hlog hA
  have hbound : w^2+(2*Cs+2)*Real.log w+Real.log 2 ≤ 2*w^2 := by nlinarith
  have he : Real.exp (w^2+(2*Cs+2)*Real.log w+Real.log 2)=2*Real.exp (w^2)*w^(2*Cs+2) := by
    rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hw0]
    rw [mul_comm (2*Cs+2) (Real.log w)]
    ring
  calc
    _ ≤ 2*Real.exp (w^2)*w^(2*Cs+2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hYup (by norm_num)) (Real.rpow_nonneg hw0.le _)
    _ = Real.exp (w^2+(2*Cs+2)*Real.log w+Real.log 2) := he.symm
    _ ≤ _ := Real.exp_le_exp.mpr hbound

noncomputable def sourceW (L : ℝ) : ℝ := L/(Real.log L)^2

theorem log_square_le_sqrt_eventually : ∀ᶠ L : ℝ in atTop,(Real.log L)^2 ≤ Real.sqrt L := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1/2) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with L hL hpos
  have hr : 0 ≤ L^((1/2:ℝ)) := Real.rpow_nonneg (by linarith) _
  simpa only [Real.rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log L)),
    abs_of_nonneg hr,one_mul,← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg L)] using hL

theorem sourceW_bounds_eventually : ∀ᶠ L : ℝ in atTop,
    1 < sourceW L ∧ Real.sqrt L ≤ sourceW L ∧ sourceW L ≤ L := by
  filter_upwards [log_square_le_sqrt_eventually,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L hsmall hL hlog
  have hL0 : 0 < L := by linarith
  have hden : 0 < (Real.log L)^2 := sq_pos_of_pos (by linarith)
  have hsq : Real.sqrt L ≤ sourceW L := by
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg L)
    simpa only [Real.mul_self_sqrt hL0.le] using hm
  have hlow : 1 < Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hL
  refine ⟨hlow.trans_le hsq,hsq,?_⟩
  exact div_le_self hL0.le (by nlinarith : 1 ≤ (Real.log L)^2)

theorem sourceW_tendsto : Tendsto sourceW atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [sourceW_bounds_eventually,Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop R)] with L hW hR
  exact hR.trans hW.2.1

theorem sourceW_square_two_L : ∀ᶠ L : ℝ in atTop,2*L ≤ (sourceW L)^2 := by
  have hh := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (s := 1) (by norm_num)).bound
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with L hsmall hL
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hl : 0 < Real.log L := Real.log_pos hL
  have h4 : (Real.log L)^4 ≤ L/2 := by
    simpa only [Real.rpow_ofNat,Real.rpow_one,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl.le 4),abs_of_pos hL0,one_div,mul_comm,div_eq_mul_inv,one_mul] using hsmall
  rw [sourceW,div_pow,← pow_mul]
  apply (le_div_iff₀ (pow_pos hl 4)).mpr
  have hm := mul_le_mul_of_nonneg_left h4 hL0.le
  nlinarith

theorem literal_source_floor_height : ∀ᶠ z : ℝ in atTop,
    ((⌊z^2/(Real.log z)^2⌋₊:ℕ):ℝ) ≤ Real.exp ((sourceW (Real.log z))^2) := by
  filter_upwards [Real.tendsto_log_atTop.eventually sourceW_square_two_L,
    eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with z hW hz hlog
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hy : ((⌊z^2/(Real.log z)^2⌋₊:ℕ):ℝ) ≤ z^2 := by
    exact (Nat.floor_le (div_nonneg (sq_nonneg z) (sq_nonneg (Real.log z)))).trans
      (div_le_self (sq_nonneg z) (by nlinarith : 1 ≤ (Real.log z)^2))
  have he : z^2=Real.exp (2*Real.log z) := by
    rw [show 2*Real.log z=Real.log (z^2) by rw [Real.log_pow]; norm_num]
    exact (Real.exp_log (sq_pos_of_pos hz0)).symm
  exact hy.trans (he.trans_le (Real.exp_le_exp.mpr hW))

theorem paper_bin_span {xi : ℝ} (hxi : 0 < xi) (hxi1 : xi ≤ 1) :
    ∀ᶠ z : ℝ in atTop,2 ≤ sourceW (Real.log z) ∧ sourceW (Real.log z) < z ∧
      (1+xi)*sourceW (Real.log z) ≤ z := by
  have hsmall := (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [Real.tendsto_log_atTop.eventually sourceW_bounds_eventually,
    (sourceW_tendsto.comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
    hsmall,eventually_gt_atTop (1:ℝ)] with z hW hw2 hlog hz
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hlog0 : 0 < Real.log z := Real.log_pos hz
  have hlog' : Real.log z ≤ z/2 := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos hlog0,abs_of_pos hz0,
      one_div,mul_comm,div_eq_mul_inv,one_mul] using hlog
  have hspan : (1+xi)*sourceW (Real.log z) ≤ z := by
    have hh := mul_le_mul_of_nonneg_right (show 1+xi ≤ 2 by linarith) (by linarith : 0 ≤ sourceW (Real.log z))
    nlinarith [hW.2.2]
  have hzw : sourceW (Real.log z) < z := by
    have hh := mul_pos hxi (show 0 < sourceW (Real.log z) by linarith)
    nlinarith
  exact ⟨hw2,hzw,hspan⟩

noncomputable def binCount (w z xi : ℝ) : ℕ := ⌈Real.log (z/w)/Real.log (1+xi)⌉₊

noncomputable def logWidth (w z xi : ℝ) : ℝ := Real.log (z/w)/(binCount w z xi:ℝ)

noncomputable def effectiveWidth (w z xi : ℝ) : ℝ := Real.exp (logWidth w z xi)-1

theorem span_log_pos {w z : ℝ} (hw : 0 < w) (hwz : w < z) : 0 < Real.log (z/w) := by
  apply Real.log_pos
  exact (lt_div_iff₀ hw).mpr (by simpa only [one_mul] using hwz)

theorem binCount_pos {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    0 < binCount w z xi :=
  Nat.ceil_pos.mpr (div_pos (span_log_pos hw hwz) (Real.log_pos (by linarith)))

theorem logWidth_pos {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    0 < logWidth w z xi :=
  div_pos (span_log_pos hw hwz) (by exact_mod_cast binCount_pos hw hwz hxi)

theorem logWidth_le {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    logWidth w z xi ≤ Real.log (1+xi) := by
  have hlog : 0 < Real.log (1+xi) := Real.log_pos (by linarith)
  have hc := Nat.le_ceil (Real.log (z/w)/Real.log (1+xi))
  have hm := (div_le_iff₀ hlog).mp hc
  change Real.log (z/w) ≤ (binCount w z xi:ℝ)*Real.log (1+xi) at hm
  apply (div_le_iff₀ (by exact_mod_cast binCount_pos hw hwz hxi : (0:ℝ) < binCount w z xi)).mpr
  exact (by nlinarith : Real.log (z/w) ≤ Real.log (1+xi)*(binCount w z xi:ℝ))

theorem logWidth_ge_half {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi)
    (hspan : Real.log (1+xi) ≤ Real.log (z/w)) :
    Real.log (1+xi)/2 ≤ logWidth w z xi := by
  have hlog : 0 < Real.log (1+xi) := Real.log_pos (by linarith)
  have hc := Nat.ceil_lt_add_one (div_pos (span_log_pos hw hwz) hlog).le
  have hm := mul_lt_mul_of_pos_right hc hlog
  have he : (Real.log (z/w)/Real.log (1+xi)+1)*Real.log (1+xi) =
      Real.log (z/w)+Real.log (1+xi) := by field_simp [hlog.ne']
  rw [he] at hm
  apply (le_div_iff₀ (by exact_mod_cast binCount_pos hw hwz hxi : (0:ℝ) < binCount w z xi)).mpr
  change _ ≤ Real.log (z/w)
  change (binCount w z xi:ℝ)*Real.log (1+xi) < _ at hm
  nlinarith

theorem effectiveWidth_pos {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    0 < effectiveWidth w z xi := by
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (logWidth_pos hw hwz hxi))

theorem effectiveWidth_le {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    effectiveWidth w z xi ≤ xi := by
  have he := Real.exp_le_exp.mpr (logWidth_le hw hwz hxi)
  rw [Real.exp_log (by linarith : 0 < 1+xi)] at he
  exact sub_le_iff_le_add.mpr (by linarith)

theorem effectiveWidth_ge_quarter {w z xi : ℝ} (hw : 0 < w) (hwz : w < z)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1) (hspan : Real.log (1+xi) ≤ Real.log (z/w)) :
    xi/4 ≤ effectiveWidth w z xi := by
  have hpos : 0 < 1+xi := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  have he : 1-(1+xi)⁻¹ = xi/(1+xi) := by field_simp [hpos.ne']; ring
  rw [he] at hl
  have hf : xi/2 ≤ xi/(1+xi) := div_le_div_of_nonneg_left hxi.le hpos (by linarith)
  have hwide := logWidth_ge_half hw hwz hxi hspan
  have hexp := Real.add_one_le_exp (logWidth w z xi)
  unfold effectiveWidth
  linarith

theorem uniform_bin_theta_error {η : ℝ} (hη : 0<η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∀ t : ℝ,η ≤ t → t ≤ 1 →
      |Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R| ≤ t*R/2 := by
  have hl := (Metric.tendsto_atTop.mp OMAPNT.tendsto_theta_div) (η/8) (by positivity)
  obtain ⟨M,hM⟩ := hl
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2:ℝ)] with R hm hR
  refine ⟨hR,?_⟩
  intro t ht ht1
  have hr : 0 < R := by linarith
  have ht0 := hη.le.trans ht
  have hge : R≤(1+t)*R := by nlinarith
  have hle : (1+t)*R≤2*R := by nlinarith
  have hbound (y : ℝ) (hy : R≤y) : |Chebyshev.theta y-y| ≤ η/8*y := by
    have h := (hM y (hm.trans hy)).le
    rw [Real.dist_eq] at h
    have hy0 := hr.trans_le hy
    rw [show Chebyshev.theta y/y-1=(Chebyshev.theta y-y)/y by field_simp] at h
    rw [abs_div,abs_of_pos hy0] at h
    simpa only [one_mul] using (div_le_iff₀ hy0).mp h
  have h := abs_sub (Chebyshev.theta ((1+t)*R) - (1+t)*R) (Chebyshev.theta R-R)
  rw [show Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R =
      (Chebyshev.theta ((1+t)*R)-(1+t)*R)-(Chebyshev.theta R-R) by ring]
  have hb := (hbound _ hge).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hlow := hbound _ le_rfl
  have hηR := mul_le_mul_of_nonneg_right ht hr.le
  linarith

theorem uniform_prime_bin_count {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ R : ℝ in atTop,2 ≤ R ∧ ∀ xi : ℝ,eta ≤ xi → xi ≤ 1 →
      xi*R/(4*Real.log R) ≤ (primeBin R xi).card ∧
      (primeBin R xi).card ≤ 2*xi*R/Real.log R := by
  filter_upwards [uniform_bin_theta_error heta] with R hR
  refine ⟨hR.1,?_⟩
  intro xi hxi hxi1
  have hxi0 := heta.le.trans hxi
  have hR0 : 0 < R := by linarith [hR.1]
  have hlog : 0 < Real.log R := Real.log_pos (by linarith [hR.1])
  have he := hR.2 xi hxi hxi1
  rw [← primeBin_log_sum hR0.le hxi0] at he
  have hlow := (abs_le.mp he).1
  have hhigh := (abs_le.mp he).2
  have hcountupper := primeBin_log_sum_upper hR.1 hxi0 hxi1
  have hcountlower := primeBin_log_sum_lower hR0 hxi0
  constructor
  · apply (div_le_iff₀ (show 0 < 4*Real.log R by positivity)).mpr
    nlinarith only [hlow,hcountupper]
  · apply (le_div_iff₀ hlog).mpr
    have hprod := mul_nonneg hxi0 hR0.le
    nlinarith only [hhigh,hcountlower,hprod]

theorem bound (C x : ℝ) (hC : 0≤C) (hx : 0<x) (hx1 : x≤1) :
    ∀ᶠ z : ℝ in atTop,
      let w := sourceW (Real.log z)
      let Y := ⌊z^2/(Real.log z)^2⌋₊
      ∀ i : ℕ, let R := w*Real.exp ((i:ℝ)*logWidth w z x)
      Real.exp (w^((1:ℝ)/4)*Real.log w) ≤ R →
      ∀ a : ℕ → ℤ,∀ r s : ℚ,eligible Y w C r → eligible Y w C s → r≠s →
      w^2*((commonAligners (primeBin R (effectiveWidth w z x)) a r s).card:ℝ) ≤
          (primeBin R (effectiveWidth w z x)).card := by
  let θ := x/4
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨R₀,hcount⟩ := eventually_atTop.mp (uniform_prime_bin_count hθ)
  have hw := sourceW_tendsto.comp Real.tendsto_log_atTop
  have hquarter := ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp hw).eventually_ge_atTop 5
  filter_upwards [literal_source_floor_height,paper_bin_span hx hx1,hw.eventually_ge_atTop R₀,
    hw.eventually_ge_atTop (2*C+3),hw.eventually_ge_atTop (8/θ),hquarter] with z hY hz hwR hwC hwθ hpow
  dsimp only
  let w := sourceW (Real.log z)
  let Y := ⌊z^2/(Real.log z)^2⌋₊
  change 2≤w ∧ w<z ∧ (1+x)*w≤z at hz
  have hw1 : 1<w := by linarith [hz.1]
  have hw0 := zero_lt_one.trans hw1
  have hspan : Real.log (1+x)≤Real.log (z/w) := by
    apply Real.log_le_log (by linarith)
    exact (le_div_iff₀ hw0).mpr hz.2.2
  have ht := effectiveWidth_ge_quarter hw0 hz.2.1 hx hx1 hspan
  have ht1 := (effectiveWidth_le hw0 hz.2.1 hx).trans hx1
  let t := effectiveWidth w z x
  intro i hs a r s hr hs' hrs
  let R := w*Real.exp ((i:ℝ)*logWidth w z x)
  have hRs : w^(5:ℕ) ≤ R := by
    have he : w^(w^((1:ℝ)/4))=Real.exp (w^((1:ℝ)/4)*Real.log w) := by
      rw [Real.rpow_def_of_pos hw0,mul_comm]
    have hp : (5:ℝ)≤w^((1:ℝ)/4) := hpow
    calc
      _ = w^(5:ℝ) := by norm_num
      _ ≤ w^(w^((1:ℝ)/4)) := Real.rpow_le_rpow_of_exponent_le hw1.le hp
      _ ≤ R := he ▸ hs
  have hwle : w≤w^5 := by simpa using (pow_le_pow_right₀ hw1.le (by decide : 1≤5))
  obtain ⟨hR2,hcard⟩ := hcount R (hwR.trans (hwle.trans hRs))
  have hR1 : 1<R := by linarith
  have hlog : 0<Real.log R := Real.log_pos hR1
  have hR0 := zero_lt_one.trans hR1
  have hh := (eligible_determinant_height (Nat.cast_nonneg Y) hw1 r s hr hs').trans
    (height_exp_square (Nat.cast_nonneg Y) hw1.le hC hwC hY)
  have hh' : ((determinant r s).natAbs:ℝ)≤R^(2*w^2/Real.log R) := by
    rw [Real.rpow_def_of_pos hR0,show Real.log R*(2*w^2/Real.log R)=2*w^2 by field_simp]
    exact hh
  have hcomm := common_primes_power_height_bound (primeBin R t) a hrs
    (fun p hp => ((mem_primeBin hR0.le (hθ.le.trans ht) p).mp hp).1) hR1
    (by norm_num : (0:ℝ)<1)
    (fun p hp => (Real.rpow_one _).trans_le ((mem_primeBin hR0.le (hθ.le.trans ht) p).mp hp).2.1.le) hh'
  rw [div_one] at hcomm
  have hwθ' := (div_le_iff₀ hθ).mp hwθ
  have hn : 8*w^4≤θ*R := by
    calc
      _ ≤ (w*θ)*w^4 := mul_le_mul_of_nonneg_right hwθ' (by positivity)
      _ = θ*w^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRs hθ.le
  have hrt := mul_le_mul_of_nonneg_right ht hR0.le
  calc
    w^2*((commonAligners (primeBin R t) a r s).card:ℝ) ≤ w^2*(2*w^2/Real.log R) :=
      mul_le_mul_of_nonneg_left hcomm (sq_nonneg _)
    _ = (8*w^4)/(4*Real.log R) := by ring
    _ ≤ t*R/(4*Real.log R) := div_le_div_of_nonneg_right (hn.trans hrt) (by positivity)
    _ ≤ _ := (hcard t ht ht1).1

theorem result : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro C x hC hx hx1
  filter_upwards [bound C x hC hx hx1] with z hz
  dsimp only
  intro a i hR r s hr hs hrs
  let w := sourceW (Real.log z)
  let y := ⌊z^2/(Real.log z)^2⌋₊
  let R := w*Real.exp ((i:ℝ)*logWidth w z x)
  let J := Nat.primesLE ⌊w*Real.exp (((i:ℝ)+1)*logWidth w z x)⌋₊ \ Nat.primesLE ⌊R⌋₊
  let aa := fun p : ℕ => (a p:ℤ)
  have hrh : |(r.num:ℝ)| ≤ (y:ℝ)*w^(C+2) := hr.2
  have hsh : |(s.num:ℝ)| ≤ (y:ℝ)*w^(C+2) := hs.2
  have hr' : eligible y w C r := ⟨hr.1,by simpa only [Nat.cast_natAbs,Int.cast_abs] using hrh⟩
  have hs' : eligible y w C s := ⟨hs.1,by simpa only [Nat.cast_natAbs,Int.cast_abs] using hsh⟩
  have ht := hz i hR aa r s hr' hs' hrs
  have he : primeBin R (effectiveWidth w z x) = J := by
    have hp : (1+effectiveWidth w z x)*R = w*Real.exp (((i:ℝ)+1)*logWidth w z x) := by
      unfold effectiveWidth R
      rw [add_mul (i:ℝ) 1,one_mul,Real.exp_add]
      ring
    simp only [primeBin,J,hp]
  rw [he] at ht
  change w^2 * ((J.filter (fun p => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p) ∧
      (s.den:ZMod p)*(a p:ZMod p)=(s.num:ZMod p))).card:ℝ) ≤ (J.card:ℝ)
  simpa only [commonAligners,aligns,aa,Int.cast_natCast] using ht
end SearchCollision

lemma step_H1 : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := SearchCollision.result
end Child1

section Child2

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @carterleffen

/-
# Bad-tag mass bound on regular compact prime histories

Given the pairwise collision bound for distinct bounded-height rationals inside every search bin,
we bound the reciprocal-product weight of all regular compact histories `u` that align with a
candidate rational `r` in `V (u.val.map lab)` on primes of exponent above `C` yet fail to receive
`r` as their first tag.

The proof combines:
1. The uniform compact tree-mass envelope `B^2 * ∑_{u ∈ T, g u ≤ k + 1} (D u)⁻¹ ≤ C` from Mertens
   and cubic-slab tree recursion (`Erdos687H2.Mertens`, `Erdos687H2.TreeMass`, `CompactBoxMass`).
2. Anchored box geometry: every regular history `u ∈ T` with `g u ≤ k` has at least
   `log w / (2 * log 3)` occupied search bins (each with multiplicity `1`), and every prime tuple
   in the same logarithmic-bin box lies in `T` with residual gap at most `k + 1`.
3. Per-box bad-tag decay: for each candidate `r ∈ V t`, either no occupied search bin is owned by
   `r` (forcing multiplicative `(1 - d / 2)` decay per search bin, yielding `w ^ (-d / (4 * log 3))`),
   or some occupied search bin is owned by `r` (forcing the largest tagged prime in the history to
   lie in a pairwise collision set of density `≤ 2 / w ^ 2`, union-bounded to `≤ w⁻¹`).
-/

namespace Erdos687H2.Mertens
open Finset Real

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst

lemma CM_pos : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := primePowerConst_nonneg
  unfold CM
  linarith

lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith

lemma primesLE_eq_range_filter (N : ℕ) :
    Nat.primesLE N = (Finset.range (N + 1)).filter Nat.Prime := by
  ext p
  simp [Nat.mem_primesLE]

lemma sum_Ioc_sub_prev (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma sum_log_div_p_Ioc_ge {A B : ℕ} (hAB : A ≤ B) :
    Real.log B - Real.log A - 2 * CM ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log p / p := by
  have hsplit : Nat.primesLE B = Nat.primesLE A ∪ (Finset.Ioc A B).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpB, hpp⟩
      by_cases hpA : p ≤ A
      · exact Or.inl ⟨hpA, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpB⟩, hpp⟩
    · rintro (⟨hpA, hpp⟩ | ⟨⟨_, hpB⟩, hpp⟩)
      · exact ⟨hpA.trans hAB, hpp⟩
      · exact ⟨hpB, hpp⟩
  have hdisj : Disjoint (Nat.primesLE A) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hA hI
    have := (Nat.mem_primesLE.mp hA).1
    have := (mem_Ioc.mp (mem_filter.mp hI).1).1
    omega
  have hsum : ∑ p ∈ Nat.primesLE B, Real.log p / p =
      (∑ p ∈ Nat.primesLE A, Real.log p / p) +
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log p / p := by
    rw [hsplit, Finset.sum_union hdisj]
  have hA := (abs_le.mp (abs_sum_log_div_sub_log_le_nat A)).2
  have hB := (abs_le.mp (abs_sum_log_div_sub_log_le_nat B)).1
  linarith

lemma abel_error_sum_le {E f : ℕ → ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n → n ≤ B → |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n → n ≤ B → 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have htel : ∀ m, A ≤ m →
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hIoc : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel B hAB]
  have hsum_le : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn hdiff
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub : ∀ m, A ≤ m → ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihj]
        ring
    exact hsub B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith

lemma sum_primes_Ioc_weighted_eq {f : ℕ → ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hstep : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [hstep]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · simp

lemma sum_inv_p_mul_log_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) ≤
      1 / Real.log A - 1 / Real.log B + 2 * CM / (Real.log A) ^ 2 := by
  let f : ℕ → ℝ := fun n => 1 / (Real.log n) ^ 2
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      1 / Real.log A - 1 / Real.log B := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (-(1 / Real.log n) - -(1 / Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by linarith)
      have hmono : Real.log (n - 1 : ℕ) ≤ Real.log n := Real.log_le_log (by linarith) hle_n
      dsimp [f]
      have hrhs : -(1 / Real.log n) - -(1 / Real.log (n - 1 : ℕ)) =
          (Real.log n - Real.log (n - 1 : ℕ)) / (Real.log (n - 1 : ℕ) * Real.log n) := by
        field_simp; ring
      rw [hrhs, mul_one_div]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmono) (mul_pos hl1 hl2) (by nlinarith)
    have htel := sum_Ioc_sub_prev (fun n => -(1 / Real.log (n : ℝ))) hAB
    linarith
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / (Real.log A) ^ 2 := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n _ _ => by dsimp [f]; positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hl1) (by nlinarith))
    have heq : 2 * CM * f A = 2 * CM / (Real.log A) ^ 2 := by dsimp [f]; ring
    linarith
  linarith

lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrat_pos : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log hrat_pos] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have htel := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq htel
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith

lemma log_floor_rpow_ge {w u : ℝ} (hw : 4 ≤ w) (hu : 1 ≤ u) :
    u * Real.log w - 2 / w ^ u ≤ Real.log ((⌊w ^ u⌋₊ : ℕ) : ℝ) := by
  have hwpos : 0 < w := by linarith
  have hwu : 4 ≤ w ^ u := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u := Real.rpow_le_rpow_of_exponent_le (by linarith) hu
  have hwu_pos : 0 < w ^ u := by linarith
  have hpos : 0 < 1 - (w ^ u)⁻¹ := by
    have : (w ^ u)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hwu
    linarith
  have hA_gt : w ^ u - 1 < (⌊w ^ u⌋₊ : ℝ) := Nat.sub_one_lt_floor (w ^ u)
  have hA_ge_mul : w ^ u * (1 - (w ^ u)⁻¹) ≤ (⌊w ^ u⌋₊ : ℝ) := by
    have : w ^ u * (1 - (w ^ u)⁻¹) = w ^ u - 1 := by field_simp
    linarith
  have hlog_mul : Real.log (w ^ u) + Real.log (1 - (w ^ u)⁻¹) ≤ Real.log (⌊w ^ u⌋₊ : ℝ) := by
    rw [← Real.log_mul hwu_pos.ne' hpos.ne']
    exact Real.log_le_log (mul_pos hwu_pos hpos) hA_ge_mul
  have hlog_rpow : Real.log (w ^ u) = u * Real.log w := Real.log_rpow hwpos u
  have hlog_sub : -(2 / w ^ u) ≤ Real.log (1 - (w ^ u)⁻¹) := by
    have h2 := Real.add_one_le_exp (-Real.log (1 - (w ^ u)⁻¹))
    rw [Real.exp_neg, Real.exp_log hpos] at h2
    have h3 : (1 - (w ^ u)⁻¹)⁻¹ ≤ 1 + 2 / w ^ u := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have h4 : (1 + 2 / w ^ u) * (1 - (w ^ u)⁻¹) = 1 + (w ^ u - 2) / (w ^ u) ^ 2 := by
        field_simp; ring
      rw [h4]
      have : 0 ≤ (w ^ u - 2) / (w ^ u) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      linarith
    linarith
  linarith

lemma sum_inv_p_mul_e_le {w u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ < u₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u₁ < Real.log p / Real.log w ∧ Real.log p / Real.log w ≤ u₂) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log p / Real.log w)) ≤
      (1 / u₁ - 1 / u₂) + (8 * CM + 4) / (u₁ ^ 2 * Real.log w) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌊w ^ u₂⌋₊
  have hA3 : 3 ≤ A := by have : 4 ≤ A := Nat.le_floor hwu1; omega
  have hAB : A ≤ B := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hu12.le)
  have hsub : S ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hgt : w ^ u₁ < (p : ℝ) := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_lt_exp.mpr
      have := (lt_div_iff₀ hlw).mp hlo
      linarith
    have hle : (p : ℝ) ≤ w ^ u₂ := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hlw).mp hhi
      linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hgt, Nat.le_floor hle⟩, hpp⟩
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log p / Real.log w)) ≤
      Real.log w * ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) := by
    rw [Finset.mul_sum]
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log w * ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))) hsub (fun p hp _ => by
      have hpp := (mem_filter.mp hp).2
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      positivity)
    have hcongr : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log p / Real.log w)) =
        ∑ p ∈ S, Real.log w * ((1 : ℝ) / ((p : ℝ) * Real.log p)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpp := (hS p hp).1
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      field_simp
    rw [hcongr]
    exact hsub_le
  have hm := sum_inv_p_mul_log_Ioc_le (by omega : 2 ≤ A) hAB
  have h1 := mul_le_mul_of_nonneg_left hm hlw.le
  have hlogA_ge : u₁ * Real.log w - 2 / w ^ u₁ ≤ Real.log (A : ℝ) := log_floor_rpow_ge hw hu₁
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : u₁ * Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have : 2 / w ^ u₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hlogB_le : Real.log (B : ℝ) ≤ u₂ * Real.log w := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hBle : (B : ℝ) ≤ w ^ u₂ := Nat.floor_le (by positivity)
    calc Real.log (B : ℝ) ≤ Real.log (w ^ u₂) := Real.log_le_log hBpos hBle
      _ = u₂ * Real.log w := Real.log_rpow hwpos u₂
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hu1lw_pos : 0 < u₁ * Real.log w := mul_pos (by linarith) hlw
  have htermA : Real.log w / Real.log (A : ℝ) ≤ 1 / u₁ + 4 / (u₁ ^ 2 * Real.log w) := by
    have hdiff : Real.log w / Real.log (A : ℝ) - 1 / u₁ =
        Real.log w * (u₁ * Real.log w - Real.log (A : ℝ)) / (Real.log (A : ℝ) * (u₁ * Real.log w)) := by
      have : u₁ ≠ 0 := by linarith
      field_simp
    have hnum : u₁ * Real.log w - Real.log (A : ℝ) ≤ 2 / w ^ u₁ := by linarith
    have hden : (u₁ * Real.log w) ^ 2 / 2 ≤ Real.log (A : ℝ) * (u₁ * Real.log w) := by
      have h := mul_le_mul_of_nonneg_right hlogA_half hu1lw_pos.le
      linarith [show u₁ * Real.log w / 2 * (u₁ * Real.log w) = (u₁ * Real.log w) ^ 2 / 2 by ring]
    have hsub_le : Real.log w / Real.log (A : ℝ) - 1 / u₁ ≤
        Real.log w * (2 / w ^ u₁) / ((u₁ * Real.log w) ^ 2 / 2) := by
      rw [hdiff]
      by_cases hnn : 0 ≤ u₁ * Real.log w - Real.log (A : ℝ)
      · calc Real.log w * (u₁ * Real.log w - Real.log (A : ℝ)) / (Real.log (A : ℝ) * (u₁ * Real.log w))
            ≤ Real.log w * (2 / w ^ u₁) / (Real.log (A : ℝ) * (u₁ * Real.log w)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hlw.le) (by positivity)
          _ ≤ Real.log w * (2 / w ^ u₁) / ((u₁ * Real.log w) ^ 2 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      · have hle0 : Real.log w * (u₁ * Real.log w - Real.log (A : ℝ)) / (Real.log (A : ℝ) * (u₁ * Real.log w)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlw.le (le_of_not_ge hnn)) (by positivity)
        exact hle0.trans (by positivity)
    have hsimp : Real.log w * (2 / w ^ u₁) / ((u₁ * Real.log w) ^ 2 / 2) =
        4 / (u₁ ^ 2 * w ^ u₁ * Real.log w) := by
      have : u₁ ≠ 0 := by linarith
      field_simp
      ring
    have hdropw : 4 / (u₁ ^ 2 * w ^ u₁ * Real.log w) ≤ 4 / (u₁ ^ 2 * Real.log w) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    linarith
  have htermB : 1 / u₂ ≤ Real.log w / Real.log (B : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hlogB_pos, one_mul, mul_comm]
    exact hlogB_le
  have htermErr : Real.log w * (2 * CM / (Real.log (A : ℝ)) ^ 2) ≤ 8 * CM / (u₁ ^ 2 * Real.log w) := by
    have hsq : (u₁ * Real.log w) ^ 2 / 4 ≤ (Real.log (A : ℝ)) ^ 2 := by
      have h := mul_le_mul hlogA_half hlogA_half (by positivity) hlogA_pos.le
      linarith [show u₁ * Real.log w / 2 * (u₁ * Real.log w / 2) = (u₁ * Real.log w) ^ 2 / 4 by ring,
                show Real.log (A : ℝ) * Real.log (A : ℝ) = (Real.log (A : ℝ)) ^ 2 by ring]
    have hpos_cm : 0 ≤ CM := CM_pos.le
    calc Real.log w * (2 * CM / (Real.log (A : ℝ)) ^ 2)
        = (2 * CM * Real.log w) / (Real.log (A : ℝ)) ^ 2 := by ring
      _ ≤ (2 * CM * Real.log w) / ((u₁ * Real.log w) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 8 * CM / (u₁ ^ 2 * Real.log w) := by
          have : u₁ ≠ 0 := by linarith
          field_simp
          ring
  have hdist : Real.log w * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) + 2 * CM / (Real.log (A : ℝ)) ^ 2) =
      Real.log w / Real.log (A : ℝ) - Real.log w / Real.log (B : ℝ) +
        Real.log w * (2 * CM / (Real.log (A : ℝ)) ^ 2) := by
    ring
  have hadd : (8 * CM + 4) / (u₁ ^ 2 * Real.log w) =
      4 / (u₁ ^ 2 * Real.log w) + 8 * CM / (u₁ ^ 2 * Real.log w) := by ring
  linarith

lemma sum_inv_p_e_le {w u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ ≤ u₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u₁ < Real.log p / Real.log w ∧ Real.log p / Real.log w ≤ u₂) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤
      (u₂ - u₁) / u₁ + (4 * CM + 2) / (u₁ * Real.log w) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌊w ^ u₂⌋₊
  have hA3 : 3 ≤ A := by have : 4 ≤ A := Nat.le_floor hwu1; omega
  have hAB : A ≤ B := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hu12)
  have hsub : S ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hgt : w ^ u₁ < (p : ℝ) := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_lt_exp.mpr
      have := (lt_div_iff₀ hlw).mp hlo
      linarith
    have hle : (p : ℝ) ≤ w ^ u₂ := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hlw).mp hhi
      linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hgt, Nat.le_floor hle⟩, hpp⟩
  have hsum_le : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hm := sum_inv_p_Ioc_le (by omega : 2 ≤ A) hAB
  have hlogA_ge : u₁ * Real.log w - 2 / w ^ u₁ ≤ Real.log (A : ℝ) := log_floor_rpow_ge hw hu₁
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : u₁ * Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have : 2 / w ^ u₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hlogB_le : Real.log (B : ℝ) ≤ u₂ * Real.log w := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hBle : (B : ℝ) ≤ w ^ u₂ := Nat.floor_le (by positivity)
    calc Real.log (B : ℝ) ≤ Real.log (w ^ u₂) := Real.log_le_log hBpos hBle
      _ = u₂ * Real.log w := Real.log_rpow hwpos u₂
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hu2_pos : 0 < u₂ := by linarith
  have hlog_term : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
      (u₂ - u₁) / u₁ + 2 / (u₁ * Real.log w) := by
    have hrat_pos : 0 < Real.log (B : ℝ) / Real.log (A : ℝ) := div_pos hlogB_pos hlogA_pos
    have hle1 : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        Real.log (u₂ / u₁) + Real.log (u₁ * Real.log w / Real.log (A : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log hrat_pos
      have heq : u₂ / u₁ * (u₁ * Real.log w / Real.log (A : ℝ)) = u₂ * Real.log w / Real.log (A : ℝ) := by
        have : u₁ ≠ 0 := by linarith
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hlogB_le hlogA_pos.le
    have hlog_u : Real.log (u₂ / u₁) ≤ (u₂ - u₁) / u₁ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₂ / u₁ by positivity)
      have heq : u₂ / u₁ - 1 = (u₂ - u₁) / u₁ := by
        have : u₁ ≠ 0 := by linarith
        field_simp
      linarith
    have hlog_err : Real.log (u₁ * Real.log w / Real.log (A : ℝ)) ≤ 2 / (u₁ * Real.log w) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₁ * Real.log w / Real.log (A : ℝ) by positivity)
      have heq : u₁ * Real.log w / Real.log (A : ℝ) - 1 =
          (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
        field_simp
      rw [heq] at h
      have hbd : (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) ≤ 2 / (u₁ * Real.log w) := by
        by_cases hnn : 0 ≤ u₁ * Real.log w - Real.log (A : ℝ)
        · calc (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ)
              ≤ (2 / w ^ u₁) / Real.log (A : ℝ) := div_le_div_of_nonneg_right (by linarith) hlogA_pos.le
            _ ≤ (2 / w ^ u₁) / (u₁ * Real.log w / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
            _ = 4 / (w ^ u₁ * (u₁ * Real.log w)) := by field_simp; ring
            _ ≤ 4 / (4 * (u₁ * Real.log w)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            _ = 1 / (u₁ * Real.log w) := by ring
            _ ≤ 2 / (u₁ * Real.log w) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) hlogA_pos.le).trans (by positivity)
      linarith
    linarith
  have herr_term : 2 * CM / Real.log (A : ℝ) ≤ 4 * CM / (u₁ * Real.log w) := by
    have hpos_cm : 0 ≤ CM := CM_pos.le
    calc 2 * CM / Real.log (A : ℝ)
        ≤ 2 * CM / (u₁ * Real.log w / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
      _ = 4 * CM / (u₁ * Real.log w) := by ring
  have hadd : (4 * CM + 2) / (u₁ * Real.log w) =
      2 / (u₁ * Real.log w) + 4 * CM / (u₁ * Real.log w) := by ring
  linarith

lemma sum_e_div_p_ge {w z u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ < u₂)
    (hz : w ^ u₂ ≤ z) :
    (u₂ - u₁) - (2 * CM + 1) / Real.log w ≤
      ∑ p ∈ ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
        (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂),
        (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  have hwu2 : 4 < w ^ u₂ := hwu1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hu12)
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌈w ^ u₂⌉₊ - 1
  have hceil_pos : 4 ≤ ⌈w ^ u₂⌉₊ := by
    have : (4 : ℝ) < (⌈w ^ u₂⌉₊ : ℝ) := hwu2.trans_le (Nat.le_ceil _)
    exact_mod_cast this.le
  have hBr_ge : w ^ u₂ - 1 ≤ (B : ℝ) := by
    have h1 : ((B : ℕ) : ℝ) = (⌈w ^ u₂⌉₊ : ℝ) - 1 := by
      dsimp [B]; rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    linarith [Nat.le_ceil (w ^ u₂)]
  have hBr_lt : (B : ℝ) < w ^ u₂ := by
    have h1 : ((B : ℕ) : ℝ) = (⌈w ^ u₂⌉₊ : ℝ) - 1 := by
      dsimp [B]; rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ w ^ u₂ by positivity)
    linarith
  by_cases hAB : A ≤ B
  · have hsub : (Finset.Ioc A B).filter Nat.Prime ⊆
        ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
          (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂) := by
      intro p hp
      obtain ⟨hIoc, hpp⟩ := mem_filter.mp hp
      obtain ⟨hAp, hpB⟩ := mem_Ioc.mp hIoc
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hgt : w ^ u₁ < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hAp
      have hlt : (p : ℝ) < w ^ u₂ := lt_of_le_of_lt (by exact_mod_cast hpB) hBr_lt
      have hw_lt_p : w < (p : ℝ) := by
        have : w ≤ w ^ u₁ := by
          calc w = w ^ (1 : ℝ) := (Real.rpow_one w).symm
            _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
        linarith
      have hp_lo : ⌊w⌋₊ + 1 ≤ p := Nat.succ_le_of_lt ((Nat.floor_lt hwpos.le).mpr hw_lt_p)
      have hp_hi : p ≤ ⌊z⌋₊ := Nat.le_floor (hlt.le.trans hz)
      have he_lo : u₁ < Real.log (p : ℝ) / Real.log w := by
        rw [lt_div_iff₀ hlw]
        have := Real.log_lt_log (by positivity) hgt
        rwa [Real.log_rpow hwpos] at this
      have he_hi : Real.log (p : ℝ) / Real.log w < u₂ := by
        rw [div_lt_iff₀ hlw]
        have := Real.log_lt_log hppos hlt
        rwa [Real.log_rpow hwpos] at this
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hpp⟩, he_lo, he_hi⟩
    have hsum_ge :
        (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log w ≤
          ∑ p ∈ ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
            (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂),
            (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
      rw [Finset.sum_div]
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (Real.log (p : ℝ) / Real.log w) / (p : ℝ)) hsub (fun p hp _ => by
        have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
        have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
        positivity)
      have hcongr : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log (p : ℝ) / (p : ℝ)) / Real.log w =
          ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [hcongr]
      exact hsub_le
    have hm := sum_log_div_p_Ioc_ge hAB
    have hApos : (0 : ℝ) < A := by
      have : 4 ≤ A := Nat.le_floor hwu1
      exact_mod_cast (show 0 < A by omega)
    have hlogA_le : Real.log (A : ℝ) ≤ u₁ * Real.log w := by
      calc Real.log (A : ℝ) ≤ Real.log (w ^ u₁) := Real.log_le_log hApos (Nat.floor_le (by positivity))
        _ = u₁ * Real.log w := Real.log_rpow hwpos u₁
    have hlogB_ge : u₂ * Real.log w - 1 ≤ Real.log (B : ℝ) := by
      have hpos : 0 < 1 - (w ^ u₂)⁻¹ := by
        have : (w ^ u₂)⁻¹ ≤ 1 / 4 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hwu2.le
        linarith
      have hB_ge_mul : w ^ u₂ * (1 - (w ^ u₂)⁻¹) ≤ (B : ℝ) := by
        have : w ^ u₂ * (1 - (w ^ u₂)⁻¹) = w ^ u₂ - 1 := by
          have : w ^ u₂ ≠ 0 := by positivity
          field_simp
        linarith
      have h1 : Real.log (w ^ u₂) + Real.log (1 - (w ^ u₂)⁻¹) ≤ Real.log (B : ℝ) := by
        rw [← Real.log_mul (by positivity) hpos.ne']
        exact Real.log_le_log (by positivity) hB_ge_mul
      have h2 : -1 ≤ Real.log (1 - (w ^ u₂)⁻¹) := by
        have h3 := Real.add_one_le_exp (-Real.log (1 - (w ^ u₂)⁻¹))
        rw [Real.exp_neg, Real.exp_log hpos] at h3
        have h4 : (1 - (w ^ u₂)⁻¹)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ hpos]
          have : (w ^ u₂)⁻¹ ≤ 1 / 4 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hwu2.le
          linarith
        linarith
      rw [Real.log_rpow hwpos] at h1
      linarith
    have hnum : (u₂ - u₁) * Real.log w - (2 * CM + 1) ≤
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hlw.le
    have hlhs : ((u₂ - u₁) * Real.log w - (2 * CM + 1)) / Real.log w =
        (u₂ - u₁) - (2 * CM + 1) / Real.log w := by
      field_simp
    linarith
  · have hBA : (B : ℝ) < (A : ℝ) := by exact_mod_cast (show B < A by omega)
    have hAle : (A : ℝ) ≤ w ^ u₁ := Nat.floor_le (by positivity)
    have hdiff_w : w ^ u₂ - w ^ u₁ < 1 := by linarith
    have hdiff_u : u₂ - u₁ ≤ 1 / Real.log w := by
      have h1 : w ^ u₁ * (1 + (u₂ - u₁) * Real.log w) ≤ w ^ u₂ := by
        have heq : w ^ u₂ = w ^ u₁ * Real.exp ((u₂ - u₁) * Real.log w) := by
          rw [Real.rpow_def_of_pos hwpos, Real.rpow_def_of_pos hwpos, ← Real.exp_add]
          congr 1; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((u₂ - u₁) * Real.log w)])
          (by positivity)
      have h2 : 4 * ((u₂ - u₁) * Real.log w) ≤ w ^ u₁ * ((u₂ - u₁) * Real.log w) :=
        mul_le_mul_of_nonneg_right hwu1 (mul_nonneg (sub_nonneg.mpr hu12.le) hlw.le)
      have h3 : (u₂ - u₁) * Real.log w ≤ 1 := by nlinarith
      exact (le_div_iff₀ hlw).mpr h3
    have hsum_nn : 0 ≤ ∑ p ∈ ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
        (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂),
        (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
      apply Finset.sum_nonneg
      intro p hp
      have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      positivity
    have hcm_nn : 0 ≤ 2 * CM / Real.log w := div_nonneg (by linarith [CM_pos]) hlw.le
    have hsplit : (2 * CM + 1) / Real.log w = 2 * CM / Real.log w + 1 / Real.log w := by ring
    linarith

lemma one_sub_inv_inv_le_exp_two {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv_le : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h1sub_pos]
    have hsq : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv_le (by positivity)
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ)⁻¹)])

lemma eulerProd_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith

lemma eulerProd_ratio_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∏ p ∈ (Finset.range (A + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤
      Real.exp (2 * (Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A)) *
        ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  let QA := (Finset.range (A + 1)).filter Nat.Prime
  let QB := (Finset.range (B + 1)).filter Nat.Prime
  let Qdiff := (Finset.Ioc A B).filter Nat.Prime
  have hunion : QB = QA ∪ Qdiff := by
    ext p
    simp only [QB, QA, Qdiff, mem_union, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hpB, hpp⟩
      by_cases hpA : p ≤ A
      · exact Or.inl ⟨by omega, hpp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hpp⟩
    · rintro (⟨hpA, hpp⟩ | ⟨⟨_, hpB⟩, hpp⟩)
      · exact ⟨by omega, hpp⟩
      · exact ⟨by omega, hpp⟩
  have hdisj : Disjoint QA Qdiff := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := mem_range.mp (mem_filter.mp h1).1
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  have hprod : ∏ p ∈ QB, (1 - (p : ℝ)⁻¹) =
      (∏ p ∈ QA, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹) := by
    rw [hunion, Finset.prod_union hdisj]
  have hQA_pos : 0 < ∏ p ∈ QA, (1 - (p : ℝ)⁻¹) :=
    eulerProd_pos QA (fun _ hp => (mem_filter.mp hp).2)
  have hQdiff_pos : 0 < ∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹) :=
    eulerProd_pos Qdiff (fun _ hp => (mem_filter.mp hp).2)
  have hinv_le : (∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹))⁻¹ ≤
      Real.exp (2 * ∑ p ∈ Qdiff, (p : ℝ)⁻¹) := by
    rw [← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      exact one_sub_inv_inv_le_exp_two (mem_filter.mp hp).2.two_le
  have hm := sum_inv_p_Ioc_le hA hAB
  have hexp_le : Real.exp (2 * ∑ p ∈ Qdiff, (p : ℝ)⁻¹) ≤
      Real.exp (2 * (Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hle := hinv_le.trans hexp_le
  calc ∏ p ∈ QA, (1 - (p : ℝ)⁻¹)
      = (∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹))⁻¹ * ((∏ p ∈ QA, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹)) := by
        rw [mul_left_comm, inv_mul_cancel₀ hQdiff_pos.ne', mul_one]
    _ = (∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹))⁻¹ * ∏ p ∈ QB, (1 - (p : ℝ)⁻¹) := by rw [← hprod]
    _ ≤ Real.exp (2 * (Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A)) *
          ∏ p ∈ QB, (1 - (p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hle (mul_pos hQA_pos hQdiff_pos |> fun h => by rw [← hprod] at h; exact h.le)

end Erdos687H2.Mertens

namespace Erdos687H2.TreeMass
open Finset Real Erdos687H2.Mertens
open scoped Classical

noncomputable def pExp (w : ℝ) (p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log w

noncomputable def prodR (d : Finset ℕ) : ℝ := ∏ p ∈ d, (p : ℝ)

noncomputable def gapOf (w G : ℝ) (d : Finset ℕ) : ℝ := G - ∑ p ∈ d, pExp w p

noncomputable def primeSet (w z : ℝ) : Finset ℕ :=
  (Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime

noncomputable def admTree (w z G : ℝ) : Finset (Finset ℕ) :=
  (primeSet w z).powerset.filter fun d => ∀ p ∈ d,
    let A := d.filter (p ≤ ·)
    Even A.card → max (2 * pExp w p) (pExp w p + 2) ≤ gapOf w G A

noncomputable def cubicQ (a Δ : ℝ) : ℝ := ((a + Δ) ^ 3 - a ^ 3) / 3

lemma cubicQ_eq (a Δ : ℝ) : cubicQ a Δ = Δ * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by
  unfold cubicQ; ring

lemma cubicQ_nonneg {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) : 0 ≤ cubicQ a Δ := by
  rw [cubicQ_eq]; positivity

lemma cubicQ_ge_mul_sq {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) : Δ * a ^ 2 ≤ cubicQ a Δ := by
  rw [cubicQ_eq]; nlinarith [sq_nonneg Δ]

lemma cubicQ_le_mul_sq {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) : cubicQ a Δ ≤ Δ * (a + Δ) ^ 2 := by
  rw [cubicQ_eq]; nlinarith [sq_nonneg Δ]

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

lemma mem_primeSet_spec {w z : ℝ} (hw : 1 < w) {p : ℕ} (hp : p ∈ primeSet w z) :
    p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ 1 < pExp w p ∧ pExp w p ≤ Real.log z / Real.log w := by
  obtain ⟨hIcc, hpp⟩ := mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hIcc
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw
  have hwp : w < (p : ℝ) := by
    have : ⌊w⌋₊ < p := by omega
    exact (Nat.floor_lt hw0.le).mp this
  have hpz : (p : ℝ) ≤ z := by
    have hz0 : 0 ≤ z := by
      have : (⌊w⌋₊ + 1 : ℕ) ≤ ⌊z⌋₊ := hlo.trans hhi
      by_contra hlt
      push Not at hlt
      have : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    exact (Nat.le_floor_iff hz0).mp hhi
  have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have he1 : 1 < pExp w p := by
    unfold pExp
    rw [one_lt_div hlw]
    exact Real.log_lt_log hw0 hwp
  have heB : pExp w p ≤ Real.log z / Real.log w := by
    unfold pExp
    exact div_le_div_of_nonneg_right (Real.log_le_log hppos hpz) hlw.le
  exact ⟨hpp, hwp, hpz, he1, heB⟩

lemma prodR_pos {w z : ℝ} (hw : 1 < w) {d : Finset ℕ} (hd : d ⊆ primeSet w z) :
    0 < prodR d := by
  unfold prodR
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast (mem_primeSet_spec hw (hd hp)).1.pos

lemma gapOf_erase {w G : ℝ} {d : Finset ℕ} {p : ℕ} (hp : p ∈ d) :
    gapOf w G d = gapOf w G (d.erase p) - pExp w p := by
  unfold gapOf
  rw [← Finset.add_sum_erase _ _ hp]
  ring

lemma admTree_erase_min {w z G : ℝ} {d : Finset ℕ} (hd : d ∈ admTree w z G) (hne : d.Nonempty) :
    d.erase (d.min' hne) ∈ admTree w z G := by
  obtain ⟨hsub, hadm⟩ := mem_filter.mp hd
  have hsub' : d.erase (d.min' hne) ∈ (primeSet w z).powerset :=
    mem_powerset.mpr ((Finset.erase_subset _ _).trans (mem_powerset.mp hsub))
  refine mem_filter.mpr ⟨hsub', fun q hq => ?_⟩
  have hqd : q ∈ d := Finset.mem_of_mem_erase hq
  have hmin_lt : d.min' hne < q :=
    lt_of_le_of_ne (Finset.min'_le d q hqd) (Ne.symm (Finset.ne_of_mem_erase hq))
  have hfilt : (d.erase (d.min' hne)).filter (q ≤ ·) = d.filter (q ≤ ·) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hqx⟩; exact ⟨hx, hqx⟩
    · rintro ⟨hx, hqx⟩; exact ⟨⟨by omega, hx⟩, hqx⟩
  rw [hfilt]
  exact hadm q hqd

lemma admTree_gap_ge_two {w z G : ℝ} (hw : 1 < w) (hB : 20 ≤ Real.log z / Real.log w)
    (hG : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    {d : Finset ℕ} (hd : d ∈ admTree w z G) :
    2 ≤ gapOf w G d := by
  obtain ⟨hpow, hadm⟩ := mem_filter.mp hd
  have hsub : d ⊆ primeSet w z := mem_powerset.mp hpow
  rcases d.eq_empty_or_nonempty with rfl | hne
  · simp only [gapOf, Finset.sum_empty, sub_zero]
    linarith
  · by_cases heven : Even d.card
    · let p := d.min' hne
      have hp : p ∈ d := Finset.min'_mem d hne
      have hfilt : d.filter (p ≤ ·) = d := by
        ext x; simp only [mem_filter, and_iff_left_iff_imp]
        intro hx; exact Finset.min'_le d x hx
      have h1 := hadm p hp
      rw [hfilt] at h1
      have h2 := h1 heven
      have hep : 1 < pExp w p := (mem_primeSet_spec hw (hsub hp)).2.2.2.1
      linarith [le_max_right (2 * pExp w p) (pExp w p + 2)]
    · let p := d.min' hne
      have hp : p ∈ d := Finset.min'_mem d hne
      let d' := d.erase p
      rcases d'.eq_empty_or_nonempty with hd'e | hd'ne
      · have hdeq : d = {p} := by
          ext x
          simp only [mem_singleton]
          constructor
          · intro hx
            by_contra hne_xp
            have : x ∈ d' := mem_erase.mpr ⟨hne_xp, hx⟩
            rw [hd'e] at this; exact Finset.notMem_empty x this
          · rintro rfl; exact hp
        rw [hdeq]
        unfold gapOf
        rw [Finset.sum_singleton]
        have hep : pExp w p ≤ Real.log z / Real.log w := (mem_primeSet_spec hw (hsub hp)).2.2.2.2
        linarith
      · let q := d'.min' hd'ne
        have hqd' : q ∈ d' := Finset.min'_mem d' hd'ne
        have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
        have hpq : p < q := lt_of_le_of_ne (Finset.min'_le d q hqd) (Ne.symm (Finset.ne_of_mem_erase hqd'))
        have hfilt : d.filter (q ≤ ·) = d' := by
          ext x
          simp only [d', mem_filter, mem_erase]
          constructor
          · rintro ⟨hx, hqx⟩; exact ⟨by omega, hx⟩
          · rintro ⟨hxp, hx⟩
            have hxd' : x ∈ d' := mem_erase.mpr ⟨hxp, hx⟩
            exact ⟨hx, Finset.min'_le d' x hxd'⟩
        have heven' : Even d'.card := by
          have hc : d'.card + 1 = d.card := Finset.card_erase_add_one hp
          rw [Nat.even_iff] at heven ⊢
          omega
        have h1 := hadm q hqd
        rw [hfilt] at h1
        have h2 := h1 heven'
        have h3 : pExp w q + 2 ≤ gapOf w G d' := (le_max_right _ _).trans h2
        have hlw : 0 < Real.log w := Real.log_pos hw
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_primeSet_spec hw (hsub hp)).1.pos
        have hep_lt : pExp w p < pExp w q := by
          unfold pExp
          exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
        rw [gapOf_erase hp]
        linarith

lemma sum_powersetCard_inv_prod_le (S : Finset ℕ) (k : ℕ) :
    ∑ d ∈ S.powersetCard k, (prodR d)⁻¹ ≤
      (∑ p ∈ S, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero =>
    simp [prodR]
  | succ k ih =>
    have hmul : ((k + 1 : ℕ) : ℝ) * ∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹ ≤
        (∑ p ∈ S, (p : ℝ)⁻¹) * ((∑ p ∈ S, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)) := by
      have hcard_eq : ((k + 1 : ℕ) : ℝ) * ∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹ =
          ∑ d ∈ S.powersetCard (k + 1), ∑ p ∈ d, (p : ℝ)⁻¹ * (prodR (d.erase p))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hcard : d.card = k + 1 := (mem_powersetCard.mp hd).2
        have hterm : ∀ p ∈ d, (p : ℝ)⁻¹ * (prodR (d.erase p))⁻¹ = (prodR d)⁻¹ := by
          intro p hp
          unfold prodR
          rw [← mul_inv, Finset.mul_prod_erase d (fun q => (q : ℝ)) hp]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [hcard_eq]
      have hswap : ∑ d ∈ S.powersetCard (k + 1), ∑ p ∈ d, (p : ℝ)⁻¹ * (prodR (d.erase p))⁻¹ =
          ∑ p ∈ S, (p : ℝ)⁻¹ * ∑ d' ∈ (S.erase p).powersetCard k, (prodR d')⁻¹ := by
        rw [Finset.sum_sigma']
        have hrhs : ∑ p ∈ S, (p : ℝ)⁻¹ * ∑ d' ∈ (S.erase p).powersetCard k, (prodR d')⁻¹ =
            ∑ x ∈ S.sigma (fun p => (S.erase p).powersetCard k), (x.1 : ℝ)⁻¹ * (prodR x.2)⁻¹ := by
          have h1 : ∑ p ∈ S, (p : ℝ)⁻¹ * ∑ d' ∈ (S.erase p).powersetCard k, (prodR d')⁻¹ =
              ∑ p ∈ S, ∑ d' ∈ (S.erase p).powersetCard k, (p : ℝ)⁻¹ * (prodR d')⁻¹ := by
            apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
          rw [h1, Finset.sum_sigma']
        rw [hrhs]
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨d, p⟩ hx
          obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hx
          obtain ⟨hdS, hcard⟩ := mem_powersetCard.mp hd
          refine Finset.mem_sigma.mpr ⟨hdS hp, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
          · intro q hq
            exact mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, hdS (Finset.mem_of_mem_erase hq)⟩
          · rw [Finset.card_erase_of_mem hp, hcard]; simp
        · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ heq
          obtain ⟨_, hp₁⟩ := Finset.mem_sigma.mp h₁
          obtain ⟨_, hp₂⟩ := Finset.mem_sigma.mp h₂
          dsimp only at hp₁ hp₂ heq
          have hp_eq : p₁ = p₂ := congrArg Sigma.fst heq
          subst hp_eq
          have hd_eq : d₁.erase p₁ = d₂.erase p₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have : d₁ = d₂ := by
            rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, hd_eq]
          subst this
          rfl
        · rintro ⟨p, d'⟩ hy
          obtain ⟨hpS, hd'⟩ := Finset.mem_sigma.mp hy
          obtain ⟨hd'sub, hcard'⟩ := mem_powersetCard.mp hd'
          have hpnot : p ∉ d' := fun h => (mem_erase.mp (hd'sub h)).1 rfl
          refine ⟨⟨insert p d', p⟩, Finset.mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self p d'⟩, ?_⟩
          · exact Finset.insert_subset hpS (hd'sub.trans (Finset.erase_subset p S))
          · rw [Finset.card_insert_of_notMem hpnot, hcard']
          · simp [Finset.erase_insert hpnot]
        · rintro ⟨d, p⟩ _
          rfl
      rw [hswap, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsub : (S.erase p).powersetCard k ⊆ S.powersetCard k :=
        Finset.powersetCard_mono (Finset.erase_subset p S)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hsub (fun d _ _ => by
        unfold prodR; positivity)).trans ih
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ))]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h1 := mul_le_mul_of_nonneg_right hmul hkf.le
    have hlhs : ((k + 1 : ℕ) : ℝ) * (∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹) * (k.factorial : ℝ) =
        (∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring
    have hrhs : (∑ p ∈ S, (p : ℝ)⁻¹) * ((∑ p ∈ S, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) =
        (∑ p ∈ S, (p : ℝ)⁻¹) ^ (k + 1) := by
      rw [pow_succ']
      field_simp
    linarith

lemma sum_primeSet_inv_le {w z : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z) (hB : 20 ≤ Real.log z / Real.log w)
    (hlw_cm : 4 * CM + 2 ≤ Real.log w) :
    ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ 2 * Real.log (Real.log z / Real.log w) := by
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hBpos : 0 < Real.log z / Real.log w := by linarith
  have hle_wz : w ≤ z := by
    have h1 : Real.log w < Real.log z := by
      have := (le_div_iff₀ hlw).mp hB; linarith
    by_contra hlt
    push Not at hlt
    have : Real.log z ≤ Real.log w := Real.log_le_log (by linarith) hlt.le
    linarith
  let A : ℕ := ⌊w⌋₊
  let B_nat : ℕ := ⌊z⌋₊
  have hA4 : 4 ≤ A := Nat.le_floor hw
  have hAB : A ≤ B_nat := Nat.floor_mono hle_wz
  have hsub : primeSet w z ⊆ (Finset.Ioc A B_nat).filter Nat.Prime := by
    intro p hp
    obtain ⟨hIcc, hpp⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hIcc
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hhi⟩, hpp⟩
  have h1 : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ ∑ p ∈ (Finset.Ioc A B_nat).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hsub (fun _ _ _ => by positivity)
  have hm := sum_inv_p_Ioc_le (by omega : 2 ≤ A) hAB
  have hlogA_ge : Real.log w - 2 / w ≤ Real.log (A : ℝ) := by
    have h := log_floor_rpow_ge hw (le_refl (1 : ℝ))
    simpa [Real.rpow_one] using h
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have hlw1 : 1 ≤ Real.log w := by
      have : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have : 2 / w ≤ 1 / 2 := by rw [div_le_div_iff₀ hw0 (by norm_num)]; linarith
    linarith
  have hlogB_le : Real.log (B_nat : ℝ) ≤ Real.log z := by
    have hBpos' : (0 : ℝ) < B_nat := by exact_mod_cast (show 0 < B_nat by omega)
    exact Real.log_le_log hBpos' (Nat.floor_le (by linarith))
  have hlogB_pos : 0 < Real.log (B_nat : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B_nat by omega))
  have hrat : Real.log (Real.log (B_nat : ℝ) / Real.log (A : ℝ)) ≤
      Real.log (Real.log z / Real.log w) + Real.log 2 := by
    rw [← Real.log_mul hBpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    apply Real.log_le_log (div_pos hlogB_pos hlogA_pos)
    calc Real.log (B_nat : ℝ) / Real.log (A : ℝ)
        ≤ Real.log z / Real.log (A : ℝ) := div_le_div_of_nonneg_right hlogB_le hlogA_pos.le
      _ ≤ Real.log z / (Real.log w / 2) := div_le_div_of_nonneg_left (by nlinarith) (by positivity) hlogA_half
      _ = Real.log z / Real.log w * 2 := by ring
  have herr : 2 * CM / Real.log (A : ℝ) ≤ 1 := by
    have hcm0 : 0 ≤ CM := CM_pos.le
    calc 2 * CM / Real.log (A : ℝ)
        ≤ 2 * CM / (Real.log w / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
      _ = 4 * CM / Real.log w := by ring
      _ ≤ 1 := (div_le_one hlw).mpr (by linarith)
  have hlog20 : 2 ≤ Real.log (Real.log z / Real.log w) := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB)
    rwa [Real.log_exp] at this
  have hlog2_lt : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := Real.log_lt_log (by norm_num) this
    rwa [Real.log_exp] at this
  linarith

lemma sum_large_card_le {w z : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z) (hB : 20 ≤ Real.log z / Real.log w)
    (hlw_cm : 4 * CM + 2 ≤ Real.log w) :
    let B := Real.log z / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    ∑ d ∈ (primeSet w z).powerset.filter (fun d => 2 * M ≤ d.card), (prodR d)⁻¹ ≤ 2 / B ^ 3 := by
  intro B M
  let K := 2 * M
  have hBpos : 0 < B := by linarith
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB)
    rwa [Real.log_exp] at this
  have hS : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ 2 * Real.log B := sum_primeSet_inv_le hw hz hB hlw_cm
  have hS_nn : 0 ≤ ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hK_ge : 20 * Real.log B ≤ (K : ℝ) := by
    have hM : 10 * Real.log B ≤ (M : ℝ) := Nat.le_ceil _
    dsimp [K]; push_cast; linarith
  let N := (primeSet w z).card
  have hpart : (primeSet w z).powerset.filter (fun d => K ≤ d.card) =
      (Finset.Icc K N).biUnion (fun k => (primeSet w z).powersetCard k) := by
    ext d
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hd, hK⟩
      exact ⟨d.card, ⟨hK, Finset.card_le_card hd⟩, hd, rfl⟩
    · rintro ⟨k, ⟨hK, _⟩, hd, rfl⟩
      exact ⟨hd, hK⟩
  have hpw : (Finset.Icc K N : Set ℕ).PairwiseDisjoint (fun k => (primeSet w z).powersetCard k) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro d hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  rw [hpart, Finset.sum_biUnion hpw]
  have hterm : ∀ k ∈ Finset.Icc K N,
      ∑ d ∈ (primeSet w z).powersetCard k, (prodR d)⁻¹ ≤ (1 / 3 : ℝ) ^ k := by
    intro k hk
    have hkK : K ≤ k := (mem_Icc.mp hk).1
    have hk_ge : 20 * Real.log B ≤ (k : ℝ) := hK_ge.trans (by exact_mod_cast hkK)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h1 := sum_powersetCard_inv_prod_le (primeSet w z) k
    have hpow_le : (∑ p ∈ primeSet w z, (p : ℝ)⁻¹) ^ k ≤ (2 * Real.log B) ^ k :=
      pow_le_pow_left₀ hS_nn hS k
    have hfac_ge : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      have hlog := log_factorial_ge k
      have hpos_f : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h2 := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hpos_f] at h2
      have h3 : Real.exp ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) = ((k : ℝ) / Real.exp 1) ^ k := by
        rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hk_pos]
      rw [← h3]; exact h2
    have hdiv : (2 * Real.log B) ^ k / (k.factorial : ℝ) ≤ (1 / 3 : ℝ) ^ k := by
      calc (2 * Real.log B) ^ k / (k.factorial : ℝ)
          ≤ (2 * Real.log B) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
        _ = (2 * Real.log B * Real.exp 1 / (k : ℝ)) ^ k := by
            rw [← div_pow]; congr 1; field_simp
        _ ≤ (1 / 3 : ℝ) ^ k := by
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_div_iff₀ hk_pos (by norm_num)]
            have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
            nlinarith
    exact h1.trans ((div_le_div_of_nonneg_right hpow_le (by positivity)).trans hdiv)
  calc ∑ k ∈ Finset.Icc K N, ∑ d ∈ (primeSet w z).powersetCard k, (prodR d)⁻¹
      ≤ ∑ k ∈ Finset.Icc K N, (1 / 3 : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ K := by
        by_cases hKN : K ≤ N
        · have hgeom : ∑ k ∈ Finset.Icc K N, (1 / 3 : ℝ) ^ k =
              (1 / 3 : ℝ) ^ K * ∑ j ∈ Finset.range (N - K + 1), (1 / 3 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - K) ?_ ?_ ?_ ?_
            · intro k hk; rw [mem_range]; have := mem_Icc.mp hk; omega
            · intro k₁ h₁ k₂ h₂ heq
              have := (mem_Icc.mp h₁).1; have := (mem_Icc.mp h₂).1; omega
            · intro j hj
              refine ⟨K + j, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩
            · intro k hk
              have hkK : K ≤ k := (mem_Icc.mp hk).1
              rw [← pow_add, Nat.add_sub_cancel' hkK]
          rw [hgeom, geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (N - K + 1) := by positivity
          have h1 : ((1 / 3 : ℝ) ^ (N - K + 1) - 1) / ((1 / 3 : ℝ) - 1) ≤ 3 / 2 := by
            have heq : ((1 / 3 : ℝ) ^ (N - K + 1) - 1) / ((1 / 3 : ℝ) - 1) =
                3 / 2 * (1 - (1 / 3 : ℝ) ^ (N - K + 1)) := by ring
            rw [heq]; linarith
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) K]
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          positivity
    _ ≤ 2 / B ^ 3 := by
        have h3_ge : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have hpow3 : Real.exp (K : ℝ) ≤ (3 : ℝ) ^ K := by
          have : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
          rw [this]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le h3_ge K
        have hinv3 : (1 / 3 : ℝ) ^ K ≤ Real.exp (-(K : ℝ)) := by
          rw [one_div, inv_pow, Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _) hpow3
        have hB3 : B ^ 3 ≤ Real.exp (K : ℝ) := by
          have h1 : B ^ 3 = Real.exp (3 * Real.log B) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hBpos]; norm_cast
          rw [h1]
          exact Real.exp_le_exp.mpr (by linarith)
        have h1 : (1 / 3 : ℝ) ^ K ≤ 1 / B ^ 3 := by
          refine hinv3.trans ?_
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) hB3
        have h2 : (0 : ℝ) ≤ 1 / B ^ 3 := by positivity
        linarith [show (2 : ℝ) / B ^ 3 = 2 * (1 / B ^ 3) by ring]

noncomputable def evenMass (w z G : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * m ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹

noncomputable def oddMass (w z G : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹

noncomputable def evenMassTwo (w z G : ℝ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    d.card = 2 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹

lemma evenMass_zero_of_out {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p) :
    evenMass w z G m a Δ p = 0 := by
  unfold evenMass
  have hEmpty : (admTree w z G).filter (fun d =>
      Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * m ∧
      (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hcond
    rcases hcond with ⟨heven, hcard2, _, ⟨hne, hmin⟩, hga, hgb⟩
    obtain ⟨hpow, hadm⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp hpow
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    rcases h with h1 | h2
    · have hex : ∃ q ∈ d, p < q := by
        have hne' : (d.erase p).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hpd]; omega
        obtain ⟨q, hq⟩ := hne'
        have hqd : q ∈ d := Finset.mem_of_mem_erase hq
        have hne_qp : q ≠ p := Finset.ne_of_mem_erase hq
        have hle : p ≤ q := hmin ▸ Finset.min'_le d q hqd
        exact ⟨q, hqd, lt_of_le_of_ne hle hne_qp.symm⟩
      obtain ⟨q, hqd, hpq⟩ := hex
      have hlw : 0 < Real.log w := Real.log_pos hw
      have hppos : (0 : ℝ) < p := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
      have hep_lt : pExp w p < pExp w q := by
        unfold pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq)) hlw
      have hsub2 : ({p, q} : Finset ℕ) ⊆ d := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hsum_ge : pExp w p + pExp w q ≤ ∑ x ∈ d, pExp w x := by
        have hnn : ∀ x ∈ d, 0 ≤ pExp w x := fun x hx => by
          have := (mem_primeSet_spec hw (hsub hx)).2.2.2.1; linarith
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := pExp w) hsub2 (fun x hx _ => hnn x hx)
        rwa [Finset.sum_pair (by omega : p ≠ q)] at this
      unfold gapOf at hga
      linarith
    · have hfilt : d.filter (p ≤ ·) = d := by
        ext x; simp only [mem_filter, and_iff_left_iff_imp]
        intro hx; exact hmin ▸ Finset.min'_le d x hx
      have h3 := hadm p hpd
      rw [hfilt] at h3
      have h4 : 2 * pExp w p ≤ gapOf w G d := (le_max_left _ _).trans (h3 heven)
      linarith
  rw [hEmpty, Finset.sum_empty, mul_zero]

lemma oddMass_zero_of_out {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 3 * pExp w p ≤ a ∨ a + Δ ≤ pExp w p) :
    oddMass w z G m a Δ p = 0 := by
  unfold oddMass
  have hEmpty : (admTree w z G).filter (fun d =>
      ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
      (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hcond
    rcases hcond with ⟨hodd, hcard3, _, ⟨hne, hmin⟩, hga, hgb⟩
    obtain ⟨hpow, hadm⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp hpow
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hlw : 0 < Real.log w := Real.log_pos hw
    have hppos : (0 : ℝ) < p := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
    rcases h with h1 | h2
    · have hsum_gt : 3 * pExp w p < ∑ x ∈ d, pExp w x := by
        have hcard_er : 2 ≤ (d.erase p).card := by
          rw [Finset.card_erase_of_mem hpd]; omega
        have hne1 : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
        let q₁ := (d.erase p).min' hne1
        have hq₁_er : q₁ ∈ d.erase p := Finset.min'_mem _ hne1
        have hq₁ : q₁ ∈ d := Finset.mem_of_mem_erase hq₁_er
        have hne2 : ((d.erase p).erase q₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hq₁_er]; omega
        obtain ⟨q₂, hq₂_er2⟩ := hne2
        have hq₂_er : q₂ ∈ d.erase p := Finset.mem_of_mem_erase hq₂_er2
        have hq₂ : q₂ ∈ d := Finset.mem_of_mem_erase hq₂_er
        have hpq₁ : p < q₁ := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q₁ hq₁)
          (Ne.symm (Finset.ne_of_mem_erase hq₁_er))
        have hpq₂ : p < q₂ := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q₂ hq₂)
          (Ne.symm (Finset.ne_of_mem_erase hq₂_er))
        have hq₁q₂ : q₁ ≠ q₂ := Ne.symm (Finset.ne_of_mem_erase hq₂_er2)
        have he1 : pExp w p < pExp w q₁ := by
          unfold pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq₁)) hlw
        have he2 : pExp w p < pExp w q₂ := by
          unfold pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq₂)) hlw
        have hsub3 : ({p, q₁, q₂} : Finset ℕ) ⊆ d := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hsum3 : ∑ x ∈ ({p, q₁, q₂} : Finset ℕ), pExp w x = pExp w p + pExp w q₁ + pExp w q₂ := by
          rw [Finset.sum_insert (by simp; omega), Finset.sum_pair hq₁q₂]; ring
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := pExp w) hsub3 (fun x hx _ => by
          have := (mem_primeSet_spec hw (hsub hx)).2.2.2.1; linarith)
        linarith
      unfold gapOf at hga
      linarith
    · let d' := d.erase p
      have hd'ne : d'.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hpd]; omega
      let q := d'.min' hd'ne
      have hqd' : q ∈ d' := Finset.min'_mem d' hd'ne
      have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
      have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
        (Ne.symm (Finset.ne_of_mem_erase hqd'))
      have hfilt : d.filter (q ≤ ·) = d' := by
        ext x; simp only [d', mem_filter, mem_erase]
        constructor
        · rintro ⟨hx, hqx⟩; exact ⟨by omega, hx⟩
        · rintro ⟨hxp, hx⟩; exact ⟨hx, Finset.min'_le d' x (mem_erase.mpr ⟨hxp, hx⟩)⟩
      have heven' : Even d'.card := by
        have hc : d'.card + 1 = d.card := Finset.card_erase_add_one hpd
        rw [Nat.even_iff] at hodd ⊢; omega
      have h3 := hadm q hqd
      rw [hfilt] at h3
      have h4 : 2 * pExp w q ≤ gapOf w G d' := (le_max_left _ _).trans (h3 heven')
      have he_lt : pExp w p < pExp w q := by
        unfold pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq)) hlw
      rw [gapOf_erase hpd] at hgb
      linarith
  rw [hEmpty, Finset.sum_empty, mul_zero]

lemma oddMass_le_sum_evenMass {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) :
    oddMass w z G m a Δ p ≤
      ∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * evenMass w z G m (a + pExp w p) Δ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
  let S_odd := (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_even : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    Even d'.card ∧ 2 ≤ d'.card ∧ d'.card ≤ 2 * m ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ)
  unfold oddMass evenMass
  have hpw : (((primeSet w z).filter (p < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint S_even := by
    intro q₁ _ q₂ _ hne_q
    rw [Function.onFun, Finset.disjoint_left]
    intro d' h1 h2
    obtain ⟨_, _, _, _, ⟨hne₁, hm₁⟩, _, _⟩ := mem_filter.mp h1
    obtain ⟨_, _, _, _, ⟨hne₂, hm₂⟩, _, _⟩ := mem_filter.mp h2
    exact hne_q (hm₁.symm.trans hm₂)
  have hrhs : ∑ q ∈ (primeSet w z).filter (p < ·),
      (q : ℝ)⁻¹ * ((q : ℝ) * ∑ d' ∈ S_even q, (prodR d')⁻¹) =
      ∑ d' ∈ ((primeSet w z).filter (p < ·)).biUnion S_even, (prodR d')⁻¹ := by
    rw [Finset.sum_biUnion hpw]
    apply Finset.sum_congr rfl
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [hrhs, Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_odd, d.erase p ∈ ((primeSet w z).filter (p < ·)).biUnion S_even ∧
      (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
    intro d hd
    obtain ⟨hdT, hodd, hcard3, hcardhi, ⟨hne, hmin⟩, hga, hgb⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase p ∈ admTree w z G := by
      rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'card : (d.erase p).card + 1 = d.card := Finset.card_erase_add_one hpd
    have hd'ne : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
    let q := (d.erase p).min' hd'ne
    have hqd' : q ∈ d.erase p := Finset.min'_mem (d.erase p) hd'ne
    have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
    have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
      (Ne.symm (Finset.ne_of_mem_erase hqd'))
    refine ⟨mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq⟩,
      mem_filter.mpr ⟨hd'T, ?_, by omega, by omega, ⟨hd'ne, rfl⟩, ?_, ?_⟩⟩, ?_⟩
    · rw [Nat.even_iff] at hodd ⊢; omega
    · rw [gapOf_erase hpd] at hga; linarith
    · rw [gapOf_erase hpd] at hgb; linarith
    · unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hpd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hsum_eq' : ∑ d ∈ S_odd, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_odd, (prodR (d.erase p))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_odd, (prodR (d.erase p))⁻¹ =
      ∑ d' ∈ S_odd.image (fun d => d.erase p), (prodR d')⁻¹ := by
    symm
    refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hmin₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hmin₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hp₁ : p ∈ d₁ := hmin₁ ▸ Finset.min'_mem d₁ hne₁
    have hp₂ : p ∈ d₂ := hmin₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
  have himg_sub : S_odd.image (fun d => d.erase p) ⊆ ((primeSet w z).filter (p < ·)).biUnion S_even := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'
    exact (hinj_map d hd).1
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹)
    himg_sub (fun d' _ _ => by unfold prodR; positivity)

lemma evenMass_succ_le {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) :
    evenMass w z G (m + 1) a Δ p ≤
      evenMassTwo w z G a Δ p +
      ∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * oddMass w z G m (a + pExp w p) Δ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
  let S_all := (admTree w z G).filter (fun d =>
    Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * (m + 1) ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_two := (admTree w z G).filter (fun d =>
    d.card = 2 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_ge4 := (admTree w z G).filter (fun d =>
    Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * (m + 1) ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  have hsplit : S_all = S_two ∪ S_ge4 := by
    ext d
    simp only [S_all, S_two, S_ge4, mem_union, mem_filter]
    constructor
    · rintro ⟨hd, hev, h2, hhi, hmin, hga, hgb⟩
      rcases eq_or_lt_of_le h2 with hc2 | hcgt
      · exact Or.inl ⟨hd, hc2.symm, hmin, hga, hgb⟩
      · have h4 : 4 ≤ d.card := by rw [Nat.even_iff] at hev; omega
        exact Or.inr ⟨hd, hev, h4, hhi, hmin, hga, hgb⟩
    · rintro (⟨hd, hc2, hmin, hga, hgb⟩ | ⟨hd, hev, h4, hhi, hmin, hga, hgb⟩)
      · exact ⟨hd, by rw [hc2]; exact even_two, by omega, by omega, hmin, hga, hgb⟩
      · exact ⟨hd, hev, by omega, hhi, hmin, hga, hgb⟩
  have hdisj : Disjoint S_two S_ge4 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have := (mem_filter.mp h1).2.1
    have := (mem_filter.mp h2).2.2.1
    omega
  unfold evenMass evenMassTwo oddMass
  change (p : ℝ) * ∑ d ∈ S_all, (prodR d)⁻¹ ≤
    (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ + _
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  refine add_le_add le_rfl ?_
  let S_odd : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    ¬ Even d'.card ∧ 3 ≤ d'.card ∧ d'.card ≤ 2 * m + 1 ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ)
  have hpw : (((primeSet w z).filter (p < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint S_odd := by
    intro q₁ _ q₂ _ hne_q
    rw [Function.onFun, Finset.disjoint_left]
    intro d' h1 h2
    obtain ⟨_, _, _, _, ⟨hne₁, hm₁⟩, _, _⟩ := mem_filter.mp h1
    obtain ⟨_, _, _, _, ⟨hne₂, hm₂⟩, _, _⟩ := mem_filter.mp h2
    exact hne_q (hm₁.symm.trans hm₂)
  have hrhs : ∑ q ∈ (primeSet w z).filter (p < ·),
      (q : ℝ)⁻¹ * ((q : ℝ) * ∑ d' ∈ S_odd q, (prodR d')⁻¹) =
      ∑ d' ∈ ((primeSet w z).filter (p < ·)).biUnion S_odd, (prodR d')⁻¹ := by
    rw [Finset.sum_biUnion hpw]
    apply Finset.sum_congr rfl
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [hrhs, Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_ge4, d.erase p ∈ ((primeSet w z).filter (p < ·)).biUnion S_odd ∧
      (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
    intro d hd
    obtain ⟨hdT, heven, hcard4, hcardhi, ⟨hne, hmin⟩, hga, hgb⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase p ∈ admTree w z G := by
      rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'card : (d.erase p).card + 1 = d.card := Finset.card_erase_add_one hpd
    have hd'ne : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
    let q := (d.erase p).min' hd'ne
    have hqd' : q ∈ d.erase p := Finset.min'_mem (d.erase p) hd'ne
    have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
    have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
      (Ne.symm (Finset.ne_of_mem_erase hqd'))
    refine ⟨mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq⟩,
      mem_filter.mpr ⟨hd'T, ?_, by omega, by omega, ⟨hd'ne, rfl⟩, ?_, ?_⟩⟩, ?_⟩
    · rw [Nat.even_iff] at heven ⊢; omega
    · rw [gapOf_erase hpd] at hga; linarith
    · rw [gapOf_erase hpd] at hgb; linarith
    · unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hpd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hsum_eq' : ∑ d ∈ S_ge4, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_ge4, (prodR (d.erase p))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_ge4, (prodR (d.erase p))⁻¹ =
      ∑ d' ∈ S_ge4.image (fun d => d.erase p), (prodR d')⁻¹ := by
    symm
    refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hmin₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hmin₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hp₁ : p ∈ d₁ := hmin₁ ▸ Finset.min'_mem d₁ hne₁
    have hp₂ : p ∈ d₂ := hmin₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
  have himg_sub : S_ge4.image (fun d => d.erase p) ⊆ ((primeSet w z).filter (p < ·)).biUnion S_odd := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'
    exact (hinj_map d hd).1
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹)
    himg_sub (fun d' _ _ => by unfold prodR; positivity)

lemma evenMassTwo_eq_zero_of_lt {w z G : ℝ} (hw : 1 < w) (a Δ : ℝ) {p : ℕ}
    (h : a + Δ + pExp w p < G - Real.log z / Real.log w) :
    evenMassTwo w z G a Δ p = 0 := by
  unfold evenMassTwo
  have hEmpty : (admTree w z G).filter (fun d =>
      d.card = 2 ∧ (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hcond
    rcases hcond with ⟨hcard2, ⟨hne, hmin⟩, _, hgb⟩
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hd).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hcard_er : (d.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpd, hcard2]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hq_er : q ∈ d.erase p := by rw [hq_eq]; exact mem_singleton_self q
    have hqd : q ∈ d := Finset.mem_of_mem_erase hq_er
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq_er
    have hdeq : d = {p, q} := by rw [← Finset.insert_erase hpd, hq_eq]
    have hgap : gapOf w G d = G - (pExp w p + pExp w q) := by
      unfold gapOf; rw [hdeq, Finset.sum_pair hqp.symm]
    have heq_le : pExp w q ≤ Real.log z / Real.log w := (mem_primeSet_spec hw (hsub hqd)).2.2.2.2
    linarith
  rw [hEmpty, Finset.sum_empty, mul_zero]

lemma evenMassTwo_le {w z : ℝ} (G : ℝ) (hw : 4 ≤ w) (a : ℝ) {p : ℕ} (hp : p ∈ primeSet w z) :
    let Δ := 1 / Real.log w
    evenMassTwo w z G a Δ p ≤
      (4 * CM + 4) * Δ / max (pExp w p) (G - a - Δ - pExp w p) := by
  intro Δ
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hp_spec := mem_primeSet_spec hw1 hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
  have hy1 : 1 < pExp w p := hp_spec.2.2.2.1
  let y := pExp w p
  let u₁ := max y (G - a - Δ - y)
  let u₂ := G - a - y
  have hu₁_ge1 : 1 ≤ u₁ := le_trans hy1.le (le_max_left _ _)
  have hu₁_pos : 0 < u₁ := by linarith
  let S_two := (admTree w z G).filter (fun d =>
    d.card = 2 ∧ (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let Q_all := (primeSet w z).filter (fun q => u₁ ≤ pExp w q ∧ pExp w q ≤ u₂)
  let Q_gt := Q_all.filter (fun q => u₁ < pExp w q)
  let Q_eq := Q_all.filter (fun q => pExp w q = u₁)
  by_cases h12 : u₁ ≤ u₂
  · have hsum_le : evenMassTwo w z G a Δ p ≤ ∑ q ∈ Q_all, (q : ℝ)⁻¹ := by
      unfold evenMassTwo
      change (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ ≤ ∑ q ∈ Q_all, (q : ℝ)⁻¹
      rw [Finset.mul_sum]
      have hmap : ∀ d ∈ S_two, ∃ q ∈ Q_all, d = {p, q} ∧ p < q ∧ (p : ℝ) * (prodR d)⁻¹ = (q : ℝ)⁻¹ := by
        intro d hd
        obtain ⟨hdT, hcard2, ⟨hne, hmin⟩, hga, hgb⟩ := mem_filter.mp hd
        have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
        have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
        have hcard_er : (d.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpd, hcard2]
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_er
        have hq_er : q ∈ d.erase p := by rw [hq_eq]; exact mem_singleton_self q
        have hqd : q ∈ d := Finset.mem_of_mem_erase hq_er
        have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
          (Ne.symm (Finset.ne_of_mem_erase hq_er))
        have hdeq : d = {p, q} := by rw [← Finset.insert_erase hpd, hq_eq]
        have hgap : gapOf w G d = G - (y + pExp w q) := by
          unfold gapOf; rw [hdeq, Finset.sum_pair (by omega : p ≠ q)]
        have hy_lt_q : y < pExp w q := by
          unfold y pExp
          exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
        have hu1_le : u₁ ≤ pExp w q := max_le hy_lt_q.le (by linarith)
        have hle_u2 : pExp w q ≤ u₂ := by linarith
        refine ⟨q, mem_filter.mpr ⟨hsub hqd, hu1_le, hle_u2⟩, hdeq, hpq, ?_⟩
        unfold prodR
        rw [hdeq, Finset.prod_pair (by omega : p ≠ q), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hp_pos.ne', one_mul]
      let f_q : Finset ℕ → ℕ := fun d => if h : (d.erase p).Nonempty then (d.erase p).min' h else 0
      have himg_sub : S_two.image f_q ⊆ Q_all := by
        intro q hq
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
        obtain ⟨q', hq'Q, hdeq, hpq', _⟩ := hmap d hd
        have her : d.erase p = {q'} := by rw [hdeq, Finset.erase_insert (by simp; omega)]
        have hf : f_q d = q' := by dsimp [f_q]; rw [her]; simp
        rwa [hf]
      have hcongr : ∑ d ∈ S_two, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_two, (f_q d : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨q', _, hdeq, hpq', hval⟩ := hmap d hd
        have her : d.erase p = {q'} := by rw [hdeq, Finset.erase_insert (by simp; omega)]
        have hf : f_q d = q' := by dsimp [f_q]; rw [her]; simp
        rw [hf, hval]
      rw [hcongr]
      have hbij : ∑ d ∈ S_two, (f_q d : ℝ)⁻¹ = ∑ q ∈ S_two.image f_q, (q : ℝ)⁻¹ := by
        symm
        refine Finset.sum_image ?_
        intro d₁ h₁ d₂ h₂ heq
        obtain ⟨q₁, _, hd₁, hpq₁, _⟩ := hmap d₁ h₁
        obtain ⟨q₂, _, hd₂, hpq₂, _⟩ := hmap d₂ h₂
        have hf1 : f_q d₁ = q₁ := by dsimp [f_q]; rw [hd₁, Finset.erase_insert (by simp; omega)]; simp
        have hf2 : f_q d₂ = q₂ := by dsimp [f_q]; rw [hd₂, Finset.erase_insert (by simp; omega)]; simp
        rw [hf1, hf2] at heq
        rw [hd₁, hd₂, heq]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹)
        himg_sub (fun _ _ _ => by positivity)
    -- Split `Q_all` into `Q_gt` and `Q_eq`
    have hQ_sub : Q_all ⊆ Q_gt ∪ Q_eq := by
      intro q hq
      have hlo := (mem_filter.mp hq).2.1
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, heq.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, hlt⟩)
    have hQ_split : ∑ q ∈ Q_all, (q : ℝ)⁻¹ ≤ (∑ q ∈ Q_gt, (q : ℝ)⁻¹) + ∑ q ∈ Q_eq, (q : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hQ_sub
        (fun _ _ _ => by positivity)).trans (sum_union_le_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) (fun _ => by positivity))
    -- `Q_eq` has at most 1 element, whose reciprocal is ≤ Δ / u₁
    have hQ_eq_le : ∑ q ∈ Q_eq, (q : ℝ)⁻¹ ≤ Δ / u₁ := by
      have hcard_le1 : Q_eq.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro q₁ h₁ q₂ h₂
        have he1 := (mem_filter.mp h₁).2
        have he2 := (mem_filter.mp h₂).2
        have hp1 : (0 : ℝ) < (q₁ : ℝ) := by
          exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp (mem_filter.mp h₁).1).1).1.pos
        have hp2 : (0 : ℝ) < (q₂ : ℝ) := by
          exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp (mem_filter.mp h₂).1).1).1.pos
        have hlog_eq : Real.log (q₁ : ℝ) = Real.log (q₂ : ℝ) := by
          unfold pExp at he1 he2
          have := he1.trans he2.symm
          exact (div_left_inj' hlw.ne').mp this
        exact_mod_cast (Real.log_injOn_pos hp1 hp2 hlog_eq)
      rcases Q_eq.eq_empty_or_nonempty with hEmp | ⟨q, hq⟩
      · rw [hEmp, Finset.sum_empty]; positivity
      · have hsing : Q_eq = {q} := Finset.card_le_one.mp hcard_le1 |> fun h =>
          Finset.ext fun x => ⟨fun hx => mem_singleton.mpr (h x hx q hq), fun hx => (mem_singleton.mp hx) ▸ hq⟩
        rw [hsing, Finset.sum_singleton]
        have heq : pExp w q = u₁ := (mem_filter.mp hq).2
        have hqpos : (0 : ℝ) < (q : ℝ) := by
          exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp (mem_filter.mp hq).1).1).1.pos
        have hq_ge : Real.log w * u₁ ≤ (q : ℝ) := by
          have h1 : Real.log (q : ℝ) = u₁ * Real.log w := by
            unfold pExp at heq; exact (div_eq_iff hlw.ne').mp heq
          have h2 := Real.add_one_le_exp (Real.log (q : ℝ))
          rw [Real.exp_log hqpos, h1] at h2
          linarith
        dsimp [Δ]
        rw [div_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le (mul_pos hlw hu₁_pos) hq_ge
    -- `Q_gt` bounded by `sum_inv_p_e_le`
    have hm := sum_inv_p_e_le hw hu₁_ge1 h12 Q_gt (fun q hq => by
      obtain ⟨hq_all, hgt⟩ := mem_filter.mp hq
      obtain ⟨hqP, _, hhi⟩ := mem_filter.mp hq_all
      exact ⟨(mem_primeSet_spec hw1 hqP).1, hgt, hhi⟩)
    have hdiff : u₂ - u₁ ≤ Δ := by
      have : G - a - Δ - y ≤ u₁ := le_max_right _ _
      dsimp [u₂]; linarith
    have h1 : (u₂ - u₁) / u₁ ≤ Δ / u₁ := div_le_div_of_nonneg_right hdiff hu₁_pos.le
    have h2 : (4 * CM + 2) / (u₁ * Real.log w) = (4 * CM + 2) * Δ / u₁ := by
      dsimp [Δ]; field_simp
    have h3 : Δ / u₁ + (4 * CM + 2) * Δ / u₁ + Δ / u₁ = (4 * CM + 4) * Δ / u₁ := by ring
    linarith
  · have hEmpty : S_two = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hcond
      rcases hcond with ⟨hcard2, ⟨hne, hmin⟩, hga, hgb⟩
      have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hd).1
      have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
      have hcard_er : (d.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpd, hcard2]
      obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hq_er : q ∈ d.erase p := by rw [hq_eq]; exact mem_singleton_self q
      have hqd : q ∈ d := Finset.mem_of_mem_erase hq_er
      have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
        (Ne.symm (Finset.ne_of_mem_erase hq_er))
      have hdeq : d = {p, q} := by rw [← Finset.insert_erase hpd, hq_eq]
      have hgap : gapOf w G d = G - (y + pExp w q) := by
        unfold gapOf; rw [hdeq, Finset.sum_pair (by omega : p ≠ q)]
      have hy_lt_q : y < pExp w q := by
        unfold y pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
      have hu1_le : u₁ ≤ pExp w q := max_le hy_lt_q.le (by linarith)
      linarith
    unfold evenMassTwo
    change (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ ≤ _
    rw [hEmpty, Finset.sum_empty, mul_zero]
    have hcm0 : 0 ≤ CM := CM_pos.le
    positivity

noncomputable def cA : ℝ := 8 * CM + 4
noncomputable def cDelta : ℝ := 1 + 9 * cA
noncomputable def cStep : ℝ := 4 * cA + (2 * CM + 1) + 8 * cDelta
noncomputable def cInit : ℝ := 8 * (4 * CM + 4)

lemma cInit_pos : 0 < cInit := by unfold cInit; linarith [CM_pos]
lemma cStep_pos : 0 < cStep := by unfold cStep cDelta cA; linarith [CM_pos]

set_option maxHeartbeats 600000 in

private lemma oddMass_step_of_even {w z G Ck : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hCk_pos : 0 < Ck) (k : ℕ)
    (hEven : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
        evenMass w z G k a Δ p ≤
          Ck / B ^ 2 *
            (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
      oddMass w z G k a' Δ q ≤
        Ck / B ^ 2 *
          (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
            max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
              (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)
          else 0) := by
  intro B Δ a' ha' q hq
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  let x := pExp w q
  have hx1 : 1 < x := (mem_primeSet_spec hw1 hq).2.2.2.1
  by_cases hact : x < a' + Δ ∧ a' < G - 3 * x
  · rw [if_pos hact]
    have hstep := oddMass_le_sum_evenMass (G := G) hw1 k a' Δ hq
    let U := (a' + x + Δ) / 2
    have hxU : x < U := by dsimp [U]; linarith
    let S_r := (primeSet w z).filter (fun r => q < r ∧ 2 * pExp w r ≤ a' + x + Δ)
    have hsum_le : ∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r ≤
        Ck / B ^ 2 * cubicQ (a' + x) Δ *
          ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
      rw [Finset.mul_sum]
      have h1 : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r ≤
          ∑ r ∈ (primeSet w z).filter (q < ·),
            (if 2 * pExp w r ≤ a' + x + Δ then
              Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
            else 0) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrP : r ∈ primeSet w z := (mem_filter.mp hr).1
        have hih := hEven (a' + x) (by linarith) r hrP
        have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
        refine hmul.trans ?_
        split_ifs with h1' h2' h2'
        · apply le_of_eq; ring
        · exfalso; exact h2' h1'.1
        · have ha'x : 0 ≤ a' + x := by linarith
          have hr_pos : 0 < pExp w r := by linarith [(mem_primeSet_spec hw1 hrP).2.2.2.1]
          have hq_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg ha'x hΔ_pos.le
          simp only [mul_zero]; positivity
        · simp
      have h2 : ∑ r ∈ (primeSet w z).filter (q < ·),
          (if 2 * pExp w r ≤ a' + x + Δ then
            Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
          else 0) =
          ∑ r ∈ S_r, Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r)) := by
        rw [← Finset.sum_filter]; congr 1; ext r; simp only [S_r, mem_filter]; tauto
      exact h1.trans_eq h2
    have hS_r_spec : ∀ r ∈ S_r, r.Prime ∧ x < Real.log (r : ℝ) / Real.log w ∧
        Real.log (r : ℝ) / Real.log w ≤ U := by
      intro r hr
      obtain ⟨hrP, hqr, hle⟩ := mem_filter.mp hr
      have hr_spec := mem_primeSet_spec hw1 hrP
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
      have hx_lt_r : x < Real.log (r : ℝ) / Real.log w := by
        unfold x pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
      exact ⟨hr_spec.1, hx_lt_r, by dsimp [U]; unfold pExp at hle; linarith⟩
    have hm := sum_inv_p_mul_e_le hw hx1.le hxU S_r hS_r_spec
    have hm' : ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
        (1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) := by
      have heq : 1 / U = 2 / (a' + x + Δ) := by
        dsimp [U]; have : a' + x + Δ ≠ 0 := by linarith
        field_simp
      unfold pExp cA; linarith
    have hq_ax_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hprod1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) ≤
        max 0 (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
      have hs_pos : 0 < a' + x + Δ := by linarith
      have hdiv_ge : Δ * (a' + x) ≤ cubicQ (a' + x) Δ / (a' + x + Δ) := by
        rw [le_div_iff₀ hs_pos, cubicQ_eq]
        have : Δ ^ 3 / 3 ≥ 0 := by positivity
        nlinarith
      have hstep1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) =
          cubicQ (a' + x) Δ / x - 2 * (cubicQ (a' + x) Δ / (a' + x + Δ)) := by ring
      have hstep2 : cubicQ (a' + x) Δ / x - 2 * (Δ * (a' + x)) =
          (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
        rw [cubicQ_eq, cubicQ_eq]
        have hx0 : x ≠ 0 := by linarith
        field_simp; ring
      have hmax := le_max_right (0 : ℝ) (cubicQ a' Δ / x - Δ * x)
      linarith
    have ha'74 : (7 : ℝ) / 4 ≤ a' := by linarith
    have hx_le : x ≤ a' + 1 / 4 := by linarith
    have hΔ2_le : Δ ^ 2 ≤ Δ * (cubicQ a' Δ / x) := by
      have hq_ge := cubicQ_ge_mul_sq (by linarith : 0 ≤ a') hΔ_pos.le
      have h1 : 1 ≤ a' ^ 2 / x := by rw [le_div_iff₀ (by linarith : 0 < x)]; nlinarith
      have h2 : Δ ≤ cubicQ a' Δ / x := by
        calc Δ = Δ * 1 := by ring
          _ ≤ Δ * (a' ^ 2 / x) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          _ = (Δ * a' ^ 2) / x := by ring
          _ ≤ cubicQ a' Δ / x := div_le_div_of_nonneg_right hq_ge (by linarith)
      nlinarith
    have hq9 : cubicQ (a' + x) Δ ≤ 9 * cubicQ a' Δ := by
      rw [cubicQ_eq, cubicQ_eq]
      have hax : a' + x ≤ 3 * a' := by linarith
      have h1 : (a' + x) ^ 2 + (a' + x) * Δ + Δ ^ 2 / 3 ≤
          9 * (a' ^ 2 + a' * Δ + Δ ^ 2 / 3) := by nlinarith
      nlinarith
    have herr_le : cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w)) ≤
        (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by
      have hcA_nn : 0 ≤ cA := by unfold cA; linarith [CM_pos]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have h1 : cA / (x ^ 2 * Real.log w) ≤ cA / (x * Real.log w) :=
        div_le_div_of_nonneg_left hcA_nn (by positivity) (by nlinarith)
      calc cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w))
          ≤ (9 * cubicQ a' Δ) * (cA / (x * Real.log w)) :=
            mul_le_mul hq9 h1 (by positivity)
              (mul_nonneg (by norm_num) (cubicQ_nonneg (by linarith) hΔ_pos.le))
        _ = (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by ring
    have hΔ_eq : Δ * (cubicQ a' Δ / x) = (1 / Real.log w) * (cubicQ a' Δ / x) := by dsimp [Δ]
    have hcDelta_eq : (1 / Real.log w) * (cubicQ a' Δ / x) + (9 * cA / Real.log w) * (cubicQ a' Δ / x) =
        (cDelta / Real.log w) * (cubicQ a' Δ / x) := by unfold cDelta; ring
    have hcomb : cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) ≤
        max 0 (cubicQ a' Δ / x - Δ * x) + (cDelta / Real.log w) * (cubicQ a' Δ / x) := by
      rw [mul_add]; linarith
    have hfinal := (hstep.trans hsum_le).trans
      (mul_le_mul_of_nonneg_left hm'
        (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hq_ax_nn))
    have hassoc : Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) =
        Ck / B ^ 2 * (cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w))) := by ring
    rw [hassoc] at hfinal
    exact hfinal.trans (mul_le_mul_of_nonneg_left hcomb (div_nonneg hCk_pos.le (sq_nonneg B)))
  · rw [if_neg hact, mul_zero]
    have hout : G - 3 * x ≤ a' ∨ a' + Δ ≤ x := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [oddMass_zero_of_out hw1 k a' Δ hq hout]

set_option maxHeartbeats 600000 in

private lemma evenMass_step_of_odd {w z G Ck : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w))
    (hCk_ge : cInit ≤ Ck) (k : ℕ)
    (hOdd : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
        oddMass w z G k a' Δ q ≤
          Ck / B ^ 2 *
            (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
              max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
                (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)
            else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      evenMass w z G (k + 1) a Δ p ≤
        Ck * (1 + cStep / Real.log w) / B ^ 2 *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ a ha p hp
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hCk_pos : 0 < Ck := cInit_pos.trans_le hCk_ge
  have hB_pow_eq_z : w ^ B = z := by
    rw [Real.rpow_def_of_pos hw0]
    have : Real.log w * B = Real.log z := by dsimp [B]; field_simp
    rw [this, Real.exp_log hz]
  let y := pExp w p
  have hy1 : 1 < y := (mem_primeSet_spec hw1 hp).2.2.2.1
  by_cases hact : 2 * y ≤ a + Δ ∧ a < G - 2 * y
  · rw [if_pos hact]
    have hdecomp := evenMass_succ_le (G := G) hw1 k a Δ hp
    have ha74 : (7 : ℝ) / 4 ≤ a := by linarith
    have hy_le_a : y ≤ a := by linarith
    have hQa_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    let V : ℝ := min (a + y + Δ) ((G - a - y) / 3)
    have hV_le_B : V ≤ B := by
      by_cases hcase : a + Δ + y < G - B
      · exact (min_le_left _ _).trans (by linarith)
      · push Not at hcase
        exact (min_le_right _ _).trans (by linarith)
    by_cases hyV : y < V
    · have hV_pos : 0 < V := by linarith
      let R0 : ℝ := Real.sqrt (cubicQ (a + y) Δ / Δ)
      have hQay_div : cubicQ (a + y) Δ / Δ = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
        rw [cubicQ_eq]; field_simp
      have hR0_sq : R0 ^ 2 = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
        dsimp [R0]; rw [Real.sq_sqrt (by rw [hQay_div]; positivity), hQay_div]
      have hR0_gt : a + y + Δ / 2 < R0 := by
        have h1 : (a + y + Δ / 2) ^ 2 < R0 ^ 2 := by
          rw [hR0_sq]; nlinarith [sq_pos_of_pos hΔ_pos]
        have h2 : 0 ≤ a + y + Δ / 2 := by linarith
        nlinarith [Real.sqrt_nonneg (cubicQ (a + y) Δ / Δ)]
      have hR0_pos : 0 < R0 := by linarith
      let W : ℝ := min V R0
      have hyW : y < W := lt_min hyV (by linarith)
      have hW_le_B : W ≤ B := (min_le_left _ _).trans hV_le_B
      have hW_pow_z : w ^ W ≤ z := by
        calc w ^ W ≤ w ^ B := Real.rpow_le_rpow_of_exponent_le hw1.le hW_le_B
          _ = z := hB_pow_eq_z
      let SV := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < V)
      let SW := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < W)
      have hOdd_sum : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
          Ck / B ^ 2 * (
            (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
             Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
            (cDelta / Real.log w) * cubicQ (a + y) Δ *
              (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))) := by
        have hq_step : ∀ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
            Ck / B ^ 2 * (
              (if y < pExp w q ∧ pExp w q < W then
                Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
              else 0) +
              (if y < pExp w q ∧ pExp w q < V then
                (cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
              else 0)) := by
          intro q hq
          have hqP : q ∈ primeSet w z := (mem_filter.mp hq).1
          have hpq : p < q := (mem_filter.mp hq).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
          have hy_lt_q : y < pExp w q := by
            unfold y pExp
            exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
          have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 hqP).2.2.2.1
          have ho := hOdd (a + y) (by linarith) q hqP
          have hmul := mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
          refine hmul.trans ?_
          have hiffV : (pExp w q < a + y + Δ ∧ a + y < G - 3 * pExp w q) ↔
              (y < pExp w q ∧ pExp w q < V) := by
            dsimp [V]; rw [lt_min_iff]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨hy_lt_q, h1, by linarith⟩
            · rintro ⟨_, h1, h2⟩; exact ⟨h1, by linarith⟩
          by_cases hV : y < pExp w q ∧ pExp w q < V
          · rw [if_pos (hiffV.mpr hV), if_pos hV]
            have hrearr : (q : ℝ)⁻¹ * (Ck / B ^ 2 * (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q))) =
                Ck / B ^ 2 * ((q : ℝ)⁻¹ * max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                  cDelta / Real.log w * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))) := by ring
            rw [hrearr]
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hCk_pos.le (sq_nonneg B))
            refine add_le_add ?_ le_rfl
            have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
            by_cases hW : y < pExp w q ∧ pExp w q < W
            · rw [if_pos hW]
              have hltR : pExp w q < R0 := hW.2.trans_le (min_le_right _ _)
              have hpos_diff : 0 ≤ cubicQ (a + y) Δ / pExp w q - Δ * pExp w q := by
                rw [hQay_eq, sub_nonneg, le_div_iff₀ (by linarith only [hq1])]
                have hsq : (pExp w q) ^ 2 ≤ R0 ^ 2 := by nlinarith only [hq1, hltR]
                have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
              rw [max_eq_right hpos_diff, hQay_eq]
              apply le_of_eq; ring
            · rw [if_neg hW]
              have hgeR : R0 ≤ pExp w q := by
                by_contra hlt; push Not at hlt
                exact hW ⟨hy_lt_q, lt_min hV.2 hlt⟩
              have hle0 : cubicQ (a + y) Δ / pExp w q - Δ * pExp w q ≤ 0 := by
                rw [hQay_eq, sub_nonpos, div_le_iff₀ (by linarith only [hq1])]
                have hsq : R0 ^ 2 ≤ (pExp w q) ^ 2 := by nlinarith only [hR0_pos, hgeR]
                have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
              rw [max_eq_left hle0, mul_zero]
          · rw [if_neg (mt hiffV.mp hV), if_neg hV]
            have hnW : ¬ (y < pExp w q ∧ pExp w q < W) := fun h => hV ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
            rw [if_neg hnW]; simp
        have hsum1 := Finset.sum_le_sum hq_step
        rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
        have hSW_eq : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < W then
              Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
            else 0) =
            Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
              Δ * (∑ q ∈ SW, pExp w q / (q : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hset : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < W) = SW := by
            ext q; simp only [SW, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqW⟩; exact ⟨hqP, hyq, hqW⟩
            · rintro ⟨hqP, hyq, hqW⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqW⟩
          rw [hset]
        have hSV_eq : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < V then
              (cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
            else 0) =
            (cDelta / Real.log w) * cubicQ (a + y) Δ *
              (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          have hset : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < V) = SV := by
            ext q; simp only [SV, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqV⟩; exact ⟨hqP, hyq, hqV⟩
            · rintro ⟨hqP, hyq, hqV⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqV⟩
          rw [hset]
        rw [hSW_eq, hSV_eq] at hsum1
        exact hsum1
      have hm1 : ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
          (1 / y - 1 / W) + cA / (y ^ 2 * Real.log w) := by
        unfold pExp cA
        exact sum_inv_p_mul_e_le hw hy1.le hyW SW (fun q hq => by
          obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
          exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
      have hm2 : (W - y) - (2 * CM + 1) / Real.log w ≤ ∑ q ∈ SW, pExp w q / (q : ℝ) := by
        exact sum_e_div_p_ge hw hy1.le hyW hW_pow_z
      have hm3 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 / y := by
        have h1 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
            (1 / y - 1 / V) + cA / (y ^ 2 * Real.log w) := by
          unfold pExp cA
          exact sum_inv_p_mul_e_le hw hy1.le hyV SV (fun q hq => by
            obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
            exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
        have h2 : cA / (y ^ 2 * Real.log w) ≤ 1 / y := by
          have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
          rw [div_le_div_iff₀ (by positivity) (by linarith only [hy1])]
          have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
          nlinarith only [hlw_cA, hy2, hy1, hlw, hcA_nn]
        have h3 : 0 ≤ 1 / V := by positivity
        linarith only [h1, h2, h3, show (1 : ℝ) / y + 1 / y = 2 / y by ring]
      have hQ4 : cubicQ (a + y) Δ ≤ 4 * cubicQ a Δ := by
        rw [cubicQ_eq, cubicQ_eq]
        have h1 : (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 ≤
            4 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by nlinarith only [hy_le_a, hy1, hΔ_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
        linarith only [h2]
      have hΔ_le_Q : Δ ≤ cubicQ a Δ / y := by
        have hq_ge := cubicQ_ge_mul_sq (by linarith only [ha74] : 0 ≤ a) hΔ_pos.le
        have h1 : 1 ≤ a ^ 2 / y := by
          rw [le_div_iff₀ (by linarith only [hy1] : 0 < y)]; nlinarith only [hy_le_a, hy1, ha74]
        calc Δ = Δ * 1 := by ring
          _ ≤ Δ * (a ^ 2 / y) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          _ = (Δ * a ^ 2) / y := by ring
          _ ≤ cubicQ a Δ / y := div_le_div_of_nonneg_right hq_ge (by linarith only [hy1])
      have hR0y : Δ * (R0 - y) ^ 2 ≤ cubicQ a Δ := by
        have h1 : Δ * (R0 - y) ^ 2 = Δ * R0 ^ 2 - 2 * Δ * y * R0 + Δ * y ^ 2 := by ring
        have h2 : Δ * R0 ^ 2 - 2 * Δ * y * (a + y + Δ / 2) + Δ * y ^ 2 = cubicQ a Δ := by
          rw [hR0_sq, cubicQ_eq]; ring
        have hmul := mul_le_mul_of_nonneg_left hR0_gt.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le) (by linarith only [hy1] : 0 ≤ y))
        linarith only [h1, h2, hmul]
      have hmain_id : Δ * R0 ^ 2 * (1 / y - 1 / W) - Δ * (W - y) =
          Δ * (R0 - y) ^ 2 / y - Δ * (R0 - W) ^ 2 / W := by
        have hy0 : y ≠ 0 := by linarith only [hy1]
        have hW0 : W ≠ 0 := by linarith only [hy1, hyW]
        field_simp; ring
      have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
      have herr1 : Δ * R0 ^ 2 * (cA / (y ^ 2 * Real.log w)) ≤
          (4 * cA / Real.log w) * (cubicQ a Δ / y) := by
        have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
        rw [← hQay_eq]
        have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
        have h1 : cA / (y ^ 2 * Real.log w) ≤ cA / (y * Real.log w) :=
          div_le_div_of_nonneg_left hcA_nn (by positivity) (mul_le_mul_of_nonneg_right hy2 hlw.le)
        calc cubicQ (a + y) Δ * (cA / (y ^ 2 * Real.log w))
            ≤ (4 * cubicQ a Δ) * (cA / (y * Real.log w)) :=
              mul_le_mul hQ4 h1 (by positivity) (mul_nonneg (by norm_num) hQa_nn)
          _ = (4 * cA / Real.log w) * (cubicQ a Δ / y) := by ring
      have herr2 : Δ * ((2 * CM + 1) / Real.log w) ≤
          ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) := by
        have hcm_nn : 0 ≤ (2 * CM + 1) / Real.log w := div_nonneg (by linarith only [CM_pos]) hlw.le
        have hmul := mul_le_mul_of_nonneg_left hΔ_le_Q hcm_nn
        linarith only [hmul]
      have herr3 : (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
          (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by
        have hcD_nn : 0 ≤ cDelta / Real.log w := div_nonneg (by unfold cDelta cA; linarith only [CM_pos]) hlw.le
        calc (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))
            ≤ (cDelta / Real.log w) * (4 * cubicQ a Δ) * (2 / y) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hQ4 hcD_nn) hm3
                (Finset.sum_nonneg (fun q hq => by
                  have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity))
                (mul_nonneg hcD_nn (mul_nonneg (by norm_num) hQa_nn))
          _ = (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by ring
      have hpart1_le : Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
          Δ * (∑ q ∈ SW, pExp w q / (q : ℝ)) ≤
          cubicQ a Δ / y - Δ * (R0 - W) ^ 2 / W +
            (4 * cA / Real.log w) * (cubicQ a Δ / y) +
            ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) := by
        have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ Δ * R0 ^ 2)
        have h2 := mul_le_mul_of_nonneg_left hm2 hΔ_pos.le
        have h3 : Δ * (R0 - y) ^ 2 / y ≤ cubicQ a Δ / y :=
          div_le_div_of_nonneg_right hR0y (by linarith only [hy1])
        rw [mul_add] at h1
        linarith only [h1, h2, h3, hmain_id, herr1, herr2]
      have hstep_sum : (4 * cA / Real.log w) * (cubicQ a Δ / y) +
          ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) +
          (8 * cDelta / Real.log w) * (cubicQ a Δ / y) =
          (cStep / Real.log w) * (cubicQ a Δ / y) := by
        unfold cStep; ring
      have hK2_bound : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
          Ck * (1 + cStep / Real.log w) / B ^ 2 * (cubicQ a Δ / y) -
            Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) := by
        have h1 : (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
            Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
            (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
            (1 + cStep / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W := by
          linarith only [hpart1_le, herr3, hstep_sum,
            show (1 + cStep / Real.log w) * (cubicQ a Δ / y) = cubicQ a Δ / y + (cStep / Real.log w) * (cubicQ a Δ / y) by ring]
        have h2 := hOdd_sum.trans (mul_le_mul_of_nonneg_left h1 (div_nonneg hCk_pos.le (sq_nonneg B)))
        linarith only [h2, show Ck / B ^ 2 * ((1 + cStep / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W) =
          Ck * (1 + cStep / Real.log w) / B ^ 2 * (cubicQ a Δ / y) - Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) by ring]
      by_cases hlt : a + Δ + y < G - B
      · have he2_zero := evenMassTwo_eq_zero_of_lt hw1 a Δ hlt
        have hW_pos : 0 < W := by linarith only [hy1, hyW]
        have hdef_nn : 0 ≤ Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) := by positivity
        linarith only [hdecomp, he2_zero, hK2_bound, hdef_nn]
      · push Not at hlt
        have hay_ge : (71 : ℝ) / 80 * B ≤ a + y := by linarith only [hlt, hG_lo, hΔ_le, hB]
        have hhi_le : (G - a - y) / 3 ≤ (89 : ℝ) / 240 * B := by linarith only [hay_ge, hG_hi]
        have hW_eq : W = (G - a - y) / 3 := by
          dsimp [W, V]
          have h1 : (G - a - y) / 3 ≤ a + y + Δ := by linarith only [hay_ge, hhi_le, hΔ_pos, hB]
          have h2 : (G - a - y) / 3 ≤ R0 := by linarith only [hR0_gt, hay_ge, hhi_le, hΔ_pos, hB]
          rw [min_eq_right h1, min_eq_left h2]
        have hR0W : B / 2 ≤ R0 - W := by linarith only [hR0_gt, hay_ge, hW_eq, hhi_le, hΔ_pos, hB]
        have hW_pos : 0 < W := by linarith only [hy1, hyW]
        have hdef_ge : (Ck / 4) * Δ / W ≤ Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) := by
          have hsq : B ^ 2 / 4 ≤ (R0 - W) ^ 2 := by nlinarith only [hR0W, hBpos]
          have h1 : (Ck / 4) * Δ / W = Ck / B ^ 2 * (Δ * (B ^ 2 / 4) / W) := by field_simp
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hCk_pos.le (sq_nonneg B))
          apply div_le_div_of_nonneg_right _ hW_pos.le
          exact mul_le_mul_of_nonneg_left hsq hΔ_pos.le
        have hmax_ge : 2 * W ≤ max y (G - a - Δ - y) := by
          have h1 : 3 * W = G - a - y := by rw [hW_eq]; ring
          have hW1 : 1 < W := hy1.trans hyW
          have h2 : 2 * W ≤ G - a - Δ - y := by linarith only [h1, hW1, hΔ_le]
          exact h2.trans (le_max_right _ _)
        have he2 := evenMassTwo_le G hw a hp
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2_le : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / (2 * W) :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith only [hW_pos]) hmax_ge)
        have hdom : (4 * CM + 4) * Δ / (2 * W) ≤ (Ck / 4) * Δ / W := by
          have h1 : (4 * CM + 4) * Δ / (2 * W) = ((4 * CM + 4) / 2) * (Δ / W) := by ring
          have h2 : (Ck / 4) * Δ / W = (Ck / 4) * (Δ / W) := by ring
          rw [h1, h2]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold cInit at hCk_ge; linarith only [hCk_ge, CM_pos]
        linarith only [hdecomp, hK2_bound, hdef_ge, he2_le, hdom]
    · push Not at hyV
      have hsum_zero : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqP : q ∈ primeSet w z := (mem_filter.mp hq).1
        have hpq : p < q := (mem_filter.mp hq).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
        have hy_lt_q : y < pExp w q := by
          unfold y pExp
          exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
        have hV_le_q : V < pExp w q := hyV.trans_lt hy_lt_q
        have hout : G - 3 * pExp w q ≤ a + y ∨ a + y + Δ ≤ pExp w q := by
          dsimp [V] at hV_le_q
          rcases min_cases (a + y + Δ) ((G - a - y) / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hV_le_q; exact Or.inr hV_le_q.le
          · rw [hmin] at hV_le_q; exact Or.inl (by linarith)
        rw [oddMass_zero_of_out hw1 k (a + y) Δ hqP hout, mul_zero]
      rw [hsum_zero, add_zero] at hdecomp
      by_cases hlt : a + Δ + y < G - B
      · rw [evenMassTwo_eq_zero_of_lt hw1 a Δ hlt] at hdecomp
        have hstep_pos : 0 < 1 + cStep / Real.log w := by have := cStep_pos; positivity
        exact hdecomp.trans (by positivity)
      · push Not at hlt
        have ha_ge_half : B / 2 ≤ a := by linarith
        have hq_ge : Δ * (B ^ 2 / 4) ≤ cubicQ a Δ := by
          have h1 := cubicQ_ge_mul_sq (by linarith : 0 ≤ a) hΔ_pos.le
          have h2 : B ^ 2 / 4 ≤ a ^ 2 := by nlinarith
          nlinarith
        have he2 := evenMassTwo_le G hw a hp
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_left _ _))
        have hstep_ge1 : 1 ≤ 1 + cStep / Real.log w := by
          have := cStep_pos; linarith [div_nonneg this.le hlw.le]
        have hCk_succ : cInit ≤ Ck * (1 + cStep / Real.log w) := by nlinarith
        have hrhs : (cInit / 4) * Δ / y ≤ Ck * (1 + cStep / Real.log w) / B ^ 2 * (cubicQ a Δ / y) := by
          have h1 : (cInit / 4) * Δ / y = cInit / B ^ 2 * (Δ * (B ^ 2 / 4) / y) := by field_simp
          rw [h1]
          apply mul_le_mul (div_le_div_of_nonneg_right hCk_succ (sq_nonneg B))
            (div_le_div_of_nonneg_right hq_ge (by linarith)) (by positivity)
            (div_nonneg (mul_nonneg hCk_pos.le (by linarith)) (sq_nonneg B))
        have hcinit_eq : (cInit / 4) * Δ / y = 2 * ((4 * CM + 4) * Δ / y) := by unfold cInit; ring
        have hnn : 0 ≤ (4 * CM + 4) * Δ / y := by positivity
        linarith
  · rw [if_neg hact, mul_zero]
    have hout : G - 2 * y ≤ a ∨ a + Δ < 2 * y := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [evenMass_zero_of_out hw1 (k + 1) a Δ hp hout]

lemma evenMass_barrier_le {w z G : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w))
    (m : ℕ) (hm : 1 ≤ m) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      evenMass w z G m a Δ p ≤
        cInit * (1 + cStep / Real.log w) ^ (m - 1) / B ^ 2 *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hstep_ge1 : 1 ≤ 1 + cStep / Real.log w := by
    have : 0 ≤ cStep / Real.log w := div_nonneg cStep_pos.le hlw.le
    linarith
  induction m, hm using Nat.le_induction with
  | base =>
    intro a ha p hp
    simp only [Nat.sub_self, pow_zero, mul_one]
    have heq_two : evenMass w z G 1 a Δ p = evenMassTwo w z G a Δ p := by
      unfold evenMass evenMassTwo
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d; simp only [mem_filter]
      constructor
      · rintro ⟨hd, _, h2, hle, hrest⟩; exact ⟨hd, by omega, hrest⟩
      · rintro ⟨hd, hc2, hrest⟩; exact ⟨hd, by rw [hc2]; exact even_two, by omega, by omega, hrest⟩
    by_cases hact : 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p
    · rw [if_pos hact, heq_two]
      let y := pExp w p
      have hy1 : 1 < y := (mem_primeSet_spec hw1 hp).2.2.2.1
      have ha_nn : 0 ≤ a := by linarith
      by_cases hlt : a + Δ + y < G - B
      · rw [evenMassTwo_eq_zero_of_lt hw1 a Δ hlt]
        have hq : 0 ≤ cubicQ a Δ := cubicQ_nonneg ha_nn hΔ_pos.le
        have := cInit_pos
        positivity
      · push Not at hlt
        have ha_ge_half : B / 2 ≤ a := by linarith
        have hq_ge : Δ * (B ^ 2 / 4) ≤ cubicQ a Δ := by
          have h1 := cubicQ_ge_mul_sq ha_nn hΔ_pos.le
          have h2 : B ^ 2 / 4 ≤ a ^ 2 := by nlinarith
          nlinarith
        have he2 := evenMassTwo_le G hw a hp
        have hmax_ge : y ≤ max y (G - a - Δ - y) := le_max_left _ _
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hmax_ge)
        have hrhs : (cInit / 4) * Δ / y ≤ cInit / B ^ 2 * (cubicQ a Δ / y) := by
          have h1 : (cInit / 4) * Δ / y = cInit / B ^ 2 * (Δ * (B ^ 2 / 4) / y) := by field_simp
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (div_nonneg cInit_pos.le (sq_nonneg B))
          exact div_le_div_of_nonneg_right hq_ge (by linarith)
        have hcinit_eq : (cInit / 4) * Δ / y = 2 * ((4 * CM + 4) * Δ / y) := by unfold cInit; ring
        have hnn : 0 ≤ (4 * CM + 4) * Δ / y := by positivity
        linarith
    · rw [if_neg hact, mul_zero]
      have hout : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p := by
        by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
      rw [evenMass_zero_of_out hw1 1 a Δ hp hout]
  | succ k hk ih =>
    let Ck : ℝ := cInit * (1 + cStep / Real.log w) ^ (k - 1)
    have hCk_ge : cInit ≤ Ck := by
      dsimp [Ck]
      have hpow : 1 ≤ (1 + cStep / Real.log w) ^ (k - 1) := one_le_pow₀ hstep_ge1
      nlinarith [cInit_pos]
    have hCk_pos : 0 < Ck := cInit_pos.trans_le hCk_ge
    have hOdd := oddMass_step_of_even hw hlw_ge hB hCk_pos k ih
    have hEven := evenMass_step_of_odd hw hz hlw_ge hB hG_lo hG_hi hCk_ge k hOdd
    intro a ha p hp
    have hpow_eq : cInit * (1 + cStep / Real.log w) ^ (k + 1 - 1) =
        Ck * (1 + cStep / Real.log w) := by
      dsimp [Ck]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow_eq]
    exact hEven a ha p hp

noncomputable def cSlab : ℝ := 4 * (1 + cDelta) * cInit * Real.exp (22 * cStep)

lemma cSlab_pos : 0 < cSlab := by
  unfold cSlab cDelta cA
  have := cInit_pos
  have := Real.exp_pos (22 * cStep)
  have := CM_pos
  positivity

set_option maxHeartbeats 600000 in

lemma oddMass_le_of_even_barrier {w z G : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w))
    (M : ℕ) (hM1 : 1 ≤ M) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let CM_val := cInit * (1 + cStep / Real.log w) ^ (M - 1)
    ∀ a : ℝ, 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      oddMass w z G M a Δ p ≤ (1 + cDelta) * CM_val / B ^ 2 * (cubicQ a Δ / pExp w p) := by
  intro B Δ CM_val a ha p hp
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hCM_pos : 0 < CM_val := by
    dsimp [CM_val]; have := cInit_pos; have := cStep_pos; positivity
  have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
  have hbar := evenMass_barrier_le hw hz hlw_ge hB hG_lo hG_hi M hM1
  let x := pExp w p
  have hx1 : 1 < x := (mem_primeSet_spec hw1 hp).2.2.2.1
  by_cases hact : x < a + Δ
  · have hstep := oddMass_le_sum_evenMass (G := G) hw1 M a Δ hp
    let U := (a + x + Δ) / 2
    have hxU : x < U := by dsimp [U]; linarith
    let S_r := (primeSet w z).filter (fun r => p < r ∧ 2 * pExp w r ≤ a + x + Δ)
    have hsum_le : ∑ r ∈ (primeSet w z).filter (p < ·),
        (r : ℝ)⁻¹ * evenMass w z G M (a + x) Δ r ≤
        CM_val / B ^ 2 * cubicQ (a + x) Δ *
          ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
      rw [Finset.mul_sum]
      have h1 : ∑ r ∈ (primeSet w z).filter (p < ·),
          (r : ℝ)⁻¹ * evenMass w z G M (a + x) Δ r ≤
          ∑ r ∈ (primeSet w z).filter (p < ·),
            (if 2 * pExp w r ≤ a + x + Δ then
              CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
            else 0) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrP := (mem_filter.mp hr).1
        have hih := hbar (a + x) (by linarith) r hrP
        have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
        refine hmul.trans ?_
        split_ifs with h1' h2' h2'
        · apply le_of_eq; dsimp [CM_val]; ring
        · exfalso; exact h2' h1'.1
        · have hr1 := (mem_primeSet_spec hw1 hrP).2.2.2.1
          have hq_nn := cubicQ_nonneg (by linarith : 0 ≤ a + x) hΔ_pos.le
          simp only [mul_zero]; positivity
        · simp
      have h2 : ∑ r ∈ (primeSet w z).filter (p < ·),
          (if 2 * pExp w r ≤ a + x + Δ then
            CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
          else 0) =
          ∑ r ∈ S_r, CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r)) := by
        rw [← Finset.sum_filter]
        congr 1; ext r; simp only [S_r, mem_filter]; tauto
      exact h1.trans_eq h2
    have hm := sum_inv_p_mul_e_le hw hx1.le hxU S_r (fun r hr => by
      obtain ⟨hrP, hpr, hle⟩ := mem_filter.mp hr
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      have hx_lt_r : x < Real.log (r : ℝ) / Real.log w := by
        unfold x pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpr)) hlw
      exact ⟨(mem_primeSet_spec hw1 hrP).1, hx_lt_r, by dsimp [U]; unfold pExp at hle; linarith⟩)
    have hq_ax_nn : 0 ≤ cubicQ (a + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hm' : ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
        (1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w) := by
      have heq : 1 / U = 2 / (a + x + Δ) := by
        dsimp [U]; have : a + x + Δ ≠ 0 := by linarith
        field_simp
      unfold pExp cA; linarith
    have hprod1 : cubicQ (a + x) Δ * (1 / x - 2 / (a + x + Δ)) ≤ cubicQ a Δ / x + Δ ^ 2 := by
      have hs_pos : 0 < a + x + Δ := by linarith
      have hdiv_ge : Δ * (a + x) ≤ cubicQ (a + x) Δ / (a + x + Δ) := by
        rw [le_div_iff₀ hs_pos, cubicQ_eq]; nlinarith [pow_nonneg hΔ_pos.le 3]
      have hstep1 : cubicQ (a + x) Δ * (1 / x - 2 / (a + x + Δ)) =
          cubicQ (a + x) Δ / x - 2 * (cubicQ (a + x) Δ / (a + x + Δ)) := by ring
      have hstep2 : cubicQ (a + x) Δ / x - 2 * (Δ * (a + x)) =
          (cubicQ a Δ / x - Δ * x) + Δ ^ 2 := by
        rw [cubicQ_eq, cubicQ_eq]
        have : x ≠ 0 := by linarith
        field_simp; ring
      have hxΔ : 0 ≤ Δ * x := by positivity
      linarith
    have hΔ2_le : Δ ^ 2 ≤ (1 / Real.log w) * (cubicQ a Δ / x) := by
      have hq_ge := cubicQ_ge_mul_sq (by linarith : 0 ≤ a) hΔ_pos.le
      have h1 : 1 ≤ a ^ 2 / x := by rw [le_div_iff₀ (by linarith : 0 < x)]; nlinarith
      have h2 : Δ ≤ cubicQ a Δ / x := by
        calc Δ = Δ * 1 := by ring
          _ ≤ Δ * (a ^ 2 / x) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          _ = (Δ * a ^ 2) / x := by ring
          _ ≤ cubicQ a Δ / x := div_le_div_of_nonneg_right hq_ge (by linarith)
      have hΔ_eq : Δ = 1 / Real.log w := rfl
      nlinarith
    have hq9 : cubicQ (a + x) Δ ≤ 9 * cubicQ a Δ := by
      rw [cubicQ_eq, cubicQ_eq]
      have : (a + x) ^ 2 + (a + x) * Δ + Δ ^ 2 / 3 ≤ 9 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by nlinarith
      nlinarith
    have herr_le : cubicQ (a + x) Δ * (cA / (x ^ 2 * Real.log w)) ≤
        (9 * cA / Real.log w) * (cubicQ a Δ / x) := by
      have hcA_nn : 0 ≤ cA := by unfold cA; linarith [CM_pos]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have h1 : cA / (x ^ 2 * Real.log w) ≤ cA / (x * Real.log w) :=
        div_le_div_of_nonneg_left hcA_nn (by positivity) (by nlinarith)
      calc cubicQ (a + x) Δ * (cA / (x ^ 2 * Real.log w))
          ≤ (9 * cubicQ a Δ) * (cA / (x * Real.log w)) :=
            mul_le_mul hq9 h1 (by positivity) (mul_nonneg (by norm_num) hQ_nn)
        _ = (9 * cA / Real.log w) * (cubicQ a Δ / x) := by ring
    have hcomb : cubicQ (a + x) Δ * ((1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w)) ≤
        (1 + cDelta) * (cubicQ a Δ / x) := by
      rw [mul_add]
      have h1 : (1 / Real.log w) * (cubicQ a Δ / x) + (9 * cA / Real.log w) * (cubicQ a Δ / x) =
          (cDelta / Real.log w) * (cubicQ a Δ / x) := by unfold cDelta; ring
      have h2 : cDelta / Real.log w ≤ cDelta := by
        rw [div_le_iff₀ hlw]; have : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
        nlinarith
      have h3 : 0 ≤ cubicQ a Δ / x := div_nonneg hQ_nn (by linarith)
      nlinarith
    have hfin := (hstep.trans hsum_le).trans
      (mul_le_mul_of_nonneg_left hm'
        (mul_nonneg (div_nonneg hCM_pos.le (sq_nonneg B)) hq_ax_nn))
    have hassoc : CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w)) =
        CM_val / B ^ 2 * (cubicQ (a + x) Δ * ((1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w))) := by ring
    rw [hassoc] at hfin
    have h4 := hfin.trans (mul_le_mul_of_nonneg_left hcomb (div_nonneg hCM_pos.le (sq_nonneg B)))
    linarith [show CM_val / B ^ 2 * ((1 + cDelta) * (cubicQ a Δ / x)) =
      (1 + cDelta) * CM_val / B ^ 2 * (cubicQ a Δ / x) by ring]
  · push Not at hact
    rw [oddMass_zero_of_out hw1 M a Δ hp (Or.inr hact)]
    have : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
    positivity

set_option maxHeartbeats 600000 in
lemma slab_total_mass_le {w z G : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    ∀ a : ℝ, 2 - Δ ≤ a →
      ∑ d ∈ (admTree w z G).filter (fun d =>
        2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹ ≤
        cSlab / B ^ 2 * cubicQ a Δ := by
  intro B Δ M a ha
  have hw1 : 1 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB)
    rwa [Real.log_exp] at this
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith [Nat.le_ceil (10 * Real.log B)]
    exact_mod_cast this.le
  have hM_le : (M : ℝ) - 1 ≤ 22 * Real.log w := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log B by linarith)
    linarith
  let CM_val := cInit * (1 + cStep / Real.log w) ^ (M - 1)
  have hCM_le : CM_val ≤ cInit * Real.exp (22 * cStep) := by
    dsimp [CM_val]
    apply mul_le_mul_of_nonneg_left _ cInit_pos.le
    have h1 : (1 + cStep / Real.log w) ^ (M - 1) ≤ Real.exp (((M - 1 : ℕ) : ℝ) * (cStep / Real.log w)) := by
      rw [Real.exp_nat_mul]
      have hcS := cStep_pos.le
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (cStep / Real.log w)]) (M - 1)
    have h2 : ((M - 1 : ℕ) : ℝ) * (cStep / Real.log w) ≤ 22 * cStep := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
      have : ((M : ℝ) - 1) * (cStep / Real.log w) ≤ (22 * Real.log w) * (cStep / Real.log w) :=
        mul_le_mul_of_nonneg_right hM_le (div_nonneg cStep_pos.le hlw.le)
      have heq : (22 * Real.log w) * (cStep / Real.log w) = 22 * cStep := by field_simp
      linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hCM_pos : 0 < CM_val := by
    dsimp [CM_val]
    have := cInit_pos; have := cStep_pos; positivity
  let S_all := (admTree w z G).filter (fun d =>
    2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_ev := S_all.filter (fun d => Even d.card)
  let S_od := S_all.filter (fun d => ¬ Even d.card)
  have hsplit : ∑ d ∈ S_all, (prodR d)⁻¹ = (∑ d ∈ S_ev, (prodR d)⁻¹) + ∑ d ∈ S_od, (prodR d)⁻¹ := by
    exact (Finset.sum_filter_add_sum_filter_not S_all (fun d => Even d.card) (fun d => (prodR d)⁻¹)).symm
  change ∑ d ∈ S_all, (prodR d)⁻¹ ≤ _
  rw [hsplit]
  have hev_le : ∑ d ∈ S_ev, (prodR d)⁻¹ ≤
      ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p := by
    have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p =
        ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
          Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold evenMass
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [hrhs]
    have hbi : S_ev = (primeSet w z).biUnion (fun p => (admTree w z G).filter (fun d =>
        Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      ext d
      simp only [S_ev, S_all, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨hdT, h2, hhi, hga, hgb⟩, hev⟩
        have hne : d.Nonempty := Finset.card_pos.mp (by omega)
        have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
        exact ⟨d.min' hne, hsub (Finset.min'_mem d hne), hdT, hev, h2, hhi, ⟨hne, rfl⟩, hga, hgb⟩
      · rintro ⟨p, _, hdT, hev, h2, hhi, _, hga, hgb⟩
        exact ⟨⟨hdT, h2, hhi, hga, hgb⟩, hev⟩
    have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
        Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      intro p₁ _ p₂ _ hne_p
      rw [Function.onFun, Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
      obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
      exact hne_p (hm₁.symm.trans hm₂)
    rw [hbi, Finset.sum_biUnion hpw]
  have hod_le : ∑ d ∈ S_od, (prodR d)⁻¹ ≤
      ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p := by
    have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p =
        ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
          ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold oddMass
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [hrhs]
    have hsub : S_od ⊆ (primeSet w z).biUnion (fun p => (admTree w z G).filter (fun d =>
        ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      intro d hd
      obtain ⟨hdSall, hodd⟩ := mem_filter.mp hd
      obtain ⟨hdT, h2, hhi, hga, hgb⟩ := mem_filter.mp hdSall
      have h3 : 3 ≤ d.card := by rw [Nat.even_iff] at hodd; omega
      have hne : d.Nonempty := Finset.card_pos.mp (by omega)
      have hsub' : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
      exact mem_biUnion.mpr ⟨d.min' hne, hsub' (Finset.min'_mem d hne),
        mem_filter.mpr ⟨hdT, hodd, h3, by omega, ⟨hne, rfl⟩, hga, hgb⟩⟩
    have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
        ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      intro p₁ _ p₂ _ hne_p
      rw [Function.onFun, Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
      obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
      exact hne_p (hm₁.symm.trans hm₂)
    rw [← Finset.sum_biUnion hpw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hsub
      (fun d _ _ => by unfold prodR; positivity)
  have hsum_pe_le2 : ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 2 := by
    have h1 := sum_inv_p_mul_e_le hw (le_refl (1 : ℝ)) (by linarith : (1 : ℝ) < B) (primeSet w z)
      (fun p hp => by
        have hs := mem_primeSet_spec hw1 hp
        exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩)
    unfold pExp
    have h2 : (8 * CM + 4) / (1 ^ 2 * Real.log w) ≤ 1 := by
      rw [one_pow, one_mul, div_le_one hlw]
      unfold cA at hlw_cA; linarith
    have h3 : 0 ≤ 1 / B := by positivity
    linarith
  have hbar := evenMass_barrier_le hw hz0 hlw_ge hB hG_lo hG_hi M hM1
  have hOdd_pt := oddMass_le_of_even_barrier hw hz0 hlw_ge hB hG_lo hG_hi M hM1 a ha
  have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
  have hev_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p ≤
      2 * CM_val / B ^ 2 * cubicQ a Δ := by
    calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p
        ≤ ∑ p ∈ primeSet w z, CM_val / B ^ 2 * cubicQ a Δ * ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 := mul_le_mul_of_nonneg_left (hbar a ha p hp) (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
          refine h1.trans ?_
          split_ifs
          · apply le_of_eq; dsimp [CM_val]; ring
          · rw [mul_zero, mul_zero]
            have := (mem_primeSet_spec hw1 hp).2.2.2.1
            positivity
      _ = CM_val / B ^ 2 * cubicQ a Δ * ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
          rw [← Finset.mul_sum]
      _ ≤ CM_val / B ^ 2 * cubicQ a Δ * 2 :=
          mul_le_mul_of_nonneg_left hsum_pe_le2 (by positivity)
      _ = 2 * CM_val / B ^ 2 * cubicQ a Δ := by ring
  have hod_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p ≤
      2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ := by
    calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p
        ≤ ∑ p ∈ primeSet w z, (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ *
            ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 := mul_le_mul_of_nonneg_left (hOdd_pt p hp) (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
          refine h1.trans_eq ?_; ring
      _ = (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ *
            ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by rw [← Finset.mul_sum]
      _ ≤ (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ * 2 :=
          mul_le_mul_of_nonneg_left hsum_pe_le2 (by
            have : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
            positivity)
      _ = 2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ := by ring
  have htot : (2 * CM_val / B ^ 2 * cubicQ a Δ) + (2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ) ≤
      cSlab / B ^ 2 * cubicQ a Δ := by
    have h1 : 2 * CM_val + 2 * (1 + cDelta) * CM_val ≤ 4 * (1 + cDelta) * (cInit * Real.exp (22 * cStep)) := by
      have hcD : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
      nlinarith
    have h2 : (2 * CM_val / B ^ 2 * cubicQ a Δ) + (2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ) =
        (2 * CM_val + 2 * (1 + cDelta) * CM_val) * (cubicQ a Δ / B ^ 2) := by ring
    have h3 : cSlab / B ^ 2 * cubicQ a Δ = (4 * (1 + cDelta) * (cInit * Real.exp (22 * cStep))) * (cubicQ a Δ / B ^ 2) := by
      unfold cSlab; ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (div_nonneg hQ_nn (sq_nonneg B))
  linarith only [hev_le, hod_le, hev_final, hod_final, htot]

lemma sum_cubicQ_range (a₀ Δ : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ =
      ((a₀ + (N : ℝ) * Δ) ^ 3 - a₀ ^ 3) / 3 := by
  induction N with
  | zero => simp [cubicQ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold cubicQ
    push_cast
    ring

set_option maxHeartbeats 600000 in

lemma tree_compact_mass_le {w z G k : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : max 20 (2 * k) ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w))
    (hk : 3 ≤ k) :
    let B := Real.log z / Real.log w
    B ^ 2 * ∑ d ∈ (admTree w z G).filter (fun d => gapOf w G d ≤ k), (prodR d)⁻¹ ≤
      1 + cSlab * (k + 1) ^ 3 / 3 := by
  intro B
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hlw_cm : 4 * CM + 2 ≤ Real.log w := by unfold cA at hlw_cA; linarith [CM_pos]
  have hB20 : 20 ≤ B := (le_max_left _ _).trans hB
  have hB2k : 2 * k ≤ B := (le_max_right _ _).trans hB
  let Δ := 1 / Real.log w
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  let M := ⌈10 * Real.log B⌉₊
  let Sk := (admTree w z G).filter (fun d => gapOf w G d ≤ k)
  let Sk_mid := Sk.filter (fun d => 2 ≤ d.card ∧ d.card ≤ 2 * M)
  let Sk_hi := Sk.filter (fun d => 2 * M < d.card)
  have hSk_sub : Sk ⊆ Sk_mid ∪ Sk_hi := by
    intro d hd
    obtain ⟨hdT, hgk⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hcard2 : 2 ≤ d.card := by
      by_contra hlt; push Not at hlt
      interval_cases hc : d.card
      · have hde : d = ∅ := Finset.card_eq_zero.mp hc
        rw [hde] at hgk; simp only [gapOf, Finset.sum_empty, sub_zero] at hgk; linarith
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
        have hpP : p ∈ primeSet w z := hsub (mem_singleton_self p)
        have hep : pExp w p ≤ B := (mem_primeSet_spec hw1 hpP).2.2.2.2
        unfold gapOf at hgk; rw [Finset.sum_singleton] at hgk; linarith
    by_cases hM : d.card ≤ 2 * M
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hcard2, hM⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd, by omega⟩)
  have hsum_split : ∑ d ∈ Sk, (prodR d)⁻¹ ≤ (∑ d ∈ Sk_mid, (prodR d)⁻¹) + ∑ d ∈ Sk_hi, (prodR d)⁻¹ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hSk_sub
      (fun d _ _ => by unfold prodR; positivity)
    exact h1.trans (sum_union_le_of_nonneg (f := fun d => (prodR d)⁻¹) (fun d => by unfold prodR; positivity))
  have hhi_le : ∑ d ∈ Sk_hi, (prodR d)⁻¹ ≤ 2 / B ^ 3 := by
    have hsub_hi : Sk_hi ⊆ (primeSet w z).powerset.filter (fun d => 2 * M ≤ d.card) := by
      intro d hd
      obtain ⟨hdSk, hgt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hdSk).1).1, by omega⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hsub_hi
      (fun d _ _ => by unfold prodR; positivity)).trans (sum_large_card_le hw hz hB20 hlw_cm)
  let a₀ := 2 - Δ
  let N := ⌈(k - a₀) / Δ⌉₊
  have hN_le : a₀ + (N : ℝ) * Δ ≤ k + 1 := by
    have hka₀ : 0 ≤ k - a₀ := by dsimp [a₀]; linarith
    have h1 : (N : ℝ) < (k - a₀) / Δ + 1 := Nat.ceil_lt_add_one (div_nonneg hka₀ hΔ_pos.le)
    have h2 : (N : ℝ) * Δ < ((k - a₀) / Δ + 1) * Δ := mul_lt_mul_of_pos_right h1 hΔ_pos
    have h3 : ((k - a₀) / Δ + 1) * Δ = k - a₀ + Δ := by field_simp
    linarith
  let slab : ℕ → Finset (Finset ℕ) := fun i =>
    (admTree w z G).filter (fun d =>
      2 ≤ d.card ∧ d.card ≤ 2 * M ∧
      a₀ + (i : ℝ) * Δ < gapOf w G d ∧ gapOf w G d ≤ a₀ + (i : ℝ) * Δ + Δ)
  have hmid_sub : Sk_mid ⊆ (Finset.range N).biUnion slab := by
    intro d hd
    obtain ⟨hdSk, h2, hhi⟩ := mem_filter.mp hd
    obtain ⟨hdT, hgk⟩ := mem_filter.mp hdSk
    have hg2 : 2 ≤ gapOf w G d := admTree_gap_ge_two hw1 hB20 hG_lo hdT
    have hdiff_pos : 0 < (gapOf w G d - a₀) / Δ := div_pos (by dsimp [a₀]; linarith) hΔ_pos
    let idx := ⌈(gapOf w G d - a₀) / Δ⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈(gapOf w G d - a₀) / Δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have hidx_lt : idx < N := by
      have hle : ⌈(gapOf w G d - a₀) / Δ⌉₊ ≤ N :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hΔ_pos.le)
      omega
    have hidx_cast : (idx : ℝ) = (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1 := by
      dsimp [idx]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hlo : a₀ + (idx : ℝ) * Δ < gapOf w G d := by
      rw [hidx_cast]
      have h1 : ((⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1) * Δ < (gapOf w G d - a₀) / Δ * Δ :=
        mul_lt_mul_of_pos_right (by linarith [Nat.ceil_lt_add_one hdiff_pos.le]) hΔ_pos
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1
      linarith
    have hhi' : gapOf w G d ≤ a₀ + (idx : ℝ) * Δ + Δ := by
      rw [hidx_cast]
      have h1 : (gapOf w G d - a₀) / Δ * Δ ≤ (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hΔ_pos.le
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1
      linarith
    exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt, mem_filter.mpr ⟨hdT, h2, hhi, hlo, hhi'⟩⟩
  have hmid_le : ∑ d ∈ Sk_mid, (prodR d)⁻¹ ≤ cSlab / B ^ 2 * ((k + 1) ^ 3 / 3) := by
    calc ∑ d ∈ Sk_mid, (prodR d)⁻¹
        ≤ ∑ d ∈ (Finset.range N).biUnion slab, (prodR d)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hmid_sub
            (fun d _ _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, ∑ d ∈ slab i, (prodR d)⁻¹ :=
          sum_biUnion_le_of_nonneg (f := fun d => (prodR d)⁻¹) (fun d => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, cSlab / B ^ 2 * cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          apply Finset.sum_le_sum
          intro i _
          have ha_i : 2 - Δ ≤ a₀ + (i : ℝ) * Δ := by
            dsimp [a₀]
            have : 0 ≤ (i : ℝ) * Δ := by positivity
            linarith
          exact slab_total_mass_le hw hz hlw_ge hB20 hlogB hG_lo hG_hi (a₀ + (i : ℝ) * Δ) ha_i
      _ = cSlab / B ^ 2 * ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          rw [← Finset.mul_sum]
      _ = cSlab / B ^ 2 * (((a₀ + (N : ℝ) * Δ) ^ 3 - a₀ ^ 3) / 3) := by
          rw [sum_cubicQ_range]
      _ ≤ cSlab / B ^ 2 * ((k + 1) ^ 3 / 3) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg cSlab_pos.le (sq_nonneg B))
          have ha₀_pos : 0 ≤ a₀ := by dsimp [a₀]; linarith only [hΔ_le]
          have hpow : (a₀ + (N : ℝ) * Δ) ^ 3 ≤ (k + 1) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hN_le 3
          have ha₀3 : 0 ≤ a₀ ^ 3 := by positivity
          linarith only [hpow, ha₀3]
  have hB2_hi : B ^ 2 * (2 / B ^ 3) ≤ 1 := by
    have : B ^ 2 * (2 / B ^ 3) = 2 / B := by field_simp
    rw [this, div_le_one (by linarith only [hB20])]; linarith only [hB20]
  have hB2_mid : B ^ 2 * (cSlab / B ^ 2 * ((k + 1) ^ 3 / 3)) = cSlab * (k + 1) ^ 3 / 3 := by
    have : B ≠ 0 := by linarith only [hB20]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left (hsum_split.trans (add_le_add hmid_le hhi_le)) (sq_nonneg B)
  linarith only [hmul, hB2_hi, hB2_mid]

lemma poly_exp_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (x + 1) ^ 2 * Real.exp (-α * x) ≤ 2 / α ^ 2 + 2 / α + 1 := by
  have ht : 0 ≤ α * x := mul_nonneg hα.le hx
  have hexp_ge : 1 + α * x + (α * x) ^ 2 / 2 ≤ Real.exp (α * x) := by
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have h1 : x ^ 2 ≤ (2 / α ^ 2) * Real.exp (α * x) := by
    have : (2 / α ^ 2) * ((α * x) ^ 2 / 2) = x ^ 2 := by field_simp
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hα)]
  have h2 : 2 * x ≤ (2 / α) * Real.exp (α * x) := by
    have : (2 / α) * (α * x) = 2 * x := by field_simp
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hα, sq_nonneg (α * x)]
  have h3 : 1 ≤ 1 * Real.exp (α * x) := by nlinarith [sq_nonneg (α * x)]
  have hcomb : (x + 1) ^ 2 ≤ (2 / α ^ 2 + 2 / α + 1) * Real.exp (α * x) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-α * x)).le
  have hcancel : Real.exp (α * x) * Real.exp (-α * x) = 1 := by rw [← Real.exp_add]; simp
  have hrearr : (2 / α ^ 2 + 2 / α + 1) * Real.exp (α * x) * Real.exp (-α * x) =
      2 / α ^ 2 + 2 / α + 1 := by rw [mul_assoc, hcancel, mul_one]
  linarith only [hmul, hrearr]

lemma geom_exp_slab_le {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hαΔ : α * Δ ≤ 1) (N : ℕ) :
    Δ * ∑ i ∈ Finset.range N, (Real.exp (-α * Δ)) ^ i ≤ 2 / α := by
  have hpos_prod : 0 < α * Δ := mul_pos hα hΔ
  have hr_lt1 : Real.exp (-α * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hr_ne1 : Real.exp (-α * Δ) ≠ 1 := hr_lt1.ne
  rw [geom_sum_eq hr_ne1]
  have hden_ge : α * Δ / 2 ≤ 1 - Real.exp (-α * Δ) := by
    have h1 : 1 + α * Δ ≤ Real.exp (α * Δ) := by linarith [Real.add_one_le_exp (α * Δ)]
    have h2 : Real.exp (-α * Δ) ≤ 1 / (1 + α * Δ) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) h1
    have h3 : 1 / (1 + α * Δ) ≤ 1 - α * Δ / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + α * Δ)]
      nlinarith
    linarith
  have hnum_le : 1 - (Real.exp (-α * Δ)) ^ N ≤ 1 := by
    have : 0 ≤ (Real.exp (-α * Δ)) ^ N := by positivity
    linarith
  have hdiv_eq : ((Real.exp (-α * Δ)) ^ N - 1) / (Real.exp (-α * Δ) - 1) =
      (1 - (Real.exp (-α * Δ)) ^ N) / (1 - Real.exp (-α * Δ)) := by
    have hne1 : Real.exp (-α * Δ) - 1 ≠ 0 := sub_ne_zero.mpr hr_ne1
    have hne2 : 1 - Real.exp (-α * Δ) ≠ 0 := by linarith
    rw [div_eq_div_iff hne1 hne2]
    ring
  rw [hdiv_eq]
  calc Δ * ((1 - (Real.exp (-α * Δ)) ^ N) / (1 - Real.exp (-α * Δ)))
      ≤ Δ * (1 / (α * Δ / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hΔ.le
        exact div_le_div₀ zero_le_one hnum_le (by positivity) hden_ge
    _ = 2 / α := by field_simp

end Erdos687H2.TreeMass

namespace CompactBoxMass
open Filter Finset Real Erdos687H2.Mertens Erdos687H2.TreeMass
open scoped Classical

private lemma log_le_rpow_div_self {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 : Real.log (L ^ p) ≤ L ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith

private lemma prime_interval (a b : ℕ) : Nat.primesLE b \ Nat.primesLE a =
    (Finset.Icc (a+1) b).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp]
  omega

set_option maxHeartbeats 1300000 in
theorem envelope : ∀ k : ℝ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
    let L := Real.log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (Real.log L) ^ 2; let B := L / Real.log w
    let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
    let D := fun s : Finset ℕ => ∏ p ∈ s, (p : ℝ)
    let g := fun s => Real.log ((Y : ℝ) / D s) / Real.log w + 2 - 1 / 100
    let e := fun p : ℕ => Real.log (p : ℝ) / Real.log w
    let T := P.powerset.filter fun s => ∀ p ∈ s, Even (s.filter (p ≤ ·)).card →
      max (2 * e p) (e p + 2) ≤ g (s.filter (p ≤ ·))
    B ^ 2 * (∑ u ∈ T.filter (fun u => g u ≤ k), (D u)⁻¹) ≤ C := by
  intro k hk3
  refine ⟨1+cSlab*(k+1)^3/3,by positivity [cSlab_pos],?_⟩
  let B₀ : ℝ := max 60 (2*k)
  let W₀ : ℝ := max 16 (Real.exp (max 4 (max (cA + 1) ((1 / 4 : ℝ) / 2))))
  let L₀ : ℝ := max (max 12 ((64 : ℝ) ^ 4)) (max ((64 * W₀) ^ 2) ((2 * B₀) ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨Real.exp L₀, fun z hz => ?_⟩
  dsimp only
  rw [prime_interval]
  set L : ℝ := Real.log z
  set Y : ℕ := ⌊z ^ 2 / L ^ 2⌋₊
  set w : ℝ := L / (Real.log L) ^ 2
  set B : ℝ := L / Real.log w
  set P : Finset ℕ := (Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime
  set D : Finset ℕ → ℝ := fun d => ∏ p ∈ d, (p : ℝ)
  set g : Finset ℕ → ℝ := fun d => Real.log ((Y : ℝ) / D d) / Real.log w + 2 - 1 / 100
  set e : ℕ → ℝ := fun p => Real.log (p : ℝ) / Real.log w
  set T : Finset (Finset ℕ) := P.powerset.filter fun d => ∀ p ∈ d,
    let A := d.filter (p ≤ ·)
    Even A.card → max (2 * e p) (e p + 2) ≤ g A
  -- Establish all asymptotic parameter inequalities from `Real.exp L₀ ≤ z`.
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos L₀) hz
    rwa [Real.log_exp] at h1
  have hL12 : 12 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hL64 : (64 : ℝ) ^ 4 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have hLW0 : (64 * W₀) ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hLB0 : (2 * B₀) ^ 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos L₀) hz
  have hz_ge_poly : 2 * L ^ 2 ≤ z := by
    have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [Real.exp_log hz_pos] at hsum
    have hL3 : 2 * L ^ 2 ≤ L ^ 3 / 6 := by nlinarith
    have hnn : 0 ≤ 1 + L + L ^ 2 / 2 := by positivity
    linarith
  have hz4 : 4 ≤ z := by nlinarith
  have hz2L2_ge2 : 2 ≤ z ^ 2 / L ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]
    nlinarith
  have hY_lo : (1 / 2 : ℝ) * (z ^ 2 / L ^ 2) ≤ (Y : ℝ) := by
    have h1 : z ^ 2 / L ^ 2 - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hY_hi : (Y : ℝ) ≤ z ^ 2 / L ^ 2 := Nat.floor_le (by positivity)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlogL_pos : 0 < Real.log L := by linarith
  have hlogL_le_rpow8 : Real.log L ≤ 8 * L ^ ((1 : ℝ) / 8) := by
    have h := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 8)
    linarith [show L ^ ((1 : ℝ) / 8) / ((1 : ℝ) / 8) = 8 * L ^ ((1 : ℝ) / 8) by ring]
  have hw_ge_rpow : L ^ ((3 : ℝ) / 4) / 64 ≤ w := by
    dsimp [w]
    have hsq : (Real.log L) ^ 2 ≤ 64 * L ^ ((1 : ℝ) / 4) := by
      have h1 : (Real.log L) ^ 2 ≤ (8 * L ^ ((1 : ℝ) / 8)) ^ 2 :=
        pow_le_pow_left₀ hlogL_pos.le hlogL_le_rpow8 2
      have h2 : (8 * L ^ ((1 : ℝ) / 8)) ^ 2 = 64 * (L ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      have h3 : (L ^ ((1 : ℝ) / 8)) ^ 2 = L ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; norm_num
      linarith
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlogL_pos)]
    have hmul : L ^ ((3 : ℝ) / 4) * (64 * L ^ ((1 : ℝ) / 4)) = 64 * L := by
      have : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by
        rw [← Real.rpow_add hL_pos]; norm_num
      linarith [show L ^ ((3 : ℝ) / 4) * (64 * L ^ ((1 : ℝ) / 4)) =
        64 * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) by ring]
    have hstep := mul_le_mul_of_nonneg_left hsq (Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 4)).le
    linarith
  have hW0_pos : 0 < W₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hw_ge_W0 : W₀ ≤ w := by
    have h1 : 64 * W₀ ≤ L ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc 64 * W₀ = Real.sqrt ((64 * W₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLW0
    have h2 : L ^ ((1 : ℝ) / 2) ≤ L ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hw16 : 16 ≤ w := (le_max_left _ _).trans hw_ge_W0
  have hw4 : 4 ≤ w := by linarith
  have hw1 : 1 < w := by linarith
  have hlw_ge : max 4 (max (cA + 1) ((1 / 4 : ℝ) / 2)) ≤ Real.log w := by
    have h1 : Real.exp (max 4 (max (cA + 1) ((1 / 4 : ℝ) / 2))) ≤ w :=
      (le_max_right _ _).trans hw_ge_W0
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlw_ge' : max 4 (cA + 1) ≤ Real.log w :=
    max_le ((le_max_left _ _).trans hlw_ge) (((le_max_left _ _).trans (le_max_right _ _)).trans hlw_ge)
  have hlw_pos : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_le_logL : Real.log w ≤ Real.log L := by
    apply Real.log_le_log (by linarith)
    dsimp [w]
    exact div_le_self hL_pos.le (by nlinarith)
  have hhalf_logL_le_lw : (1 / 2 : ℝ) * Real.log L ≤ Real.log w := by
    have h1 : Real.log (L ^ ((3 : ℝ) / 4) / 64) ≤ Real.log w :=
      Real.log_le_log (by positivity) hw_ge_rpow
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hL_pos] at h1
    have h2 : 4 * Real.log 64 ≤ Real.log L := by
      have := Real.log_le_log (by positivity) hL64
      rw [Real.log_pow] at this; push_cast at this; linarith
    linarith
  have hB0_pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hB_ge_B0 : B₀ ≤ B := by
    have hlogL_le_half : Real.log L ≤ 2 * L ^ ((1 : ℝ) / 2) := by
      have h := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
      linarith [show L ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * L ^ ((1 : ℝ) / 2) by ring]
    have h1 : 2 * B₀ ≤ L ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc 2 * B₀ = Real.sqrt ((2 * B₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLB0
    dsimp [B]
    rw [le_div_iff₀ hlw_pos]
    have hsq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have h2 : B₀ * Real.log w ≤ B₀ * (2 * L ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hlw_le_logL.trans hlogL_le_half) hB0_pos.le
    nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2)]
  have hB60 : 60 ≤ B := (le_max_left _ _).trans hB_ge_B0
  have hB20 : 20 ≤ B := by linarith
  have hB2k : 2 * k ≤ B := (le_max_right _ _).trans hB_ge_B0
  have hB_pos : 0 < B := by linarith
  have hlogB_le : Real.log B ≤ 2 * Real.log w := by
    have hB_le_L : B ≤ L := by
      dsimp [B]; exact div_le_self hL_pos.le (by linarith)
    have h1 : Real.log B ≤ Real.log L := Real.log_le_log hB_pos hB_le_L
    linarith
  -- Define `G := Real.log (Y : ℝ) / Real.log w + 2 - 1 / 100` and verify `(19/10)*B ≤ G ≤ 2*B`.
  set G : ℝ := Real.log (Y : ℝ) / Real.log w + 2 - 1 / 100
  have hG_hi : G ≤ 2 * B := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log (z ^ 2 / L ^ 2) := Real.log_le_log hY_pos hY_hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log (Y : ℝ) / Real.log w ≤ 2 * B - 2 * (Real.log L / Real.log w) := by
      rw [show 2 * B - 2 * (Real.log L / Real.log w) = (2 * L - 2 * Real.log L) / Real.log w by
        dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h1 hlw_pos.le
    have h3 : 1 ≤ Real.log L / Real.log w := (one_le_div hlw_pos).mpr hlw_le_logL
    dsimp [G]; linarith
  have hG_lo : (19 : ℝ) / 10 * B ≤ G := by
    have h1 : Real.log ((1 / 2 : ℝ) * (z ^ 2 / L ^ 2)) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) hY_lo
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have hlog2_le : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
    have h2 : 2 * L - 3 * Real.log L ≤ Real.log (Y : ℝ) := by linarith
    have h3 : 2 * B - 3 * (Real.log L / Real.log w) ≤ Real.log (Y : ℝ) / Real.log w := by
      rw [show 2 * B - 3 * (Real.log L / Real.log w) = (2 * L - 3 * Real.log L) / Real.log w by
        dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h2 hlw_pos.le
    have h4 : Real.log L / Real.log w ≤ 2 := by
      rw [div_le_iff₀ hlw_pos]; linarith
    dsimp [G]; linarith
  -- Match `g d = gapOf w G d` and `T = admTree w z G`.
  have hg_eq : ∀ d ⊆ P, g d = gapOf w G d := by
    intro d hd
    have hdp : ∀ p ∈ d, p.Prime := fun p hp => (mem_filter.mp (hd hp)).2
    have hD_pos : 0 < D d := Finset.prod_pos fun p hp => by exact_mod_cast (hdp p hp).pos
    have hlogD : Real.log (D d) = ∑ p ∈ d, Real.log (p : ℝ) := by
      dsimp [D]
      exact Real.log_prod fun p hp => by exact_mod_cast (hdp p hp).pos.ne'
    dsimp [g, G]
    unfold gapOf pExp
    rw [Real.log_div hY_pos.ne' hD_pos.ne', hlogD, sub_div, Finset.sum_div]
    ring
  have hT_eq : T = admTree w z G := by
    ext d
    simp only [T, admTree, primeSet, P, mem_filter, mem_powerset]
    refine and_congr_right fun hd => ?_
    refine forall₂_congr fun p _ => ?_
    have hAsub : d.filter (p ≤ ·) ⊆ P := (Finset.filter_subset _ _).trans hd
    rw [hg_eq _ hAsub]
    rfl
  have hcompact := tree_compact_mass_le hw4 hz4 hlw_ge' (max_le hB20 hB2k) hlogB_le hG_lo hG_hi hk3
  have hs : T.filter (fun d => g d ≤ k) = (admTree w z G).filter (fun d => gapOf w G d ≤ k) := by
    ext u
    simp only [mem_filter,←hT_eq]
    refine and_congr_right fun hu => ?_
    rw [hg_eq u (mem_powerset.mp (mem_filter.mp hu).1)]
  change B^2*(∑ d∈T.filter (fun d => g d≤k),(D d)⁻¹) ≤ _
  rw [hs]
  exact hcompact
end CompactBoxMass

namespace BadTagMass
open Filter Finset Real
open scoped Classical

private lemma log_le_rpow_div_self {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 : Real.log (L ^ p) ≤ L ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset β) (t : β → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    have he : (∑ x ∈ t b ∪ s.biUnion t, f x) + (∑ x ∈ t b ∩ s.biUnion t, f x) =
        (∑ x ∈ t b, f x) + (∑ x ∈ s.biUnion t, f x) := Finset.sum_union_inter
    have hn : 0 ≤ ∑ x ∈ t b ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private lemma sum_powersetCard_one_inv (B : Finset ℕ) :
    ∑ s ∈ B.powersetCard 1, (∏ p ∈ s, (p : ℝ))⁻¹ = ∑ p ∈ B, (p : ℝ)⁻¹ := by
  rw [Finset.powersetCard_one, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  simp

private lemma non_nearfull_inv_sum {B A : Finset ℕ} {R x d : ℝ}
    (hR : 0 < R) (hx0 : 0 < x) (hx1 : x ≤ 1) (hd0 : 0 < d)
    (hB : ∀ p ∈ B, R < (p : ℝ) ∧ (p : ℝ) ≤ (1 + x) * R)
    (hAB : A ⊆ B) (hcard : (A.card : ℝ) < (1 - d) * (B.card : ℝ)) :
    ∑ p ∈ A, (p : ℝ)⁻¹ ≤ (1 - d / 2) * ∑ p ∈ B, (p : ℝ)⁻¹ := by
  have hB1 : ∀ p ∈ B, (p : ℝ)⁻¹ ≤ R⁻¹ := fun p hp =>
    inv_anti₀ hR (hB p hp).1.le
  have hB2 : ∀ p ∈ B, ((1 + x) * R)⁻¹ ≤ (p : ℝ)⁻¹ := fun p hp =>
    inv_anti₀ (lt_trans hR (hB p hp).1) (hB p hp).2
  have hsumB_le : ∑ p ∈ B, (p : ℝ)⁻¹ ≤ (B.card : ℝ) * R⁻¹ := by
    calc ∑ p ∈ B, (p : ℝ)⁻¹ ≤ ∑ _p ∈ B, R⁻¹ := Finset.sum_le_sum hB1
      _ = (B.card : ℝ) * R⁻¹ := by simp
  have hdiff_card : d * (B.card : ℝ) ≤ ((B \ A).card : ℝ) := by
    have h1 : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hAB
    have h2 : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast h1
    linarith
  have hsumDiff_ge : (d / 2) * ((B.card : ℝ) * R⁻¹) ≤ ∑ p ∈ B \ A, (p : ℝ)⁻¹ := by
    have h2R : 0 < (1 + x) * R := by positivity
    have hinv_ge : (2 * R)⁻¹ ≤ ((1 + x) * R)⁻¹ := by
      apply inv_anti₀ h2R
      nlinarith
    calc (d / 2) * ((B.card : ℝ) * R⁻¹)
        = (d * (B.card : ℝ)) * (2 * R)⁻¹ := by field_simp
      _ ≤ ((B \ A).card : ℝ) * (2 * R)⁻¹ :=
          mul_le_mul_of_nonneg_right hdiff_card (by positivity)
      _ ≤ ((B \ A).card : ℝ) * ((1 + x) * R)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_ge (Nat.cast_nonneg _)
      _ = ∑ _p ∈ B \ A, ((1 + x) * R)⁻¹ := by simp
      _ ≤ ∑ p ∈ B \ A, (p : ℝ)⁻¹ :=
          Finset.sum_le_sum fun p hp => hB2 p (Finset.mem_sdiff.mp hp).1
  have hsplit : ∑ p ∈ A, (p : ℝ)⁻¹ + ∑ p ∈ B \ A, (p : ℝ)⁻¹ = ∑ p ∈ B, (p : ℝ)⁻¹ := by
    rw [add_comm, Finset.sum_sdiff hAB]
  have hdiff_ge : (d / 2) * ∑ p ∈ B, (p : ℝ)⁻¹ ≤ ∑ p ∈ B \ A, (p : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hsumB_le (by positivity)).trans hsumDiff_ge
  linarith

private lemma collision_inv_sum {B W : Finset ℕ} {R x w : ℝ}
    (hR : 0 < R) (hx0 : 0 < x) (hx1 : x ≤ 1) (hw : 2 ≤ w)
    (hB : ∀ p ∈ B, R < (p : ℝ) ∧ (p : ℝ) ≤ (1 + x) * R)
    (hWB : W ⊆ B) (hcard : w ^ 2 * (W.card : ℝ) ≤ (B.card : ℝ)) :
    ∑ p ∈ W, (p : ℝ)⁻¹ ≤ (2 / w ^ 2) * ∑ p ∈ B, (p : ℝ)⁻¹ := by
  have hw0 : 0 < w := by linarith
  have hW_le : ∑ p ∈ W, (p : ℝ)⁻¹ ≤ (W.card : ℝ) * R⁻¹ := by
    calc ∑ p ∈ W, (p : ℝ)⁻¹ ≤ ∑ _p ∈ W, R⁻¹ :=
          Finset.sum_le_sum fun p hp => inv_anti₀ hR (hB p (hWB hp)).1.le
      _ = (W.card : ℝ) * R⁻¹ := by simp
  have hB_ge : (B.card : ℝ) * (2 * R)⁻¹ ≤ ∑ p ∈ B, (p : ℝ)⁻¹ := by
    have h2R : 0 < (1 + x) * R := by positivity
    have hinv_ge : (2 * R)⁻¹ ≤ ((1 + x) * R)⁻¹ := by
      apply inv_anti₀ h2R; nlinarith
    calc (B.card : ℝ) * (2 * R)⁻¹
        ≤ (B.card : ℝ) * ((1 + x) * R)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_ge (Nat.cast_nonneg _)
      _ = ∑ _p ∈ B, ((1 + x) * R)⁻¹ := by simp
      _ ≤ ∑ p ∈ B, (p : ℝ)⁻¹ :=
          Finset.sum_le_sum fun p hp => inv_anti₀ (lt_trans hR (hB p hp).1) (hB p hp).2
  have hcard' : (W.card : ℝ) ≤ (B.card : ℝ) / w ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hw0)).mpr (by linarith)
  calc ∑ p ∈ W, (p : ℝ)⁻¹
      ≤ (W.card : ℝ) * R⁻¹ := hW_le
    _ ≤ ((B.card : ℝ) / w ^ 2) * R⁻¹ := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = (2 / w ^ 2) * ((B.card : ℝ) * (2 * R)⁻¹) := by field_simp
    _ ≤ (2 / w ^ 2) * ∑ p ∈ B, (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hB_ge (by positivity)

private lemma piFinset_inv_sum {M : ℕ} {J : Fin M → Finset ℕ}
    (hdisj : Pairwise fun i j : Fin M => Disjoint (J i) (J j))
    (A : Fin M → Finset (Finset ℕ))
    (hA : ∀ i : Fin M, ∀ s ∈ A i, s ⊆ J i) :
    ∑ f ∈ Fintype.piFinset A, (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹ =
      ∏ i : Fin M, ∑ s ∈ A i, (∏ p ∈ s, (p : ℝ))⁻¹ := by
  have hprod : ∀ f ∈ Fintype.piFinset A,
      (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹ = ∏ i : Fin M, (∏ p ∈ f i, (p : ℝ))⁻¹ := by
    intro f hf
    rw [Finset.prod_biUnion, Finset.prod_inv_distrib]
    intro i _ j _ hij
    have hfi : f i ⊆ J i := hA i (f i) ((Fintype.mem_piFinset.mp hf) i)
    have hfj : f j ⊆ J j := hA j (f j) ((Fintype.mem_piFinset.mp hf) j)
    exact Disjoint.mono hfi hfj (hdisj hij)
  rw [Finset.sum_congr rfl hprod]
  exact (Finset.prod_univ_sum (t := A) (f := fun _ s => (∏ p ∈ s, (p : ℝ))⁻¹)).symm

private lemma piFinset_subset_prod_le {M : ℕ} {J : Fin M → Finset ℕ}
    (hdisj : Pairwise fun i j : Fin M => Disjoint (J i) (J j))
    (A B : Fin M → Finset (Finset ℕ))
    (hA : ∀ i, ∀ s ∈ A i, s ⊆ J i) (hB : ∀ i, ∀ s ∈ B i, s ⊆ J i)
    (c : Fin M → ℝ)
    (hle : ∀ i, ∑ s ∈ A i, (∏ p ∈ s, (p : ℝ))⁻¹ ≤ c i * ∑ s ∈ B i, (∏ p ∈ s, (p : ℝ))⁻¹) :
    ∑ f ∈ Fintype.piFinset A, (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹ ≤
      (∏ i : Fin M, c i) * ∑ f ∈ Fintype.piFinset B, (∏ p ∈ Finset.univ.biUnion f, (p : ℝ))⁻¹ := by
  rw [piFinset_inv_sum hdisj A hA, piFinset_inv_sum hdisj B hB, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact Finset.sum_nonneg fun s _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _)
  · intro i _
    exact hle i

private lemma bin_geometry {z w x : ℝ} (hw1 : 1 < w) (hx0 : 0 < x)
    (hzw : (1 + x) * w < z) :
    let M := ⌈Real.log (z / w) / Real.log (1 + x)⌉₊
    let δl := Real.log (z / w) / (M : ℝ)
    let lo := fun i : ℕ => w * Real.exp (i * δl)
    let lab := fun p : ℕ => min (M - 1) (⌈Real.log ((p : ℝ) / w) / δl⌉₊ - 1)
    let J := fun i : ℕ => Nat.primesLE ⌊w * Real.exp ((i + 1) * δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
    let P := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
    0 < M ∧ 0 < δl ∧ δl ≤ Real.log (1 + x) ∧ Real.exp δl ≤ 1 + x ∧ δl ≤ x ∧
    (∀ p ∈ P, lab p < M ∧ p ∈ J (lab p)) ∧
    (∀ i < M, ∀ p ∈ J i, p ∈ P ∧ lab p = i ∧ lo i < (p : ℝ) ∧ (p : ℝ) ≤ lo i * Real.exp δl) ∧
    (∀ i < M, ∀ j < M, i < j → ∀ p ∈ J i, ∀ q ∈ J j, p < q) := by
  dsimp only
  set M := ⌈Real.log (z / w) / Real.log (1 + x)⌉₊
  set δl := Real.log (z / w) / (M : ℝ)
  set lo := fun i : ℕ => w * Real.exp (i * δl)
  set lab := fun p : ℕ => min (M - 1) (⌈Real.log ((p : ℝ) / w) / δl⌉₊ - 1)
  set J := fun i : ℕ => Nat.primesLE ⌊w * Real.exp ((i + 1) * δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  set P := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by nlinarith
  have h1x : 1 < 1 + x := by linarith
  have hlog1x : 0 < Real.log (1 + x) := Real.log_pos h1x
  have hzw1 : 1 + x < z / w := (lt_div_iff₀ hw0).mpr hzw
  have hlogzw : Real.log (1 + x) < Real.log (z / w) := Real.log_lt_log (by positivity) hzw1
  have hq1 : 1 < Real.log (z / w) / Real.log (1 + x) := (one_lt_div hlog1x).mpr hlogzw
  have hM_ge : Real.log (z / w) / Real.log (1 + x) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_pos : 0 < M := by exact_mod_cast hM_pos_r
  have hlogzw_pos : 0 < Real.log (z / w) := lt_trans hlog1x hlogzw
  have hδl_pos : 0 < δl := div_pos hlogzw_pos hM_pos_r
  have hδl_le : δl ≤ Real.log (1 + x) := by
    dsimp [δl]
    rw [div_le_iff₀ hM_pos_r]
    have := (div_le_iff₀ hlog1x).mp hM_ge
    linarith
  have hexp_δl : Real.exp δl ≤ 1 + x := by
    calc Real.exp δl ≤ Real.exp (Real.log (1 + x)) := Real.exp_le_exp.mpr hδl_le
      _ = 1 + x := Real.exp_log (by positivity)
  have hδl_le_x : δl ≤ x := by
    have h1 : Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hMδl : (M : ℝ) * δl = Real.log (z / w) := by
    dsimp [δl]; field_simp [hM_pos_r.ne']
  have hJ_bounds : ∀ i < M, ∀ p ∈ J i,
      p ∈ P ∧ lab p = i ∧ lo i < (p : ℝ) ∧ (p : ℝ) ≤ lo i * Real.exp δl := by
    intro i hi p hp
    obtain ⟨hp_hi, hp_nlo⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp_le_hi, hp_prime⟩ := Nat.mem_primesLE.mp hp_hi
    have hp_gt_lo_nat : ⌊lo i⌋₊ < p := by
      by_contra hle
      exact hp_nlo (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_lt hle, hp_prime⟩)
    have hlo_lt_p : lo i < (p : ℝ) := by
      have h1 : lo i < (⌊lo i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (lo i)
      have h2 : (⌊lo i⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt_lo_nat
      linarith
    have hp_le_hi_r : (p : ℝ) ≤ w * Real.exp (((i : ℝ) + 1) * δl) := by
      have h1 : (p : ℝ) ≤ (⌊w * Real.exp (((i : ℝ) + 1) * δl)⌋₊ : ℝ) := by exact_mod_cast hp_le_hi
      exact h1.trans (Nat.floor_le (by positivity))
    have hhi_eq : w * Real.exp (((i : ℝ) + 1) * δl) = lo i * Real.exp δl := by
      dsimp [lo]; rw [add_mul, one_mul, Real.exp_add]; ring
    have hp_le_hi' : (p : ℝ) ≤ lo i * Real.exp δl := by rwa [← hhi_eq]
    have hhi_le_z : w * Real.exp (((i : ℝ) + 1) * δl) ≤ z := by
      have hi1 : ((i : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hi
      calc w * Real.exp (((i : ℝ) + 1) * δl)
          ≤ w * Real.exp ((M : ℝ) * δl) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi1 hδl_pos.le)) hw0.le
        _ = w * Real.exp (Real.log (z / w)) := by rw [hMδl]
        _ = w * (z / w) := by rw [Real.exp_log (div_pos hz0 hw0)]
        _ = z := mul_div_cancel₀ z hw0.ne'
    have hp_le_z : p ≤ ⌊z⌋₊ := Nat.le_floor (hp_le_hi_r.trans hhi_le_z)
    have hw_le_lo : w ≤ lo i := by
      dsimp [lo]
      have h1 : 1 ≤ Real.exp ((i : ℝ) * δl) := Real.one_le_exp (by positivity)
      nlinarith
    have hp_gt_w : ⌊w⌋₊ < p := lt_of_le_of_lt (Nat.floor_mono hw_le_lo) hp_gt_lo_nat
    have hpP : p ∈ P := Finset.mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hp_le_z, hp_prime⟩,
       fun h => Nat.not_lt.mpr (Nat.mem_primesLE.mp h).1 hp_gt_w⟩
    have hdiv_lo : Real.exp ((i : ℝ) * δl) < (p : ℝ) / w := by
      rw [lt_div_iff₀ hw0]; dsimp [lo] at hlo_lt_p; linarith
    have hdiv_hi : (p : ℝ) / w ≤ Real.exp (((i : ℝ) + 1) * δl) := by
      rw [div_le_iff₀ hw0]; linarith
    have hlog_lo : (i : ℝ) < Real.log ((p : ℝ) / w) / δl := by
      rw [lt_div_iff₀ hδl_pos]
      have := Real.log_lt_log (Real.exp_pos _) hdiv_lo
      rwa [Real.log_exp] at this
    have hlog_hi : Real.log ((p : ℝ) / w) / δl ≤ (i : ℝ) + 1 := by
      rw [div_le_iff₀ hδl_pos]
      have := Real.log_le_log (lt_trans (Real.exp_pos _) hdiv_lo) hdiv_hi
      rwa [Real.log_exp] at this
    have hceil : ⌈Real.log ((p : ℝ) / w) / δl⌉₊ = i + 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by exact_mod_cast hlog_hi)
      · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlog_lo)
    have hlab : lab p = i := by
      dsimp [lab]
      rw [hceil, Nat.add_sub_cancel]
      exact Nat.min_eq_right (by omega)
    exact ⟨hpP, hlab, hlo_lt_p, hp_le_hi'⟩
  have hP_lab : ∀ p ∈ P, lab p < M ∧ p ∈ J (lab p) := by
    intro p hp
    obtain ⟨hpz, hpnw⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp_le_z, hp_prime⟩ := Nat.mem_primesLE.mp hpz
    have hp_gt_w_nat : ⌊w⌋₊ < p := by
      by_contra hle
      exact hpnw (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_lt hle, hp_prime⟩)
    have hw_lt_p : w < (p : ℝ) := by
      have h1 : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
      have h2 : (⌊w⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt_w_nat
      linarith
    have hp_le_zr : (p : ℝ) ≤ z := (by exact_mod_cast hp_le_z : (p : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans (Nat.floor_le hz0.le)
    have hpw_gt1 : 1 < (p : ℝ) / w := (one_lt_div hw0).mpr hw_lt_p
    have hlog_pos : 0 < Real.log ((p : ℝ) / w) / δl := div_pos (Real.log_pos hpw_gt1) hδl_pos
    have hlog_le_M : Real.log ((p : ℝ) / w) / δl ≤ (M : ℝ) := by
      rw [div_le_iff₀ hδl_pos, hMδl]
      exact Real.log_le_log (div_pos (lt_trans hw0 hw_lt_p) hw0) (div_le_div_of_nonneg_right hp_le_zr hw0.le)
    set c := ⌈Real.log ((p : ℝ) / w) / δl⌉₊
    have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hlog_pos)
    have hc_le_M : c ≤ M := Nat.ceil_le.mpr hlog_le_M
    have hlab_eq : lab p = c - 1 := by
      dsimp [lab]
      exact Nat.min_eq_right (by omega)
    have hlab_lt : lab p < M := by omega
    have hcast_pred : ((lab p : ℝ) + 1) = (c : ℝ) := by
      rw [hlab_eq]; exact_mod_cast Nat.sub_add_cancel hc_pos
    have hceil_lt : (lab p : ℝ) < Real.log ((p : ℝ) / w) / δl := by
      have h2 : ((c - 1 : ℕ) : ℝ) < Real.log ((p : ℝ) / w) / δl := by
        by_contra hle
        have := Nat.ceil_le.mpr (not_lt.mp hle)
        omega
      rwa [hlab_eq]
    have hceil_le : Real.log ((p : ℝ) / w) / δl ≤ (lab p : ℝ) + 1 := by
      rw [hcast_pred]; exact Nat.le_ceil _
    have hlo_lt_p : lo (lab p) < (p : ℝ) := by
      have h1 := (lt_div_iff₀ hδl_pos).mp hceil_lt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (div_pos (lt_trans hw0 hw_lt_p) hw0)] at h2
      dsimp [lo]; exact (lt_div_iff₀ hw0).mp h2 |>.trans_eq (by ring) |> fun h => by linarith
    have hp_le_hi : (p : ℝ) ≤ w * Real.exp (((lab p : ℝ) + 1) * δl) := by
      have h1 := (div_le_iff₀ hδl_pos).mp hceil_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos (lt_trans hw0 hw_lt_p) hw0)] at h2
      exact (div_le_iff₀ hw0).mp h2 |> fun h => by linarith
    have hp_mem_J : p ∈ J (lab p) := by
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hp_le_hi, hp_prime⟩, ?_⟩
      intro hmem
      have hle := (Nat.mem_primesLE.mp hmem).1
      have hle_r : (p : ℝ) ≤ lo (lab p) :=
        (by exact_mod_cast hle : (p : ℝ) ≤ (⌊lo (lab p)⌋₊ : ℝ)).trans (Nat.floor_le (by dsimp [lo]; positivity))
      linarith
    exact ⟨hlab_lt, hp_mem_J⟩
  have hlt_J : ∀ i < M, ∀ j < M, i < j → ∀ p ∈ J i, ∀ q ∈ J j, p < q := by
    intro i hi j hj hij p hp q hq
    have hp_hi := (hJ_bounds i hi p hp).2.2.2
    have hq_lo := (hJ_bounds j hj q hq).2.2.1
    have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hij
    have h1 : lo i * Real.exp δl ≤ lo j := by
      dsimp [lo]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hw0.le
      apply Real.exp_le_exp.mpr
      nlinarith
    have hlt_r : (p : ℝ) < (q : ℝ) := lt_of_le_of_lt (hp_hi.trans h1) hq_lo
    exact_mod_cast hlt_r
  exact ⟨hM_pos, hδl_pos, hδl_le, hexp_δl, hδl_le_x, hP_lab, hJ_bounds, hlt_J⟩

private lemma list_sort_desc_props (u : Finset ℕ) :
    (u.sort (· ≥ ·)).length = u.card ∧ (u.sort (· ≥ ·)).Nodup ∧
    (u.sort (· ≥ ·)).Pairwise (· > ·) ∧ (∀ p, p ∈ u.sort (· ≥ ·) ↔ p ∈ u) ∧
    ((u.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = u.val := by
  have hlen : (u.sort (· ≥ ·)).length = u.card := Finset.length_sort (· ≥ ·)
  have hnd : (u.sort (· ≥ ·)).Nodup := u.sort_nodup (· ≥ ·)
  have hmem : ∀ p, p ∈ u.sort (· ≥ ·) ↔ p ∈ u := fun p => Finset.mem_sort (· ≥ ·)
  have hpge : (u.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort u (· ≥ ·)
  have hpne : (u.sort (· ≥ ·)).Pairwise (· ≠ ·) := hnd
  have hpgt : (u.sort (· ≥ ·)).Pairwise (· > ·) := by
    refine (List.pairwise_and_iff.mpr ⟨hpge, hpne⟩).imp ?_
    intro a b ⟨hge, hne⟩
    exact lt_of_le_of_ne hge hne.symm
  have hval : ((u.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = u.val := by
    apply Multiset.ext.mpr
    intro p
    rw [Multiset.coe_count, List.Nodup.count hnd]
    by_cases hp : p ∈ u
    · have hp' : p ∈ u.sort (· ≥ ·) := (hmem p).mpr hp
      rw [if_pos hp', Multiset.count_eq_one_of_mem u.nodup hp]
    · have hp' : p ∉ u.sort (· ≥ ·) := fun h => hp ((hmem p).mp h)
      rw [if_neg hp', Multiset.count_eq_zero.mpr hp]
  exact ⟨hlen, hnd, hpgt, hmem, hval⟩

private lemma filter_ge_eq_take_of_pairwise_gt (u : Finset ℕ) (j : ℕ)
    (hj : j < (u.sort (· ≥ ·)).length) :
    u.filter ((u.sort (· ≥ ·))[j] ≤ ·) = ((u.sort (· ≥ ·)).take (j + 1)).toFinset ∧
    (u.filter ((u.sort (· ≥ ·))[j] ≤ ·)).card = j + 1 := by
  obtain ⟨_, hnd, hpgt, hmem, _⟩ := list_sort_desc_props u
  set ls := u.sort (· ≥ ·)
  have htake_nd : (ls.take (j + 1)).Nodup := hnd.take
  have heq : u.filter (ls[j] ≤ ·) = (ls.take (j + 1)).toFinset := by
    ext q
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hqu, hle⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem q).mpr hqu)
      have hij : i ≤ j := by
        by_contra hnot
        have hji : j < i := by omega
        have hgt : ls[j] > ls[i] := List.pairwise_iff_getElem.mp hpgt j i hj hi hji
        omega
      rw [List.mem_iff_getElem]
      refine ⟨i, by rw [List.length_take]; omega, ?_⟩
      simp only [List.getElem_take]
    · intro hq
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hq
      have hi_lt : i < j + 1 := lt_of_lt_of_le hi (List.length_take_le _ _)
      have hi_len : i < ls.length := by omega
      have hqi : ls[i] = q := by simpa [List.getElem_take] using hget
      subst hqi
      refine ⟨(hmem _).mp (List.getElem_mem hi_len), ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi_lt) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hpgt i j hi_len hj hlt)
  have hcard : (u.filter (ls[j] ≤ ·)).card = j + 1 := by
    rw [heq, List.toFinset_card_of_nodup htake_nd, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hj)]
  exact ⟨heq, hcard⟩

private lemma list_perm_eq_of_pairwise_ge {l₁ l₂ : List ℕ}
    (hp : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≥ ·)) (h2 : l₂.Pairwise (· ≥ ·)) :
    l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) h1 h2

private lemma list_take_succ_eq_append {l : List ℕ} {m : ℕ} (hm : m < l.length) :
    l.take (m + 1) = l.take m ++ [l[m]] := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_append, List.length_take, List.length_singleton]
    omega
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_append]
    have hlen : (l.take m).length = m := by rw [List.length_take]; omega
    have hi_le : i ≤ m := by rw [List.length_take] at hi1; omega
    rcases eq_or_lt_of_le hi_le with hEq | hlt
    · rw [dif_neg (by omega)]
      simp only [hEq, hlen, Nat.sub_self, List.getElem_singleton]
    · rw [dif_pos (by omega), List.getElem_take]

private lemma sum_toFinset_take_eq {l : List ℕ} (hnd : l.Nodup) (f : ℕ → ℝ) (m : ℕ) (hm : m ≤ l.length) :
    ∑ p ∈ (l.take m).toFinset, f p = ∑ t ∈ Finset.range m, f (l.getD t 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < l.length := by omega
    have htake : l.take (m + 1) = l.take m ++ [l[m]] := list_take_succ_eq_append hm'
    have hnotmem : l[m] ∉ (l.take m).toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hi_lt : i < m := lt_of_lt_of_le hi (List.length_take_le _ _)
      have hi_len : i < l.length := by omega
      have heq : l[i] = l[m] := by simpa [List.getElem_take] using hget
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi_len⟩) (a₂ := ⟨m, hm'⟩) heq
      have : i = m := Fin.mk.inj this
      omega
    have htf : (l.take (m + 1)).toFinset = insert l[m] (l.take m).toFinset := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_insert, htake, List.mem_append, List.mem_singleton, or_comm]
    rw [htf, Finset.sum_insert hnotmem, ih (by omega), Finset.sum_range_succ,
      List.getD_eq_getElem _ _ hm', add_comm]

private lemma search_count_ge_aux {ls : List ℕ} {G₀ k B w c : ℝ}
    {e : ℕ → ℝ} {search : ℕ → Prop}
    (hG0_lo : (19 / 10 : ℝ) * B ≤ G₀)
    (hw_le_G0 : w ≤ G₀) (hw1 : 1 < w)
    (he_nn : ∀ p ∈ ls, 0 ≤ e p)
    (he_le_B : ∀ p ∈ ls, e p ≤ B)
    (he_nonsearch : ∀ p ∈ ls, ¬ search p → e p ≤ w ^ ((1 : ℝ) / 4) + 1)
    (hstep_even : ∀ j (hj : j < ls.length), Even (j + 1) →
      2 * e ls[j] ≤ G₀ - ∑ t ∈ Finset.range (j + 1), e (ls.getD t 0))
    (hdesc : ∀ i j (hi : i < ls.length) (hj : j < ls.length), i < j → e ls[j] ≤ e ls[i])
    (hGr : G₀ - ∑ t ∈ Finset.range ls.length, e (ls.getD t 0) ≤ k)
    (hlen : (ls.length : ℝ) ≤ 2 * c * Real.log w)
    (hsmall : k + 2 * c * Real.log w * (w ^ ((1 : ℝ) / 4) + 1) ≤ w ^ ((1 : ℝ) / 2)) :
    Real.log w / (2 * Real.log 3) ≤ ((ls.countP (fun p => decide (search p)) : ℕ) : ℝ) := by
  let G : ℕ → ℝ := fun j => G₀ - ∑ t ∈ Finset.range j, e (ls.getD t 0)
  have hG_step : ∀ j (hj : j < ls.length), G j = G (j + 1) + e ls[j] := by
    intro j hj
    dsimp [G]
    rw [Finset.sum_range_succ, List.getD_eq_getElem _ _ hj]
    ring
  have hG_mul3 : ∀ j (hj : j < ls.length), G j ≤ 3 * G (j + 1) := by
    intro j hj
    have hstep := hG_step j hj
    have hej_nn : 0 ≤ e ls[j] := he_nn ls[j] (List.getElem_mem hj)
    by_cases hev : Even (j + 1)
    · have h2e : 2 * e ls[j] ≤ G (j + 1) := hstep_even j hj hev
      linarith
    · rcases eq_or_ne j 0 with rfl | hj0
      · have hB0 := he_le_B ls[0] (List.getElem_mem hj)
        have hG0_eq : G 0 = G₀ := by simp [G]
        have hG1 : G 1 = G₀ - e ls[0] := by linarith
        linarith
      · have hjm : j - 1 < ls.length := by omega
        have hj_eq : j - 1 + 1 = j := by omega
        have hev_prev : Even (j - 1 + 1) := by
          rw [hj_eq]
          rcases Nat.even_or_odd j with h | h
          · exact h
          · exact False.elim (hev (by obtain ⟨m, hm⟩ := h; exact ⟨m + 1, by omega⟩))
        have h2e_prev := hstep_even (j - 1) hjm hev_prev
        rw [hj_eq] at h2e_prev
        have hmono : e ls[j] ≤ e ls[j - 1] := hdesc (j - 1) j hjm hj (by omega)
        change 2 * e ls[j - 1] ≤ G j at h2e_prev
        linarith
  have hind : ∀ m ≤ ls.length,
      G (ls.length - m) ≤ (3 : ℝ) ^ ((ls.drop (ls.length - m)).countP (fun p => decide (search p))) *
        (G ls.length + (((ls.drop (ls.length - m)).countP (fun p => decide (¬ search p)) : ℕ) : ℝ) *
          (w ^ ((1 : ℝ) / 4) + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.drop_length, List.countP_nil, pow_zero, one_mul,
        Nat.cast_zero, zero_mul, add_zero, le_refl]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      set j := ls.length - (m + 1)
      have hj : j < ls.length := by omega
      have hj1 : ls.length - m = j + 1 := by omega
      rw [hj1] at hprev
      have hdrop : ls.drop j = ls[j] :: ls.drop (j + 1) := List.drop_eq_getElem_cons hj
      rw [hdrop]
      by_cases hs : search ls[j]
      · rw [List.countP_cons, List.countP_cons]
        simp only [hs, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_true, ite_false, add_zero, pow_succ']
        have h3 := hG_mul3 j hj
        linarith only [h3, hprev]
      · rw [List.countP_cons, List.countP_cons]
        simp only [hs, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true,
          ite_false, ite_true, add_zero]
        have hstep := hG_step j hj
        have he_ns : e ls[j] ≤ w ^ ((1 : ℝ) / 4) + 1 := he_nonsearch ls[j] (List.getElem_mem hj) hs
        have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((ls.drop (j + 1)).countP (fun p => decide (search p))) :=
          one_le_pow₀ (by norm_num)
        have hns_nn : (0 : ℝ) ≤ w ^ ((1 : ℝ) / 4) + 1 := by positivity
        push_cast
        nlinarith only [hstep, hprev, he_ns, hpow_ge1, hns_nn]
  have h0 := hind ls.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at h0
  have hG0_eq : G 0 = G₀ := by simp [G]
  rw [hG0_eq] at h0
  have hns_le : ((ls.countP (fun p => decide (¬ search p)) : ℕ) : ℝ) ≤ 2 * c * Real.log w := by
    have h1 : ls.countP (fun p => decide (¬ search p)) ≤ ls.length := List.countP_le_length
    exact (by exact_mod_cast h1 : ((ls.countP _ : ℕ) : ℝ) ≤ (ls.length : ℝ)).trans hlen
  have hns_nn : (0 : ℝ) ≤ w ^ ((1 : ℝ) / 4) + 1 := by positivity
  have hbracket : G ls.length + ((ls.countP (fun p => decide (¬ search p)) : ℕ) : ℝ) *
      (w ^ ((1 : ℝ) / 4) + 1) ≤ w ^ ((1 : ℝ) / 2) := by
    calc G ls.length + ((ls.countP (fun p => decide (¬ search p)) : ℕ) : ℝ) * (w ^ ((1 : ℝ) / 4) + 1)
        ≤ k + (2 * c * Real.log w) * (w ^ ((1 : ℝ) / 4) + 1) :=
          add_le_add hGr (mul_le_mul_of_nonneg_right hns_le hns_nn)
      _ ≤ w ^ ((1 : ℝ) / 2) := hsmall
  have hw0 : 0 < w := by linarith
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ (ls.countP (fun p => decide (search p))) := by positivity
  have hmain : w ≤ (3 : ℝ) ^ (ls.countP (fun p => decide (search p))) * w ^ ((1 : ℝ) / 2) := by
    calc w ≤ G₀ := hw_le_G0
      _ ≤ (3 : ℝ) ^ (ls.countP (fun p => decide (search p))) *
            (G ls.length + ((ls.countP (fun p => decide (¬ search p)) : ℕ) : ℝ) * (w ^ ((1 : ℝ) / 4) + 1)) := h0
      _ ≤ (3 : ℝ) ^ (ls.countP (fun p => decide (search p))) * w ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hbracket hpow_pos.le
  have hlog := Real.log_le_log hw0 hmain
  rw [Real.log_mul hpow_pos.ne' (Real.rpow_pos_of_pos hw0 _).ne', Real.log_pow, Real.log_rpow hw0] at hlog
  rw [div_le_iff₀ (show (0 : ℝ) < 2 * Real.log 3 by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity)]
  linarith

private lemma box_mem_T_of_reg {P : Finset ℕ} {lab : ℕ → ℕ} {e : ℕ → ℝ} {g : Finset ℕ → ℝ}
    {G₀ k c x B w δl : ℝ}
    (hc : 1 ≤ c) (hx0 : 0 < x) (h2cx : 2 * c * x ≤ 1)
    (hlw1 : 1 ≤ Real.log w) (hlogB_le : Real.log B ≤ 2 * Real.log w) (hB1 : 1 ≤ B)
    (hδl_pos : 0 < δl) (hδl_le_x : δl ≤ x)
    (hg_eq : ∀ s ⊆ P, g s = G₀ - ∑ p ∈ s, e p)
    (habs_e : ∀ p ∈ P, ∀ q ∈ P, lab p = lab q → |e p - e q| ≤ δl / Real.log w)
    (hlab_mono : ∀ p ∈ P, ∀ q ∈ P, q < p → lab q ≤ lab p)
    {u u' : Finset ℕ} (huP : u ⊆ P) (hu'P : u' ⊆ P)
    (hgu : g u ≤ k) (hcard : (u.card : ℝ) ≤ c * Real.log B)
    (hclr_u : ∀ p ∈ u, Even (u.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) + 20 * c * x < g (u.filter (p ≤ ·)))
    (hmap : u'.val.map lab = u.val.map lab) :
    (∀ p' ∈ u', Even (u'.filter (p' ≤ ·)).card → max (2 * e p') (e p' + 2) ≤ g (u'.filter (p' ≤ ·))) ∧
    g u' ≤ k + 1 := by
  obtain ⟨hlen, hnd, hpgt, hmem, hval⟩ := list_sort_desc_props u
  obtain ⟨hlen', hnd', hpgt', hmem', hval'⟩ := list_sort_desc_props u'
  set ls := u.sort (· ≥ ·)
  set ls' := u'.sort (· ≥ ·)
  have hls_ge : (ls.map lab).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hpgt
    intro a b ha hb hab
    exact hlab_mono a (huP ((hmem a).mp ha)) b (huP ((hmem b).mp hb)) hab
  have hls'_ge : (ls'.map lab).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hpgt'
    intro a b ha hb hab
    exact hlab_mono a (hu'P ((hmem' a).mp ha)) b (hu'P ((hmem' b).mp hb)) hab
  have hperm : (ls'.map lab).Perm (ls.map lab) := by
    rw [← Multiset.coe_eq_coe]
    change ((ls' : Multiset ℕ).map lab) = ((ls : Multiset ℕ).map lab)
    rw [hval', hval, hmap]
  have hlab_eq : ls'.map lab = ls.map lab := list_perm_eq_of_pairwise_ge hperm hls'_ge hls_ge
  have hlen_eq : ls'.length = ls.length := by
    have := congrArg List.length hlab_eq
    simpa only [List.length_map] using this
  have hlab_at : ∀ j (hj : j < ls'.length), lab ls'[j] = lab (ls[j]'(by omega)) := by
    intro j hj
    have h1 := congrArg (fun l => l[j]?) hlab_eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show j < ls.length by omega)] at h1
    exact Option.some.inj h1
  have hlw_pos : 0 < Real.log w := by linarith
  have hprefix_diff : ∀ m ≤ ls'.length,
      |g (ls'.take m).toFinset - g (ls.take m).toFinset| ≤ 2 * c * x := by
    intro m hm
    have hs' : (ls'.take m).toFinset ⊆ P := fun q hq =>
      hu'P ((hmem' q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq)))
    have hs : (ls.take m).toFinset ⊆ P := fun q hq =>
      huP ((hmem q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq)))
    rw [hg_eq _ hs', hg_eq _ hs, sum_toFinset_take_eq hnd' e m hm,
      sum_toFinset_take_eq hnd e m (by omega)]
    have heq_sub : G₀ - ∑ t ∈ Finset.range m, e (ls'.getD t 0) -
        (G₀ - ∑ t ∈ Finset.range m, e (ls.getD t 0)) =
        ∑ t ∈ Finset.range m, (e (ls.getD t 0) - e (ls'.getD t 0)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [heq_sub]
    have hm_le : (m : ℝ) ≤ c * Real.log B := by
      have h1 : (m : ℝ) ≤ (u.card : ℝ) := by exact_mod_cast (show m ≤ u.card by omega)
      exact h1.trans hcard
    calc |∑ t ∈ Finset.range m, (e (ls.getD t 0) - e (ls'.getD t 0))|
        ≤ ∑ t ∈ Finset.range m, |e (ls.getD t 0) - e (ls'.getD t 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range m, (δl / Real.log w) := by
          apply Finset.sum_le_sum
          intro t ht
          have htm : t < m := Finset.mem_range.mp ht
          have ht' : t < ls'.length := by omega
          have ht0 : t < ls.length := by omega
          rw [List.getD_eq_getElem _ _ ht0, List.getD_eq_getElem _ _ ht']
          exact habs_e _ (huP ((hmem _).mp (List.getElem_mem ht0)))
            _ (hu'P ((hmem' _).mp (List.getElem_mem ht'))) (hlab_at t ht').symm
      _ = (m : ℝ) * (δl / Real.log w) := by simp
      _ ≤ (c * Real.log B) * (x / Real.log w) := by
          apply mul_le_mul hm_le (div_le_div_of_nonneg_right hδl_le_x hlw_pos.le) (by positivity)
            (mul_nonneg (by linarith) (Real.log_nonneg hB1))
      _ ≤ (c * (2 * Real.log w)) * (x / Real.log w) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogB_le (by linarith)) (by positivity)
      _ = 2 * c * x := by field_simp [hlw_pos.ne']
  constructor
  · intro p' hp' hev'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem' p').mpr hp')
    have hj_ls : j < ls.length := by omega
    obtain ⟨hfilt', hcard'⟩ := filter_ge_eq_take_of_pairwise_gt u' j hj
    obtain ⟨hfilt, hcard⟩ := filter_ge_eq_take_of_pairwise_gt u j hj_ls
    rw [hcard'] at hev'
    have hev : Even (u.filter (ls[j] ≤ ·)).card := by rwa [hcard]
    have hclr := hclr_u ls[j] ((hmem _).mp (List.getElem_mem hj_ls)) hev
    have hdiff_g := (abs_le.mp (hprefix_diff (j + 1) (Nat.succ_le_of_lt hj))).1
    rw [← hfilt', ← hfilt] at hdiff_g
    have hdiff_e := (abs_le.mp (habs_e _ (hu'P ((hmem' _).mp (List.getElem_mem hj)))
      _ (huP ((hmem _).mp (List.getElem_mem hj_ls))) (hlab_at j hj))).2
    have hδlw : δl / Real.log w ≤ x := (div_le_self hδl_pos.le hlw1).trans hδl_le_x
    have hmax_le : max (2 * e ls'[j]) (e ls'[j] + 2) ≤ max (2 * e ls[j]) (e ls[j] + 2) + 2 * x := by
      apply max_le
      · have := le_max_left (2 * e ls[j]) (e ls[j] + 2); linarith
      · have := le_max_right (2 * e ls[j]) (e ls[j] + 2); linarith
    have hcx : 2 * x ≤ 2 * c * x := by nlinarith
    linarith
  · have htake' : (ls'.take ls'.length).toFinset = u' := by
      rw [List.take_length]; ext q; exact (List.mem_toFinset).trans (hmem' q)
    have htake : (ls.take ls'.length).toFinset = u := by
      rw [hlen_eq, List.take_length]; ext q; exact (List.mem_toFinset).trans (hmem q)
    have hdiff := (abs_le.mp (hprefix_diff ls'.length le_rfl)).2
    rw [htake', htake] at hdiff
    linarith

private lemma own_unique_of_collision {J : Finset ℕ} {al : ℚ → ℕ → Prop} {ht : ℚ → Prop}
    {w d : ℝ} (hw2 : 2 ≤ w) (hd1 : d ≤ 1 / 4) (hJpos : 0 < J.card)
    (hcoll : ∀ r s : ℚ, ht r → ht s → r ≠ s →
      ∀ W : Finset ℕ, (∀ p ∈ W, p ∈ J ∧ al r p ∧ al s p) →
        w ^ 2 * (W.card : ℝ) ≤ (J.card : ℝ))
    {r s : ℚ} (hr_ht : ht r) (hs_ht : ht s)
    (hr_card : (1 - d) * (J.card : ℝ) ≤ ((J.filter (al r)).card : ℝ))
    (hs_card : (1 - d) * (J.card : ℝ) ≤ ((J.filter (al s)).card : ℝ)) :
    r = s := by
  by_contra hne
  have hc := hcoll r s hr_ht hs_ht hne (J.filter (fun p => al r p ∧ al s p))
    (fun p hp => by obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp; exact ⟨h1, h2, h3⟩)
  have hinter_eq : J.filter (al r) ∩ J.filter (al s) = J.filter (fun p => al r p ∧ al s p) := by
    ext p; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  have hunion_le : (J.filter (al r) ∪ J.filter (al s)).card ≤ J.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hcard_eq := Finset.card_union_add_card_inter (J.filter (al r)) (J.filter (al s))
  rw [hinter_eq] at hcard_eq
  have h1 : ((J.filter (al r)).card : ℝ) + ((J.filter (al s)).card : ℝ) ≤
      (J.card : ℝ) + ((J.filter (fun p => al r p ∧ al s p)).card : ℝ) := by
    have : (J.filter (al r)).card + (J.filter (al s)).card ≤
        J.card + (J.filter (fun p => al r p ∧ al s p)).card := by omega
    exact_mod_cast this
  have hJpos_r : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJpos
  have h12 : (1 / 2 : ℝ) * (J.card : ℝ) ≤ ((J.filter (fun p => al r p ∧ al s p)).card : ℝ) := by
    nlinarith only [h1, hr_card, hs_card, hd1, hJpos_r]
  have hwsq : (4 : ℝ) ≤ w ^ 2 := by nlinarith only [hw2]
  nlinarith only [hc, h12, hwsq, hJpos_r]

private lemma box_bijection_aux {M : ℕ} {P : Finset ℕ} {lab : ℕ → ℕ} {J : ℕ → Finset ℕ}
    (hP_lab : ∀ p ∈ P, lab p < M ∧ p ∈ J (lab p))
    (hJ_mem : ∀ i < M, ∀ p ∈ J i, p ∈ P ∧ lab p = i)
    (t : Multiset ℕ) (htM : ∀ i ∈ t, i < M) :
    let Box := P.powerset.filter (fun u => u.val.map lab = t)
    let Sels := Fintype.piFinset (fun i : Fin M => (J i.1).powersetCard (t.count i.1))
    let comb : (Fin M → Finset ℕ) → Finset ℕ := fun f => Finset.univ.biUnion f
    (∀ f ∈ Sels, comb f ∈ Box) ∧
    (∀ u ∈ Box, ∃ f ∈ Sels, comb f = u) ∧
    (∀ f₁ ∈ Sels, ∀ f₂ ∈ Sels, comb f₁ = comb f₂ → f₁ = f₂) := by
  dsimp only
  set Sels := Fintype.piFinset (fun i : Fin M => (J i.1).powersetCard (t.count i.1))
  let comb : (Fin M → Finset ℕ) → Finset ℕ := fun f => Finset.univ.biUnion f
  have hmem_Sels : ∀ f ∈ Sels, comb f ∈ P.powerset.filter (fun u => u.val.map lab = t) := by
    intro f hf
    have hf' := Fintype.mem_piFinset.mp hf
    have hsub : comb f ⊆ P := by
      intro p hp
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (hJ_mem i.1 i.2 p ((Finset.mem_powersetCard.mp (hf' i)).1 hpi)).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    apply Multiset.ext.mpr
    intro k0
    rw [Multiset.count_map]
    have hfilt_eq : (comb f).filter (fun p => k0 = lab p) =
        if hk0 : k0 < M then f ⟨k0, hk0⟩ else ∅ := by
      ext p
      split_ifs with hk0
      · simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, comb]
        constructor
        · rintro ⟨⟨i, hpi⟩, heq⟩
          have hlab := (hJ_mem i.1 i.2 p ((Finset.mem_powersetCard.mp (hf' i)).1 hpi)).2
          have hi_eq : i = ⟨k0, hk0⟩ := Fin.ext (hlab.symm.trans heq.symm)
          rwa [← hi_eq]
        · intro hp
          refine ⟨⟨⟨k0, hk0⟩, hp⟩, ?_⟩
          exact (hJ_mem k0 hk0 p ((Finset.mem_powersetCard.mp (hf' ⟨k0, hk0⟩)).1 hp)).2.symm
      · simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and, comb]
        rintro ⟨i, hpi⟩ heq
        have hlab := (hJ_mem i.1 i.2 p ((Finset.mem_powersetCard.mp (hf' i)).1 hpi)).2
        exact hk0 (heq ▸ hlab ▸ i.2)
    have hcard_eq : (Multiset.filter (fun p => k0 = lab p) (comb f).val).card =
        ((comb f).filter (fun p => k0 = lab p)).card := rfl
    rw [hcard_eq, hfilt_eq]
    split_ifs with hk0
    · exact (Finset.mem_powersetCard.mp (hf' ⟨k0, hk0⟩)).2
    · simp only [Finset.card_empty]
      symm
      exact Multiset.count_eq_zero.mpr fun hmem => hk0 (htM k0 hmem)
  have hsurj : ∀ u ∈ P.powerset.filter (fun u => u.val.map lab = t), ∃ f ∈ Sels, comb f = u := by
    intro u hu
    obtain ⟨huP, humap⟩ := Finset.mem_filter.mp hu
    have huP' := Finset.mem_powerset.mp huP
    let f : Fin M → Finset ℕ := fun i => u.filter (fun p => lab p = i.1)
    have hf : f ∈ Sels := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro p hp
        obtain ⟨hpu, hlab⟩ := Finset.mem_filter.mp hp
        have hpJ := (hP_lab p (huP' hpu)).2
        rwa [hlab] at hpJ
      · have hc' := congrArg (Multiset.count i.1) humap
        rw [Multiset.count_map] at hc'
        have h1 : (Multiset.filter (fun p => i.1 = lab p) u.val).card = (u.filter (fun p => lab p = i.1)).card := by
          congr 1
          change (u.filter (fun p => i.1 = lab p)).val = (u.filter (fun p => lab p = i.1)).val
          congr 1; ext p; simp [eq_comm]
        rw [← h1, hc']
    refine ⟨f, hf, ?_⟩
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, comb, f]
    constructor
    · rintro ⟨_, hpu, _⟩; exact hpu
    · intro hpu; exact ⟨⟨lab p, (hP_lab p (huP' hpu)).1⟩, hpu, rfl⟩
  have hinj : ∀ f₁ ∈ Sels, ∀ f₂ ∈ Sels, comb f₁ = comb f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ heq
    funext i
    ext p
    have h1 := Fintype.mem_piFinset.mp hf₁
    have h2 := Fintype.mem_piFinset.mp hf₂
    constructor
    · intro hp
      have hpc : p ∈ comb f₂ := heq ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hpc
      have hli := (hJ_mem i.1 i.2 p ((Finset.mem_powersetCard.mp (h1 i)).1 hp)).2
      have hlj := (hJ_mem j.1 j.2 p ((Finset.mem_powersetCard.mp (h2 j)).1 hpj)).2
      have hij : j = i := Fin.ext (hlj.symm.trans hli)
      rwa [← hij]
    · intro hp
      have hpc : p ∈ comb f₁ := heq.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hpc
      have hli := (hJ_mem i.1 i.2 p ((Finset.mem_powersetCard.mp (h2 i)).1 hp)).2
      have hlj := (hJ_mem j.1 j.2 p ((Finset.mem_powersetCard.mp (h1 j)).1 hpj)).2
      have hij : j = i := Fin.ext (hlj.symm.trans hli)
      rwa [← hij]
  exact ⟨hmem_Sels, hsurj, hinj⟩

private lemma box_bad_r_bound {M : ℕ} {P : Finset ℕ} {lab : ℕ → ℕ} {J : ℕ → Finset ℕ}
    {lo : ℕ → ℝ} {e : ℕ → ℝ} {al : ℚ → ℕ → Prop} {ht : ℚ → Prop}
    {w x d C c : ℝ}
    (hw2 : 2 ≤ w) (hx0 : 0 < x) (hx1 : x ≤ 1) (hd0 : 0 < d) (hd1 : d ≤ 1 / 4)
    (h4clw : 4 * c * Real.log w ≤ w)
    (hlo_pos : ∀ i : ℕ, 0 < lo i)
    (hP_lab : ∀ p ∈ P, lab p < M ∧ p ∈ J (lab p))
    (hJ_bounds : ∀ i < M, ∀ p ∈ J i, p ∈ P ∧ lab p = i ∧ lo i < (p : ℝ) ∧ (p : ℝ) ≤ (1 + x) * lo i)
    (hsearch_gt_C : ∀ p ∈ P, Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p) → C < e p)
    (hcoll : ∀ i : ℕ, Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i →
      ∀ r s : ℚ, ht r → ht s → r ≠ s →
        ∀ W : Finset ℕ, (∀ p ∈ W, p ∈ J i ∧ al r p ∧ al s p) →
          w ^ 2 * (W.card : ℝ) ≤ ((J i).card : ℝ))
    (t : Multiset ℕ) (htM : ∀ i ∈ t, i < M)
    (I : Finset (Fin M))
    (hI_def : I = Finset.univ.filter (fun i : Fin M =>
      Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i.1 ∧ 0 < t.count i.1))
    (hI_single : ∀ i ∈ I, t.count i.1 = 1)
    (hI_card_ge : Real.log w / (2 * Real.log 3) ≤ (I.card : ℝ))
    (hI_card_le : (I.card : ℝ) ≤ 2 * c * Real.log w)
    (r : ℚ) (hr_ht : ht r)
    (SubBad : Finset (Finset ℕ))
    (hSub : ∀ u ∈ SubBad, u ∈ P.powerset.filter (fun u => u.val.map lab = t) ∧
      (∀ p ∈ u, C < e p → al r p) ∧
      ¬ (∃ p ∈ u,
          (Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p) ∧
            (ht r ∧ (1 - d) * ((J (lab p)).card : ℝ) ≤ (((J (lab p)).filter (al r)).card : ℝ)) ∧
            (∀ q', (ht q' ∧ (1 - d) * ((J (lab p)).card : ℝ) ≤ (((J (lab p)).filter (al q')).card : ℝ)) → r ≤ q') ∧
            al r p) ∧
          ∀ q0 ∈ u, p < q0 → ∀ q',
            ¬ (Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab q0) ∧
              (ht q' ∧ (1 - d) * ((J (lab q0)).card : ℝ) ≤ (((J (lab q0)).filter (al q')).card : ℝ)) ∧
              (∀ q'', (ht q'' ∧ (1 - d) * ((J (lab q0)).card : ℝ) ≤ (((J (lab q0)).filter (al q'')).card : ℝ)) → q' ≤ q'') ∧
              al q' q0))) :
    ∑ u ∈ SubBad, (∏ p ∈ u, (p : ℝ))⁻¹ ≤
      (w ^ (-(d / (4 * Real.log 3))) + w⁻¹) *
        ∑ u ∈ P.powerset.filter (fun u => u.val.map lab = t), (∏ p ∈ u, (p : ℝ))⁻¹ := by
  set Box := P.powerset.filter (fun u => u.val.map lab = t)
  let own : ℕ → ℚ → Prop := fun i q => ht q ∧ (1 - d) * ((J i).card : ℝ) ≤ (((J i).filter (al q)).card : ℝ)
  let tg : ℕ → ℚ → Prop := fun p q => Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p) ∧
    own (lab p) q ∧ (∀ q', own (lab p) q' → q ≤ q') ∧ al q p
  let tag : Finset ℕ → ℚ → Prop := fun u q => ∃ p ∈ u, tg p q ∧ ∀ q0 ∈ u, p < q0 → ∀ q', ¬ tg q0 q'
  let D : Finset ℕ → ℝ := fun u => ∏ p ∈ u, (p : ℝ)
  have hSub' : SubBad ⊆ Box.filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r) := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hSub u hu
    exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hSub'
    (fun u _ _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _))).trans ?_
  have hw0 : 0 < w := by linarith
  have hJ_mem : ∀ i < M, ∀ p ∈ J i, p ∈ P ∧ lab p = i :=
    fun i hi p hp => ⟨(hJ_bounds i hi p hp).1, (hJ_bounds i hi p hp).2.1⟩
  have hJ_disj : Pairwise fun i j : Fin M => Disjoint (J i.1) (J j.1) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    exact hij (Fin.ext ((hJ_mem i.1 i.2 p hpi).2.symm.trans (hJ_mem j.1 j.2 p hpj).2))
  set Sels := Fintype.piFinset (fun i : Fin M => (J i.1).powersetCard (t.count i.1))
  let comb : (Fin M → Finset ℕ) → Finset ℕ := fun f => Finset.univ.biUnion f
  obtain ⟨hmem_Sels, hsurj, hinj⟩ := box_bijection_aux hP_lab hJ_mem t htM
  have hBox_eq_image : Box = Sels.image comb := by
    ext u
    simp only [Finset.mem_image]
    exact ⟨fun hu => hsurj u hu, fun ⟨f, hf, hfu⟩ => hfu ▸ hmem_Sels f hf⟩
  have hBox_sum : ∑ u ∈ Box, (D u)⁻¹ = ∑ f ∈ Sels, (D (comb f))⁻¹ := by
    rw [hBox_eq_image, Finset.sum_image (fun f₁ hf₁ f₂ hf₂ heq => hinj f₁ hf₁ f₂ hf₂ heq)]
  have hBox_nn : 0 ≤ ∑ f ∈ Sels, (D (comb f))⁻¹ :=
    Finset.sum_nonneg fun f _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _)
  have hown_uniq : ∀ i : ℕ, Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i → 0 < (J i).card →
      ∀ r1 r2 : ℚ, own i r1 → own i r2 → r1 = r2 :=
    fun i hsi hJpos _ _ h1 h2 =>
      own_unique_of_collision hw2 hd1 hJpos (hcoll i hsi) h1.1 h2.1 h1.2 h2.2
  by_cases hA : ∀ i ∈ I, ¬ own i.1 r
  · let A : Fin M → Finset (Finset ℕ) := fun i =>
      if i ∈ I then ((J i.1).filter (al r)).powersetCard 1 else (J i.1).powersetCard (t.count i.1)
    have hsub_pi : Box.filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r) ⊆
        (Fintype.piFinset A).image comb := by
      intro u hu
      obtain ⟨huBox, hal, _⟩ := Finset.mem_filter.mp hu
      obtain ⟨f, hfSels, rfl⟩ := hsurj u huBox
      refine Finset.mem_image.mpr ⟨f, ?_, rfl⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hfi := (Fintype.mem_piFinset.mp hfSels) i
      dsimp only [A]
      split_ifs with hiI
      · obtain ⟨hsubJ, hcardf⟩ := Finset.mem_powersetCard.mp hfi
        refine Finset.mem_powersetCard.mpr ⟨?_, by rw [hcardf, hI_single i hiI]⟩
        intro p hp
        refine Finset.mem_filter.mpr ⟨hsubJ hp, ?_⟩
        have hpP := (hJ_bounds i.1 i.2 p (hsubJ hp)).1
        have hlabp := (hJ_bounds i.1 i.2 p (hsubJ hp)).2.1
        have hsi : Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p) := by
          rw [hlabp]; rw [hI_def] at hiI; exact (Finset.mem_filter.mp hiI).2.1
        exact hal p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩) (hsearch_gt_C p hpP hsi)
      · exact hfi
    have hsum_le : ∑ u ∈ Box.filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r), (D u)⁻¹ ≤
        ∑ f ∈ Fintype.piFinset A, (D (comb f))⁻¹ := by
      calc _ ≤ ∑ u ∈ (Fintype.piFinset A).image comb, (D u)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi
              (fun u _ _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _))
        _ ≤ ∑ f ∈ Fintype.piFinset A, (D (comb f))⁻¹ :=
            Finset.sum_image_le_of_nonneg (fun f _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _))
    have hpi_le := piFinset_subset_prod_le hJ_disj A
      (fun i => (J i.1).powersetCard (t.count i.1))
      (fun i s hs => by
        dsimp only [A] at hs
        split_ifs at hs with hiI
        · exact (Finset.mem_powersetCard.mp hs).1.trans (Finset.filter_subset _ _)
        · exact (Finset.mem_powersetCard.mp hs).1)
      (fun i s hs => (Finset.mem_powersetCard.mp hs).1)
      (fun i => if i ∈ I then (1 - d / 2) else 1)
      (fun i => by
        dsimp only [A]
        split_ifs with hiI
        · rw [hI_single i hiI, sum_powersetCard_one_inv, sum_powersetCard_one_inv]
          have hnot_own := hA i hiI
          have hcard_lt : (((J i.1).filter (al r)).card : ℝ) < (1 - d) * ((J i.1).card : ℝ) := by
            by_contra hge
            exact hnot_own ⟨hr_ht, not_lt.mp hge⟩
          exact non_nearfull_inv_sum (hlo_pos i.1) hx0 hx1 hd0
            (fun p hp => (hJ_bounds i.1 i.2 p hp).2.2)
            (Finset.filter_subset _ _) hcard_lt
        · rw [one_mul])
    have hprod_eq : ∏ i : Fin M, (if i ∈ I then (1 - d / 2) else 1) = (1 - d / 2) ^ I.card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2; ext i; simp
    have hpow_le : (1 - d / 2) ^ I.card ≤ w ^ (-(d / (4 * Real.log 3))) := by
      have h1 : 1 - d / 2 ≤ Real.exp (-(d / 2)) := by linarith only [Real.add_one_le_exp (-(d / 2))]
      have h2 : (1 - d / 2) ^ I.card ≤ (Real.exp (-(d / 2))) ^ I.card :=
        pow_le_pow_left₀ (by linarith only [hd1]) h1 _
      rw [← Real.exp_nat_mul] at h2
      have h3 : (I.card : ℝ) * (-(d / 2)) ≤ -(d / (4 * Real.log 3)) * Real.log w := by
        have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have := mul_le_mul_of_nonneg_left hI_card_ge (show 0 ≤ d / 2 by positivity)
        have hrew : d / 2 * (Real.log w / (2 * Real.log 3)) = d / (4 * Real.log 3) * Real.log w := by
          field_simp; ring
        linarith only [this, hrew]
      calc (1 - d / 2) ^ I.card ≤ Real.exp ((I.card : ℝ) * (-(d / 2))) := h2
        _ ≤ Real.exp (-(d / (4 * Real.log 3)) * Real.log w) := Real.exp_le_exp.mpr h3
        _ = w ^ (-(d / (4 * Real.log 3))) := by rw [Real.rpow_def_of_pos hw0, mul_comm]
    rw [hBox_sum]
    calc ∑ u ∈ Box.filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r), (D u)⁻¹
        ≤ ∑ f ∈ Fintype.piFinset A, (D (comb f))⁻¹ := hsum_le
      _ ≤ (1 - d / 2) ^ I.card * ∑ f ∈ Sels, (D (comb f))⁻¹ := by
          rw [← hprod_eq]; exact hpi_le
      _ ≤ w ^ (-(d / (4 * Real.log 3))) * ∑ f ∈ Sels, (D (comb f))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_le hBox_nn
      _ ≤ (w ^ (-(d / (4 * Real.log 3))) + w⁻¹) * ∑ f ∈ Sels, (D (comb f))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hBox_nn
  · have hEx : ∃ i₀ ∈ I, own i₀.1 r := by
      by_contra hno
      exact hA fun i hi hown => hno ⟨i, hi, hown⟩
    obtain ⟨i₀, hi₀I, hi₀own⟩ := hEx
    let wrong : Fin M → Finset ℕ := fun j =>
      (J j.1).filter (fun p => ∃ r' : ℚ, own j.1 r' ∧ r' ≠ r ∧ al r' p ∧ al r p)
    let Bj : Fin M → Fin M → Finset (Finset ℕ) := fun j i =>
      if i = j then (wrong j).powersetCard 1 else (J i.1).powersetCard (t.count i.1)
    have hsub_union : Box.filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r) ⊆
        I.biUnion (fun j => (Fintype.piFinset (Bj j)).image comb) := by
      intro u hu
      obtain ⟨huBox, hal, hnotag⟩ := Finset.mem_filter.mp hu
      obtain ⟨f, hfSels, rfl⟩ := hsurj u huBox
      have hfi₀ := (Fintype.mem_piFinset.mp hfSels) i₀
      obtain ⟨hfi₀J, hfi₀c⟩ := Finset.mem_powersetCard.mp hfi₀
      rw [hI_single i₀ hi₀I] at hfi₀c
      obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hfi₀c
      have hp₀_f : p₀ ∈ f i₀ := by rw [hp₀_eq]; exact Finset.mem_singleton_self p₀
      have hp₀_u : p₀ ∈ comb f := Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, hp₀_f⟩
      have hp₀_J : p₀ ∈ J i₀.1 := hfi₀J hp₀_f
      have hp₀_P : p₀ ∈ P := (hJ_bounds i₀.1 i₀.2 p₀ hp₀_J).1
      have hp₀_lab : lab p₀ = i₀.1 := (hJ_bounds i₀.1 i₀.2 p₀ hp₀_J).2.1
      have hi₀_si : Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i₀.1 := by
        rw [hI_def] at hi₀I; exact (Finset.mem_filter.mp hi₀I).2.1
      have hp₀_search : Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p₀) := by
        rwa [hp₀_lab]
      have hp₀_al : al r p₀ := hal p₀ hp₀_u (hsearch_gt_C p₀ hp₀_P hp₀_search)
      have htg₀ : tg p₀ r := by
        refine ⟨hp₀_search, by rwa [hp₀_lab], ?_, hp₀_al⟩
        intro r' hr'
        have hJpos : 0 < (J i₀.1).card := Finset.card_pos.mpr ⟨p₀, hp₀_J⟩
        have heq := hown_uniq i₀.1 hi₀_si hJpos r r' hi₀own (by rwa [hp₀_lab] at hr')
        exact heq.le
      set Tgs := (comb f).filter (fun q => ∃ r', tg q r')
      have hTgs_ne : Tgs.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_u, r, htg₀⟩⟩
      set pstar := Tgs.max' hTgs_ne
      obtain ⟨hpstar_u, rstar, htgstar⟩ := Finset.mem_filter.mp (Finset.max'_mem Tgs hTgs_ne)
      have hmax_before : ∀ q ∈ comb f, pstar < q → ∀ r', ¬ tg q r' := by
        intro q hqu hlt r' htgq
        have hle := Finset.le_max' Tgs q (Finset.mem_filter.mpr ⟨hqu, r', htgq⟩)
        omega
      have hrstar_ne : rstar ≠ r := by
        intro heq
        subst heq
        exact hnotag ⟨pstar, hpstar_u, htgstar, hmax_before⟩
      obtain ⟨j, _, hpstar_fj⟩ := Finset.mem_biUnion.mp hpstar_u
      have hfj := (Fintype.mem_piFinset.mp hfSels) j
      have hpstar_J : pstar ∈ J j.1 := (Finset.mem_powersetCard.mp hfj).1 hpstar_fj
      have hpstar_P : pstar ∈ P := (hJ_bounds j.1 j.2 pstar hpstar_J).1
      have hpstar_lab : lab pstar = j.1 := (hJ_bounds j.1 j.2 pstar hpstar_J).2.1
      have hj_pos : 0 < t.count j.1 := by
        have hc' := (Finset.mem_powersetCard.mp hfj).2
        have hpos : 0 < (f j).card := Finset.card_pos.mpr ⟨pstar, hpstar_fj⟩
        omega
      have hjI : j ∈ I := by
        rw [hI_def]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hpstar_lab]; exact htgstar.1, hj_pos⟩
      have hpstar_wrong : pstar ∈ wrong j := by
        refine Finset.mem_filter.mpr ⟨hpstar_J, rstar, ?_, hrstar_ne, htgstar.2.2.2,
          hal pstar hpstar_u (hsearch_gt_C pstar hpstar_P htgstar.1)⟩
        have := htgstar.2.1; rwa [hpstar_lab] at this
      refine Finset.mem_biUnion.mpr ⟨j, hjI, Finset.mem_image.mpr ⟨f, ?_, rfl⟩⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      dsimp only [Bj]
      split_ifs with hij
      · subst i
        have hcard1 : (f j).card = 1 := by
          rw [(Finset.mem_powersetCard.mp hfj).2, hI_single j hjI]
        refine Finset.mem_powersetCard.mpr ⟨?_, hcard1⟩
        intro q hq
        have hq_eq : q = pstar := Finset.card_le_one.mp hcard1.le q hq pstar hpstar_fj
        rwa [hq_eq]
      · exact (Fintype.mem_piFinset.mp hfSels) i
    have hwrong_card : ∀ j ∈ I, w ^ 2 * ((wrong j).card : ℝ) ≤ ((J j.1).card : ℝ) := by
      intro j hjI
      by_cases hwne : (wrong j).Nonempty
      · obtain ⟨p₁, hp₁⟩ := hwne
        obtain ⟨hp₁J, r₁, hr₁own, hr₁ne, _, _⟩ := Finset.mem_filter.mp hp₁
        have hJpos : 0 < (J j.1).card := Finset.card_pos.mpr ⟨p₁, hp₁J⟩
        have hsi : Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo j.1 := by
          rw [hI_def] at hjI; exact (Finset.mem_filter.mp hjI).2.1
        have hsub : wrong j ⊆ (J j.1).filter (fun p => al r p ∧ al r₁ p) := by
          intro p hp
          obtain ⟨hpJ, r', hr'own, _, hal', halr⟩ := Finset.mem_filter.mp hp
          have hr'_eq : r' = r₁ := hown_uniq j.1 hsi hJpos r' r₁ hr'own hr₁own
          rw [hr'_eq] at hal'
          exact Finset.mem_filter.mpr ⟨hpJ, halr, hal'⟩
        have hc2 := hcoll j.1 hsi r r₁ hr_ht hr₁own.1 hr₁ne.symm (wrong j) (fun p hp => by
          obtain ⟨hpJ, halr, hal1⟩ := Finset.mem_filter.mp (hsub hp)
          exact ⟨hpJ, halr, hal1⟩)
        exact hc2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hwne]
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
    have hterm_le : ∀ j ∈ I,
        ∑ u ∈ (Fintype.piFinset (Bj j)).image comb, (D u)⁻¹ ≤
          (2 / w ^ 2) * ∑ f ∈ Sels, (D (comb f))⁻¹ := by
      intro j hjI
      have h1 : ∑ u ∈ (Fintype.piFinset (Bj j)).image comb, (D u)⁻¹ ≤
          ∑ f ∈ Fintype.piFinset (Bj j), (D (comb f))⁻¹ :=
        Finset.sum_image_le_of_nonneg (fun f _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _))
      have h2 := piFinset_subset_prod_le hJ_disj (Bj j)
        (fun i => (J i.1).powersetCard (t.count i.1))
        (fun i s hs => by
          dsimp only [Bj] at hs
          split_ifs at hs with hij
          · subst i; exact (Finset.mem_powersetCard.mp hs).1.trans (Finset.filter_subset _ _)
          · exact (Finset.mem_powersetCard.mp hs).1)
        (fun i s hs => (Finset.mem_powersetCard.mp hs).1)
        (fun i => if i = j then 2 / w ^ 2 else 1)
        (fun i => by
          dsimp only [Bj]
          split_ifs with hij
          · subst i
            rw [hI_single j hjI, sum_powersetCard_one_inv, sum_powersetCard_one_inv]
            exact collision_inv_sum (hlo_pos j.1) hx0 hx1 hw2
              (fun p hp => (hJ_bounds j.1 j.2 p hp).2.2)
              (Finset.filter_subset _ _) (hwrong_card j hjI)
          · rw [one_mul])
      have hprod_eq : ∏ i : Fin M, (if i = j then (2 / w ^ 2 : ℝ) else 1) = 2 / w ^ 2 := by
        rw [Finset.prod_ite_eq' Finset.univ j (fun _ => (2 / w ^ 2 : ℝ))]
        simp
      rw [hprod_eq] at h2
      exact h1.trans h2
    have hbi_le : ∑ u ∈ I.biUnion (fun j => (Fintype.piFinset (Bj j)).image comb), (D u)⁻¹ ≤
        ∑ j ∈ I, ∑ u ∈ (Fintype.piFinset (Bj j)).image comb, (D u)⁻¹ :=
      sum_biUnion_le_sum I _ (fun u => (D u)⁻¹)
        (fun u => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _))
    have hsum_le : ∑ u ∈ Box.filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r), (D u)⁻¹ ≤
        (I.card : ℝ) * (2 / w ^ 2) * ∑ f ∈ Sels, (D (comb f))⁻¹ := by
      calc _ ≤ ∑ u ∈ I.biUnion (fun j => (Fintype.piFinset (Bj j)).image comb), (D u)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union
              (fun u _ _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _))
        _ ≤ ∑ j ∈ I, ∑ u ∈ (Fintype.piFinset (Bj j)).image comb, (D u)⁻¹ := hbi_le
        _ ≤ ∑ _j ∈ I, (2 / w ^ 2) * ∑ f ∈ Sels, (D (comb f))⁻¹ := Finset.sum_le_sum hterm_le
        _ = (I.card : ℝ) * (2 / w ^ 2) * ∑ f ∈ Sels, (D (comb f))⁻¹ := by simp [mul_assoc]
    have hrate : (I.card : ℝ) * (2 / w ^ 2) ≤ w⁻¹ := by
      have h1 : (I.card : ℝ) * 2 ≤ w := by linarith only [hI_card_le, h4clw]
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hw0)]
      have : w⁻¹ * w ^ 2 = w := by field_simp [hw0.ne']
      linarith only [h1, this]
    rw [hBox_sum]
    calc ∑ u ∈ Box.filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r), (D u)⁻¹
        ≤ (I.card : ℝ) * (2 / w ^ 2) * ∑ f ∈ Sels, (D (comb f))⁻¹ := hsum_le
      _ ≤ w⁻¹ * ∑ f ∈ Sels, (D (comb f))⁻¹ := mul_le_mul_of_nonneg_right hrate hBox_nn
      _ ≤ (w ^ (-(d / (4 * Real.log 3))) + w⁻¹) * ∑ f ∈ Sels, (D (comb f))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.rpow_nonneg hw0.le _)) hBox_nn

private lemma anchor_box_search_props {M : ℕ} {P : Finset ℕ} {lab : ℕ → ℕ}
    {lo : ℕ → ℝ} {e : ℕ → ℝ} {g : Finset ℕ → ℝ}
    {z G₀ k B w c : ℝ}
    (hw1 : 1 < w) (hlw_pos : 0 < Real.log w)
    (hc : 1 ≤ c) (hB_pos : 0 < B) (hw_le_B : w ≤ B) (hlogB_le : Real.log B ≤ 2 * Real.log w)
    (hG0_lo : (19 / 10 : ℝ) * B ≤ G₀)
    (hnonsearch : k + 2 * c * Real.log w * (w ^ ((1 : ℝ) / 4) + 1) ≤ w ^ ((1 : ℝ) / 2))
    (hP_prime : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z)
    (hP_lab : ∀ p ∈ P, lab p < M)
    (he_eq : ∀ p : ℕ, e p = Real.log (p : ℝ) / Real.log w)
    (hB_eq : B = Real.log z / Real.log w)
    (hg_eq : ∀ s ⊆ P, g s = G₀ - ∑ p ∈ s, e p)
    (hnonsearch_le : ∀ p ∈ P, ¬ (Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p)) →
      e p ≤ w ^ ((1 : ℝ) / 4) + 1)
    {u₀ : Finset ℕ} (hu₀P : u₀ ⊆ P)
    (hu₀_adm : ∀ p ∈ u₀, Even (u₀.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) ≤ g (u₀.filter (p ≤ ·)))
    (hgu₀ : g u₀ ≤ k)
    (hcard₀ : (u₀.card : ℝ) ≤ c * Real.log B)
    (hsingle₀ : ∀ p ∈ u₀, Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p) →
      (u₀.filter (fun q => lab q = lab p)).card = 1) :
    let t₀ := u₀.val.map lab
    let I : Finset (Fin M) := Finset.univ.filter (fun i : Fin M =>
      Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i.1 ∧ 0 < t₀.count i.1)
    (∀ i ∈ t₀, i < M) ∧
    (∀ i ∈ I, t₀.count i.1 = 1) ∧
    Real.log w / (2 * Real.log 3) ≤ (I.card : ℝ) ∧
    (I.card : ℝ) ≤ 2 * c * Real.log w := by
  dsimp only
  let search : ℕ → Prop := fun p => Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p)
  set t₀ := u₀.val.map lab
  set I : Finset (Fin M) := Finset.univ.filter (fun i : Fin M =>
    Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i.1 ∧ 0 < t₀.count i.1)
  have htM : ∀ i ∈ t₀, i < M := by
    intro i hi; obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hi; exact hP_lab p (hu₀P hp)
  have hI_single : ∀ i ∈ I, t₀.count i.1 = 1 := by
    intro i hi
    obtain ⟨hsi, hpos⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨p, hpu₀, hlabp⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
    have hcard1 := hsingle₀ p hpu₀ (by rwa [hlabp])
    change (u₀.val.map lab).count i.1 = 1
    rw [Multiset.count_map]
    have h1 : (Multiset.filter (fun q => i.1 = lab q) u₀.val).card =
        (u₀.filter (fun q => lab q = lab p)).card := by
      rw [hlabp]
      change (u₀.filter (fun q => i.1 = lab q)).card = (u₀.filter (fun q => lab q = i.1)).card
      congr 1; ext q; simp [eq_comm]
    rw [h1, hcard1]
  have hI_card_eq : I.card = (u₀.filter search).card := by
    refine (Finset.card_bij
      (fun p hp => (⟨lab p, hP_lab p (hu₀P (Finset.mem_filter.mp hp).1)⟩ : Fin M))
      ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hpu₀, hsp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp,
        Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨p, hpu₀, rfl⟩)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hp₁u, hsp₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂u, _⟩ := Finset.mem_filter.mp hp₂
      have hlab_eq : lab p₁ = lab p₂ := Fin.mk.inj heq
      have hcard1 := hsingle₀ p₁ hp₁u hsp₁
      have hm1 : p₁ ∈ u₀.filter (fun q => lab q = lab p₁) := Finset.mem_filter.mpr ⟨hp₁u, rfl⟩
      have hm2 : p₂ ∈ u₀.filter (fun q => lab q = lab p₁) := Finset.mem_filter.mpr ⟨hp₂u, hlab_eq.symm⟩
      exact Finset.card_le_one.mp hcard1.le p₁ hm1 p₂ hm2
    · intro i hi
      obtain ⟨hsi, hpos⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨p, hpu₀, hlabp⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      exact ⟨p, Finset.mem_filter.mpr ⟨hpu₀, by dsimp [search]; rwa [hlabp]⟩, Fin.ext hlabp⟩
  have hcard_2c : (u₀.card : ℝ) ≤ 2 * c * Real.log w := by
    have h1 := hcard₀.trans (mul_le_mul_of_nonneg_left hlogB_le (by linarith only [hc]))
    linarith only [h1]
  have hI_card_ge : Real.log w / (2 * Real.log 3) ≤ (I.card : ℝ) := by
    rw [hI_card_eq]
    obtain ⟨hlen, hnd, hpgt, hmem, _⟩ := list_sort_desc_props u₀
    set ls := u₀.sort (· ≥ ·)
    have hcount_eq : ls.countP (fun p => decide (search p)) = (u₀.filter search).card := by
      rw [List.countP_eq_length_filter]
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1; ext p
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, hmem]
    rw [← hcount_eq]
    apply search_count_ge_aux (e := e) (k := k) hG0_lo (hw_le_B.trans (by linarith only [hG0_lo, hB_pos])) hw1
    · intro p hp
      have hpr := (hP_prime p (hu₀P ((hmem p).mp hp))).1
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
      rw [he_eq p]
      exact div_nonneg (Real.log_nonneg h1) hlw_pos.le
    · intro p hp
      have hpp := hP_prime p (hu₀P ((hmem p).mp hp))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.1.pos
      rw [he_eq p, hB_eq]
      exact div_le_div_of_nonneg_right (Real.log_le_log hp_pos hpp.2) hlw_pos.le
    · intro p hp hns; exact hnonsearch_le p (hu₀P ((hmem p).mp hp)) hns
    · intro j hj hev
      obtain ⟨hfilt, hcard⟩ := filter_ge_eq_take_of_pairwise_gt u₀ j hj
      have hadm := hu₀_adm ls[j] ((hmem _).mp (List.getElem_mem hj)) (by rwa [hcard])
      have h2e : 2 * e ls[j] ≤ g (u₀.filter (ls[j] ≤ ·)) := (le_max_left _ _).trans hadm
      have hsubP : (ls.take (j + 1)).toFinset ⊆ P := fun q hq =>
        hu₀P ((hmem q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq)))
      rw [hfilt, hg_eq _ hsubP, sum_toFinset_take_eq hnd e (j + 1) (Nat.succ_le_of_lt hj)] at h2e
      exact h2e
    · intro i j hi hj hij
      have hgt : ls[j] < ls[i] := List.pairwise_iff_getElem.mp hpgt i j hi hj hij
      have hpos : (0 : ℝ) < (ls[j] : ℝ) := by
        exact_mod_cast (hP_prime _ (hu₀P ((hmem _).mp (List.getElem_mem hj)))).1.pos
      rw [he_eq, he_eq]
      exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hgt.le)) hlw_pos.le
    · have hsum_eq : ∑ t ∈ Finset.range ls.length, e (ls.getD t 0) = ∑ p ∈ u₀, e p := by
        rw [← sum_toFinset_take_eq hnd e ls.length le_rfl, List.take_length]
        congr 1; ext q; exact (List.mem_toFinset).trans (hmem q)
      rw [hsum_eq, ← hg_eq u₀ hu₀P]
      exact hgu₀
    · rw [hlen]; exact hcard_2c
    · exact hnonsearch
  have hI_card_le : (I.card : ℝ) ≤ 2 * c * Real.log w := by
    rw [hI_card_eq]
    have h1 : ((u₀.filter search).card : ℝ) ≤ (u₀.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le u₀ search
    exact h1.trans hcard_2c
  exact ⟨htM, hI_single, hI_card_ge, hI_card_le⟩

theorem bad_tag_from_envelope
    (henv : ∀ k : ℝ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
      let L := Real.log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (Real.log L) ^ 2; let B := L / Real.log w
      let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
      let D := fun s : Finset ℕ => ∏ p ∈ s, (p : ℝ)
      let g := fun s => Real.log ((Y : ℝ) / D s) / Real.log w + 2 - 1 / 100
      let e := fun p : ℕ => Real.log (p : ℝ) / Real.log w
      let T := P.powerset.filter fun s => ∀ p ∈ s, Even (s.filter (p ≤ ·)).card →
        max (2 * e p) (e p + 2) ≤ g (s.filter (p ≤ ·))
      B ^ 2 * (∑ u ∈ T.filter (fun u => g u ≤ k), (D u)⁻¹) ≤ C) :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro k δ d C c x hk hδ hd0 hd1 hC hc hx0 hx1 h2cx N
  obtain ⟨Cenv, hCenv_pos, hEnv⟩ := henv (k + 1) (by linarith)
  have hL_tend : Tendsto (fun z : ℝ => Real.log z) atTop atTop := Real.tendsto_log_atTop
  have hw_tend : Tendsto (fun z : ℝ => Real.log z / (Real.log (Real.log z)) ^ 2) atTop atTop := by
    have h1 : ∀ᶠ L : ℝ in atTop, L ^ ((1 : ℝ) / 2) / 16 ≤ L / (Real.log L) ^ 2 := by
      filter_upwards [eventually_ge_atTop (16 : ℝ)] with L hL
      have hLp : 0 < L := by linarith
      have hlog : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
        have := log_le_rpow_div_self hLp (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
      have hsq : (Real.log L) ^ 2 ≤ 16 * L ^ ((1 : ℝ) / 2) := by
        have hr : (L ^ ((1 : ℝ) / 4)) ^ 2 = L ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; norm_num
        nlinarith [sq_nonneg (Real.log L)]
      have hLp_eq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
        rw [← Real.rpow_add hLp]; norm_num
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlog_pos)]
      nlinarith [Real.rpow_pos_of_pos hLp ((1 : ℝ) / 2)]
    have ht : Tendsto (fun L : ℝ => L ^ ((1 : ℝ) / 2) / 16) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    exact (tendsto_atTop_mono' atTop h1 ht).comp hL_tend
  have hdecay_exp : 0 < d / (4 * Real.log 3) := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hdecay_tend : Tendsto (fun w : ℝ => (N : ℝ) * Cenv * (w ^ (-(d / (4 * Real.log 3))) + w⁻¹))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun w : ℝ => w ^ (-(d / (4 * Real.log 3)))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hdecay_exp
    have h2 : Tendsto (fun w : ℝ => w⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have h3 := (h1.add h2).const_mul ((N : ℝ) * Cenv)
    simpa only [add_zero, mul_zero] using h3
  have hdecay_ev : ∀ᶠ w : ℝ in atTop,
      (N : ℝ) * Cenv * (w ^ (-(d / (4 * Real.log 3))) + w⁻¹) ≤ δ :=
    ((tendsto_order.mp hdecay_tend).2 δ hδ).mono fun _ h => h.le
  have hlogw_over_w : ∀ᶠ w : ℝ in atTop, 4 * c * Real.log w ≤ w := by
    have h1 := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).bound
      (show 0 < (1 : ℝ) / (4 * c) by positivity)
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with w hw hgt1
    have hlw : 0 < Real.log w := Real.log_pos hgt1
    have hw0 : 0 < w := by linarith
    have hw' : Real.log w ≤ (1 / (4 * c)) * w := by
      simpa only [Real.norm_eq_abs, abs_of_pos hlw, Real.rpow_one, abs_of_pos hw0] using hw
    have hc0 : 0 < 4 * c := by positivity
    have := mul_le_mul_of_nonneg_left hw' hc0.le
    field_simp [hc0.ne'] at this
    linarith
  have hnonsearch_ev : ∀ᶠ w : ℝ in atTop,
      k + 2 * c * Real.log w * (w ^ ((1 : ℝ) / 4) + 1) ≤ w ^ ((1 : ℝ) / 2) := by
    have h1 := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 4) (by norm_num)).bound
      (show 0 < (1 : ℝ) / (8 * c) by positivity)
    have h2 : ∀ᶠ w : ℝ in atTop, 2 * k ≤ w ^ ((1 : ℝ) / 2) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (2 * k)
    filter_upwards [h1, h2, eventually_gt_atTop (1 : ℝ)] with w hlog hk2 hw1
    have hw0 : 0 < w := by linarith
    have hlw : 0 < Real.log w := Real.log_pos hw1
    have hrp : 0 < w ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hw0 _
    have hrp1 : 1 ≤ w ^ ((1 : ℝ) / 4) := Real.one_le_rpow hw1.le (by norm_num)
    have hlog' : Real.log w ≤ (1 / (8 * c)) * w ^ ((1 : ℝ) / 4) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hlw, abs_of_pos hrp] using hlog
    have hsq : w ^ ((1 : ℝ) / 4) * w ^ ((1 : ℝ) / 4) = w ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hw0]; norm_num
    have h2clw : 0 ≤ 2 * c * Real.log w := by positivity
    have hmul : 2 * c * Real.log w * (w ^ ((1 : ℝ) / 4) + 1) ≤ (1 / 2 : ℝ) * w ^ ((1 : ℝ) / 2) := by
      calc 2 * c * Real.log w * (w ^ ((1 : ℝ) / 4) + 1)
          ≤ 2 * c * Real.log w * (2 * w ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (by linarith) h2clw
        _ = 4 * c * Real.log w * w ^ ((1 : ℝ) / 4) := by ring
        _ ≤ 4 * c * ((1 / (8 * c)) * w ^ ((1 : ℝ) / 4)) * w ^ ((1 : ℝ) / 4) := by gcongr
        _ = (1 / 2 : ℝ) * (w ^ ((1 : ℝ) / 4) * w ^ ((1 : ℝ) / 4)) := by field_simp; ring
        _ = (1 / 2 : ℝ) * w ^ ((1 : ℝ) / 2) := by rw [hsq]
    linarith
  have hCw_ev : ∀ᶠ w : ℝ in atTop, C ≤ w ^ ((1 : ℝ) / 4) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop C
  filter_upwards [hEnv,
    eventually_gt_atTop (1 : ℝ),
    hw_tend.eventually hdecay_ev,
    hw_tend.eventually hlogw_over_w,
    hw_tend.eventually hnonsearch_ev,
    hw_tend.eventually hCw_ev,
    hw_tend.eventually (eventually_ge_atTop (Real.exp 4)),
    hL_tend.eventually (eventually_ge_atTop (max 100 ((64 : ℝ) ^ 4)))]
    with z hEnvz hz1 hdecay h4clw hnonsearch hCw hw_ge hL_ge
  dsimp only [Function.comp_def] at hdecay h4clw hnonsearch hCw hw_ge hL_ge ⊢
  set L := Real.log z
  set Y := ⌊z ^ 2 / L ^ 2⌋₊
  set w := L / (Real.log L) ^ 2
  set B := L / Real.log w
  set Q := Nat.primesLE ⌊w⌋₊
  set P := Nat.primesLE ⌊z⌋₊ \ Q
  set D : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (p : ℝ)
  set g : Finset ℕ → ℝ := fun s => Real.log ((Y : ℝ) / D s) / Real.log w + 2 - 1 / 100
  set e : ℕ → ℝ := fun p => Real.log (p : ℝ) / Real.log w
  set T : Finset (Finset ℕ) := P.powerset.filter fun s => ∀ p ∈ s, Even (s.filter (p ≤ ·)).card →
    max (2 * e p) (e p + 2) ≤ g (s.filter (p ≤ ·))
  set M := ⌈Real.log (z / w) / Real.log (1 + x)⌉₊
  set δl := Real.log (z / w) / (M : ℝ)
  set lo : ℕ → ℝ := fun i => w * Real.exp (i * δl)
  set lab : ℕ → ℕ := fun p => min (M - 1) (⌈Real.log ((p : ℝ) / w) / δl⌉₊ - 1)
  set J : ℕ → Finset ℕ := fun i => Nat.primesLE ⌊w * Real.exp ((i + 1) * δl)⌋₊ \ Nat.primesLE ⌊lo i⌋₊
  set search : ℕ → Prop := fun p => Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p)
  set reg : Finset ℕ → Prop := fun u => (u.card : ℝ) ≤ c * Real.log B ∧
    (∀ p ∈ u, Even (u.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) + 20 * c * x < g (u.filter (p ≤ ·))) ∧
    ∀ p ∈ u, search p → (u.filter (fun q => lab q = lab p)).card = 1
  have hL100 : 100 ≤ L := (le_max_left _ _).trans hL_ge
  have hL64 : (64 : ℝ) ^ 4 ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL100]
  have hz_pos : 0 < z := by linarith only [hz1]
  have hw4 : 4 ≤ w := by
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
    linarith only [h1, hw_ge]
  have hw1 : 1 < w := by linarith only [hw4]
  have hw2 : 2 ≤ w := by linarith only [hw4]
  have hw0 : 0 < w := by linarith only [hw4]
  have hlw4 : 4 ≤ Real.log w := by
    have h1 := Real.log_le_log (Real.exp_pos 4) hw_ge
    rwa [Real.log_exp] at h1
  have hlw_pos : 0 < Real.log w := by linarith only [hlw4]
  have hlw1 : 1 ≤ Real.log w := by linarith only [hlw4]
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith only [hL100, Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hw_le_L : w ≤ L := by
    dsimp [w]
    exact div_le_self hL_pos.le (by nlinarith only [hlogL_ge1])
  have hlw_le_logL : Real.log w ≤ Real.log L := Real.log_le_log hw0 hw_le_L
  have hlogL_le_2lw : Real.log L ≤ 2 * Real.log w := by
    have h2 : (Real.log L) ^ 2 ≤ L ^ ((1 : ℝ) / 2) := by
      have h8 : Real.log L ≤ 8 * L ^ ((1 : ℝ) / 8) := by
        have := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 8)
        linarith only [this]
      have h8sq : (L ^ ((1 : ℝ) / 8)) ^ 2 = L ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have h64_14 : (64 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hL64 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h64 : ((64 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 64 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [this, h64]
      have hsq' : L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have h1 : (Real.log L) ^ 2 ≤ 64 * L ^ ((1 : ℝ) / 4) := by
        have hpos : 0 ≤ Real.log L := by linarith only [hlogL_ge1]
        have hsq8 : (Real.log L) ^ 2 ≤ (8 * L ^ ((1 : ℝ) / 8)) ^ 2 := by nlinarith only [h8, hpos]
        nlinarith only [hsq8, h8sq]
      nlinarith only [h1, h64_14, hsq', Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 4)]
    have hw_ge_sqrt : L ^ ((1 : ℝ) / 2) ≤ w := by
      dsimp [w]
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith only [hlogL_ge1]))]
      have hsq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
        rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith only [h2, hsq, Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2)]
    have hlog_ge := Real.log_le_log (Real.rpow_pos_of_pos hL_pos _) hw_ge_sqrt
    rw [Real.log_rpow hL_pos] at hlog_ge
    linarith only [hlog_ge]
  have hB_pos : 0 < B := div_pos hL_pos hlw_pos
  have hlogB_le : Real.log B ≤ 2 * Real.log w := by
    have hB_le_L : B ≤ L := div_le_self hL_pos.le hlw1
    exact (Real.log_le_log hB_pos hB_le_L).trans hlogL_le_2lw
  have hw_le_B : w ≤ B := by
    dsimp [w, B]
    have hlw_le_sq : Real.log w ≤ (Real.log L) ^ 2 := by nlinarith only [hlw_le_logL, hlogL_ge1]
    exact div_le_div_of_nonneg_left hL_pos.le hlw_pos hlw_le_sq
  have hB1 : 1 ≤ B := by linarith only [hw1, hw_le_B]
  have hz_ge_poly : 2 * L ^ 2 ≤ z := by
    have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [Real.exp_log hz_pos] at hsum
    have hL3 : 2 * L ^ 2 ≤ L ^ 3 / 6 := by nlinarith only [hL100]
    have hnn : 0 ≤ 1 + L + L ^ 2 / 2 := by positivity
    linarith only [hsum, hL3, hnn]
  have hzw : (1 + x) * w < z := by nlinarith only [hx1, hw0, hw_le_L, hL100, hz_ge_poly]
  have hz2L2_ge2 : 2 ≤ z ^ 2 / L ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]
    have hL2_ge : 2 * L ≤ z := by nlinarith only [hz_ge_poly, hL100]
    nlinarith only [hL2_ge, hL_pos]
  have hY_lo : (1 / 2 : ℝ) * (z ^ 2 / L ^ 2) ≤ (Y : ℝ) := by
    have h1 : z ^ 2 / L ^ 2 - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _
    linarith only [h1, hz2L2_ge2]
  have hY_hi : (Y : ℝ) ≤ z ^ 2 / L ^ 2 := Nat.floor_le (by positivity)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith only [hY_lo, hz2L2_ge2]
  set G₀ : ℝ := Real.log (Y : ℝ) / Real.log w + 2 - 1 / 100
  have hG0_hi : G₀ ≤ 2 * B := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log (z ^ 2 / L ^ 2) := Real.log_le_log hY_pos hY_hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log (Y : ℝ) / Real.log w ≤ 2 * B - 2 * (Real.log L / Real.log w) := by
      rw [show 2 * B - 2 * (Real.log L / Real.log w) = (2 * L - 2 * Real.log L) / Real.log w by
        dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h1 hlw_pos.le
    have h3 : 1 ≤ Real.log L / Real.log w := (one_le_div hlw_pos).mpr hlw_le_logL
    dsimp [G₀]; linarith only [h2, h3]
  have hG0_lo : (19 / 10 : ℝ) * B ≤ G₀ := by
    have h1 : Real.log ((1 / 2 : ℝ) * (z ^ 2 / L ^ 2)) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) hY_lo
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have hlog2_le : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith only [hL100])
    have h2 : 2 * L - 3 * Real.log L ≤ Real.log (Y : ℝ) := by linarith only [h1, hlog2_le]
    have h3 : 2 * B - 3 * (Real.log L / Real.log w) ≤ Real.log (Y : ℝ) / Real.log w := by
      rw [show 2 * B - 3 * (Real.log L / Real.log w) = (2 * L - 3 * Real.log L) / Real.log w by
        dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h2 hlw_pos.le
    have h4 : Real.log L / Real.log w ≤ 2 := (div_le_iff₀ hlw_pos).mpr hlogL_le_2lw
    have hB_ge60 : 60 ≤ B := by
      have h1' : 60 * Real.log w ≤ L := by
        have hlogL := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
        have h64 : (120 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
          have := Real.rpow_le_rpow (by positivity) hL64 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hsq : ((64 : ℝ) ^ 4) ^ ((1 : ℝ) / 2) = 64 ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [this, hsq]
        have hsq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
          rw [← Real.rpow_add hL_pos]; norm_num
        nlinarith only [hlogL, hlw_le_logL, h64, hsq, Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2)]
      exact (le_div_iff₀ hlw_pos).mpr h1'
    dsimp [G₀]; linarith only [h3, h4, hB_ge60]
  obtain ⟨hM_pos, hδl_pos, hδl_le, hexp_δl, hδl_le_x, hP_lab, hJ_bounds, hlt_J⟩ :=
    bin_geometry hw1 hx0 hzw
  have hP_lab' : ∀ p ∈ P, lab p < M ∧ p ∈ J (lab p) := hP_lab
  have hJ_bounds' : ∀ i < M, ∀ p ∈ J i, p ∈ P ∧ lab p = i ∧ lo i < (p : ℝ) ∧ (p : ℝ) ≤ lo i * Real.exp δl :=
    hJ_bounds
  have hlt_J' : ∀ i < M, ∀ j < M, i < j → ∀ p ∈ J i, ∀ q ∈ J j, p < q := hlt_J
  have hlo_pos : ∀ i : ℕ, 0 < lo i := fun i => by dsimp [lo]; positivity
  have hP_prime : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z := by
    intro p hp
    have hpz := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact ⟨hpz.2, (by exact_mod_cast hpz.1 : (p : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans (Nat.floor_le hz_pos.le)⟩
  have hg_eq : ∀ s ⊆ P, g s = G₀ - ∑ p ∈ s, e p := by
    intro s hs
    have hsp : ∀ p ∈ s, 0 < (p : ℝ) := fun p hp => by exact_mod_cast (hP_prime p (hs hp)).1.pos
    have hD_pos : 0 < D s := Finset.prod_pos hsp
    have hlogD : Real.log (D s) = ∑ p ∈ s, Real.log (p : ℝ) :=
      Real.log_prod fun p hp => (hsp p hp).ne'
    dsimp [g, G₀, e]
    rw [Real.log_div hY_pos.ne' hD_pos.ne', hlogD, sub_div, Finset.sum_div]
    ring
  have habs_e : ∀ p ∈ P, ∀ q ∈ P, lab p = lab q → |e p - e q| ≤ δl / Real.log w := by
    intro p hp q hq hlab
    have hpJ : p ∈ J (lab p) := (hP_lab' p hp).2
    have hqJ : q ∈ J (lab p) := hlab ▸ (hP_lab' q hq).2
    have hi : lab p < M := (hP_lab' p hp).1
    have hpb := hJ_bounds' (lab p) hi p hpJ
    have hqb := hJ_bounds' (lab p) hi q hqJ
    have hlo_p : 0 < lo (lab p) := hlo_pos (lab p)
    have hlogp_lo : Real.log (lo (lab p)) < Real.log (p : ℝ) := Real.log_lt_log hlo_p hpb.2.2.1
    have hlogp_hi : Real.log (p : ℝ) ≤ Real.log (lo (lab p)) + δl := by
      have h1 := Real.log_le_log (lt_trans hlo_p hpb.2.2.1) hpb.2.2.2
      rwa [Real.log_mul hlo_p.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlogq_lo : Real.log (lo (lab p)) < Real.log (q : ℝ) := Real.log_lt_log hlo_p hqb.2.2.1
    have hlogq_hi : Real.log (q : ℝ) ≤ Real.log (lo (lab p)) + δl := by
      have h1 := Real.log_le_log (lt_trans hlo_p hqb.2.2.1) hqb.2.2.2
      rwa [Real.log_mul hlo_p.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hdiff : |Real.log (p : ℝ) - Real.log (q : ℝ)| ≤ δl :=
      abs_le.mpr ⟨by linarith only [hlogp_lo, hlogq_hi], by linarith only [hlogp_hi, hlogq_lo]⟩
    have : e p - e q = (Real.log (p : ℝ) - Real.log (q : ℝ)) / Real.log w := by dsimp [e]; ring
    rw [this, abs_div, abs_of_pos hlw_pos]
    exact div_le_div_of_nonneg_right hdiff hlw_pos.le
  have hlab_mono : ∀ p ∈ P, ∀ q ∈ P, q < p → lab q ≤ lab p := by
    intro p hp q hq hqp
    by_contra hlt
    have h1 : lab p < lab q := Nat.lt_of_not_le hlt
    have h2 := hlt_J' (lab p) (hP_lab' p hp).1 (lab q) (hP_lab' q hq).1 h1 p (hP_lab' p hp).2 q (hP_lab' q hq).2
    omega
  have hsearch_gt_C : ∀ p ∈ P, Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p) → C < e p := by
    intro p hp hs
    have hi := (hP_lab' p hp).1
    have hlo_lt := (hJ_bounds' (lab p) hi p (hP_lab' p hp).2).2.2.1
    have hexp_lt : Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) < (p : ℝ) := lt_of_le_of_lt hs hlo_lt
    have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp] at hlog_lt
    have h1 : w ^ ((1 : ℝ) / 4) < e p := (lt_div_iff₀ hlw_pos).mpr hlog_lt
    linarith only [hCw, h1]
  have hnonsearch_le : ∀ p ∈ P, ¬ (Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p)) →
      e p ≤ w ^ ((1 : ℝ) / 4) + 1 := by
    intro p hp hns
    have hi := (hP_lab' p hp).1
    have hp_le := (hJ_bounds' (lab p) hi p (hP_lab' p hp).2).2.2.2
    have hlo_lt : lo (lab p) < Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) := not_le.mp hns
    have hp_lt : (p : ℝ) < Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) * (1 + x) := by
      calc (p : ℝ) ≤ lo (lab p) * Real.exp δl := hp_le
        _ ≤ lo (lab p) * (1 + x) := mul_le_mul_of_nonneg_left hexp_δl (hlo_pos _).le
        _ < Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) * (1 + x) :=
            mul_lt_mul_of_pos_right hlo_lt (by positivity)
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (hP_prime p hp).1.pos
    have hlog := Real.log_lt_log hp_pos hp_lt
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    have hlog1x : Real.log (1 + x) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
      linarith only [this, hx1]
    dsimp [e]
    rw [div_le_iff₀ hlw_pos]
    nlinarith only [hlog, hlog1x, hlw1]
  have hJ_b : ∀ i < M, ∀ p ∈ J i, p ∈ P ∧ lab p = i ∧ lo i < (p : ℝ) ∧ (p : ℝ) ≤ (1 + x) * lo i := by
    intro i hi p hp
    have hb := hJ_bounds' i hi p hp
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
    have h1 : lo i * Real.exp δl ≤ lo i * (1 + x) :=
      mul_le_mul_of_nonneg_left hexp_δl (hlo_pos i).le
    linarith only [hb.2.2.2, h1]
  intro a V hV hcoll
  clear henv hEnv hL_tend hw_tend hdecay_exp hdecay_tend hdecay_ev hlogw_over_w hnonsearch_ev hCw_ev
  clear hG0_hi hP_lab hJ_bounds hlt_J hM_pos hδl_le hL100 hL64 hL_pos hlw4 hlogL_ge1 hw_le_L hlw_le_logL hlogL_le_2lw hz_ge_poly hzw hz2L2_ge2 hY_lo hY_hi hY_pos
  let al : ℚ → ℕ → Prop := fun r p => (r.den : ZMod p) * (a p : ZMod p) = (r.num : ZMod p)
  let ht : ℚ → Prop := fun r => (r.den : ℝ) ≤ w ^ C ∧ |(r.num : ℝ)| ≤ (Y : ℝ) * w ^ (C + 2)
  let own : ℕ → ℚ → Prop := fun i r => (r.den : ℝ) ≤ w ^ C ∧ |(r.num : ℝ)| ≤ (Y : ℝ) * w ^ (C + 2) ∧
    (1 - d) * ((J i).card : ℝ) ≤ ((J i).filter (al r)).card
  let tg : ℕ → ℚ → Prop := fun p r => search p ∧ own (lab p) r ∧ (∀ r', own (lab p) r' → r ≤ r') ∧ al r p
  let tag : Finset ℕ → ℚ → Prop := fun u r => ∃ p ∈ u, tg p r ∧ ∀ q ∈ u, p < q → ∀ r', ¬ tg q r'
  let bad : Finset ℕ → Prop := fun u => ∃ r ∈ V (u.val.map lab), (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r
  have hcoll' : ∀ i : ℕ, Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i →
      ∀ r s : ℚ, ht r → ht s → r ≠ s →
        w ^ 2 * (((J i).filter (fun p => al r p ∧ al s p)).card : ℝ) ≤ ((J i).card : ℝ) := hcoll
  have hV' : ∀ t : Multiset ℕ, (V t).card ≤ N ∧ ∀ r ∈ V t, ht r := hV
  clear hcoll hV
  let Box : Multiset ℕ → Finset (Finset ℕ) := fun t => P.powerset.filter (fun u => u.val.map lab = t)
  set BadAll := T.filter (fun u => g u ≤ k ∧ reg u ∧ bad u)
  set Boxes := BadAll.image (fun u => u.val.map lab)
  have hsub_all : BadAll ⊆ Boxes.biUnion (fun t =>
      (V t).biUnion (fun r => (Box t).filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r))) := by
    intro u hu
    obtain ⟨huT, hgu, hregu, r, hrV, hal, hnotag⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_biUnion.mpr ⟨u.val.map lab, Finset.mem_image_of_mem _ hu, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨r, hrV, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huT).1, rfl⟩, hal, hnotag⟩
  have hBox_disj : Set.PairwiseDisjoint (Boxes : Set (Multiset ℕ)) Box := by
    intro t₁ _ t₂ _ hne
    change Disjoint (Box t₁) (Box t₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hBox_sub_T : Boxes.biUnion Box ⊆ T.filter (fun u => g u ≤ k + 1) := by
    intro u hu
    obtain ⟨t, htB, huBox⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨u₀, hu₀Bad, rfl⟩ := Finset.mem_image.mp htB
    obtain ⟨hu₀T, hgu₀, hreg₀, _⟩ := Finset.mem_filter.mp hu₀Bad
    obtain ⟨huP, humap⟩ := Finset.mem_filter.mp huBox
    have hT' := box_mem_T_of_reg hc hx0 h2cx hlw1 hlogB_le hB1 hδl_pos hδl_le_x
      hg_eq habs_e hlab_mono (Finset.mem_powerset.mp (Finset.mem_filter.mp hu₀T).1)
      (Finset.mem_powerset.mp huP) hgu₀ hreg₀.1 hreg₀.2.1 humap
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huP, hT'.1⟩, hT'.2⟩
  have hBoxes_mass : ∑ t ∈ Boxes, ∑ u ∈ Box t, (D u)⁻¹ ≤ ∑ u ∈ T.filter (fun u => g u ≤ k + 1), (D u)⁻¹ := by
    rw [← Finset.sum_biUnion hBox_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hBox_sub_T
      (fun u _ _ => inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _))
  set rate : ℝ := w ^ (-(d / (4 * Real.log 3))) + w⁻¹
  have hrate_nn : 0 ≤ rate := add_nonneg (Real.rpow_nonneg hw0.le _) (by positivity)
  have hD_nn : ∀ u : Finset ℕ, 0 ≤ (D u)⁻¹ := fun u =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p _ => Nat.cast_nonneg _)
  have hper_box : ∀ t ∈ Boxes, ∀ r ∈ V t,
      ∑ u ∈ (Box t).filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r), (D u)⁻¹ ≤
        rate * ∑ u ∈ Box t, (D u)⁻¹ := by
    intro t htB r hrV
    obtain ⟨u₀, hu₀Bad, rfl⟩ := Finset.mem_image.mp htB
    obtain ⟨hu₀T, hgu₀, hreg₀, _⟩ := Finset.mem_filter.mp hu₀Bad
    have hu₀P : u₀ ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hu₀T).1
    obtain ⟨htM, hI_single, hI_card_ge, hI_card_le⟩ :=
      anchor_box_search_props hw1 hlw_pos hc hB_pos hw_le_B hlogB_le hG0_lo
        hnonsearch hP_prime (fun p hp => (hP_lab' p hp).1) (fun _ => rfl) rfl hg_eq
        hnonsearch_le hu₀P (Finset.mem_filter.mp hu₀T).2 hgu₀ hreg₀.1 hreg₀.2.2
    have hown_iff : ∀ i q, own i q ↔
        (ht q ∧ (1 - d) * ((J i).card : ℝ) ≤
          ((@Finset.filter ℕ (al q) (fun _ => Classical.propDecidable _) (J i)).card : ℝ)) := by
      intro i q
      have hfeq : @Finset.filter ℕ (al q) (fun _ => Classical.propDecidable _) (J i) = (J i).filter (al q) := by
        ext p; simp only [Finset.mem_filter]
      rw [hfeq]
      dsimp [own, ht]; tauto
    have hcoll_cl : ∀ i : ℕ, Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo i →
        ∀ r s : ℚ, ht r → ht s → r ≠ s →
          ∀ W : Finset ℕ, (∀ p ∈ W, p ∈ J i ∧ al r p ∧ al s p) →
            w ^ 2 * (W.card : ℝ) ≤ ((J i).card : ℝ) := by
      intro i hi r s hr hs hne W hW
      have hWsub : W ⊆ (J i).filter (fun p => al r p ∧ al s p) := fun p hp => by
        obtain ⟨h1, h2, h3⟩ := hW p hp
        exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
      have hcardW : (W.card : ℝ) ≤ (((J i).filter (fun p => al r p ∧ al s p)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hWsub
      exact (mul_le_mul_of_nonneg_left hcardW (sq_nonneg w)).trans (hcoll' i hi r s hr hs hne)
    exact box_bad_r_bound (M := M) (P := P) (lab := lab) (J := J) (lo := lo) (e := e)
      (al := al) (ht := ht) hw2 hx0 hx1 hd0 hd1 h4clw hlo_pos hP_lab' hJ_b hsearch_gt_C
      hcoll_cl (u₀.val.map lab) htM _ rfl hI_single hI_card_ge hI_card_le r ((hV' _).2 r hrV) _ (by
        intro u hu
        obtain ⟨huBox, hal, hnotag⟩ := Finset.mem_filter.mp hu
        refine ⟨huBox, hal, ?_⟩
        rintro ⟨p, hpu, ⟨hs, hownp, hminp, halp⟩, hbef⟩
        apply hnotag
        refine ⟨p, hpu, ⟨hs, (hown_iff _ _).mpr hownp, fun q' hq' => hminp q' ((hown_iff _ _).mp hq'), halp⟩, ?_⟩
        intro q0 hq0 hlt q' ⟨hs0, hown0, hmin0, hal0⟩
        exact hbef q0 hq0 hlt q' ⟨hs0, (hown_iff _ _).mp hown0, fun q'' hq'' => hmin0 q'' ((hown_iff _ _).mpr hq''), hal0⟩)
  have hBad_mass : ∑ u ∈ BadAll, (D u)⁻¹ ≤ (N : ℝ) * rate * ∑ t ∈ Boxes, ∑ u ∈ Box t, (D u)⁻¹ := by
    calc ∑ u ∈ BadAll, (D u)⁻¹
        ≤ ∑ u ∈ Boxes.biUnion (fun t =>
            (V t).biUnion (fun r => (Box t).filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r))), (D u)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun u _ _ => hD_nn u)
      _ ≤ ∑ t ∈ Boxes, ∑ u ∈ (V t).biUnion
            (fun r => (Box t).filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r)), (D u)⁻¹ :=
          sum_biUnion_le_sum Boxes _ (fun u => (D u)⁻¹) hD_nn
      _ ≤ ∑ t ∈ Boxes, ∑ r ∈ V t,
            ∑ u ∈ (Box t).filter (fun u => (∀ p ∈ u, C < e p → al r p) ∧ ¬ tag u r), (D u)⁻¹ :=
          Finset.sum_le_sum fun t _ => sum_biUnion_le_sum (V t) _ (fun u => (D u)⁻¹) hD_nn
      _ ≤ ∑ t ∈ Boxes, ∑ _r ∈ V t, rate * ∑ u ∈ Box t, (D u)⁻¹ :=
          Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun r hr => hper_box t ht r hr
      _ = ∑ t ∈ Boxes, ((V t).card : ℝ) * (rate * ∑ u ∈ Box t, (D u)⁻¹) := by simp
      _ ≤ ∑ t ∈ Boxes, (N : ℝ) * (rate * ∑ u ∈ Box t, (D u)⁻¹) := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hV' t).1)
            (mul_nonneg hrate_nn (Finset.sum_nonneg fun u _ => hD_nn u))
      _ = (N : ℝ) * rate * ∑ t ∈ Boxes, ∑ u ∈ Box t, (D u)⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
  calc B ^ 2 * ∑ u ∈ BadAll, (D u)⁻¹
      ≤ B ^ 2 * ((N : ℝ) * rate * ∑ t ∈ Boxes, ∑ u ∈ Box t, (D u)⁻¹) :=
        mul_le_mul_of_nonneg_left hBad_mass (sq_nonneg B)
    _ = (N : ℝ) * rate * (B ^ 2 * ∑ t ∈ Boxes, ∑ u ∈ Box t, (D u)⁻¹) := by ring
    _ ≤ (N : ℝ) * rate * (B ^ 2 * ∑ u ∈ T.filter (fun u => g u ≤ k + 1), (D u)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBoxes_mass (sq_nonneg B))
          (mul_nonneg (Nat.cast_nonneg N) hrate_nn)
    _ ≤ (N : ℝ) * rate * Cenv :=
        mul_le_mul_of_nonneg_left hEnvz (mul_nonneg (Nat.cast_nonneg N) hrate_nn)
    _ = (N : ℝ) * Cenv * rate := by ring
    _ ≤ δ := hdecay

end BadTagMass

lemma step_H2 : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  BadTagMass.bad_tag_from_envelope CompactBoxMass.envelope
end Child2

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.main step_H1 step_H2
