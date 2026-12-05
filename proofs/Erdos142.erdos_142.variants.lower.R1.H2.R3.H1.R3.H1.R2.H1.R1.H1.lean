import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-
Quantitative U³ inverse over the prime cyclic group, with the literal local
quadratic, translation-averaged correlation, and Bohr stability requirements.

Mathematical sources: Leng, arXiv:2212.09635, Appendix A.2–A.4; Green–Tao,
arXiv:math/0503014; the prime Freiman graph refinement is due to Gowers.
The fourfold Bohr argument follows the known Croot–Sisask/Schoen–Sisask
almost-periodicity strategy, using direct finite scalar moment sampling and
a finite Riesz-product large-spectrum argument. The BSG argument uses the
finite Fox–Sudakov dependent random choice method, reusing our earlier
#47363 H3 formalization; compare Adam McKenna's independent Lean development.
The high-order growth step is Mathlib's Plünnecke–Ruzsa theorem.
-/

/- Local proof component: BoxEnergy. -/

open scoped BigOperators ComplexConjugate

namespace Event142PrimeFreiman

theorem weighted_rows_sq {G : Type*} (H : Finset G) (u t : G → ℂ)
    (hu : ∀ h∈H, ‖u h‖ ≤ 1) :
    ‖∑ h∈H, u h*t h‖^2 ≤ (H.card:ℝ)*(∑ h∈H, ‖t h‖^2) := by
  have hnorm : ‖∑ h∈H, u h*t h‖ ≤ ∑ h∈H, ‖t h‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro h hh
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu h hh)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun h => ‖t h‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

theorem square_sum_as_box {G : Type*} (Y : Finset G) (T : G→ℂ) :
    ((‖∑ y∈Y, T y‖^2 : ℝ):ℂ) = ∑ y∈Y, ∑ z∈Y, T y*conj (T z) := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,←map_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Exact boxed fourth-moment inequality for two arbitrary bounded factors. -/
theorem box_cauchy_fourth {G : Type*} {H : Type*} (X : Finset G) (Y : Finset H)
    (u : G→ℂ) (v : H→ℂ) (W : G→H→ℂ)
    (hu : ∀ x∈X, ‖u x‖ ≤ 1) (hv : ∀ y∈Y, ‖v y‖ ≤ 1) :
    ‖∑ x∈X, ∑ y∈Y, u x*v y*W x y‖^4 ≤
      (X.card:ℝ)^2*(Y.card:ℝ)^2*
        ‖∑ y∈Y, ∑ z∈Y, ∑ x∈X, ∑ w∈X, W x y*conj (W x z)*conj (W w y)*W w z‖ := by
  let R (x : G) := ∑ y∈Y, v y*W x y
  let C (y z : H) := ∑ x∈X, W x y*conj (W x z)
  have he : (∑ x∈X, ∑ y∈Y, u x*v y*W x y) = ∑ x∈X, u x*R x := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [R,Finset.mul_sum,mul_assoc]
  rw [he]
  have hsq1 := weighted_rows_sq X u R hu
  have hA : ((∑ x∈X, ‖R x‖^2 : ℝ):ℂ) =
      ∑ y∈Y, ∑ z∈Y, v y*conj (v z)*C y z := by
    rw [Complex.ofReal_sum]
    simp_rw [R,square_sum_as_box]
    calc
      _ = ∑ y∈Y, ∑ x∈X, ∑ z∈Y, v y*W x y*conj (v z*W x z) := Finset.sum_comm
      _ = ∑ y∈Y, ∑ z∈Y, ∑ x∈X, v y*W x y*conj (v z*W x z) := by
        apply Finset.sum_congr rfl
        intro y _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro z _
        rw [show C y z=∑ x∈X,W x y*conj (W x z) from rfl,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [map_mul]
        ring
  have hnorm := congrArg (norm : ℂ→ℝ) hA
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
  rw [hnorm] at hsq1
  let S := Y ×ˢ Y
  let U (q : H×H) := v q.1*conj (v q.2)
  let V (q : H×H) := C q.1 q.2
  have hU (q : H×H) (hq : q∈S) : ‖U q‖ ≤ 1 := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hq
    simp only [U,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hv _ h1) (norm_nonneg _) (hv _ h2)
  have hsq2 := weighted_rows_sq S U V hU
  change ‖∑ q∈Y ×ˢ Y,v q.1*conj (v q.2)*C q.1 q.2‖^2 ≤
    ((Y ×ˢ Y).card:ℝ)*(∑ q∈Y ×ˢ Y, ‖C q.1 q.2‖^2) at hsq2
  rw [Finset.card_product,Nat.cast_mul,
    Finset.sum_product' Y Y (fun y z => v y*conj (v z)*C y z),
    Finset.sum_product' Y Y (fun y z => ‖C y z‖^2)] at hsq2
  have hexp : ((∑ y∈Y, ∑ z∈Y, ‖C y z‖^2 : ℝ):ℂ) =
       ∑ y∈Y, ∑ z∈Y, ∑ x∈X, ∑ w∈X,W x y*conj (W x z)*conj (W w y)*W w z := by
    simp only [Complex.ofReal_sum,C,square_sum_as_box,map_mul,starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro w _
    ring
  have h2 := congrArg (norm : ℂ→ℝ) hexp
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h2
  have H1 := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
  rw [← pow_mul,mul_pow] at H1
  rw [show 2*2=4 by decide] at H1
  rw [h2] at hsq2
  exact H1.trans (by
    rw [pow_two (Y.card:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _))

/-- Reparametrize every boxed tuple by x,d and two difference coordinates. -/
theorem shear_four {G : Type*} [AddCommGroup G] [Fintype G]
    (T : G→G→G→G→ℂ) :
    (∑ y : G, ∑ z : G, ∑ x : G, ∑ w : G, T x w y z) =
      ∑ h : G, ∑ k : G, ∑ d : G, ∑ x : G, T x (x+d) (x+h) (x+k) := by
  have hsum (x : G) (F : G→ℂ) : (∑ y : G, F y) = ∑ y : G, F (x+y) :=
    (Equiv.sum_comp (Equiv.addLeft x) F).symm
  calc
    _ = ∑ y : G, ∑ x : G, ∑ z : G, ∑ w : G, T x w y z := by
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ = ∑ x : G, ∑ y : G, ∑ z : G, ∑ w : G, T x w y z := Finset.sum_comm
    _ = ∑ x : G, ∑ h : G, ∑ k : G, ∑ d : G, T x (x+d) (x+h) (x+k) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hsum x (fun y => ∑ z : G, ∑ w : G, T x w y z)]
      apply Finset.sum_congr rfl
      intro y _
      rw [hsum x (fun z => ∑ w : G, T x w (x+y) z)]
      apply Finset.sum_congr rfl
      intro z _
      exact hsum x (fun w => T x w (x+y) (x+z))
    _ = ∑ h : G, ∑ x : G, ∑ k : G, ∑ d : G, T x (x+d) (x+h) (x+k) := Finset.sum_comm
    _ = ∑ h : G, ∑ k : G, ∑ x : G, ∑ d : G, T x (x+d) (x+h) (x+k) := by
      apply Finset.sum_congr rfl
      intro h _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm

theorem char_orthog_short {p : ℕ} [NeZero p] (E : ZMod p→ℂ) (h0 : E 0=1)
    (ha : ∀ x y, E (x+y)=E x*E y) (hprim : ∀ k, E k=1→k=0) (k : ZMod p) :
    (∑ x : ZMod p, E (x*k)) = if k=0 then (p:ℂ) else 0 := by
  classical
  by_cases hk : k=0
  · simp [hk,h0,ZMod.card]
  · rw [if_neg hk]
    let r := ∑ x : ZMod p, E (x*k)
    change r=0
    have shift : (∑ x : ZMod p, E ((x+1)*k)) = r :=
      Equiv.sum_comp (Equiv.addRight 1) (fun x => E (x*k))
    simp only [add_mul,one_mul,ha,← Finset.sum_mul] at shift
    have hh : r*(E k-1)=0 := by rw [mul_sub,mul_one,sub_eq_zero]; exact shift
    exact (mul_eq_zero.mp hh).resolve_right (fun h => hk (hprim _ (sub_eq_zero.mp h)))

/-- Exact selected-frequency compatibility count, with the fourth difference
forced by the first three rather than counted in an additional dimension. -/
def selectorCount {p : ℕ} [NeZero p] (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p) : ℕ :=
  ∑ h : ZMod p, ∑ k : ZMod p, ∑ d : ZMod p,
    if h∈H ∧ k∈H ∧ h-d∈H ∧ k-d∈H ∧ -ξ h+ξ k+ξ (h-d)-ξ (k-d)=0 then 1 else 0

/-- Derivative-frequency boxed average loses no factors of p; its surviving
rows are precisely the compatible additive quadruples. -/
theorem selected_box_controls_energy {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hunit : ∀ x, ‖E x‖=1)
    (hprim : ∀ k, E k=1→k=0)
    (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p)
    (c : ZMod p→ℂ) (hcb : ∀ x, ‖c x‖ ≤ 1) (hcz : ∀ x∉H,c x=0)
    (u v : ZMod p→ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    ‖∑ x : ZMod p, ∑ y : ZMod p, u x*v y*c (y-x)*E (-(ξ (y-x)*x))‖^4 ≤
      (p:ℝ)^5*(selectorCount H ξ:ℝ) := by
  classical
  let W (x y : ZMod p) := c (y-x)*E (-(ξ (y-x)*x))
  let X : Finset (ZMod p) := Finset.univ
  let Δ (h k d : ZMod p) := -ξ h+ξ k+ξ (h-d)-ξ (k-d)
  let ρ (h k d : ZMod p) := ξ (h-d)-ξ (k-d)
  let Q (h k d : ZMod p) := c h*conj (c k)*conj (c (h-d))*c (k-d)*E (d*ρ h k d)
  let I (h k d : ZMod p) := if h∈H ∧ k∈H ∧ h-d∈H ∧ k-d∈H ∧ Δ h k d=0 then (1:ℝ) else 0
  have hb := box_cauchy_fourth X X u v W (fun x _=>hu x) (fun y _=>hv y)
  have hsplit : (∑ x : ZMod p, ∑ y : ZMod p, u x*v y*c (y-x)*E (-(ξ (y-x)*x))) =
      ∑ x∈X, ∑ y∈X, u x*v y*W x y := by
    simp only [mul_assoc,W,X]
  rw [hsplit]
  refine hb.trans ?_
  have hterm (h k d x : ZMod p) :
      W x (x+h)*conj (W x (x+k))*conj (W (x+d) (x+h))*W (x+d) (x+k) =
      Q h k d*E (x*Δ h k d) := by
    have hs (a b : ZMod p) : x+a-(x+b) = a-b := by ring
    simp only [W,add_sub_cancel_left,hs,map_mul,hc,Q]
    have he :
        -(ξ h*x) + -(-(ξ k*x)) + -(-(ξ (h-d)*(x+d))) + -(ξ (k-d)*(x+d)) =
          d*ρ h k d + x*Δ h k d := by dsimp [ρ,Δ]; ring
    have hmm := congrArg E he
    simp only [ha] at hmm
    linear_combination (c h*conj (c k)*conj (c (h-d))*c (k-d))*hmm
  have habs (h k d : ZMod p) : ‖∑ x : ZMod p, Q h k d*E (x*Δ h k d)‖ ≤ (p:ℝ)*I h k d := by
    rw [← Finset.mul_sum,char_orthog_short E h0 ha hprim]
    by_cases hz : Δ h k d=0
    · rw [if_pos hz]
      by_cases hH : h∈H ∧ k∈H ∧ h-d∈H ∧ k-d∈H
      · rcases hH with ⟨h1,h2,h3,h4⟩
        simp only [I,h1,h2,h3,h4,hz,and_self,if_true,norm_mul,Complex.norm_natCast,mul_one]
        apply mul_le_of_le_one_left (Nat.cast_nonneg p)
        simp only [Q,norm_mul,Complex.norm_conj,hunit,mul_one]
        exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hcb _) (norm_nonneg _) (hcb _))
          (norm_nonneg _) (hcb _)) (norm_nonneg _) (hcb _)
      · have hQ : Q h k d=0 := by
          by_cases h1 : h∈H
          · by_cases h2 : k∈H
            · by_cases h3 : h-d∈H
              · exact by simp [Q,hcz _ (fun h4 => hH ⟨h1,h2,h3,h4⟩)]
              · simp [Q,hcz _ h3]
            · simp [Q,hcz _ h2]
          · simp [Q,hcz _ h1]
        simp [hQ,I,hH,hz]
    · rw [if_neg hz]
      simp [I,hz]
  have hsum := shear_four (fun x w y z => W x y*conj (W x z)*conj (W w y)*W w z)
  simp only [X,Finset.card_univ,ZMod.card]
  rw [hsum]
  simp_rw [hterm]
  have hs :
      ‖∑ h : ZMod p, ∑ k : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p, Q h k d*E (x*Δ h k d)‖
        ≤ (p:ℝ)*(selectorCount H ξ:ℝ) := by
    calc
      _ ≤ ∑ h : ZMod p, ∑ k : ZMod p, ∑ d : ZMod p, ‖∑ x : ZMod p, Q h k d*E (x*Δ h k d)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h _ => (norm_sum_le _ _).trans ?_))
        exact Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
      _ ≤ ∑ h : ZMod p, ∑ k : ZMod p, ∑ d : ZMod p, (p:ℝ)*I h k d :=
        Finset.sum_le_sum (fun h _ => Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun d _ => habs h k d)))
      _ = _ := by simp only [← Finset.mul_sum,selectorCount, Nat.cast_sum, Nat.cast_ite,
                              Nat.cast_one,Nat.cast_zero,I,Δ]
  exact (calc
      _ ≤ (p:ℝ)^2*(p:ℝ)^2*((p:ℝ)*(selectorCount H ξ:ℝ)) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (p:ℝ)^5*(selectorCount H ξ:ℝ) := by ring)

def compatibleTriples {p : ℕ} [NeZero p] (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p) :
    Finset (ZMod p × ZMod p × ZMod p) :=
  Finset.univ.filter (fun t => let (h,k,d) := t
    h∈H ∧ k∈H ∧ h-d∈H ∧ k-d∈H ∧ -ξ h+ξ k+ξ (h-d)-ξ (k-d)=0)

lemma selectorCount_eq_card {p : ℕ} [NeZero p] (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p) :
    selectorCount H ξ = (compatibleTriples H ξ).card := by
  classical
  let P (h k d : ZMod p) := h∈H ∧ k∈H ∧ h-d∈H ∧ k-d∈H ∧ -ξ h+ξ k+ξ (h-d)-ξ (k-d)=0
  let S : Finset (ZMod p) := Finset.univ
  let f (t : ZMod p × ZMod p × ZMod p) : ℕ := if P t.1 t.2.1 t.2.2 then 1 else 0
  have h1 : (compatibleTriples H ξ).card = ∑ t : ZMod p × ZMod p × ZMod p, f t := by
    dsimp only [f]
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    apply Finset.filter_congr
    rintro ⟨h,k,d⟩ _
    rfl
  rw [h1]
  change _ = ∑ t∈(Finset.univ : Finset (ZMod p × ZMod p × ZMod p)),f t
  rw [show (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)) = S ×ˢ (S ×ˢ S) by
    simp [S,Finset.univ_product_univ]]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_product]

def additiveQuadruples {G : Type*} [Fintype G] [DecidableEq G] [AddCommMonoid G] (Γ : Finset G) :
    Finset (G × G × G × G) :=
  Finset.univ.filter (fun t => let (a,b,c,d) := t
    a∈Γ ∧ b∈Γ ∧ c∈Γ ∧ d∈Γ ∧ a+b=c+d)

theorem selectorCount_le_graph_energy {p : ℕ} [NeZero p] (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p) :
    selectorCount H ξ ≤ (additiveQuadruples (H.image (fun h => (h,ξ h)))).card := by
  classical
  rw [selectorCount_eq_card]
  let g (h : ZMod p) := (h,ξ h)
  let J (t : ZMod p × ZMod p × ZMod p) :=
    (g t.1,g (t.2.1-t.2.2),g t.2.1,g (t.1-t.2.2))
  apply Finset.card_le_card_of_injOn J
  · rintro ⟨h,k,d⟩ ht
    have ⟨hh,hk,hhd,hkd,he⟩ := (Finset.mem_filter.mp ht).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_,?_,?_,?_⟩
    · exact Finset.mem_image_of_mem _ hh
    · exact Finset.mem_image_of_mem _ hkd
    · exact Finset.mem_image_of_mem _ hk
    · exact Finset.mem_image_of_mem _ hhd
    · apply Prod.ext
      · change h+(k-d)=k+(h-d)
        ring
      · change ξ h+ξ (k-d)=ξ k+ξ (h-d)
        linear_combination -he
  · rintro ⟨h,k,d⟩ _ ⟨h',k',d'⟩ _ he
    have hh : h=h' := congrArg (fun q : (ZMod p×ZMod p) × (ZMod p×ZMod p) ×
        (ZMod p×ZMod p) × (ZMod p×ZMod p) => q.1.1) he
    have hk : k=k' := congrArg (fun q : (ZMod p×ZMod p) × (ZMod p×ZMod p) ×
        (ZMod p×ZMod p) × (ZMod p×ZMod p) => q.2.2.1.1) he
    have hd : k-d=k'-d' := congrArg (fun q : (ZMod p×ZMod p) × (ZMod p×ZMod p) ×
        (ZMod p×ZMod p) × (ZMod p×ZMod p) => q.2.1.1) he
    subst h'
    subst k'
    have hd' : d=d' := by linear_combination -hd
    subst d'
    rfl

/-- Direct derivative-row mass form of the selected graph-energy bound. The
two bounded inputs can differ, and all chosen rows may have distinct phases. -/
theorem derivative_row_mass_controls_graph_energy {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hunit : ∀ x, ‖E x‖=1)
    (hprim : ∀ k, E k=1→k=0)
    (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p)
    (u v : ZMod p→ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    (∑ h∈H, ‖∑ x : ZMod p, u x*v (x+h)*E (-(ξ h*x))‖)^4 ≤
      (p:ℝ)^5*((additiveQuadruples (H.image (fun h => (h,ξ h)))).card:ℝ) := by
  classical
  let R (h : ZMod p) := ∑ x : ZMod p, u x*v (x+h)*E (-(ξ h*x))
  let phase (z : ℂ) := conj z/(‖z‖:ℂ)
  let c (h : ZMod p) := if h∈H then phase (R h) else 0
  have hp (z : ℂ) : ‖phase z‖ ≤ 1 := by
    by_cases hz : z=0
    · simp [phase,hz]
    · simp [phase,Complex.norm_real,norm_ne_zero_iff.mpr hz]
  have hphase (z : ℂ) : phase z*z=(‖z‖:ℂ) := by
    by_cases hz : z=0
    · simp [phase,hz]
    · have h0 : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      unfold phase
      apply (div_mul_eq_mul_div _ _ _).trans
      apply (div_eq_iff h0).2
      rw [mul_comm (conj z) z,Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq,pow_two,Complex.ofReal_mul]
  have hcb (h : ZMod p) : ‖c h‖ ≤ 1 := by
    by_cases hh : h∈H <;> simp [c,hh,hp]
  have hcz (h : ZMod p) (hh : h∉H) : c h=0 := by simp [c,hh]
  have heq : ((∑ h∈H, ‖R h‖:ℝ):ℂ) =
      ∑ x : ZMod p, ∑ y : ZMod p, u x*v y*c (y-x)*E (-(ξ (y-x)*x)) := by
    calc
      _ = ∑ h∈H, phase (R h)*R h := by rw [Complex.ofReal_sum]; simp_rw [hphase]
      _ = ∑ h : ZMod p, c h*R h := by
        simp only [c,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
      _ = ∑ h : ZMod p, ∑ x : ZMod p, u x*v (x+h)*c h*E (-(ξ h*x)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [show R h=∑ x : ZMod p,u x*v (x+h)*E (-(ξ h*x)) from rfl,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = ∑ x : ZMod p, ∑ h : ZMod p, u x*v (x+h)*c h*E (-(ξ h*x)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        have hh := Equiv.sum_comp (Equiv.addLeft x)
          (fun y : ZMod p => u x*v y*c (y-x)*E (-(ξ (y-x)*x)))
        change (∑ h : ZMod p, u x*v (x+h)*c (x+h-x)*E (-(ξ (x+h-x)*x))) = _ at hh
        simpa only [add_sub_cancel_left] using hh
  have hn := congrArg (norm : ℂ→ℝ) heq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hn
  change (∑ h∈H, ‖R h‖)^4 ≤ _
  rw [hn]
  exact (selected_box_controls_energy E h0 ha hc hunit hprim H ξ c hcb hcz u v hu hv).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast selectorCount_le_graph_energy H ξ) (pow_nonneg (Nat.cast_nonneg _) _))

/-- Uniform selection from fourth-moment derivative spectra. The input is
exactly the finite Fourier side of the cube identity; Parseval is explicit. -/
theorem select_fourth_moment_rows {p : ℕ} [NeZero p] (A : ZMod p→ZMod p→ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbound : ∀ h k, ‖A h k‖ ≤ (p:ℝ))
    (hparseval : ∀ h, (∑ k : ZMod p, ‖A h k‖^2) ≤ (p:ℝ)^2)
    (hmoment : δ^8*(p:ℝ)^5 ≤ ∑ h : ZMod p, ∑ k : ZMod p, ‖A h k‖^4) :
    ∃ (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p),
      (∀ h∈H, δ^4*(p:ℝ)/2 ≤ ‖A h (ξ h)‖) ∧
      δ^8*(p:ℝ)^2/2 ≤ ∑ h∈H, ‖A h (ξ h)‖ := by
  classical
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hmax (h : ZMod p) : ∃ k : ZMod p, ∀ j, ‖A h j‖ ≤ ‖A h k‖ := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) (fun k => ‖A h k‖)
      ⟨0,Finset.mem_univ _⟩
    exact ⟨k,fun j => hk j (Finset.mem_univ _)⟩
  choose ξ hξ using hmax
  let M (h : ZMod p) := ‖A h (ξ h)‖
  let H := Finset.univ.filter (fun h : ZMod p => δ^4*(p:ℝ)/2 ≤ M h)
  refine ⟨H,ξ,fun h hh => (Finset.mem_filter.mp hh).2,?_⟩
  have hf (h : ZMod p) : (∑ k : ZMod p, ‖A h k‖^4) ≤ (p:ℝ)^2*(M h)^2 := by
    calc
      _ ≤ ∑ k : ZMod p, (M h)^2*‖A h k‖^2 := by
        apply Finset.sum_le_sum
        intro k _
        have hh := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hξ h k) 2) (sq_nonneg ‖A h k‖)
        simpa only [← pow_add,show 2+2=4 by decide] using hh
      _ ≤ _ := by rw [← Finset.mul_sum,mul_comm]; exact mul_le_mul_of_nonneg_right (hparseval h) (sq_nonneg _)
  have hb := hmoment.trans (Finset.sum_le_sum (fun h (_ : h∈Finset.univ) => hf h))
  rw [← Finset.mul_sum] at hb
  have hs : δ^8*(p:ℝ)^3 ≤ ∑ h : ZMod p, (M h)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [hb]
  have hsplit : (∑ h : ZMod p, (M h)^2) ≤
      (p:ℝ)*(∑ h∈H,M h)+δ^8*(p:ℝ)^3/4 := by
    calc
      _ ≤ ∑ h : ZMod p, ((if h∈H then (p:ℝ)*M h else 0)+δ^8*(p:ℝ)^2/4) := by
        apply Finset.sum_le_sum
        intro h _
        by_cases hm : h∈H
        · have h1 : (M h)^2 ≤ (p:ℝ)*M h := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (hbound h (ξ h)) (norm_nonneg _)
          simpa only [if_pos hm] using h1.trans (le_add_of_nonneg_right (by
            exact div_nonneg (mul_nonneg (pow_nonneg hδ _) (sq_nonneg _)) (by norm_num)))
        · have hlt : M h ≤ δ^4*(p:ℝ)/2 := le_of_not_ge (fun hg => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
          have h2 := pow_le_pow_left₀ (show 0 ≤ M h from norm_nonneg _) hlt 2
          rw [if_neg hm,zero_add]
          linarith only [h2]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum]
        simp [ZMod.card]
        ring
  change _ ≤ ∑ h∈H, M h
  apply le_of_mul_le_mul_left _ hp
  have hδ0 : 0 ≤ δ^8*(p:ℝ)^3 := mul_nonneg (pow_nonneg hδ _) (pow_nonneg hp.le _)
  linarith only [hs,hsplit,hδ0]

/-- Concrete selected derivative-frequency graph, with polynomial energy
and a uniform correlation threshold. Only Fourier moment/Parseval inputs. -/
theorem selected_graph_from_moments {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hunit : ∀ x, ‖E x‖=1)
    (hprim : ∀ k, E k=1→k=0)
    (u v : ZMod p→ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (A : ZMod p→ZMod p→ℂ)
    (hA : ∀ h k, A h k = ∑ x : ZMod p, u x*v (x+h)*E (-(k*x)))
    (hparseval : ∀ h, (∑ k : ZMod p, ‖A h k‖^2) ≤ (p:ℝ)^2)
    (hmoment : δ^8*(p:ℝ)^5 ≤ ∑ h : ZMod p, ∑ k : ZMod p, ‖A h k‖^4) :
    ∃ (H : Finset (ZMod p)) (ξ : ZMod p→ZMod p),
      (∀ h∈H, δ^4*(p:ℝ)/2 ≤ ‖A h (ξ h)‖) ∧
      δ^32*(p:ℝ)^3/16 ≤ ((additiveQuadruples (H.image (fun h => (h,ξ h)))).card:ℝ) := by
  classical
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hbound (h k : ZMod p) : ‖A h k‖ ≤ (p:ℝ) := by
    rw [hA]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _x : ZMod p, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        simp only [norm_mul,hunit,mul_one]
        exact mul_le_one₀ (hu x) (norm_nonneg _) (hv (x+h))
      _ = _ := by simp [ZMod.card]
  obtain ⟨H,ξ,hl,hg⟩ := select_fourth_moment_rows A δ hδ hbound hparseval hmoment
  refine ⟨H,ξ,hl,?_⟩
  have he := derivative_row_mass_controls_graph_energy E h0 ha hc hunit hprim H ξ u v hu hv
  simp only [hA] at hg
  have hh := (pow_le_pow_left₀
    (show 0 ≤ δ^8*(p:ℝ)^2/2 from div_nonneg (mul_nonneg (pow_nonneg hδ _) (sq_nonneg _)) (by norm_num))
    hg 4).trans he
  apply le_of_mul_le_mul_left _ (pow_pos hp 5)
  linarith only [hh]


end Event142PrimeFreiman

/- Local proof component: SpectralTail. -/

open scoped BigOperators ComplexConjugate

namespace Event142AlmostPeriodicBohr

/-- The deterministic Fourier endpoint. Discarding the small T-spectrum
costs only twice its mth-power decay, independent of all its phases. -/
theorem spectral_tail_controls_translation {ι : Type*} (I : Finset ι)
    (C q φ : ι→ℂ) (m : ℕ) (r B : ℝ) (hr : 0 ≤ r)
    (hB : (∑ k∈I, ‖C k‖) ≤ B)
    (hq : ∀ k∈I, ‖q k‖ ≤ 1) (hφ : ∀ k∈I, ‖φ k‖=1)
    (hhigh : ∀ k∈I, 1/2 ≤ ‖q k‖ → ‖φ k-1‖ ≤ r) :
    ‖(∑ k∈I, q k^m*C k*φ k) - (∑ k∈I, q k^m*C k)‖ ≤
      (r+2*(1/2:ℝ)^m)*B := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k∈I, (r+2*(1/2:ℝ)^m)*‖C k‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have he : q k^m*C k*φ k-q k^m*C k=q k^m*C k*(φ k-1) := by ring
      rw [he,norm_mul,norm_mul,norm_pow]
      have hgap : ‖φ k-1‖ ≤ 2 := by
        simpa only [hφ k hk,norm_one,one_add_one_eq_two] using (norm_sub_le (φ k) (1:ℂ))
      have hpow : ‖q k‖^m ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hq k hk) m
      have ht : ‖q k‖^m*‖φ k-1‖ ≤ r+2*(1/2:ℝ)^m := by
        by_cases hh : (1/2:ℝ) ≤ ‖q k‖
        · have hc := (mul_le_of_le_one_left (norm_nonneg _) hpow).trans (hhigh k hk hh)
          have hn : 0 ≤ 2*(1/2:ℝ)^m := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
          linarith only [hc,hn]
        · have hh' := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hh) m
          have hc := mul_le_mul hh' hgap (norm_nonneg _) (pow_nonneg (by norm_num) _)
          linarith only [hc,hr]
      calc
        _ = (‖q k‖^m*‖φ k-1‖)*‖C k‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ = (r+2*(1/2:ℝ)^m)*(∑ k∈I, ‖C k‖) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (add_nonneg hr (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)))

/-- A Fourier expansion and its boosted smoothing are close uniformly. Near
the spectrum Bohr window the original normalized function stays near F(0). -/
theorem smoothing_to_near_one {G ι : Type*} [Zero G] (I : Finset ι)
    (F : G→ℂ) (C q : ι→ℂ) (E : ι→G→ℂ) (m : ℕ) (r B ε : ℝ) (hr : 0 ≤ r)
    (hF0 : F 0=1) (horig : ∀ t, F t=∑ k∈I,C k*E k t)
    (hE0 : ∀ k∈I, E k 0=1)
    (hB : (∑ k∈I, ‖C k‖) ≤ B) (hq : ∀ k∈I, ‖q k‖ ≤ 1)
    (hE : ∀ k∈I, ∀ t, ‖E k t‖=1)
    (hsmooth : ∀ t, ‖F t-(∑ k∈I, q k^m*C k*E k t)‖ ≤ ε)
    (t : G) (hhigh : ∀ k∈I, 1/2 ≤ ‖q k‖ → ‖E k t-1‖ ≤ r) :
    ‖F t-1‖ ≤ 2*ε+(r+2*(1/2:ℝ)^m)*B := by
  let Gm (t : G) := ∑ k∈I, q k^m*C k*E k t
  have hG0 : Gm 0=∑ k∈I,q k^m*C k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [hE0 k hk]
  have hm : ‖Gm t-Gm 0‖ ≤ (r+2*(1/2:ℝ)^m)*B := by
    rw [hG0]
    exact spectral_tail_controls_translation I C q (fun k => E k t) m r B hr hB hq
      (fun k hk => hE k hk t) hhigh
  have h1 : ‖F t-Gm t‖ ≤ ε := hsmooth t
  have h2 : ‖Gm 0-F 0‖ ≤ ε := by rw [norm_sub_rev]; exact hsmooth 0
  have he : F t-1=(F t-Gm t)+(Gm t-Gm 0)+(Gm 0-F 0) := by rw [hF0]; ring
  rw [he]
  have h := (norm_add_le ((F t-Gm t)+(Gm t-Gm 0)) (Gm 0-F 0)).trans
    (add_le_add (norm_add_le (F t-Gm t) (Gm t-Gm 0)) le_rfl)
  linarith only [h,h1,h2,hm]

/-- One witnessed rank list controls the whole large spectrum, without
choosing any Fourier maximizers or needing a regular Bohr radius. -/
def SignedSpan {G : Type*} [AddCommGroup G] (S : Finset G) (x : G) : Prop :=
  ∃ c : G→ℤ, (∀ s∈S, c s = -1 ∨ c s = 0 ∨ c s = 1) ∧ x = ∑ s∈S,c s • s

theorem phase_signed_span {p : ℕ} [NeZero p] (E : ZMod p→ℂ)
    (h0 : E 0=1) (ha : ∀ a b, E (a+b)=E a*E b)
    (hc : ∀ a, conj (E a)=E (-a)) (hunit : ∀ a, ‖E a‖=1)
    (S : Finset (ZMod p)) (r : ℝ) (hr : 0 ≤ r) (t x : ZMod p)
    (ht : ∀ a∈S, ‖E (a*t)-1‖ ≤ r) (hx : SignedSpan S x) :
    ‖E (x*t)-1‖ ≤ (S.card:ℝ)*r := by
  classical
  obtain ⟨c,hc',rfl⟩ := hx
  have hsum (U : Finset (ZMod p)) (hU : U⊆S) :
      ‖E ((∑ s∈U,c s • s)*t)-1‖ ≤ (U.card:ℝ)*r := by
    induction U using Finset.induction_on with
    | empty => simp [h0]
    | @insert a U haU ih =>
      rw [Finset.sum_insert haU,Finset.card_insert_of_notMem haU,Nat.cast_add,Nat.cast_one]
      have haS : a∈S := hU (Finset.mem_insert_self _ _)
      have hUS : U⊆S := fun b hb => hU (Finset.mem_insert_of_mem hb)
      have h1 : ‖E ((c a • a)*t)-1‖ ≤ r := by
        rcases hc' a haS with hh|hh|hh
        · have hz : (-1:ℤ) • a = -a := by simp
          rw [hh,hz,neg_mul,← hc]
          have he : conj (E (a*t)) - 1 = conj (E (a*t)-1) := by simp
          rw [he,Complex.norm_conj]
          exact ht a haS
        · simp [hh,h0,hr]
        · simpa only [hh,one_zsmul] using ht a haS
      rw [add_mul,ha]
      have he (a b : ℂ) : a*b-1=a*(b-1)+(a-1) := by ring
      rw [he]
      have happ := (norm_add_le (E ((c a • a)*t)*(E ((∑ s∈U,c s • s)*t)-1))
        (E ((c a • a)*t)-1)).trans (add_le_add
          (le_of_eq (norm_mul (E ((c a • a)*t)) (E ((∑ s∈U,c s • s)*t)-1))) le_rfl)
      rw [hunit,one_mul] at happ
      linarith only [happ,h1,ih hUS]
  exact hsum S (Finset.Subset.refl _)


end Event142AlmostPeriodicBohr

/- Local proof component: DifferenceSupport. -/

open scoped BigOperators ComplexConjugate

namespace Event142AlmostPeriodicBohr

open Event142PrimeFreiman (char_orthog_short square_sum_as_box)

def diffSet {G : Type*} [AddGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  A.biUnion fun a => A.image fun b => a-b

lemma mem_diffSet {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset G) (x : G) : x∈diffSet A ↔ ∃ a∈A, ∃ b∈A, a-b=x := by
  simp only [diffSet,Finset.mem_biUnion,Finset.mem_image]

noncomputable def differencePacket {G : Type*} [AddGroup G] [DecidableEq G] (A : Finset G) (t : G) : ℂ :=
  (∑ a∈A, ∑ b∈A, if t-a+b∈diffSet A then (1:ℂ) else 0)/(A.card:ℂ)^2

lemma differencePacket_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (hA : A.Nonempty) : differencePacket A 0=1 := by
  have hn : (A.card:ℂ)≠0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have hab (a b : G) (ha : a∈A) (hb : b∈A) : 0-a+b∈diffSet A := by
    exact (mem_diffSet A _).mpr ⟨b,hb,a,ha,by simp [sub_eq_add_neg,add_comm]⟩
  unfold differencePacket
  have H : (∑ a∈A, ∑ b∈A, if 0-a+b∈diffSet A then (1:ℂ) else 0) =
      ∑ _a∈A, ∑ _b∈A,(1:ℂ) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [if_pos (hab a b ha hb)]
  rw [H]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,←pow_two]
  exact div_self (pow_ne_zero _ hn)

lemma differencePacket_support {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : G) (ht : differencePacket A t≠0) :
    ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t := by
  classical
  by_contra hnone
  have hz : (∑ a∈A, ∑ b∈A, if t-a+b∈diffSet A then (1:ℂ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h
    obtain ⟨c,hc,d,hd,he⟩ := (mem_diffSet A _).mp h
    exact hnone ⟨a,ha,b,hb,c,hc,d,hd,by rw [show a+c-b-d=a-b+(c-d) by abel,he]; abel⟩
  apply ht
  rw [differencePacket,hz,zero_div]

def rawTransform {p : ℕ} (E : ZMod p→ℂ) (D : Finset (ZMod p)) (k : ZMod p) : ℂ :=
  ∑ d∈D, E (-(k*d))

theorem indicator_inverse {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hprim : ∀ k, E k=1→k=0) (D : Finset (ZMod p)) (x : ZMod p) :
    (∑ k : ZMod p, rawTransform E D k*E (k*x)) =
      if x∈D then (p:ℂ) else 0 := by
  classical
  simp only [rawTransform,Finset.sum_mul,← ha]
  rw [Finset.sum_comm]
  have hrew (k d : ZMod p) : -(k*d)+k*x=k*(x-d) := by ring
  simp_rw [hrew,char_orthog_short E h0 ha hprim,sub_eq_zero]
  exact Finset.sum_ite_eq D x (fun _ => (p:ℂ))

theorem rawTransform_parseval {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hprim : ∀ k, E k=1→k=0)
    (A : Finset (ZMod p)) :
    (∑ k : ZMod p, ‖rawTransform E A k‖^2) = (p:ℝ)*(A.card:ℝ) := by
  classical
  have he : ((∑ k : ZMod p, ‖rawTransform E A k‖^2 : ℝ):ℂ) = (p:ℂ)*(A.card:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [rawTransform,square_sum_as_box,hc,← ha]
    have hr (k a b : ZMod p) : -(k*a)+ -(-(k*b))=k*(b-a) := by ring
    simp_rw [hr]
    calc
      _ = ∑ a∈A, ∑ k : ZMod p, ∑ b∈A,E (k*(b-a)) := Finset.sum_comm
      _ = ∑ a∈A, ∑ b∈A, ∑ k : ZMod p,E (k*(b-a)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [char_orthog_short E h0 ha hprim,sub_eq_zero,Finset.sum_ite_eq']
        rw [show (∑ a∈A, if a∈A then (p:ℂ) else 0)=∑ _a∈A,(p:ℂ) by
          apply Finset.sum_congr rfl
          intro a ha
          rw [if_pos ha]]
        simp [mul_comm]
  exact_mod_cast he

noncomputable def packetCoeff {p : ℕ} (E : ZMod p→ℂ) (A : Finset (ZMod p)) (k : ZMod p) : ℂ :=
    rawTransform E (diffSet A) k * rawTransform E A k * conj (rawTransform E A k) /
      ((p:ℂ)*(A.card:ℂ)^2)

theorem differencePacket_fourier {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hprim : ∀ k, E k=1→k=0)
    (A : Finset (ZMod p)) (t : ZMod p) :
    differencePacket A t = ∑ k : ZMod p, packetCoeff E A k * E (k*t) := by
  classical
  have hp : (p:ℂ)≠0 := by exact_mod_cast NeZero.ne p
  have hind (x : ZMod p) :
      (if x∈diffSet A then (1:ℂ) else 0)=
        (∑ k : ZMod p, rawTransform E (diffSet A) k*E (k*x))/(p:ℂ) := by
    rw [indicator_inverse E h0 ha hprim]
    by_cases hh : x∈diffSet A <;> simp [hh,hp]
  unfold differencePacket
  simp_rw [hind]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  have hdiv (z : ℂ) : z*(p:ℂ)⁻¹*((A.card:ℂ)^2)⁻¹=z/((p:ℂ)*(A.card:ℂ)^2) := by ring
  rw [hdiv]
  have hswap : (∑ a∈A, ∑ b∈A, ∑ k : ZMod p, rawTransform E (diffSet A) k*E (k*(t-a+b))) =
      ∑ k : ZMod p, ∑ a∈A, ∑ b∈A,rawTransform E (diffSet A) k*E (k*(t-a+b)) := by
    calc
      _ = ∑ a∈A, ∑ k : ZMod p, ∑ b∈A, rawTransform E (diffSet A) k*E (k*(t-a+b)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  unfold packetCoeff
  have hconj : conj (rawTransform E A k)=∑ b∈A, E (k*b) := by
    simp [rawTransform,map_sum,hc]
  have hsplit : (∑ a∈A, ∑ b∈A, rawTransform E (diffSet A) k*E (k*(t-a+b))) =
      rawTransform E (diffSet A) k*rawTransform E A k*conj (rawTransform E A k)*E (k*t) := by
    rw [hconj,show rawTransform E A k=(∑ a∈A,E (-(k*a))) from rfl]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [show (∑ a∈A, ∑ b∈A, rawTransform E (diffSet A) k*E (-(k*b))*E (k*a)*E (k*t)) =
      ∑ a∈A, ∑ b∈A, rawTransform E (diffSet A) k*E (-(k*a))*E (k*b)*E (k*t) from Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have hph : k*(t-a+b)=-(k*a)+k*b+k*t := by ring
    rw [hph,ha,ha]
    ring
  rw [hsplit]
  ring

theorem packetCoeff_l1 {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hunit : ∀ x, ‖E x‖=1) (hprim : ∀ k, E k=1→k=0)
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    (∑ k : ZMod p, ‖packetCoeff E A k‖) ≤ (p:ℝ)/(A.card:ℝ) := by
  have hA0 : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hraw (k : ZMod p) : ‖rawTransform E (diffSet A) k‖ ≤ (p:ℝ) := by
    apply (norm_sum_le _ _).trans
    simp only [hunit,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hD := Finset.card_le_univ (diffSet A)
    rw [ZMod.card] at hD
    exact_mod_cast hD
  calc
    _ ≤ ∑ k : ZMod p, ‖rawTransform E A k‖^2/(A.card:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k _
      simp only [packetCoeff,norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_conj]
      apply (div_le_iff₀ (mul_pos hp (sq_pos_of_pos hA0))).2
      have he :
          (‖rawTransform E A k‖^2/(A.card:ℝ)^2)*((p:ℝ)*(A.card:ℝ)^2) =
            (p:ℝ)*‖rawTransform E A k‖^2 := by
        field_simp [hA0.ne']
      rw [he]
      simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_right (hraw k) (sq_nonneg ‖rawTransform E A k‖)
    _ = _ := by
      simp only [div_eq_mul_inv,← Finset.sum_mul,rawTransform_parseval E h0 ha hc hprim A]
      field_simp [hA0.ne']


end Event142AlmostPeriodicBohr

/- Local proof component: Assemble. -/

open scoped BigOperators ComplexConjugate

namespace Event142AlmostPeriodicBohr

noncomputable def probabilityFourier {p : ℕ} (E : ZMod p→ℂ) (T : Finset (ZMod p))
    (k : ZMod p) : ℂ := rawTransform E T k/(T.card:ℂ)

noncomputable def smoothAvg {G : Type*} [Sub G] (T : Finset G) (f : G→ℂ) (t : G) : ℂ :=
  (∑ a∈T,f (t-a))/(T.card:ℂ)

noncomputable def smoothIter {G : Type*} [Sub G] (T : Finset G) (f : G→ℂ) : ℕ→G→ℂ
  | 0 => f
  | m+1 => smoothAvg T (smoothIter T f m)

theorem smoothIter_fourier {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (ha : ∀ x y,E (x+y)=E x*E y)
    (T : Finset (ZMod p)) (F C : ZMod p→ℂ)
    (hF : ∀ t,F t=∑ k : ZMod p,C k*E (k*t)) (m : ℕ) (t : ZMod p) :
    smoothIter T F m t = ∑ k : ZMod p, (probabilityFourier E T k)^m*C k*E (k*t) := by
  induction m generalizing t with
  | zero => simpa only [smoothIter,pow_zero,one_mul] using hF t
  | succ m ih =>
    simp only [smoothIter,smoothAvg,ih]
    rw [Finset.sum_comm]
    have hdiv (g : ZMod p→ℂ) :
        (∑ k : ZMod p,g k)/(T.card:ℂ) = ∑ k : ZMod p,g k/(T.card:ℂ) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    rw [hdiv]
    apply Finset.sum_congr rfl
    intro k _
    have hs : (∑ a∈T, probabilityFourier E T k^m*C k*E (k*(t-a))) =
        probabilityFourier E T k^m*C k*E (k*t)*rawTransform E T k := by
      simp only [rawTransform,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have he : k*(t-a)=k*t + -(k*a) := by ring
      rw [he,ha]
      ring
    rw [hs,pow_succ]
    unfold probabilityFourier
    ring

theorem probabilityFourier_norm {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (hunit : ∀ x, ‖E x‖=1) (T : Finset (ZMod p)) (k : ZMod p) :
    ‖probabilityFourier E T k‖ ≤ 1 := by
  by_cases hT : T.Nonempty
  · have hc : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
    rw [probabilityFourier,norm_div,Complex.norm_natCast]
    apply (div_le_one hc).2
    apply (norm_sum_le _ _).trans
    simp [hunit]
  · have hT' : T=∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp [probabilityFourier,hT',rawTransform]

/-- Fully finite bridge from the two existing analytic inputs: boosted
almost-periodicity for the concrete difference packet, and signed-span
control of the half-large Fourier spectrum of the smoothing measure. -/
theorem span_window_in_fourfold_difference {p : ℕ} [NeZero p]
    (E : ZMod p→ℂ) (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hunit : ∀ x, ‖E x‖=1) (hprim : ∀ k, E k=1→k=0)
    (A T S : Finset (ZMod p)) (hA : A.Nonempty)
    (m : ℕ) (ε radius : ℝ) (hr : 0 ≤ radius)
    (hsmooth : ∀ t, ‖differencePacket A t-smoothIter T (differencePacket A) m t‖ ≤ ε)
    (hspan : ∀ k, 1/2 ≤ ‖probabilityFourier E T k‖ → SignedSpan S k)
    (hbudget : 2*ε + ((S.card:ℝ)*radius + 2*(1/2:ℝ)^m)*((p:ℝ)/(A.card:ℝ)) < 1)
    (t : ZMod p) (ht : ∀ s∈S, ‖E (s*t)-1‖ ≤ radius) :
    ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t := by
  have hs : ∀ t, ‖differencePacket A t -
      (∑ k : ZMod p, (probabilityFourier E T k)^m*packetCoeff E A k*E (k*t))‖ ≤ ε := by
    intro x
    rw [← smoothIter_fourier E ha T (differencePacket A) (packetCoeff E A)
      (differencePacket_fourier E h0 ha hc hprim A) m x]
    exact hsmooth x
  have hhs : ∀ k∈(Finset.univ : Finset (ZMod p)), 1/2 ≤ ‖probabilityFourier E T k‖ →
      ‖E (k*t)-1‖ ≤ (S.card:ℝ)*radius := fun k _ hk =>
    phase_signed_span E h0 ha hc hunit S radius hr t k ht (hspan k hk)
  have hn := smoothing_to_near_one (Finset.univ : Finset (ZMod p))
    (differencePacket A) (packetCoeff E A) (probabilityFourier E T)
    (fun k t => E (k*t)) m ((S.card:ℝ)*radius) ((p:ℝ)/(A.card:ℝ)) ε
    (mul_nonneg (Nat.cast_nonneg _) hr) (differencePacket_zero A hA)
    (differencePacket_fourier E h0 ha hc hprim A) (fun k _ => by simp [h0])
    (packetCoeff_l1 E h0 ha hc hunit hprim A hA)
    (fun k _ => probabilityFourier_norm E hunit T k) (fun k _ x => hunit _) hs t hhs
  apply differencePacket_support A t
  intro hn0
  rw [hn0,zero_sub,norm_neg,norm_one] at hn
  linarith only [hn,hbudget]


end Event142AlmostPeriodicBohr

/- Local proof component: Budget. -/

open scoped BigOperators ComplexConjugate

namespace Event142AlmostPeriodicBohr

noncomputable def logDensity {p : ℕ} (A : Finset (ZMod p)) : ℝ :=
  1+Real.log ((p:ℝ)/(A.card:ℝ))

/-- Normalized finite statement of the boosted APAP almost-period theorem
specialized to the concrete difference packet at error 1/8. -/
def BoostedDifferenceSmoothing : Prop :=
  ∀ (p : ℕ) [NeZero p] (A : Finset (ZMod p)), A.Nonempty →
    ∀ m : ℕ, 0 < m → ∃ T : Finset (ZMod p), T.Nonempty ∧
      Real.exp (-(2:ℝ)^19*(logDensity A)^2*(m:ℝ)^2) ≤ (T.card:ℝ)/(p:ℝ) ∧
      ∀ t, ‖differencePacket A t-smoothIter T (differencePacket A) m t‖ ≤ 1/8

/-- Counting-Fourier form of APAP Chang for the half-large spectrum. -/
def HalfSpectrumRank : Prop :=
  ∀ (p : ℕ) [NeZero p] (E : ZMod p→ℂ), E 0=1 →
    (∀ x y, E (x+y)=E x*E y) → (∀ x, conj (E x)=E (-x)) →
    (∀ x, ‖E x‖=1) → (∀ k, E k=1→k=0) →
    ∀ T : Finset (ZMod p), T.Nonempty →
      ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ 1024*(2+Real.log ((p:ℝ)/(T.card:ℝ))) ∧
        ∀ k, 1/2 ≤ ‖probabilityFourier E T k‖ → SignedSpan S k

lemma log_two_coarse : (1/2:ℝ) ≤ Real.log 2 ∧ Real.log (2:ℝ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  exact ⟨by linarith only [h],by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]⟩

lemma short_power_budget (B : ℝ) (hB : 1 ≤ B) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ 9*(1+Real.log B) ∧
      (2*(1/2:ℝ)^m)*B ≤ 1/8 := by
  let L := 1+Real.log B
  let m := ⌈8*L⌉₊
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hB]
  have hm : 8*L ≤ (m:ℝ) := Nat.le_ceil _
  have hm0 : 0 < (m:ℝ) := by linarith only [hL,hm]
  refine ⟨m,by exact_mod_cast hm0,?_,?_⟩
  · have h := Nat.ceil_lt_add_one (show 0 ≤ 8*L by linarith only [hL])
    linarith only [hL,h]
  have h16 : 16*B ≤ (2:ℝ)^m := by
    apply (Real.log_le_log_iff (mul_pos (by norm_num) hB0)
      (pow_pos (by norm_num) _)).1
    rw [Real.log_mul (by norm_num) hB0.ne',Real.log_pow,show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left log_two_coarse.1 hm0.le
    change 4*Real.log (2:ℝ)+Real.log B ≤ (m:ℝ)*Real.log (2:ℝ)
    have hlog := Real.log_nonneg hB
    dsimp [L] at hm
    nlinarith only [hh,hm,hlog,log_two_coarse.2]
  rw [one_div_pow,show 2*(1/(2:ℝ)^m)*B=(2*B)/(2:ℝ)^m by ring]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) _)).2
  linarith only [h16]

lemma rank_and_radius_budget (B : ℝ) (hB : 1 ≤ B) (D : ℕ)
    (hD : (D:ℝ) ≤ (2:ℝ)^38*(1+Real.log B)^4) :
    Real.exp (-(64*(1+Real.log B))) ≤ 1/(64*B*((D:ℝ)+1)) := by
  let L := 1+Real.log B
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hB]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hD0 : 0 < (D:ℝ)+1 := by
    have h := Nat.cast_nonneg (α := ℝ) D
    linarith
  have hL4 : 1 ≤ L^4 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 4
  have hD' : (D:ℝ)+1 ≤ (2:ℝ)^39*L^4 := by
    norm_num [L] at hD ⊢
    change (D:ℝ)+1 ≤ 549755813888*L^4
    change (D:ℝ) ≤ 274877906944*L^4 at hD
    linarith only [hD,hL4]
  have hLogD : Real.log ((D:ℝ)+1) ≤ 39*Real.log 2 + 4*Real.log L := by
    have h := Real.log_le_log hD0 hD'
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by linarith only [hL])),
      Real.log_pow,Real.log_pow] at h
    exact h
  have hlogL := Real.log_le_sub_one_of_pos (show 0 < L by linarith only [hL])
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hB0) hD0)).2
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (mul_pos (mul_pos (by norm_num) hB0) hD0))
    (show (0:ℝ) < 1 by norm_num)).1
  rw [Real.log_mul (Real.exp_ne_zero _) (mul_ne_zero (mul_ne_zero (by norm_num) hB0.ne') hD0.ne'),
    Real.log_exp,Real.log_mul (mul_ne_zero (by norm_num) hB0.ne') hD0.ne',
    Real.log_mul (by norm_num) hB0.ne',Real.log_one,show (64:ℝ)=2^6 by norm_num,Real.log_pow]
  norm_num
  change 6*Real.log (2:ℝ)+Real.log B+Real.log ((D:ℝ)+1) ≤ 64*L
  have he : Real.log B=L-1 := by dsimp [L]; ring
  linarith only [hLogD,hlogL,hL,he,log_two_coarse.2]

/-- Quantitative prime-cyclic assembly, conditional only on the boosted
AP and Chang results from the already formalized APAP project. The phase
radius has deliberately generous constants to ease the circle conversion. -/
theorem global_fourfold_phase_bohr (hAP : BoostedDifferenceSmoothing) (hRank : HalfSpectrumRank)
    {p : ℕ} [NeZero p] (E : ZMod p→ℂ) (h0 : E 0=1)
    (ha : ∀ x y, E (x+y)=E x*E y) (hc : ∀ x, conj (E x)=E (-x))
    (hunit : ∀ x, ‖E x‖=1) (hprim : ∀ k, E k=1→k=0)
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ (2:ℝ)^38*(logDensity A)^4 ∧
      ∀ t, (∀ s∈S, ‖E (s*t)-1‖ ≤ Real.exp (-(64*logDensity A))) →
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t := by
  let B := (p:ℝ)/(A.card:ℝ)
  let L := logDensity A
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hAc : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hB : 1 ≤ B := by
    apply (le_div_iff₀ hAc).2
    rw [one_mul]
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have hL : 1 ≤ L := by change 1 ≤ 1+Real.log B; linarith only [Real.log_nonneg hB]
  obtain ⟨m,hm,hmL,hmTail⟩ := short_power_budget B hB
  change (m:ℝ) ≤ 9*L at hmL
  obtain ⟨T,hT,hTmass,hTnear⟩ := hAP p A hA m hm
  obtain ⟨S,hS,hSpan⟩ := hRank p E h0 ha hc hunit hprim T hT
  have hTc : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hLogT : Real.log ((p:ℝ)/(T.card:ℝ)) ≤ (2:ℝ)^26*L^4 := by
    have hl := Real.log_le_log (Real.exp_pos _) hTmass
    rw [Real.log_exp,div_eq_mul_inv,Real.log_mul hTc.ne' (inv_ne_zero hp.ne'),Real.log_inv] at hl
    rw [div_eq_mul_inv,Real.log_mul hp.ne' (inv_ne_zero hTc.ne'),Real.log_inv]
    change -2^19*L^2*(m:ℝ)^2 ≤ Real.log (T.card:ℝ)-Real.log (p:ℝ) at hl
    have hms := pow_le_pow_left₀ (Nat.cast_nonneg m : (0:ℝ) ≤ m) hmL 2
    have hms' := mul_le_mul_of_nonneg_left hms
      (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 19) (sq_nonneg L))
    norm_num at hl hms' ⊢
    have hL4 := pow_nonneg (show 0 ≤ L by linarith only [hL]) 4
    nlinarith only [hl,hms',hL4]
  have hL4 : 1 ≤ L^4 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 4
  have hS' : (S.card:ℝ) ≤ (2:ℝ)^38*L^4 := by
    norm_num at hLogT ⊢
    nlinarith only [hS,hLogT,hL4]
  refine ⟨S,hS',fun t ht => ?_⟩
  let r := 1/(64*B*((S.card:ℝ)+1))
  have hB0 := zero_lt_one.trans_le hB
  have hSplus : 0 < (S.card:ℝ)+1 := by
    have h := Nat.cast_nonneg (α := ℝ) S.card
    linarith only [h]
  have hr : 0 ≤ r := div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hB0.le) hSplus.le)
  have hrad : Real.exp (-(64*L)) ≤ r := rank_and_radius_budget B hB S.card hS'
  have hi : ((S.card:ℝ)*r)*B ≤ 1/64 := by
    have hD : 0 < 64*B*((S.card:ℝ)+1) := mul_pos (mul_pos (by norm_num) hB0) hSplus
    dsimp [r]
    have he : (S.card:ℝ)*(1/(64*B*((S.card:ℝ)+1)))*B =
        ((S.card:ℝ)*B)/(64*B*((S.card:ℝ)+1)) := by ring
    rw [he]
    apply (div_le_iff₀ hD).2
    linarith only [hB0.le]
  have hBudget : 2*(1/8:ℝ)+((S.card:ℝ)*r+2*(1/2:ℝ)^m)*B < 1 := by
    rw [add_mul]
    linarith only [hi,hmTail]
  exact span_window_in_fourfold_difference E h0 ha hc hunit hprim A T S hA m (1/8) r hr
    hTnear hSpan hBudget t (fun s hs => (ht s hs).trans hrad)


end Event142AlmostPeriodicBohr

/- Local proof component: CyclicCharacter. -/

open scoped BigOperators ComplexConjugate

namespace Event142AnchoredTransport

noncomputable def cycleChar {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ) :
    AddChar (ZMod p) ℂ := χ.compAddMonoidHom ZMod.toAddCircle

theorem norm_character (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (he : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (z : AddCircle (1:ℝ)) : ‖χ z‖ = 1 := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  change ‖χ (x : AddCircle (1:ℝ))‖ = 1
  rw [he]
  have hx : 2*(Real.pi:ℂ)*Complex.I*(x:ℂ) = ((2*Real.pi*x:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [hx,Complex.norm_exp_ofReal_mul_I]

theorem cycleChar_primitive {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (he : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    {z : ZMod p} (hz : cycleChar χ z = 1) : z = 0 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
  let a := (z.val:ℝ)/(p:ℝ)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := (div_lt_one hp).2 (by exact_mod_cast ZMod.val_lt z)
  have hex : Complex.exp (((2*Real.pi*a:ℝ):ℂ)*Complex.I) = 1 := by
    have hh : χ (ZMod.toAddCircle z) = 1 := hz
    rw [ZMod.toAddCircle_apply,he] at hh
    convert hh using 2 <;> dsimp [a] <;> push_cast <;> ring
  have hcos : Real.cos (2*Real.pi*a) = 1 := by
    have hh := congrArg Complex.re hex
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re] using hh
  have hπ : 0 < Real.pi := Real.pi_pos
  have hlo : -(2*Real.pi) < 2*Real.pi*a :=
    (by linarith only [hπ] : -(2*Real.pi) < 0).trans_le (by positivity)
  have hhi : 2*Real.pi*a < 2*Real.pi := by nlinarith only [mul_lt_mul_of_pos_left ha1 (by positivity : 0 < 2*Real.pi)]
  have hz0 := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).1 hcos
  have ha : a = 0 := (mul_eq_zero.mp (show (2*Real.pi)*a = 0 from hz0)).resolve_left (by positivity)
  exact (ZMod.val_eq_zero z).mp (by
    have hs := (div_eq_zero_iff).1 (show (z.val:ℝ)/(p:ℝ)=0 from ha)
    exact_mod_cast hs.resolve_right hp.ne')

lemma conj_char_eq {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hN : ∀ x, ‖E x‖ = 1) (x : ZMod p) :
    conj (E x) = E (-x) := by
  have hx : E x ≠ 0 := by
    intro hh
    have hn := hN x
    simpa [hh] using hn
  apply mul_left_cancel₀ hx
  rw [Complex.mul_conj',hN,← E.map_add_eq_mul,add_neg_cancel,E.map_zero_eq_one]
  norm_num


end Event142AnchoredTransport


/- Local proof component: Circle. -/

open scoped BigOperators ComplexConjugate

namespace Event142AlmostPeriodicBohr

open Event142AnchoredTransport (cycleChar norm_character cycleChar_primitive conj_char_eq)

/-- Coarse globally valid phase proximity, with a centered representative and
no need for any additional trigonometric module or π arithmetic. -/
theorem circle_character_gap (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (u : AddCircle (1:ℝ)) :
    ‖χ u-1‖ ≤ 4*Real.pi*‖u‖ := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  change ‖χ (x : AddCircle (1:ℝ))-1‖ ≤ 4*Real.pi*‖(x : AddCircle (1:ℝ))‖
  let s := x - (round x:ℝ)
  have hInt : (((round x:ℤ):ℝ):AddCircle (1:ℝ))=0 := by
    have h := AddCircle.coe_zsmul (1:ℝ) (n := round x) (x := 1)
    simpa [zsmul_eq_mul,AddCircle.coe_period] using h
  have hs : (s:AddCircle (1:ℝ))=(x:AddCircle (1:ℝ)) := by
    rw [show s=x-(round x:ℝ) from rfl,AddCircle.coe_sub,hInt,sub_zero]
  have hn : ‖(x:AddCircle (1:ℝ))‖=|s| := by
    rw [AddCircle.norm_eq]
    simp [s]
  rw [← hs,hχ,hs,hn]
  let z : ℂ := ((2*Real.pi*s:ℝ):ℂ)*Complex.I
  have hZ (a : ℝ) : 2*(Real.pi:ℂ)*Complex.I*(a:ℂ) = ((2*Real.pi*a:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [hZ]
  change ‖Complex.exp z-1‖ ≤ 4*Real.pi*|s|
  have hz : ‖z‖=2*Real.pi*|s| := by
    dsimp [z]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le)]
  by_cases hsmall : ‖z‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hsmall
    rw [hz] at h
    linarith only [h]
  · have hE : ‖Complex.exp z‖=1 := Complex.norm_exp_ofReal_mul_I _
    have h := norm_sub_le (Complex.exp z) (1:ℂ)
    rw [hE,norm_one] at h
    rw [hz] at hsmall
    linarith only [h,hsmall]

/-- Circle-norm Bohr form ready for both the original local Freiman step and
relative skew chart. Analytic inputs are the two APAP-port propositions. -/
theorem global_fourfold_circle_bohr (hAP : BoostedDifferenceSmoothing) (hRank : HalfSpectrumRank)
    {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ (2:ℝ)^38*(logDensity A)^4 ∧
      ∀ t, (∀ s∈S, ‖ZMod.toAddCircle (s*t)‖ ≤ Real.exp (-(64*logDensity A))/(4*Real.pi)) →
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t := by
  let E : AddChar (ZMod p) ℂ := cycleChar χ
  have hE (k : ZMod p) : ‖E k‖=1 := norm_character χ hχ (ZMod.toAddCircle k)
  obtain ⟨S,hS,hgoal⟩ := global_fourfold_phase_bohr hAP hRank E E.map_zero_eq_one
      E.map_add_eq_mul (conj_char_eq E hE) hE
      (fun _ hz => cycleChar_primitive χ hχ hz) A hA
  refine ⟨S,hS,?_⟩
  intro t ht
  apply hgoal
  intro s hs
  have h := circle_character_gap χ hχ (ZMod.toAddCircle (s*t))
  have h4 : 0 < 4*Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact h.trans (by rw [mul_comm]; exact (le_div_iff₀ h4).1 (ht s hs))


end Event142AlmostPeriodicBohr

/- Local proof component: RieszRank. -/

open scoped BigOperators

namespace Event142ThinChang

/-- Fixed amplitude 1/4: the logarithmic argument needs neither cosh nor
a quantitative Rudin L^p theorem. -/
theorem log_riesz_lower (y : ℝ) (hy : |y| ≤ 1) :
    y/4-1/12 ≤ Real.log (1+y/4) := by
  have hyb := abs_le.mp hy
  have hp : 0 < 1+y/4 := by linarith only [hyb.1]
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at ht
  have he : 1-(1+y/4)⁻¹ = (y/4)/(1+y/4) := by
    apply (eq_div_iff hp.ne').2
    rw [sub_mul,one_mul,inv_mul_cancel₀ hp.ne']
    ring
  have hlog : (y/4)/(1+y/4) ≤ Real.log (1+y/4) := by
    linarith only [ht,he]
  apply le_trans _ hlog
  apply (le_div_iff₀ hp).2
  have hsq : y^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    simpa [sq_abs] using h
  nlinarith only [hsq,hyb.1]

/-- Mathlib's randomisation supplies exactly the last hypothesis for a
dissociated set. This recovers the half-spectrum rank without APAP's
Rudin, compact Fourier, high-moment or convolution infrastructure. -/
theorem fixed_half_riesz_rank {G J : Type*} [Fintype G] (A : Finset G)
    (hA : A.Nonempty) (S : Finset J) (r : J→G→ℝ)
    (hpoint : ∀ j∈S, ∀ x, |r j x| ≤ 1)
    (halign : ∀ j∈S, (A.card:ℝ)/2 ≤ ∑ x∈A,r j x)
    (hmass : (∑ x : G, ∏ j∈S, (1+r j x/4))=(Fintype.card G:ℝ)) :
    (S.card:ℝ) ≤ 24*Real.log ((Fintype.card G:ℝ)/(A.card:ℝ)) := by
  classical
  let R (x : G) := ∏ j∈S, (1+r j x/4)
  let d := (S.card:ℝ)/24
  have hD : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hA0 : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hpos (j : J) (hj : j∈S) (x : G) : 0 < 1+r j x/4 := by
    linarith only [(abs_le.mp (hpoint j hj x)).1]
  have hRpos (x : G) : 0 < R x := Finset.prod_pos (fun j hj => hpos j hj x)
  have hlogs : (A.card:ℝ)*d ≤ ∑ x∈A, Real.log (R x) := by
    have hswap : (∑ x∈A, Real.log (R x))=∑ j∈S, ∑ x∈A, Real.log (1+r j x/4) := by
      simp_rw [R,Real.log_prod (fun j hj => (hpos j hj _).ne')]
      exact Finset.sum_comm
    rw [hswap]
    calc
      _ = ∑ _j∈S, (A.card:ℝ)/24 := by
        simp only [d,Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := Finset.sum_le_sum (s := A) (fun x _ => log_riesz_lower (r j x) (hpoint j hj x))
        simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,
          ← Finset.sum_mul] at hh
        simp only [div_eq_mul_inv]
        norm_num at hh ⊢
        linarith only [hh,halign j hj]
  have hsum : (A.card:ℝ) ≤ ∑ x∈A, R x/Real.exp d := by
    calc
      _ ≤ ∑ x∈A, ((Real.log (R x)-d)+1) := by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
        linarith only [hlogs]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x _
        have h := Real.add_one_le_exp (Real.log (R x)-d)
        rwa [Real.exp_sub,Real.exp_log (hRpos x)] at h
  have hsum' : (A.card:ℝ)*Real.exp d ≤ ∑ x∈A, R x := by
    apply (le_div_iff₀ (Real.exp_pos _)).1
    simpa only [div_eq_mul_inv,Finset.sum_mul] using hsum
  have hupper : (∑ x∈A, R x) ≤ (Fintype.card G:ℝ) := by
    have hh : (∑ x∈A,R x) ≤ ∑ x : G,R x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => (hRpos x).le)
    exact hh.trans (le_of_eq hmass)
  have hreal : Real.exp d ≤ (Fintype.card G:ℝ)/(A.card:ℝ) := by
    apply (le_div_iff₀ hA0).2
    simpa only [mul_comm] using hsum'.trans hupper
  have hP0 : 0 < (Fintype.card G:ℝ) := by
    obtain ⟨x,_⟩ := hA
    have : Nonempty G := ⟨x⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hl := (Real.le_log_iff_exp_le (div_pos hP0 hA0)).2 hreal
  dsimp [d] at hl
  linarith only [hl]


end Event142ThinChang

/- Local proof component: GreedyRiesz. -/

open scoped BigOperators ComplexConjugate

namespace Event142ThinChang

open Event142AlmostPeriodicBohr (SignedSpan)
open Event142PrimeFreiman (char_orthog_short)

lemma span_empty {G : Type*} [AddCommGroup G] (t : G) :
    SignedSpan (∅ : Finset G) t ↔ t=0 := by
  constructor
  · rintro ⟨c,_,hc⟩
    simpa using hc
  · intro ht
    exact ⟨fun _ => 0,by simp,by simp [ht]⟩

lemma span_mem {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}
    {a : G} (ha : a∈S) : SignedSpan S a := by
  refine ⟨fun k => if k=a then 1 else 0, ?_,?_⟩
  · intro k _
    by_cases h : k=a <;> simp [h]
  · symm
    rw [Finset.sum_eq_single (f := fun x => (if x=a then (1:ℤ) else 0) • x) a]
    · simp
    · intro b _ hba
      simp [hba]
    · intro hn
      exact (hn ha).elim

lemma span_neg {G : Type*} [AddCommGroup G] {S : Finset G} {x : G}
    (hx : SignedSpan S x) : SignedSpan S (-x) := by
  obtain ⟨c,hc,rfl⟩ := hx
  refine ⟨fun k => -c k, ?_,?_⟩
  · intro k hk
    rcases hc k hk with h|h|h <;> simp [h]
  · simp [Finset.sum_neg_distrib]

lemma span_insert_smul {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}
    {a x : G} (ha : a∉S) (hx : SignedSpan S x) (e : ℤ)
    (he : e= -1 ∨ e=0 ∨ e=1) :
    SignedSpan (insert a S) (e • a+x) := by
  obtain ⟨c,hc,hx⟩ := hx
  let d (k : G) := if k=a then e else c k
  refine ⟨d,?_,?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simpa [d] using he
    · simpa [d,(show k≠a from fun h => ha (h ▸ hk))] using hc k hk
  · rw [Finset.sum_insert ha]
    have hsum : (∑ k∈S,d k • k)=∑ k∈S,c k • k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [d,show k≠a from fun h => ha (h ▸ hk)]
    simp only [d,ite_true]
    rw [hsum,← hx]

noncomputable def factor {p : ℕ} (E w : ZMod p→ℂ) (a x : ZMod p) : ℂ :=
  1+((w a*E (a*x))+conj (w a*E (a*x)))/8

noncomputable def moment {p : ℕ} [NeZero p] (E w : ZMod p→ℂ)
    (S : Finset (ZMod p)) (t : ZMod p) : ℂ :=
  ∑ x : ZMod p, E (t*x)*(∏ a∈S,factor E w a x)

lemma moment_insert {p : ℕ} [NeZero p] (E w : ZMod p→ℂ)
    (ha : ∀ x y,E (x+y)=E x*E y) (hc : ∀ x, conj (E x)=E (-x))
    (S : Finset (ZMod p)) (a t : ZMod p) (h : a∉S) :
    moment E w (insert a S) t =
      moment E w S t+(w a/8)*moment E w S (t+a)+(conj (w a)/8)*moment E w S (t-a) := by
  classical
  unfold moment
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.prod_insert h,factor,map_mul,hc,add_mul,sub_mul,ha,sub_eq_add_neg,neg_add_rev]
  have hz : E (t*x-a*x)=E (t*x)*E (-(a*x)) := by
    rw [sub_eq_add_neg,ha]
  simp only [sub_eq_add_neg,ha] at *
  ring

/-- Off-support vanishing for an arbitrary frequency set; dissociation is
not required. This will allow a greedy basis without its whole theory. -/
theorem moment_vanish_off_span {p : ℕ} [NeZero p] (E w : ZMod p→ℂ)
    (h0 : E 0=1) (ha : ∀ x y,E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hprim : ∀ k,E k=1→k=0)
    (S : Finset (ZMod p)) (t : ZMod p) (ht : ¬ SignedSpan S t) :
    moment E w S t=0 := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty =>
    have ht0 : t≠0 := fun h => ht (span_empty t |>.2 h)
    simpa [moment,mul_comm,ht0] using char_orthog_short E h0 ha hprim t
  | @insert a S haS ih =>
    have hS : ¬ SignedSpan S t := fun h =>
      ht (by simpa using span_insert_smul haS h 0 (by decide))
    have hplus : ¬ SignedSpan S (t+a) := fun h => ht (by
      have hh := span_insert_smul haS h (-1) (by decide)
      have he : (-1:ℤ) • a+(t+a)=t := by simp
      rwa [he] at hh)
    have hminus : ¬ SignedSpan S (t-a) := fun h => ht (by
      have hh := span_insert_smul haS h 1 (by decide)
      have he : (1:ℤ) • a+(t-a)=t := by simp
      rwa [he] at hh)
    rw [moment_insert E w ha hc S a t haS,ih t hS,ih (t+a) hplus,ih (t-a) hminus]
    ring

theorem greedy_exact_riesz_basis {p : ℕ} [NeZero p] (E w : ZMod p→ℂ)
    (h0 : E 0=1) (ha : ∀ x y,E (x+y)=E x*E y)
    (hc : ∀ x, conj (E x)=E (-x)) (hprim : ∀ k,E k=1→k=0)
    (L : Finset (ZMod p)) :
    ∃ S⊆L, moment E w S 0=(p:ℂ) ∧ ∀ k∈L, SignedSpan S k := by
  classical
  let W := L.powerset.filter (fun S => moment E w S 0=(p:ℂ))
  have hemp : (∅ : Finset (ZMod p))∈W := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp [moment,h0,ZMod.card]⟩
  obtain ⟨S,hS,hbig⟩ := Finset.exists_max_image W Finset.card ⟨∅,hemp⟩
  have hSn := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hSn.1
  refine ⟨S,hsub,hSn.2,?_⟩
  intro a haL
  by_contra hn
  have haS : a∉S := fun h => hn (span_mem h)
  have hneg : ¬ SignedSpan S (-a) := fun h => hn (by simpa using span_neg h)
  have hnew : moment E w (insert a S) 0=(p:ℂ) := by
    rw [moment_insert E w ha hc S a 0 haS,zero_add,zero_sub,hSn.2,
      moment_vanish_off_span E w h0 ha hc hprim S a hn,
      moment_vanish_off_span E w h0 ha hc hprim S (-a) hneg]
    ring
  have hw : insert a S∈W := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨haL,hsub⟩),hnew⟩
  have hh := hbig _ hw
  rw [Finset.card_insert_of_notMem haS] at hh
  omega


end Event142ThinChang

/- Local proof component: HalfNative. -/

open scoped BigOperators ComplexConjugate

namespace Event142ThinChang

open Event142AlmostPeriodicBohr (SignedSpan rawTransform probabilityFourier HalfSpectrumRank)

lemma phase_norm_le_one (z : ℂ) : ‖conj z/(‖z‖:ℂ)‖ ≤ 1 := by
  by_cases hz : z=0
  · simp [hz]
  · simp [Complex.norm_real,norm_ne_zero_iff.mpr hz]

lemma phase_align (z : ℂ) : (conj z/(‖z‖:ℂ))*z=(‖z‖:ℂ) := by
  by_cases hz : z=0
  · simp [hz]
  · have h0 : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    apply (div_mul_eq_mul_div _ _ _).trans
    apply (div_eq_iff h0).2
    rw [mul_comm (conj z) z,Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq,pow_two,Complex.ofReal_mul]

/-- Mathlib-only analytic route for the half-spectrum rank, based on a
greedy exact-mass Riesz product. No APAP or AddCombi theorem is assumed. -/
theorem half_spectrum_native_at {p : ℕ} [NeZero p] (E : ZMod p→ℂ)
    (h0 : E 0=1) (ha : ∀ x y, E (x+y)=E x*E y) (hc : ∀ x, conj (E x)=E (-x))
    (hunit : ∀ x, ‖E x‖=1) (hprim : ∀ k, E k=1→k=0)
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ 24*Real.log ((p:ℝ)/(A.card:ℝ)) ∧
      ∀ k, 1/2 ≤ ‖probabilityFourier E A k‖ → SignedSpan S k := by
  classical
  let P (k : ZMod p) := ∑ x∈A,E (k*x)
  let w (k : ZMod p) := conj (P k)/(‖P k‖:ℂ)
  let L : Finset (ZMod p) := Finset.univ.filter (fun k => (1/2:ℝ) ≤ ‖probabilityFourier E A k‖)
  obtain ⟨S,hS,hMass,hcover⟩ := greedy_exact_riesz_basis E w h0 ha hc hprim L
  let r (k x : ZMod p) := (w k*E (k*x)).re
  have hAc : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hrepr (k : ZMod p) : ‖rawTransform E A k‖=‖P k‖ := by
    have hh : conj (rawTransform E A k)=P k := by
      simp only [rawTransform,map_sum,hc,neg_neg,P]
    rw [← hh,Complex.norm_conj]
  have halign (k : ZMod p) (hk : k∈S) : (A.card:ℝ)/2 ≤ ∑ x∈A,r k x := by
    have hlarge := (Finset.mem_filter.mp (hS hk)).2
    rw [probabilityFourier,norm_div,Complex.norm_natCast,hrepr] at hlarge
    have hh := (le_div_iff₀ hAc).1 hlarge
    have hreal : (∑ x∈A,r k x)=‖P k‖ := by
      simp only [r,← Complex.re_sum,← Finset.mul_sum]
      change (w k*P k).re=‖P k‖
      rw [show w k*P k=(‖P k‖:ℂ) from phase_align (P k),Complex.ofReal_re]
    rw [hreal]
    linarith only [hh]
  have hb (k : ZMod p) (_ : k∈S) (x : ZMod p) : |r k x| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [show w k*E (k*x)=(conj (P k)/(‖P k‖:ℂ))*E (k*x) from rfl,norm_mul,hunit,mul_one]
    exact phase_norm_le_one (P k)
  have hcast (k x : ZMod p) : ((1+r k x/4:ℝ):ℂ)=factor E w k x := by
    simp only [r,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      Complex.re_eq_add_conj,factor]
    ring
  have hmass : (∑ x : ZMod p, ∏ k∈S, (1+r k x/4))=(Fintype.card (ZMod p):ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_prod,hcast,Complex.ofReal_natCast,ZMod.card]
    simpa only [moment,zero_mul,h0,one_mul] using hMass
  refine ⟨S,?_,fun k hk => hcover k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩
  have hRank := fixed_half_riesz_rank A hA S r hb halign hmass
  simpa only [ZMod.card] using hRank

theorem half_spectrum_native : HalfSpectrumRank := by
  intro p hp E h0 ha hc hunit hprim A hA
  obtain ⟨S,hRank,hSpan⟩ := half_spectrum_native_at E h0 ha hc hunit hprim A hA
  refine ⟨S,?_,hSpan⟩
  have hAc : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hU : (A.card:ℝ) ≤ p := by
    have hh := Finset.card_le_univ A
    rw [ZMod.card] at hh
    exact_mod_cast hh
  have hlog : 0 ≤ Real.log ((p:ℝ)/(A.card:ℝ)) :=
    Real.log_nonneg ((le_div_iff₀ hAc).2 (by simpa only [one_mul] using hU))
  linarith only [hRank,hlog]


end Event142ThinChang

/- Local proof component: OneAnalyticInput. -/

open scoped BigOperators ComplexConjugate

namespace Event142ThinChang

open Event142AlmostPeriodicBohr

/-- Exact smallest source-shaped remaining analytic interface for this
route: one scalar smoothing witness with density and a Fourier-tail
budget. It does not assert Bohr structure or any solution. -/
def SingleScaleScalarBoosted : Prop :=
  ∀ (p : ℕ) [NeZero p] (A : Finset (ZMod p)), A.Nonempty →
    ∃ (m : ℕ) (T : Finset (ZMod p)), T.Nonempty ∧
      Real.log ((p:ℝ)/(T.card:ℝ)) ≤ (2:ℝ)^32*(logDensity A)^5 ∧
      (2*(1/2:ℝ)^m)*((p:ℝ)/(A.card:ℝ)) ≤ 1/8 ∧
      ∀ t, ‖differencePacket A t-smoothIter T (differencePacket A) m t‖ ≤ 1/8

/-- The previously audited APAP boosted theorem already gives the weaker,
single-scale proposition. This uses no external declaration itself. -/
theorem original_boosted_to_single_scale (hAP : BoostedDifferenceSmoothing) :
    SingleScaleScalarBoosted := by
  intro p hp A hA
  let B := (p:ℝ)/(A.card:ℝ)
  let L := logDensity A
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hA0 : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hB : 1 ≤ B := by
    apply (le_div_iff₀ hA0).2
    rw [one_mul]
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have hL : 1 ≤ L := by change 1 ≤ 1+Real.log B; linarith only [Real.log_nonneg hB]
  obtain ⟨m,hm,hmL,hmTail⟩ := short_power_budget B hB
  change (m:ℝ) ≤ 9*L at hmL
  obtain ⟨T,hT,hTmass,hTnear⟩ := hAP p A hA m hm
  refine ⟨m,T,hT,?_,hmTail,hTnear⟩
  have hTc : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hl := Real.log_le_log (Real.exp_pos _) hTmass
  rw [Real.log_exp,div_eq_mul_inv,Real.log_mul hTc.ne' (inv_ne_zero hp0.ne'),Real.log_inv] at hl
  rw [div_eq_mul_inv,Real.log_mul hp0.ne' (inv_ne_zero hTc.ne'),Real.log_inv]
  change -2^19*L^2*(m:ℝ)^2 ≤ Real.log (T.card:ℝ)-Real.log (p:ℝ) at hl
  have hms := pow_le_pow_left₀ (Nat.cast_nonneg m : (0:ℝ) ≤ m) hmL 2
  have hms' := mul_le_mul_of_nonneg_left hms
      (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 19) (sq_nonneg L))
  have h45 : L^4 ≤ L^5 := by
    rw [show 5=4+1 by decide,pow_add,pow_one]
    exact le_mul_of_one_le_right (by linarith only [sq_nonneg (L^2)] : 0 ≤ L^4) hL
  norm_num at hl hms' ⊢
  change Real.log (p:ℝ) ≤ 4294967296*L^5+Real.log (T.card:ℝ)
  have hz : 0 ≤ L^4 := pow_nonneg (by linarith only [hL]) _
  nlinarith only [hl,hms',h45,hz]

/-- The complete old quantitative containment output now needs only
one analytic hypothesis. The half-spectrum argument is discharged natively. -/
theorem global_circle_from_one_analytic_input (hAP : BoostedDifferenceSmoothing)
    {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ (2:ℝ)^38*(logDensity A)^4 ∧
      ∀ t, (∀ s∈S, ‖ZMod.toAddCircle (s*t)‖ ≤ Real.exp (-(64*logDensity A))/(4*Real.pi)) →
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t :=
  global_fourfold_circle_bohr hAP half_spectrum_native χ hχ A hA

lemma rank_and_radius_budget_single_scale (B : ℝ) (hB : 1 ≤ B) (D : ℕ)
    (hD : (D:ℝ) ≤ (2:ℝ)^37*(1+Real.log B)^5) :
    Real.exp (-(64*(1+Real.log B))) ≤ 1/(64*B*((D:ℝ)+1)) := by
  let L := 1+Real.log B
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hB]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hD0 : 0 < (D:ℝ)+1 := by
    have h := Nat.cast_nonneg (α := ℝ) D
    linarith
  have hL5 : 1 ≤ L^5 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 5
  have hD' : (D:ℝ)+1 ≤ (2:ℝ)^38*L^5 := by
    norm_num [L] at hD ⊢
    change (D:ℝ)+1 ≤ 274877906944*L^5
    change (D:ℝ) ≤ 137438953472*L^5 at hD
    linarith only [hD,hL5]
  have hLogD : Real.log ((D:ℝ)+1) ≤ 38*Real.log 2 + 5*Real.log L := by
    have h := Real.log_le_log hD0 hD'
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by linarith only [hL])),
      Real.log_pow,Real.log_pow] at h
    exact h
  have hlogL := Real.log_le_sub_one_of_pos (show 0 < L by linarith only [hL])
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hB0) hD0)).2
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (mul_pos (mul_pos (by norm_num) hB0) hD0))
    (show (0:ℝ) < 1 by norm_num)).1
  rw [Real.log_mul (Real.exp_ne_zero _) (mul_ne_zero (mul_ne_zero (by norm_num) hB0.ne') hD0.ne'),
    Real.log_exp,Real.log_mul (mul_ne_zero (by norm_num) hB0.ne') hD0.ne',
    Real.log_mul (by norm_num) hB0.ne',Real.log_one,show (64:ℝ)=2^6 by norm_num,Real.log_pow]
  norm_num
  change 6*Real.log (2:ℝ)+Real.log B+Real.log ((D:ℝ)+1) ≤ 64*L
  have he : Real.log B=L-1 := by dsimp [L]; ring
  linarith only [hLogD,hlogL,hL,he,log_two_coarse.2]

theorem global_fourfold_phase_bohr_single_scale (hAP : SingleScaleScalarBoosted)
    {p : ℕ} [NeZero p] (E : ZMod p→ℂ) (h0 : E 0=1)
    (ha : ∀ x y, E (x+y)=E x*E y) (hc : ∀ x, conj (E x)=E (-x))
    (hunit : ∀ x, ‖E x‖=1) (hprim : ∀ k, E k=1→k=0)
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ (2:ℝ)^37*(logDensity A)^5 ∧
      ∀ t, (∀ s∈S, ‖E (s*t)-1‖ ≤ Real.exp (-(64*logDensity A))) →
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t := by
  let B := (p:ℝ)/(A.card:ℝ)
  let L := logDensity A
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hAc : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hB : 1 ≤ B := by
    apply (le_div_iff₀ hAc).2
    rw [one_mul]
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have hL : 1 ≤ L := by change 1 ≤ 1+Real.log B; linarith only [Real.log_nonneg hB]

  obtain ⟨m,T,hT,hLogT,hmTail,hTnear⟩ := hAP p A hA
  obtain ⟨S,hS,hSpan⟩ := half_spectrum_native_at E h0 ha hc hunit hprim T hT
  change Real.log ((p:ℝ)/(T.card:ℝ)) ≤ (2:ℝ)^32*L^5 at hLogT
  have hS' : (S.card:ℝ) ≤ (2:ℝ)^37*L^5 := by
    have hL5 := pow_nonneg (zero_le_one.trans hL) 5
    norm_num at hLogT ⊢
    nlinarith only [hS,hLogT,hL5]
  refine ⟨S,hS',fun t ht => ?_⟩
  let r := 1/(64*B*((S.card:ℝ)+1))
  have hB0 := zero_lt_one.trans_le hB
  have hSplus : 0 < (S.card:ℝ)+1 := by
    have h := Nat.cast_nonneg (α := ℝ) S.card
    linarith only [h]
  have hr : 0 ≤ r := div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hB0.le) hSplus.le)
  have hrad : Real.exp (-(64*L)) ≤ r := rank_and_radius_budget_single_scale B hB S.card hS'
  have hi : ((S.card:ℝ)*r)*B ≤ 1/64 := by
    have hD : 0 < 64*B*((S.card:ℝ)+1) := mul_pos (mul_pos (by norm_num) hB0) hSplus
    dsimp [r]
    have he : (S.card:ℝ)*(1/(64*B*((S.card:ℝ)+1)))*B =
        ((S.card:ℝ)*B)/(64*B*((S.card:ℝ)+1)) := by ring
    rw [he]
    apply (div_le_iff₀ hD).2
    linarith only [hB0.le]
  have hBudget : 2*(1/8:ℝ)+((S.card:ℝ)*r+2*(1/2:ℝ)^m)*B < 1 := by
    rw [add_mul]
    linarith only [hi,hmTail]
  exact span_window_in_fourfold_difference E h0 ha hc hunit hprim A T S hA m (1/8) r hr
    hTnear hSpan hBudget t (fun s hs => (ht s hs).trans hrad)

open Event142AnchoredTransport (cycleChar norm_character cycleChar_primitive conj_char_eq)

theorem global_fourfold_circle_bohr_single_scale (hAP : SingleScaleScalarBoosted)
    {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ (2:ℝ)^37*(logDensity A)^5 ∧
      ∀ t, (∀ s∈S, ‖ZMod.toAddCircle (s*t)‖ ≤ Real.exp (-(64*logDensity A))/(4*Real.pi)) →
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t := by
  let E : AddChar (ZMod p) ℂ := cycleChar χ
  have hE (k : ZMod p) : ‖E k‖=1 := norm_character χ hχ (ZMod.toAddCircle k)
  obtain ⟨S,hS,hgoal⟩ := global_fourfold_phase_bohr_single_scale hAP E E.map_zero_eq_one
      E.map_add_eq_mul (conj_char_eq E hE) hE
      (fun _ hz => cycleChar_primitive χ hχ hz) A hA
  refine ⟨S,hS,?_⟩
  intro t ht
  apply hgoal
  intro s hs
  have h := circle_character_gap χ hχ (ZMod.toAddCircle (s*t))
  have h4 : 0 < 4*Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact h.trans (by rw [mul_comm]; exact (le_div_iff₀ h4).1 (ht s hs))

/-- Explicit quantitative specialization for a dense subset of any
finite chart of known mass, with an arbitrary parent Bohr window
preserved by the frequency union. -/
theorem relative_fourfold_circle_bohr_single_scale (hAP : SingleScaleScalarBoosted)
    {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (A X F : Finset (ZMod p)) (hA : A.Nonempty)
    (P r : ℝ) (hP : 2 ≤ P)
    (hXmass : (p:ℝ) ≤ Real.exp (2*P^2)*(X.card:ℝ))
    (hAmass : Real.exp (-P)*(X.card:ℝ) ≤ (A.card:ℝ))
    (hF : (F.card:ℝ) ≤ P) :
    ∃ S : Finset (ZMod p), F⊆S ∧
      (S.card:ℝ) ≤ P+(2:ℝ)^37*(3*P^2)^5 ∧
      ∀ t, (∀ s∈S, ‖ZMod.toAddCircle (s*t)‖ ≤ min r (Real.exp (-(192*P^2))/(4*Real.pi))) →
        (∀ s∈F, ‖ZMod.toAddCircle (s*t)‖ ≤ r) ∧
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t := by
  classical
  let M := Real.exp (2*P^2+P)
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hA0 : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hb : (p:ℝ)/(A.card:ℝ) ≤ M := by
    apply (div_le_iff₀ hA0).2
    refine hXmass.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hAmass (Real.exp_pos (2*P^2+P)).le
    rw [← mul_assoc,← Real.exp_add,show 2*P^2+P+ -P=2*P^2 by ring] at hmul
    exact hmul
  have hLD' := Real.log_le_log (div_pos hp hA0) hb
  rw [show M=Real.exp (2*P^2+P) from rfl,Real.log_exp] at hLD'
  have hL : logDensity A ≤ 3*P^2 := by
    have hf := mul_le_mul_of_nonneg_right hP (by linarith only [hP] : 0 ≤ P)
    dsimp [logDensity]
    nlinarith only [hP,hf,hLD']
  have hL0 : 0 ≤ logDensity A := by
    have hb0 : 1 ≤ (p:ℝ)/(A.card:ℝ) := by
      apply (le_div_iff₀ hA0).2
      rw [one_mul]
      have h := Finset.card_le_univ A
      rw [ZMod.card] at h
      exact_mod_cast h
    dsimp [logDensity]
    linarith only [Real.log_nonneg hb0]
  obtain ⟨S,hS,hcontain⟩ := global_fourfold_circle_bohr_single_scale hAP χ hχ A hA
  refine ⟨F∪S,Finset.subset_union_left,?_,?_⟩
  · have hu : ((F∪S).card:ℝ) ≤ (F.card:ℝ)+(S.card:ℝ) := by exact_mod_cast Finset.card_union_le F S
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL 5)
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 37)
    linarith only [hu,hF,hS,hh]
  · intro t ht
    refine ⟨fun s hs => (ht s (Finset.mem_union_left _ hs)).trans (min_le_left _ _),hcontain t ?_⟩
    intro s hs
    refine (ht s (Finset.mem_union_right _ hs)).trans ((min_le_right _ _).trans ?_)
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) Real.pi_pos.le)
    apply Real.exp_le_exp.2
    linarith only [hL]


end Event142ThinChang

/- Local proof component: FiniteSampling. -/

open scoped BigOperators

namespace Event142ThinSampling

/-- A finite substitute for quotient-orbit language. Any family of
positive-length tuples has a base and a translate cluster with the
sharp factor |G|^(k-1). No sampling/probability assumptions. -/
theorem tuple_translate_cluster {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (Good : Finset (Fin (k+1)→G)) (hGood : Good.Nonempty) :
    ∃ (u : Fin (k+1)→G) (T : Finset G), u∈Good ∧ 0∈T ∧
      Good.card ≤ (Fintype.card G)^k*T.card ∧
      ∀ t∈T, (fun i => u i+t)∈Good := by
  classical
  let key (u : Fin (k+1)→G) (i : Fin k) := u i.succ-u 0
  let f (v : Fin k→G) := Good.filter (fun u => key u=v)
  let C : Finset (Fin k→G) := Finset.univ
  obtain ⟨v,_,hmax⟩ := Finset.exists_max_image C (fun v => (f v).card)
    ⟨fun _ => 0,Finset.mem_univ _⟩
  have hcard : Good.card ≤ (Fintype.card G)^k*(f v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := C) (fun _ _ => Finset.mem_univ _)]
    calc
      _ ≤ ∑ _w∈C, (f v).card := Finset.sum_le_sum hmax
      _ = _ := by simp [C]
  have hf : (f v).Nonempty := by
    apply Finset.card_pos.mp
    by_contra hh
    have hz : (f v).card=0 := by omega
    rw [hz,Nat.mul_zero] at hcard
    have hg := Finset.card_pos.mpr hGood
    omega
  obtain ⟨u,hu⟩ := hf
  have hu' := Finset.mem_filter.mp hu
  let T := (f v).image (fun w => w 0-u 0)
  have hInj : Set.InjOn (fun w : Fin (k+1)→G => w 0-u 0) (↑(f v) : Set (Fin (k+1)→G)) := by
    intro a ha b hb he
    have h0 : a 0=b 0 := by
      simpa only [sub_add_cancel] using congrArg (fun z : G => z+u 0) he
    have hk : key a=key b := ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    have hj := congrFun hk j
    change a j.succ-a 0=b j.succ-b 0 at hj
    rw [h0] at hj
    simpa only [sub_add_cancel] using congrArg (fun z : G => z+b 0) hj
  have hEq : T.card=(f v).card := Finset.card_image_of_injOn hInj
  refine ⟨u,T,hu'.1,Finset.mem_image.mpr ⟨u,hu,sub_self _⟩,?_,?_⟩
  · rwa [hEq]
  · intro t ht
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp ht
    have hw' := Finset.mem_filter.mp hw
    have hkey : key w=key u := hw'.2.trans hu'.2.symm
    have heq : (fun i => u i+t)=w := by
      funext i
      refine Fin.cases (by rw [← he]; abel) (fun j => ?_) i
      have hh := congrFun hkey j
      change w j.succ-w 0=u j.succ-u 0 at hh
      rw [← he]
      have hhh := congrArg (fun z : G => z+w 0) hh
      rw [sub_add_cancel] at hhh
      calc
        _ = (u j.succ-u 0)+w 0 := by abel
        _ = _ := hhh.symm
    rw [heq]
    exact hw'.1

/-- Markov testing over a prescribed finite host: no Hölder, rpow or
normalized Lp formalism is needed. -/
theorem test_average_from_even_moment {G : Type*} [Fintype G] (S : Finset G)
    (hS : S.Nonempty) (e : G→ℝ) (unit : ∀ x, |e x| ≤ 1)
    (m : ℕ) (η P : ℝ) (hη : 0 < η)
    (hmoment : (∑ x : G, |e x|^m) ≤ P*η^m) :
    (∑ x∈S, |e x|)/(S.card:ℝ) ≤ 2*η+(P/(S.card:ℝ))*(1/2:ℝ)^m := by
  classical
  let U := S.filter (fun x => 2*η ≤ |e x|)
  have h2 : 0 < 2*η := mul_pos (by norm_num) hη
  have hcard : (U.card:ℝ)*(2*η)^m ≤ P*η^m := by
    calc
      _ = ∑ _x∈U,(2*η)^m := by simp
      _ ≤ ∑ x∈U, |e x|^m := Finset.sum_le_sum (fun x hx =>
        pow_le_pow_left₀ h2.le (Finset.mem_filter.mp hx).2 m)
      _ ≤ ∑ x : G, |e x|^m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => pow_nonneg (abs_nonneg _) _)
      _ ≤ _ := hmoment
  have hcard' : (U.card:ℝ) ≤ P*(1/2:ℝ)^m := by
    apply le_of_mul_le_mul_right _ (pow_pos h2 m)
    rw [show P*(1/2:ℝ)^m*(2*η)^m=P*η^m by
      rw [mul_assoc,← mul_pow]
      congr 2
      ring]
    exact hcard
  have hle : (∑ x∈S, |e x|) ≤ (S.card:ℝ)*(2*η)+(U.card:ℝ) := by
    calc
      _ ≤ ∑ x∈S, (2*η+(if x∈U then (1:ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro x hx
        by_cases hh : x∈U
        · simpa [hh] using (unit x).trans (le_add_of_nonneg_left h2.le)
        · have e0 : |e x| ≤ 2*η :=
            le_of_not_ge (fun he => hh (Finset.mem_filter.mpr ⟨hx,he⟩))
          simpa [hh] using e0
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
        simp [U]
  have hS0 : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  apply (div_le_iff₀ hS0).2
  have hh := hle.trans (add_le_add
    (le_rfl : (S.card:ℝ)*(2*η) ≤ (S.card:ℝ)*(2*η)) hcard')
  have he : (2*η+P/(S.card:ℝ)*(1/2:ℝ)^m)*(S.card:ℝ) =
      (S.card:ℝ)*(2*η)+P*(1/2:ℝ)^m := by
    field_simp [hS0.ne']
  rw [he]
  exact hh


end Event142ThinSampling

/- Local proof component: MomentFactor. -/

open scoped BigOperators

namespace Event142ThinSampling

/-- Split the finite sum over independent sample coordinates into a product of moments. -/
theorem product_sample_moment {J I X : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [Fintype X] (φ : I→J) (z : X→ℝ) :
    (∑ u : J→X, ∏ i : I, z (u (φ i))) =
      ∏ j : J, ∑ x : X, z x^((Finset.univ.filter (fun i : I => φ i=j)).card) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∏ j : J, ∏ i ∈ (Finset.univ.filter (fun i : I => φ i=j)), z (u j) :=
      (Finset.prod_fiberwise' Finset.univ φ (fun j => z (u j))).symm
    _ = _ := by simp

theorem singleton_sample_moment {J I X : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [Fintype X] (φ : I→J) (z : X→ℝ)
    (hz : ∑ x : X, z x=0) {j : J}
    (hj : (Finset.univ.filter (fun i : I => φ i=j)).card=1) :
    (∑ u : J→X, ∏ i : I, z (u (φ i)))=0 := by
  rw [product_sample_moment]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa only [hj,pow_one] using hz

/-- Native even-moment bound leaving only the count of control maps
with no singleton fibers; no integration or RCLike constants. -/
theorem even_sample_moment_bound {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]
    (z : X→ℝ) (hz : ∑ x : X, z x=0) (hu : ∀ x, |z x| ≤ 1) (n : ℕ) :
    (∑ u : J→X, |∑ j : J, z (u j)|^(2*n)) ≤
      (Finset.univ.filter (fun φ : Fin (2*n)→J =>
        ∀ j : J, (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card≠1)).card *
        (Fintype.card X:ℝ)^(Fintype.card J) := by
  classical
  let Good := Finset.univ.filter (fun φ : Fin (2*n)→J =>
        ∀ j : J, (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card≠1)
  have hEven (t:ℝ) : |t|^(2*n)=t^(2*n) := by simp only [pow_mul,sq_abs]
  simp_rw [hEven,Fintype.sum_pow]
  rw [Finset.sum_comm]
  calc
    _ = ∑ φ : Fin (2*n)→J, if φ∈Good then (∑ u : J→X, ∏ i, z (u (φ i))) else 0 := by
      apply Finset.sum_congr rfl
      intro φ _
      by_cases h : φ∈Good
      · simp [h]
      · simp only [h, ite_false]
        have h' : ¬ ∀ j : J, (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card≠1 :=
          fun hh => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
        simp only [not_forall,not_ne_iff] at h'
        obtain ⟨j,hj⟩ := h'
        exact singleton_sample_moment φ z hz hj
    _ = ∑ φ ∈ Good, ∑ u : J→X, ∏ i, z (u (φ i)) := by rw [← Finset.sum_filter]; simp
    _ ≤ ∑ _φ ∈ Good, (Fintype.card X:ℝ)^(Fintype.card J) := by
      apply Finset.sum_le_sum
      intro φ _
      calc
        _ ≤ ∑ _u : J→X, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro u _
          apply (le_abs_self _).trans
          rw [Finset.abs_prod]
          have hProd (S : Finset (Fin (2*n))) : (∏ i∈S, |z (u (φ i))|) ≤ 1 := by
            induction S using Finset.induction_on with
            | empty => simp
            | @insert i S hi ih =>
              rw [Finset.prod_insert hi]
              exact (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans
                (by simpa only [mul_one] using hu (u (φ i)))
          exact hProd Finset.univ
        _ = _ := by simp
    _ = _ := by simp [Good]

theorem nonsingleton_card_image_le {J : Type*} [DecidableEq J] (n : ℕ)
    (φ : Fin (2*n)→J)
    (hφ : ∀ j : J, (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card≠1) :
    (Finset.univ.image φ).card ≤ n := by
  classical
  let S := Finset.univ.image φ
  have hc : (Finset.univ : Finset (Fin (2*n))).card =
      ∑ j∈S, (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hi => Finset.mem_image_of_mem φ hi)
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  have ht : (∑ _j∈S, 2) ≤ ∑ j∈S, (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    obtain ⟨i,hi,hji⟩ := Finset.mem_image.mp hj
    have hh : 0 < (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hji⟩⟩
    have hn := hφ j
    omega
  simp only [Finset.sum_const,smul_eq_mul] at ht
  change S.card ≤ n
  omega

theorem nonsingleton_control_count {J : Type*} [Fintype J] [DecidableEq J]
    (j₀ : J) (n : ℕ) :
    (Finset.univ.filter (fun φ : Fin (2*n)→J =>
        ∀ j : J, (Finset.univ.filter (fun i : Fin (2*n) => φ i=j)).card≠1)).card ≤
      (Fintype.card J)^n*n^(2*n) := by
  classical
  let X := (Fin n→J) × (Fin (2*n)→Fin n)
  let c (x : X) : Fin (2*n)→J := x.1 ∘ x.2
  let U := (Finset.univ : Finset X)
  apply le_trans (Finset.card_le_card (t := U.image c) ?_) ?_
  · intro φ hφ
    have h := (Finset.mem_filter.mp hφ).2
    let S := Finset.univ.image φ
    have hs : Fintype.card (↑S : Type _) ≤ Fintype.card (Fin n) := by
      simpa only [Fintype.card_coe,Fintype.card_fin] using nonsingleton_card_image_le n φ h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
    let g (i : Fin (2*n)) : ↥S := ⟨φ i, Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
    let a : Fin n→J := Function.extend e Subtype.val (fun _ => j₀)
    let b (i : Fin (2*n)) : Fin n := e (g i)
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,?_⟩
    funext i
    change Function.extend e Subtype.val (fun _ => j₀) (e (g i)) = φ i
    rw [e.injective.extend_apply]
  · exact (Finset.card_image_le).trans (by simp [U,X])

/-- Full raw uniform finite even-moment bound. In the application,
divide by sample count to the 2n-th power and by the number of tuples. -/
theorem scalar_even_sample_moment {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]
    (j₀ : J) (z : X→ℝ) (hz : ∑ x : X, z x=0) (hu : ∀ x, |z x| ≤ 1) (n : ℕ) :
    (∑ u : J→X, |∑ j : J, z (u j)|^(2*n)) ≤
      ((Fintype.card J:ℝ)^n*(n:ℝ)^(2*n))*(Fintype.card X:ℝ)^(Fintype.card J) := by
  refine (even_sample_moment_bound z hz hu n).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast nonsingleton_control_count j₀ n


end Event142ThinSampling

/- Local proof component: SampleGlue. -/

open scoped BigOperators

namespace Event142ThinSampling

noncomputable def realMean {X : Type*} [Fintype X] (f : X→ℝ) : ℝ :=
  (∑ x, f x)/(Fintype.card X:ℝ)

theorem realMean_bounds {X : Type*} [Fintype X] [Nonempty X] (f : X→ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ realMean f ∧ realMean f ≤ 1 := by
  have hx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg (fun x _ => (hf x).1)) hx.le, ?_⟩
  apply (div_le_iff₀ hx).2
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => (hf x).2))

theorem centered_realMean_sum {X : Type*} [Fintype X] [Nonempty X]
    (f : X→ℝ) : (∑ x, (f x-realMean f))=0 := by
  have hx : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,realMean]
  field_simp [hx]
  ring

theorem realMean_comp_sub {I X : Type*} [Fintype I] [Nonempty I] [Fintype X]
    (f : X→ℝ) (u : I→X) :
    realMean (f∘u)-realMean f = (∑ i, (f (u i)-realMean f))/(Fintype.card I:ℝ) := by
  have hi : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [show realMean (f∘u)=(∑ i, f (u i))/(Fintype.card I:ℝ) from rfl]
  field_simp [hi]

theorem scalar_mean_error_moment {I X : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Nonempty X]
    (f : X→ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) :
    (∑ u : I→X, |realMean (f∘u)-realMean f|^(2*n)) ≤
      (Fintype.card X:ℝ)^(Fintype.card I) * (((n:ℝ)^2)/(Fintype.card I:ℝ))^n := by
  classical
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hf' : ∀ x, |f x-realMean f| ≤ 1 := by
    intro x
    apply abs_le.mpr
    have h := realMean_bounds f hf
    exact ⟨by linarith only [(hf x).1,h.2],by linarith only [(hf x).2,h.1]⟩
  simp_rw [realMean_comp_sub,abs_div,abs_of_pos hi,div_pow,div_eq_mul_inv,← Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_right
    (scalar_even_sample_moment (Classical.arbitrary I) (fun x => f x-realMean f)
      (centered_realMean_sum f) hf' n)
    (inv_nonneg.mpr (pow_nonneg hi.le (2*n)))
  refine h.trans_eq ?_
  rw [pow_mul (Fintype.card I:ℝ) 2 n,pow_mul (n:ℝ) 2 n]
  rw [show ((Fintype.card I:ℝ)^2)^n=((Fintype.card I:ℝ)^n)^2 by
    rw [← pow_mul,← pow_mul,Nat.mul_comm 2 n]]
  field_simp [pow_ne_zero n hi.ne']

/-- Half of a finite population lie below a positive threshold whenever
the overall nonnegative total is at most half the size times that threshold. -/
theorem half_good_from_total {U : Type*} [Fintype U] (e : U→ℝ) (he : ∀ u, 0 ≤ e u)
    (z : ℝ) (hz : 0 < z) (ht : (∑ u, e u) ≤ (Fintype.card U:ℝ)*z/2) :
    Fintype.card U ≤ 2*(Finset.univ.filter (fun u => e u ≤ z)).card := by
  classical
  let Good := Finset.univ.filter (fun u => e u ≤ z)
  let Bad := Finset.univ.filter (fun u => ¬ e u ≤ z)
  have hc : Good.card+Bad.card=Fintype.card U := by
    simpa only [Good,Bad,Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U)) (fun u => e u ≤ z)
  have hB : (Bad.card:ℝ)*z ≤ (Fintype.card U:ℝ)*z/2 := by
    calc
      _ = ∑ _u∈Bad,z := by simp
      _ ≤ ∑ u∈Bad,e u := Finset.sum_le_sum (fun _ hu => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hu).2))
      _ ≤ ∑ u,e u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => he u)
      _ ≤ _ := ht
  have hBr : (Bad.card:ℝ) ≤ (Fintype.card U:ℝ)/2 := by
    apply le_of_mul_le_mul_right _ hz
    calc
      _ ≤ (Fintype.card U:ℝ)*z/2 := hB
      _ = _ := by ring
  have hBn : 2*Bad.card ≤ Fintype.card U := by
    exact_mod_cast (by linarith only [hBr] : (2:ℝ)*(Bad.card:ℝ) ≤ (Fintype.card U:ℝ))
  change Fintype.card U ≤ 2*Good.card
  omega

theorem many_good_samples {I X G : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Nonempty X]
    [Fintype G] [Nonempty G] (f : G→X→ℝ) (hf : ∀ x a, 0 ≤ f x a ∧ f x a ≤ 1)
    (n : ℕ) (η : ℝ) (hη : 0 < η)
    (hbudget : (((n:ℝ)^2)/(Fintype.card I:ℝ))^n ≤ η^(2*n)/2) :
    Fintype.card X ^ Fintype.card I ≤
      2*(Finset.univ.filter (fun u : I→X =>
        (∑ x, |realMean (f x∘u)-realMean (f x)|^(2*n)) ≤ (Fintype.card G:ℝ)*η^(2*n))).card := by
  classical
  have hG : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  let e (u : I→X) := ∑ x, |realMean (f x∘u)-realMean (f x)|^(2*n)
  have hnon (u : I→X) : 0 ≤ e u := Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _)
  have ht : (∑ u, e u) ≤ (Fintype.card (I→X):ℝ)*((Fintype.card G:ℝ)*η^(2*n))/2 := by
    unfold e
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x : G,(Fintype.card X:ℝ)^(Fintype.card I) * (η^(2*n)/2) :=
        Finset.sum_le_sum (fun x _ => (scalar_mean_error_moment (f x) (hf x) n).trans
          (mul_le_mul_of_nonneg_left hbudget (pow_nonneg (Nat.cast_nonneg _) _)))
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]; ring
  simpa only [Fintype.card_fun,e] using
    half_good_from_total e hnon _ (mul_pos hG (pow_pos hη _)) ht


end Event142ThinSampling

/- Local proof component: SampleOrbit. -/

open scoped BigOperators

namespace Event142ThinSampling

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def shiftSampleMean (A : Finset G) (g : G→ℝ) (x : G) : ℝ :=
  realMean (fun a : ↥A => g (x-a))

noncomputable def shiftTupleMean {d : ℕ} (g : G→ℝ) (u : Fin d→G) (x : G) : ℝ :=
  realMean (fun i => g (x-u i))

noncomputable def testTranslateMean (A : Finset G) (g : G→ℝ) (x : G) : ℝ :=
  (∑ a∈A,g (x+a))/(A.card:ℝ)

omit [DecidableEq G] [Fintype G] in
theorem tuple_translate_shift {d : ℕ} (g : G→ℝ) (u : Fin d→G) (x t : G) :
    shiftTupleMean g (fun i => u i+t) x = shiftTupleMean g u (x-t) := by
  unfold shiftTupleMean
  congr 1
  funext i
  congr 1
  simp only [sub_eq_add_neg,neg_add_rev]
  abel

omit [DecidableEq G] [Fintype G] in
theorem shiftSampleMean_sum (A : Finset G) (g : G→ℝ) (x : G) :
    shiftSampleMean A g x = (∑ a∈A,g (x-a))/(A.card:ℝ) := by
  rw [shiftSampleMean,realMean,Fintype.card_coe,← Finset.sum_attach A]
  rfl

theorem shiftMoment_cluster (A : Finset G) (hA : A.Nonempty) (g : G→ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (k n : ℕ) (η : ℝ) (hη : 0 < η)
    (hbudget : (((n:ℝ)^2)/((k+1:ℕ):ℝ))^n ≤ η^(2*n)/2) :
    ∃ (u : Fin (k+1)→G) (T : Finset G),
      0∈T ∧ A.card^(k+1) ≤ 2*(Fintype.card G)^k*T.card ∧
      ∀ t∈T, (∑ x : G, |shiftTupleMean g (fun i => u i+t) x-shiftSampleMean A g x|^(2*n))
        ≤ (Fintype.card G:ℝ)*η^(2*n) := by
  classical
  let _ : Nonempty ↥A := ⟨⟨hA.choose,hA.choose_spec⟩⟩
  let fs (x : G) (a : ↥A) := g (x-a)
  let e : (Fin (k+1)→↥A) ↪ (Fin (k+1)→G) :=
    ⟨fun u i => u i,fun u v h => funext (fun i => Subtype.ext (congrFun h i))⟩
  let Good₀ := Finset.univ.filter (fun u : Fin (k+1)→↥A =>
    (∑ x, |realMean (fs x∘u)-realMean (fs x)|^(2*n)) ≤ (Fintype.card G:ℝ)*η^(2*n))
  let Good := Good₀.map e
  have hcnt : A.card^(k+1) ≤ 2*Good.card := by
    rw [Finset.card_map]
    have hb : (((n:ℝ)^2)/(Fintype.card (Fin (k+1)):ℝ))^n ≤ η^(2*n)/2 := by
      simpa only [Fintype.card_fin] using hbudget
    have hm := many_good_samples (I := Fin (k+1)) fs (fun x a => hg (x-a)) n η hη hb
    rwa [Fintype.card_coe,Fintype.card_fin] at hm
  have hGood : Good.Nonempty := by
    have hpos := pow_pos (Finset.card_pos.mpr hA) (k+1)
    apply Finset.card_pos.mp
    omega
  obtain ⟨u,T,_,hzero,hcard,hgood⟩ := tuple_translate_cluster k Good hGood
  refine ⟨u,T,hzero,?_,?_⟩
  · simpa only [Nat.mul_assoc] using hcnt.trans (Nat.mul_le_mul_left 2 hcard)
  · intro t ht
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp (hgood t ht)
    rw [←he]
    exact (Finset.mem_filter.mp hv).2

omit [DecidableEq G] [Fintype G] in
theorem testTranslateMean_sub (A : Finset G) (f g : G→ℝ) (x : G) :
    testTranslateMean A f x-testTranslateMean A g x =
      testTranslateMean A (fun y => f y-g y) x := by
  simp only [testTranslateMean,Finset.sum_sub_distrib,sub_div]

omit [DecidableEq G] [Fintype G] in
theorem testTranslateMean_shift (A : Finset G) (f : G→ℝ) (x t : G) :
    testTranslateMean A (fun y => f (y-t)) x = testTranslateMean A f (x-t) := by
  unfold testTranslateMean
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change f (x+a-t)=f (x-t+a)
  rw [show x+a-t=x-t+a by abel]

omit [DecidableEq G] in
theorem testTranslate_abs_budget (A : Finset G) (hA : A.Nonempty) (e : G→ℝ)
    (he : ∀ y, |e y| ≤ 1) (m : ℕ) (η P : ℝ) (hη : 0 < η)
    (hmoment : (∑ y : G, |e y|^m) ≤ P*η^m) (x : G) :
    |testTranslateMean A e x| ≤ 2*η+(P/(A.card:ℝ))*(1/2:ℝ)^m := by
  let S := A.map (Equiv.addLeft x).toEmbedding
  have hS : S.Nonempty := hA.map
  have hcard : S.card=A.card := Finset.card_map _
  have h := test_average_from_even_moment S hS e he m η P hη hmoment
  rw [hcard] at h
  refine le_trans ?_ h
  simp only [S,Finset.sum_map,Equiv.toEmbedding_apply,testTranslateMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A.card)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |∑ a∈A, e (x+a)| ≤ ∑ a∈A, |e (x+a)|
  have hnorm := norm_sum_le A (fun a => e (x+a))
  simpa only [Real.norm_eq_abs] using hnorm

theorem sampled_double_mean_shift (A : Finset G) (hA : A.Nonempty) (g : G→ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (k n : ℕ) (η : ℝ) (hη : 0 < η)
    (hbudget : (((n:ℝ)^2)/((k+1:ℕ):ℝ))^n ≤ η^(2*n)/2) :
    ∃ T : Finset G, 0∈T ∧ A.card^(k+1) ≤ 2*(Fintype.card G)^k*T.card ∧
      ∀ t∈T, ∀ x, |testTranslateMean A (shiftSampleMean A g) x -
          testTranslateMean A (shiftSampleMean A g) (x-t)| ≤
        2*(2*η+((Fintype.card G:ℝ)/(A.card:ℝ))*(1/2:ℝ)^(2*n)) := by
  classical
  let _ : Nonempty ↥A := ⟨⟨hA.choose,hA.choose_spec⟩⟩
  obtain ⟨u,T,hzero,hcard,hgood⟩ := shiftMoment_cluster A hA g hg k n η hη hbudget
  refine ⟨T,hzero,hcard,?_⟩
  let f := shiftSampleMean A g
  let F := testTranslateMean A f
  let fTu (t : G) := shiftTupleMean g (fun i => u i+t)
  let FT (t : G) := testTranslateMean A (fTu t)
  let B := 2*η+((Fintype.card G:ℝ)/(A.card:ℝ))*(1/2:ℝ)^(2*n)
  have hF (t : G) (ht : t∈T) (x : G) : |FT t x-F x| ≤ B := by
    dsimp only [FT,F]
    rw [testTranslateMean_sub]
    apply testTranslate_abs_budget A hA _ ?_ (2*n) η _ hη (hgood t ht)
    intro y
    apply abs_le.mpr
    have hfull : 0 ≤ f y ∧ f y ≤ 1 := realMean_bounds _ (fun a => hg (y-a))
    have htup : 0 ≤ fTu t y ∧ fTu t y ≤ 1 := realMean_bounds _ (fun i => hg (y-(u i+t)))
    exact ⟨by linarith only [hfull.2,htup.1],by linarith only [hfull.1,htup.2]⟩
  intro t ht x
  have hshift : FT t x=FT 0 (x-t) := by
    have hh : fTu t = (fun y => shiftTupleMean g u (y-t)) := funext (fun y => tuple_translate_shift g u y t)
    change testTranslateMean A (fTu t) x = testTranslateMean A (fTu 0) (x-t)
    rw [hh, testTranslateMean_shift]
    simp only [fTu,add_zero]
  have h₁ := hF t ht x
  have h₂ := hF 0 hzero (x-t)
  change |F x-F (x-t)| ≤ 2*B
  calc
    _ ≤ |F x-FT t x|+|FT t x-F (x-t)| := abs_sub_le _ _ _
    _ = |FT t x-F x|+|FT 0 (x-t)-F (x-t)| := by rw [abs_sub_comm (F x),hshift]
    _ ≤ _ := by linarith only [h₁,h₂]


end Event142ThinSampling

/- Local proof component: ScalarBudget. -/

open scoped BigOperators

namespace Event142ThinSampling
open Event142AlmostPeriodicBohr (log_two_coarse short_power_budget)

theorem scalar_tail_budget (B : ℝ) (hB : 1 ≤ B) (m n : ℕ) (hm : 0 < m)
    (hmL : (m:ℝ) ≤ 9*(1+Real.log B)) (hnL : 32*(1+Real.log B) ≤ (n:ℝ)) :
    B*(1/2:ℝ)^(2*n) ≤ 1/(64*(m:ℝ)) := by
  let L := 1+Real.log B
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hB]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogL := Real.log_le_sub_one_of_pos hL0
  have hlm : Real.log (m:ℝ) ≤ 4*Real.log 2+Real.log L := by
    have hb : (m:ℝ) ≤ (2:ℝ)^4*L := by
      change (m:ℝ) ≤ 9*L at hmL
      norm_num
      linarith only [hmL,hL]
    have h := Real.log_le_log hm0 hb
    rw [Real.log_mul (pow_ne_zero 4 (by norm_num)) hL0.ne',Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hlarge : 64*(m:ℝ)*B ≤ (2:ℝ)^(2*n) := by
    apply (Real.log_le_log_iff (mul_pos (mul_pos (by norm_num) hm0) hB0) (pow_pos (by norm_num) _)).1
    rw [Real.log_mul (mul_ne_zero (by norm_num) hm0.ne') hB0.ne',
      Real.log_mul (by norm_num) hm0.ne',show (64:ℝ)=2^6 by norm_num,Real.log_pow,Real.log_pow]
    push_cast
    have hlogB : Real.log B=L-1 := by dsimp [L]; ring
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have ht := mul_le_mul_of_nonneg_left log_two_coarse.1 hn
    change 32*L ≤ (n:ℝ) at hnL
    linarith only [hL,hlogL,hlogB,hlm,ht,hnL,log_two_coarse.2]
  rw [one_div_pow,show B*(1/(2:ℝ)^(2*n))=B/(2:ℝ)^(2*n) by ring]
  apply (div_le_div_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) _) (mul_pos (by norm_num) hm0)).2
  simpa [mul_comm] using hlarge

theorem sampled_window_quantity (B : ℝ) (hB : 1 ≤ B) :
    ∃ (m n k : ℕ) (η : ℝ), 0 < η ∧
      ((n:ℝ)^2/((k+1:ℕ):ℝ))^n ≤ η^(2*n)/2 ∧
      ((k+1:ℕ):ℝ) ≤ (2:ℝ)^31*(1+Real.log B)^4 ∧
      (2*(1/2:ℝ)^m)*B ≤ 1/8 ∧
      (m:ℝ)*(2*(2*η+B*(1/2:ℝ)^(2*n))) ≤ 1/8 := by
  let L := 1+Real.log B
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hB]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  obtain ⟨m,hm,hmL,hmTail⟩ := short_power_budget B hB
  change (m:ℝ) ≤ 9*L at hmL
  let n := ⌈32*L⌉₊
  have hnL : 32*L ≤ (n:ℝ) := Nat.le_ceil _
  have hnL' : (n:ℝ) ≤ 33*L := by
    have hh := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hL0)
    linarith only [hL,hh]
  have hn0 : 0 < (n:ℝ) := by linarith only [hnL,hL]
  have hn : 0 < n := by exact_mod_cast hn0
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  let d := 2^14*n^2*m^2
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hn _)) (pow_pos hm _)
  let k := d-1
  have hk : k+1=d := by omega
  let η : ℝ := 1/(64*(m:ℝ))
  have hη : 0 < η := div_pos one_pos (mul_pos (by norm_num) hm0)
  have hdR : (d:ℝ)=(2:ℝ)^14*(n:ℝ)^2*(m:ℝ)^2 := by push_cast [d]; norm_num
  refine ⟨m,n,k,η,hη,?_,?_,hmTail,?_⟩
  · rw [hk,hdR]
    have hnorm : (n:ℝ)^2/((2:ℝ)^14*(n:ℝ)^2*(m:ℝ)^2) = η^2*(1/4:ℝ) := by
      dsimp [η]
      field_simp [hn0.ne',hm0.ne']
      ring
    rw [hnorm,mul_pow,← pow_mul]
    have hc : (1/4:ℝ)^n ≤ 1/2 := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [ha,pow_succ]
      have hp : (1/4:ℝ)^a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [hp]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa using hc) (pow_nonneg hη.le _)
  · rw [hk,hdR]
    have hn2 := pow_le_pow_left₀ hn0.le hnL' 2
    have hm2 := pow_le_pow_left₀ hm0.le hmL 2
    have ht := mul_le_mul hn2 hm2 (sq_nonneg (m:ℝ)) (sq_nonneg (33*L))
    calc
      _ = (2:ℝ)^14*((n:ℝ)^2*(m:ℝ)^2) := by ring
      _ ≤ (2:ℝ)^14*((33*L)^2*(9*L)^2) := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = ((2:ℝ)^14*33^2*9^2)*L^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hL0 _)
  · have htail : B*(1/2:ℝ)^(2*n) ≤ η := scalar_tail_budget B hB m n hm hmL hnL
    have hh : 2*(2*η+B*(1/2:ℝ)^(2*n)) ≤ 6*η := by linarith only [htail]
    calc
      _ ≤ (m:ℝ)*(6*η) := mul_le_mul_of_nonneg_left hh hm0.le
      _ = 3/32 := by dsimp [η]; field_simp [hm0.ne']; ring
      _ ≤ _ := by norm_num

theorem sampled_log_density {p a t k : ℕ} (hp : 0 < p) (ha : 0 < a) (ht : 0 < t)
    (haP : a ≤ p) (hcard : a^(k+1) ≤ 2*p^k*t)
    (hbudget : ((k+1:ℕ):ℝ) ≤ (2:ℝ)^31*(1+Real.log ((p:ℝ)/(a:ℝ)))^4) :
    Real.log ((p:ℝ)/(t:ℝ)) ≤ (2:ℝ)^32*(1+Real.log ((p:ℝ)/(a:ℝ)))^5 := by
  let L := 1+Real.log ((p:ℝ)/(a:ℝ))
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast ht
  have hB : 1 ≤ (p:ℝ)/(a:ℝ) := (le_div_iff₀ ha0).2 (by simpa using (show (a:ℝ) ≤ p by exact_mod_cast haP))
  have hLB := Real.log_nonneg hB
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hLB]
  have hz : (a:ℝ)^(k+1) ≤ 2*(p:ℝ)^k*(t:ℝ) := by exact_mod_cast hcard
  have hh := Real.log_le_log (pow_pos ha0 (k+1)) hz
  rw [Real.log_pow,Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hp0.ne')) ht0.ne',
    Real.log_mul (by norm_num) (pow_ne_zero _ hp0.ne'),Real.log_pow] at hh
  have hlog : Real.log ((p:ℝ)/(t:ℝ)) ≤
      Real.log 2+((k+1:ℕ):ℝ)*Real.log ((p:ℝ)/(a:ℝ)) := by
    rw [Real.log_div hp0.ne' ht0.ne',Real.log_div hp0.ne' ha0.ne']
    push_cast at hh ⊢
    nlinarith only [hh]
  have hL5 : 1 ≤ L^5 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 5
  have hl : Real.log ((p:ℝ)/(a:ℝ)) ≤ L := by dsimp [L]; linarith
  have hprod := mul_le_mul hbudget hl hLB (mul_nonneg (by norm_num : (0:ℝ) ≤ 2^31)
    (pow_nonneg (zero_le_one.trans hL) 4))
  change Real.log ((p:ℝ)/(t:ℝ)) ≤ (2:ℝ)^32*L^5
  have hpoly : (2:ℝ)^31*L^4*L=(2:ℝ)^31*L^5 := by ring
  rw [hpoly] at hprod
  norm_num at hprod ⊢
  push_cast at hlog
  linarith only [hL5,hprod,hlog,log_two_coarse.2]


end Event142ThinSampling

/- Local proof component: ScalarSmoothing. -/

open scoped BigOperators ComplexConjugate

namespace Event142ThinSampling
open Event142AlmostPeriodicBohr

noncomputable def diffIndicator {G : Type*} [AddGroup G] [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x∈diffSet A then 1 else 0

theorem diffIndicator_bounds {G : Type*} [AddGroup G] [DecidableEq G] (A : Finset G) (x : G) :
    0 ≤ diffIndicator A x ∧ diffIndicator A x ≤ 1 := by
  unfold diffIndicator
  split <;> norm_num

theorem packet_of_test_mean {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (x : G) :
    differencePacket A x = (testTranslateMean A (shiftSampleMean A (diffIndicator A)) x:ℝ) := by
  have hind (y : G) : ((diffIndicator A y : ℝ):ℂ)=if y∈diffSet A then 1 else 0 := by
    unfold diffIndicator
    split <;> simp
  rw [testTranslateMean,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [shiftSampleMean_sum,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,hind]
  have hsum : (∑ b∈A, (∑ a∈A, if x+b-a∈diffSet A then (1:ℂ) else 0)/(A.card:ℂ)) =
      (∑ b∈A, ∑ a∈A, if x+b-a∈diffSet A then (1:ℂ) else 0)/(A.card:ℂ) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [hsum,div_div,← pow_two]
  unfold differencePacket
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [show x-b+a=x+a-b by abel]

theorem smoothIter_telescope {G : Type*} [Sub G] (T : Finset G) (hT : T.Nonempty)
    (F : G→ℂ) (ε : ℝ) (hshift : ∀ s∈T, ∀ x, ‖F x-F (x-s)‖ ≤ ε) (m : ℕ) :
    ∀ x, ‖F x-smoothIter T F m x‖ ≤ (m:ℝ)*ε := by
  have hT0 : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hTC : (T.card:ℂ)≠0 := by exact_mod_cast (Finset.card_pos.mpr hT).ne'
  induction m with
  | zero => intro x; simp [smoothIter]
  | succ m ih =>
    intro x
    rw [smoothIter,smoothAvg]
    have he :
        F x-(∑ s∈T,smoothIter T F m (x-s))/(T.card:ℂ)=
          (∑ s∈T,(F x-smoothIter T F m (x-s)))/(T.card:ℂ) := by
      simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      field_simp [hTC]
    rw [he,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hT0).2
    calc
      _ ≤ ∑ s∈T, ‖F x-smoothIter T F m (x-s)‖ := norm_sum_le _ _
      _ ≤ ∑ _s∈T, (ε+(m:ℝ)*ε) := by
        apply Finset.sum_le_sum
        intro s hs
        have hh := norm_add_le (F x-F (x-s)) (F (x-s)-smoothIter T F m (x-s))
        rw [show F x-F (x-s)+(F (x-s)-smoothIter T F m (x-s)) =
          F x-smoothIter T F m (x-s) by ring] at hh
        exact hh.trans (add_le_add (hshift s hs x) (ih (x-s)))
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_succ]; ring

theorem singleScale_scalar_boosted_native : Event142ThinChang.SingleScaleScalarBoosted := by
  intro p hp A hA
  let B := (p:ℝ)/(A.card:ℝ)
  have hp0 : 0 < p := NeZero.pos p
  have hAc : 0 < A.card := Finset.card_pos.mpr hA
  have haP : A.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ A
  have hA0 : 0 < (A.card:ℝ) := by exact_mod_cast hAc
  have hB : 1 ≤ B := (le_div_iff₀ hA0).2 (by simpa using (show (A.card:ℝ) ≤ p by exact_mod_cast haP))
  obtain ⟨m,n,k,η,hη,hbudget,hsize,htail,hsmooth⟩ := sampled_window_quantity B hB
  have hI := fun x => diffIndicator_bounds A x
  obtain ⟨T,hzero,hcard,hShift⟩ :=
    sampled_double_mean_shift A hA (diffIndicator A) hI k n η hη hbudget
  have hT : T.Nonempty := ⟨0,hzero⟩
  rw [ZMod.card] at hcard
  refine ⟨m,T,hT,?_,htail,?_⟩
  · exact sampled_log_density hp0 hAc (Finset.card_pos.mpr hT) haP hcard hsize
  · let ε := 2*(2*η+B*(1/2:ℝ)^(2*n))
    have hsh (s : ZMod p) (hs : s∈T) (x : ZMod p) :
        ‖differencePacket A x-differencePacket A (x-s)‖ ≤ ε := by
      simp only [packet_of_test_mean,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa only [ZMod.card] using hShift s hs x
    intro t
    exact (smoothIter_telescope T hT (differencePacket A) ε hsh m t).trans hsmooth

/-- Unconditional Bohr containment from the finite moment and native
half-spectrum route. No axiom/hypothesis for APAP or Chang. -/
theorem global_fourfold_circle_bohr_native {p : ℕ} [NeZero p]
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ S : Finset (ZMod p), (S.card:ℝ) ≤ (2:ℝ)^37*(logDensity A)^5 ∧
      ∀ t, (∀ s∈S, ‖ZMod.toAddCircle (s*t)‖ ≤ Real.exp (-(64*logDensity A))/(4*Real.pi)) →
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t :=
  Event142ThinChang.global_fourfold_circle_bohr_single_scale singleScale_scalar_boosted_native χ hχ A hA

/-- Unconditional relative fourfold containment for a chart of explicit
ambient mass. Its output is independently reusable in the U³ pipeline. -/
theorem relative_fourfold_circle_bohr_native {p : ℕ} [NeZero p]
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (A X F : Finset (ZMod p)) (hA : A.Nonempty)
    (P r : ℝ) (hP : 2 ≤ P)
    (hXmass : (p:ℝ) ≤ Real.exp (2*P^2)*(X.card:ℝ))
    (hAmass : Real.exp (-P)*(X.card:ℝ) ≤ (A.card:ℝ))
    (hF : (F.card:ℝ) ≤ P) :
    ∃ S : Finset (ZMod p), F⊆S ∧
      (S.card:ℝ) ≤ P+(2:ℝ)^37*(3*P^2)^5 ∧
      ∀ t, (∀ s∈S, ‖ZMod.toAddCircle (s*t)‖ ≤ min r (Real.exp (-(192*P^2))/(4*Real.pi))) →
        (∀ s∈F, ‖ZMod.toAddCircle (s*t)‖ ≤ r) ∧
        ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a+c-b-d=t :=
  Event142ThinChang.relative_fourfold_circle_bohr_single_scale singleScale_scalar_boosted_native
    χ hχ A X F hA P r hP hXmass hAmass hF


end Event142ThinSampling

/- Local proof component: Separator. -/

open scoped BigOperators

namespace Event142PrimeFreiman

lemma prime_nonzero_unit {p : ℕ} [Fact p.Prime] (v : ZMod p) (hv : v≠0) : IsUnit v := by
  rw [← ZMod.natCast_zmod_val v,ZMod.isUnit_iff_coprime,Nat.coprime_comm,
    (Fact.out : p.Prime).coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero fun h => hv ((ZMod.val_eq_zero v).mp h)) (ZMod.val_lt v)

/-- One dilation simultaneously avoids the same finite collection of short
residues at every nonzero element of V. -/
theorem dilation_avoids {p : ℕ} [Fact p.Prime] (V D : Finset (ZMod p)) (hV : 0∉V)
    (hsmall : V.card*D.card < p-1) :
    ∃ s : ZMod p, s≠0 ∧ ∀ v∈V, s*v∉D := by
  classical
  let badv (v : ZMod p) := Finset.univ.filter (fun s => s*v∈D)
  let bad : Finset (ZMod p) := V.biUnion badv
  have hc : bad.card ≤ V.card*D.card := by
    refine (Finset.card_biUnion_le (s := V)).trans ?_
    calc
      _ ≤ ∑ _v∈V, D.card := by
        apply Finset.sum_le_sum
        intro v hv
        have hne : v≠0 := fun h => hV (h ▸ hv)
        exact Finset.card_le_card_of_injOn (fun s => s*v)
          (fun _ hz => (Finset.mem_filter.mp hz).2) (prime_nonzero_unit v hne).mul_left_injective.injOn
      _ = _ := by simp
  let U := (Finset.univ : Finset (ZMod p)).erase 0
  have hU : U.card=p-1 := by
    simp [U,Finset.card_erase_of_mem,ZMod.card]
  have hout : (U\bad).Nonempty := by
    by_contra hn
    have hs : U⊆bad := by
      intro s hs
      by_contra hb
      exact hn ⟨s,Finset.mem_sdiff.mpr ⟨hs,hb⟩⟩
    have hh := Finset.card_le_card hs
    omega
  obtain ⟨s,hs⟩ := hout
  have hs' := Finset.mem_sdiff.mp hs
  refine ⟨s,(Finset.mem_erase.mp hs'.1).1,?_⟩
  intro v hv hvD
  exact hs'.2 (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvD⟩⟩)


/-- The nonzero integer casts of centered width q, with card at most 2q. -/
def centeredNonzero (p q : ℕ) : Finset (ZMod p) :=
  ((Finset.range q).image fun i => ((i+1:ℕ):ZMod p)) ∪
    ((Finset.range q).image fun i => -((i+1:ℕ):ZMod p))

lemma centeredNonzero_card (p q : ℕ) : (centeredNonzero p q).card ≤ 2*q := by
  classical
  unfold centeredNonzero
  have h1 : ((Finset.range q).image fun i => ((i+1:ℕ):ZMod p)).card ≤ q := by
    simpa only [Finset.card_range] using (Finset.card_image_le
      (s := Finset.range q) (f := fun i => ((i+1:ℕ):ZMod p)))
  have h2 : ((Finset.range q).image fun i => -((i+1:ℕ):ZMod p)).card ≤ q := by
    simpa only [Finset.card_range] using (Finset.card_image_le
      (s := Finset.range q) (f := fun i => -((i+1:ℕ):ZMod p)))
  have h := Finset.card_union_le
    ((Finset.range q).image fun i => ((i+1:ℕ):ZMod p))
    ((Finset.range q).image fun i => -((i+1:ℕ):ZMod p))
  omega

lemma centeredNonzero_mem (p q : ℕ) (z : ℤ) (hz : z≠0) (hq : z.natAbs ≤ q) :
    (z:ZMod p)∈centeredNonzero p q := by
  classical
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hid : z.natAbs-1+1=z.natAbs := by omega
  have hr : z.natAbs-1∈Finset.range q := Finset.mem_range.mpr (by omega)
  by_cases h : 0 ≤ z
  · apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨_,hr,?_⟩
    rw [hid]
    have hh := congrArg (fun t : ℤ => (t:ZMod p)) (Int.natAbs_of_nonneg h)
    simpa only [Int.cast_natCast] using hh
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨_,hr,?_⟩
    rw [hid]
    have he : -((z.natAbs:ℕ):ℤ)=z := by
      rw [Int.ofNat_natAbs_of_nonpos (by omega),neg_neg]
    have hh := congrArg (fun t : ℤ => (t:ZMod p)) he
    simpa only [Int.cast_neg,Int.cast_natCast] using hh

/-- Prime separator with a tunable short representative, no circle objects. -/
theorem one_dilation_short {p : ℕ} [Fact p.Prime] (V : Finset (ZMod p)) (hV : 0∉V) :
    ∃ s : ZMod p, s≠0 ∧ ∀ v∈V, ∀ z : ℤ,
      2*(V.card+1)*z.natAbs < p → (z:ZMod p) ≠ s*v := by
  classical
  let m := V.card
  let q := (p-1)/(2*(m+1))
  have hp := (Fact.out : p.Prime).two_le
  have hq : (2*(m+1))*q ≤ p-1 := by
    dsimp [q]
    exact Nat.mul_div_le _ _
  have hlt : V.card*(centeredNonzero p q).card < p-1 := by
    have hh := Nat.mul_le_mul_left m (centeredNonzero_card p q)
    change m*(centeredNonzero p q).card ≤ m*(2*q) at hh
    have he : 2*(m+1)*q=m*(2*q)+2*q := by ring
    rw [he] at hq
    change m*(centeredNonzero p q).card < p-1
    rcases Nat.eq_zero_or_pos q with h | h
    · have hD : (centeredNonzero p q).card = 0 := by simpa [h] using centeredNonzero_card p q
      rw [hD,Nat.mul_zero]
      omega
    · omega
  obtain ⟨s,hs,hab⟩ := dilation_avoids V (centeredNonzero p q) hV hlt
  refine ⟨s,hs,?_⟩
  intro v hv z hsmall heq
  have hze : z≠0 := by
    intro h
    subst z
    rw [Int.cast_zero,← zero_mul v] at heq
    exact hs ((prime_nonzero_unit v (fun h => hV (h ▸ hv))).mul_right_cancel heq).symm
  have hq' : z.natAbs ≤ q := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos m))).2
    change 2*(m+1)*z.natAbs < p at hsmall
    have hm : 2*(m+1)*z.natAbs ≤ p-1 := by omega
    rwa [Nat.mul_comm] at hm
  apply hab v hv
  rw [← heq]
  exact centeredNonzero_mem p q z hze hq'


end Event142PrimeFreiman

/- Local proof component: Refine. -/

open scoped BigOperators

namespace Event142PrimeFreiman

/-- All differences of two length-k sums. Repetition is permitted. -/
def diffs {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (Γ : Finset G) : Finset G :=
  (Finset.univ.filter fun a : (Fin k→G) × (Fin k→G) =>
    (∀ i, a.1 i∈Γ) ∧ (∀ i, a.2 i∈Γ)).image
    fun a => (∑ i, a.1 i)-(∑ i, a.2 i)

theorem mem_diffs {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (Γ : Finset G) (x : G) :
    x∈diffs k Γ ↔ ∃ a b : Fin k→G, (∀ i, a i∈Γ) ∧ (∀ i, b i∈Γ) ∧
      (∑ i, a i)-(∑ i, b i)=x := by
  unfold diffs
  constructor
  · intro h
    obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp h
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hq
    exact ⟨q.1,q.2,ha,hb,heq⟩
  · rintro ⟨a,b,ha,hb,heq⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb⟩,heq⟩

theorem diffs_mono {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) {Γ Γ' : Finset G} (hsub : Γ'⊆Γ) : diffs k Γ'⊆diffs k Γ := by
  intro x hx
  obtain ⟨a,b,ha,hb,heq⟩ := (mem_diffs _ _ _).mp hx
  exact (mem_diffs _ _ _).mpr ⟨a,b,fun i => hsub (ha i),fun i => hsub (hb i),heq⟩

theorem sub_mem_diffs_double {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (Γ : Finset G) {x y : G} (hx : x∈diffs k Γ) (hy : y∈diffs k Γ) :
    x-y∈diffs (k+k) Γ := by
  obtain ⟨a,b,ha,hb,hab⟩ := (mem_diffs _ _ _).mp hx
  obtain ⟨c,d,hc,hd,hcd⟩ := (mem_diffs _ _ _).mp hy
  refine (mem_diffs _ _ _).mpr ⟨Fin.append a d,Fin.append b c,?_,?_,?_⟩
  · intro i
    exact Fin.addCases (motive := fun i => Fin.append a d i∈Γ)
      (fun j => by rw [Fin.append_left]; exact ha j) (fun j => by rw [Fin.append_right]; exact hd j) i
  · intro i
    exact Fin.addCases (motive := fun i => Fin.append b c i∈Γ)
      (fun j => by rw [Fin.append_left]; exact hb j) (fun j => by rw [Fin.append_right]; exact hc j) i
  · rw [← hab,← hcd,Fin.sum_univ_add,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    abel

/-- The list of genuinely nonzero vertical defects. -/
def defects {p : ℕ} [NeZero p] (k : ℕ) (Γ : Finset (ZMod p × ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun v => v≠0 ∧ (0,v)∈diffs k Γ

lemma mem_defects {p : ℕ} [NeZero p] (k : ℕ) (Γ : Finset (ZMod p × ZMod p)) (v : ZMod p) :
    v∈defects k Γ ↔ v≠0 ∧ (0,v)∈diffs k Γ := by
  simp [defects]

/-- One shelf has at least the average occupancy, without division or rounding. -/
theorem max_color_fiber {G : Type*} (Γ : Finset G) (Q : ℕ) (hQ : 0 < Q)
    (c : G→ℕ) (hc : ∀ x∈Γ,c x < Q) :
    ∃ j < Q, Γ.card ≤ Q*(Γ.filter (fun x => c x=j)).card := by
  classical
  let A (j : ℕ) := (Γ.filter (fun x => c x=j)).card
  obtain ⟨j,hj,hbig⟩ := Finset.exists_max_image (Finset.range Q) A ⟨0,Finset.mem_range.mpr hQ⟩
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  change _ ≤ Q*A j
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.range Q)
    (fun x hx => Finset.mem_range.mpr (hc x hx))]
  calc
    _ ≤ ∑ _z ∈ Finset.range Q,A j := Finset.sum_le_sum hbig
    _ = _ := by simp

/-- Integer diameter of a common floor-grid bin. -/
lemma same_bin_pair (p Q a b : ℕ) (hp : 0 < p) (h : (Q*a)/p=(Q*b)/p) :
    ((Q:ℤ)*((a:ℤ)-(b:ℤ))).natAbs ≤ p-1 := by
  have ha := Nat.div_add_mod (Q*a) p
  have hb := Nat.div_add_mod (Q*b) p
  rw [h] at ha
  have he : ((Q:ℤ)*((a:ℤ)-(b:ℤ))) = ((Q*a)%p:ℕ)-(((Q*b)%p:ℕ):ℤ) := by
    have xa : ((p*(Q*b/p)+(Q*a)%p:ℕ):ℤ)=(Q*a:ℕ) := congrArg (fun n : ℕ => (n:ℤ)) ha
    have xb : ((p*(Q*b/p)+(Q*b)%p:ℕ):ℤ)=(Q*b:ℕ) := congrArg (fun n : ℕ => (n:ℤ)) hb
    push_cast at xa xb
    rw [mul_sub]
    omega
  rw [he]
  have ha' := Nat.mod_lt (Q*a) hp
  have hb' := Nat.mod_lt (Q*b) hp
  omega

/-- A single bin traps any eight-minus-eight label sum in a short integer cast. -/
lemma same_bin_short {p : ℕ} [NeZero p] (s : ZMod p) (m : ℕ)
    (a b : Fin 8→ZMod p) (h : ∀ i,
      (16*(m+1)*(s*a i).val)/p = (16*(m+1)*(s*b i).val)/p) :
    ∃ z : ℤ, 2*(m+1)*z.natAbs < p ∧
      (z:ZMod p)=s*((∑ i,a i)-(∑ i,b i)) := by
  let Q := 16*(m+1)
  let d (i : Fin 8) : ℤ := ((s*a i).val:ℤ)-((s*b i).val:ℤ)
  let z := ∑ i,d i
  use z
  constructor
  · have hs : (((Q:ℤ)*z).natAbs) ≤ 8*(p-1) := by
      dsimp only [z]
      rw [Finset.mul_sum]
      apply (Int.natAbs_sum_le _ _).trans
      calc
        _ ≤ ∑ _i : Fin 8, (p-1) := by
          apply Finset.sum_le_sum
          intro i _
          change (((Q:ℤ)*(((s*a i).val:ℤ)-((s*b i).val:ℤ))).natAbs) ≤ p-1
          exact same_bin_pair p Q (s*a i).val (s*b i).val (NeZero.pos p) (h i)
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          rfl
    rw [Int.natAbs_mul] at hs
    simp only [Int.natAbs_natCast] at hs
    have hEq : Q*z.natAbs=8*(2*(m+1)*z.natAbs) := by dsimp [Q]; ring
    rw [hEq] at hs
    have hp := NeZero.pos p
    generalize ht : 2*(m+1)*z.natAbs = t at hs ⊢
    omega
  · simp only [z,d,Int.cast_sum,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,
      mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]

/-- Prime-cyclic form of the Green–Tao refinement, with just one integer
shelf and exact loss 16 times the size of the full vertical defect fiber. -/
theorem refine_graph_defect {p : ℕ} [Fact p.Prime] (Γ : Finset (ZMod p × ZMod p)) :
    ∃ Γ'⊆Γ, Γ.card ≤ 16*((defects 8 Γ).card+1)*Γ'.card ∧
      Set.InjOn Prod.fst (↑(diffs 4 Γ') : Set (ZMod p × ZMod p)) := by
  classical
  let V := defects 8 Γ
  have h0 : 0∉V := fun h => ((mem_defects 8 Γ 0).mp h).1 rfl
  obtain ⟨s,_,hs⟩ := one_dilation_short V h0
  let Q := 16*(V.card+1)
  let color (x : ZMod p × ZMod p) := Q*(s*x.2).val/p
  have hQ : 0 < Q := Nat.mul_pos (by decide : 0 < 16) (Nat.succ_pos V.card)
  have hc (x : ZMod p × ZMod p) : color x < Q := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hQ
  obtain ⟨j,_,hJ⟩ := max_color_fiber Γ Q hQ color (fun x _ => hc x)
  let Γ' := Γ.filter (fun x => color x=j)
  have hsub : Γ'⊆Γ := Finset.filter_subset _ _
  refine ⟨Γ',hsub,hJ,?_⟩
  intro x hx y hy hxy
  change x∈diffs 4 Γ' at hx
  change y∈diffs 4 Γ' at hy
  have he : x-y=(0,x.2-y.2) := Prod.ext (sub_eq_zero.mpr hxy) rfl
  have hdiff := sub_mem_diffs_double 4 Γ' hx hy
  rw [he] at hdiff
  by_contra hne
  have hsnd : x.2-y.2≠0 := fun h => hne (Prod.ext hxy (sub_eq_zero.mp h))
  have hbad : x.2-y.2∈V := (mem_defects 8 Γ _).mpr
    ⟨hsnd,diffs_mono 8 hsub hdiff⟩
  obtain ⟨a,b,ha,hb,hab⟩ := (mem_diffs 8 Γ' _).mp hdiff
  have hc2 (i : Fin 8) : color (a i)=color (b i) :=
    ((Finset.mem_filter.mp (ha i)).2).trans ((Finset.mem_filter.mp (hb i)).2).symm
  obtain ⟨z,hz,hcast⟩ := same_bin_short s V.card (fun i => (a i).2) (fun i => (b i).2) hc2
  let snd := AddMonoidHom.snd (ZMod p) (ZMod p)
  have hsum := congrArg snd hab
  simp only [map_sub,map_sum] at hsum
  change (∑ i,(a i).2)-(∑ i,(b i).2)=x.2-y.2 at hsum
  rw [hsum] at hcast
  exact hs _ hbad z hz hcast

/-- Exact 9-minus-8 covering set. -/
def extended {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (Γ : Finset G) : Finset G :=
  Γ.biUnion fun x => (diffs 8 Γ).image (fun h => x+h)

theorem vertical_fiber_card {p : ℕ} [NeZero p] (Γ : Finset (ZMod p × ZMod p))
    (hn : Γ.Nonempty) (hgraph : Set.InjOn Prod.fst (↑Γ : Set (ZMod p × ZMod p))) :
    Γ.card*((defects 8 Γ).card+1) ≤ (extended Γ).card := by
  classical
  let V := defects 8 Γ
  have hv : (0:ZMod p)∉V := fun h => ((mem_defects 8 Γ 0).mp h).1 rfl
  let T := Γ.product (insert (0:ZMod p) V)
  have hsize : T.card = Γ.card*(V.card+1) := by
    change (Γ ×ˢ (insert 0 V)).card = _
    rw [Finset.card_product,Finset.card_insert_of_notMem hv]
  rw [← hsize]
  apply Finset.card_le_card_of_injOn (fun q : (ZMod p × ZMod p) × ZMod p => q.1+(0,q.2))
  · intro q hq
    obtain ⟨hqx,hqv⟩ := Finset.mem_product.mp hq
    apply Finset.mem_biUnion.mpr
    refine ⟨q.1,hqx,Finset.mem_image.mpr ⟨(0,q.2),?_,rfl⟩⟩
    rcases Finset.mem_insert.mp hqv with h0|hV
    · obtain ⟨g,hg⟩ := hn
      refine (mem_diffs 8 Γ (0,q.2)).mpr ⟨fun _ => g,fun _ => g,fun _ => hg,fun _ => hg,?_⟩
      rw [h0,sub_self]
      rfl
    · exact ((mem_defects 8 Γ q.2).mp hV).2
  · intro x hx y hy he
    have hfirst := congrArg (fun z : ZMod p × ZMod p => z.1) he
    simp only [Prod.fst_add,add_zero] at hfirst
    have hg := hgraph (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1 hfirst
    have hv := congrArg (fun z : ZMod p × ZMod p => z.2) he
    simp only [Prod.snd_add,hg] at hv
    exact Prod.ext hg (add_left_cancel hv)

/-- Fully finite prime refinement: |Γ'| ≥ |Γ|² / (16 |9Γ−8Γ|). -/
theorem prime_freiman_refinement {p : ℕ} [Fact p.Prime] (Γ : Finset (ZMod p × ZMod p))
    (hn : Γ.Nonempty) (hgraph : Set.InjOn Prod.fst (↑Γ : Set (ZMod p × ZMod p))) :
    ∃ Γ'⊆Γ, Γ.card^2 ≤ 16*(extended Γ).card*Γ'.card ∧
      Set.InjOn Prod.fst (↑(diffs 4 Γ') : Set (ZMod p × ZMod p)) := by
  obtain ⟨Γ',hsub,hsize,hgraph'⟩ := refine_graph_defect Γ
  refine ⟨Γ',hsub,?_,hgraph'⟩
  have h1 := Nat.mul_le_mul_left Γ.card hsize
  have h2 := Nat.mul_le_mul_right Γ'.card
    (Nat.mul_le_mul_left 16 (vertical_fiber_card Γ hn hgraph))
  calc
    Γ.card^2 ≤ Γ.card * (16*((defects 8 Γ).card+1)*Γ'.card) := by simpa [pow_two] using h1
    _ = (16*(Γ.card*((defects 8 Γ).card+1)))*Γ'.card := by ring
    _ ≤ _ := h2


end Event142PrimeFreiman

/- Local proof component: GraphLift. -/

open scoped BigOperators

namespace Event142PrimeFreiman

lemma add_mem_diffs_double {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (Γ : Finset G) {x y : G} (hx : x∈diffs k Γ) (hy : y∈diffs k Γ) :
    x+y∈diffs (k+k) Γ := by
  obtain ⟨a,b,ha,hb,hab⟩ := (mem_diffs _ _ _).mp hx
  obtain ⟨c,d,hc,hd,hcd⟩ := (mem_diffs _ _ _).mp hy
  refine (mem_diffs _ _ _).mpr ⟨Fin.append a c,Fin.append b d,?_,?_,?_⟩
  · intro i
    exact Fin.addCases (motive := fun i => Fin.append a c i∈Γ)
      (fun j => by rw [Fin.append_left]; exact ha j) (fun j => by rw [Fin.append_right]; exact hc j) i
  · intro i
    exact Fin.addCases (motive := fun i => Fin.append b d i∈Γ)
      (fun j => by rw [Fin.append_left]; exact hb j) (fun j => by rw [Fin.append_right]; exact hd j) i
  · rw [← hab,← hcd,Fin.sum_univ_add,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    abel

lemma quad_mem_diffs2 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset G) {a b c d : G} (ha : a∈Γ) (hb : b∈Γ) (hc : c∈Γ) (hd : d∈Γ) :
    a+c-b-d∈diffs 2 Γ := by
  let u : Fin 2→G := Fin.cases a (fun _ => c)
  let v : Fin 2→G := Fin.cases b (fun _ => d)
  refine (mem_diffs _ _ _).mpr ⟨u,v,?_,?_,?_⟩
  · exact Fin.cases ha (fun _ => hc)
  · exact Fin.cases hb (fun _ => hd)
  · rw [Fin.sum_univ_two,Fin.sum_univ_two]
    change a+c-(b+d)=a+c-b-d
    abel

lemma pair_sub_mem_diffs2 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset G) {a b : G} (ha : a∈Γ) (hb : b∈Γ) :
    a-b∈diffs 2 Γ := by
  have h := quad_mem_diffs2 Γ ha hb hb hb
  rwa [show a+b-b-b=a-b by abel] at h

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem graph_lift_from_horizontal_differences
    (Γ : Finset (G×G)) (hΓ : Γ.Nonempty)
    (hgraph : Set.InjOn Prod.fst (↑(diffs 4 Γ) : Set (G×G)))
    (W : Finset G)
    (hW : ∀ t∈W, ∃ a∈Γ.image Prod.fst, ∃ b∈Γ.image Prod.fst,
      ∃ c∈Γ.image Prod.fst, ∃ d∈Γ.image Prod.fst, a+c-b-d=t) :
    ∃ L : G→G,
      (∀ t∈W, (t,L t)∈diffs 2 Γ) ∧
      (∀ x∈W, ∀ y∈W, x+y∈W → L (x+y)=L x+L y) ∧
      (∀ a∈Γ, ∀ b∈Γ, a.1-b.1∈W → L (a.1-b.1)=a.2-b.2) := by
  classical
  have hV (t : G) (ht : t∈W) : ∃ y, (t,y)∈diffs 2 Γ := by
    obtain ⟨_,ha,_,hb,_,hc,_,hd,h⟩ := hW t ht
    obtain ⟨a,haa,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hbb,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,hcc,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d,hdd,rfl⟩ := Finset.mem_image.mp hd
    refine ⟨a.2+c.2-b.2-d.2,?_⟩
    have he : a+c-b-d = (t,a.2+c.2-b.2-d.2) := Prod.ext h rfl
    rw [← he]
    exact quad_mem_diffs2 Γ haa hbb hcc hdd
  let L (t : G) := if ht : t∈W then (hV t ht).choose else 0
  have hL (t : G) (ht : t∈W) : (t,L t)∈diffs 2 Γ := by
    simpa [L,ht] using (hV t ht).choose_spec
  have h24 : diffs 2 Γ ⊆ diffs 4 Γ := by
    obtain ⟨a,ha⟩ := hΓ
    have h0 : (0:G×G)∈diffs 2 Γ := sub_self a ▸ pair_sub_mem_diffs2 Γ ha ha
    intro x hx
    simpa only [add_zero] using add_mem_diffs_double 2 Γ hx h0
  refine ⟨L,hL,?_,?_⟩
  · intro x hx y hy hxy
    have h1 := add_mem_diffs_double 2 Γ (hL x hx) (hL y hy)
    have h2 := h24 (hL (x+y) hxy)
    exact congrArg Prod.snd (hgraph h2 h1 rfl)
  · intro a ha b hb hab
    have h1 := h24 (pair_sub_mem_diffs2 Γ ha hb)
    have h2 := h24 (hL (a.1-b.1) hab)
    exact congrArg Prod.snd (hgraph h2 h1 rfl)

theorem ambient_center_overlap (H X Y : Finset G) (hH : H.Nonempty) (hX : X.Nonempty)
    (hXY : ∀ x∈X, ∀ y∈X, x-y∈Y) :
    ∃ a∈H, H.card*X.card ≤ Fintype.card G*(Y.filter (fun y => a+y∈H)).card := by
  classical
  let C (t : G) := X.filter (fun x => t+x∈H)
  have hsum : (∑ t : G,(C t).card)=H.card*X.card := by
    simp only [C,Finset.card_filter]
    rw [Finset.sum_comm]
    have hh (x : G) :
        (∑ t : G, if t+x∈H then 1 else 0) = H.card := by
      have he := Equiv.sum_comp (Equiv.addRight x) (fun t : G => if t∈H then (1:ℕ) else 0)
      exact he.trans (by simp)
    simp only [hh,Finset.sum_const,smul_eq_mul,mul_comm]
  obtain ⟨t,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G) (fun t => (C t).card)
    ⟨0,Finset.mem_univ _⟩
  have hbest : H.card*X.card ≤ Fintype.card G*(C t).card := by
    rw [← hsum]
    calc
      _ ≤ ∑ _j : G, (C t).card := Finset.sum_le_sum hmax
      _ = _ := by simp
  have hCt : (C t).Nonempty := by
    have hh := Nat.mul_pos (Finset.card_pos.mpr hH) (Finset.card_pos.mpr hX)
    apply Finset.card_pos.mp
    by_contra h
    have hz : (C t).card=0 := by omega
    rw [hz,Nat.mul_zero] at hbest
    omega
  obtain ⟨v,hv⟩ := hCt
  have hv' := Finset.mem_filter.mp hv
  refine ⟨t+v,hv'.2,hbest.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply Finset.card_le_card_of_injOn (fun x => x-v)
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hXY x hx'.1 v hv'.1,?_⟩
    rw [show t+v+(x-v)=t+x by abel]
    exact hx'.2
  · intro x _ y _ h
    exact sub_left_injective h

end


end Event142PrimeFreiman

/- Local proof component: BohrGraphRows. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AlmostPeriodicBohr (logDensity)
open Event142ThinSampling (global_fourfold_circle_bohr_native)

noncomputable def rowWindow {p : ℕ} [NeZero p] (F : Finset (ZMod p)) (r : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => ∀ s∈F, ‖ZMod.toAddCircle (s*x)‖ ≤ r)

lemma mem_rowWindow {p : ℕ} [NeZero p] (F : Finset (ZMod p)) (r : ℝ) (x : ZMod p) :
    x∈rowWindow F r ↔ ∀ s∈F, ‖ZMod.toAddCircle (s*x)‖ ≤ r := by
  simp [rowWindow]

lemma rowWindow_mono {p : ℕ} [NeZero p] (F : Finset (ZMod p)) {r s : ℝ} (h : r ≤ s) :
    rowWindow F r⊆rowWindow F s := by
  intro x hx
  exact (mem_rowWindow F s x).mpr (fun f hf => ((mem_rowWindow F r x).mp hx f hf).trans h)

lemma rowWindow_zero {p : ℕ} [NeZero p] (F : Finset (ZMod p)) {r : ℝ} (h : 0 ≤ r) :
    0∈rowWindow F r := by
  apply (mem_rowWindow F r 0).mpr
  intro f _
  simpa only [mul_zero,map_zero,norm_zero] using h

lemma rowWindow_sub {p : ℕ} [NeZero p] (F : Finset (ZMod p)) {r s : ℝ} {x y : ZMod p}
    (hx : x∈rowWindow F r) (hy : y∈rowWindow F s) : x-y∈rowWindow F (r+s) := by
  apply (mem_rowWindow F (r+s) _).mpr
  intro f hf
  rw [mul_sub,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add ((mem_rowWindow F r x).mp hx f hf) ((mem_rowWindow F s y).mp hy f hf))

/-- A.2, given a refined derivative graph: assemble native fourfold Bohr
containment and a polynomial-density ambient overlap. No relative Plünnecke
input for the anchoring step. Score can be the actual derivative modulus. -/
theorem actual_graph_to_local_row_mass {p : ℕ} [NeZero p]
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (Γ : Finset (ZMod p×ZMod p)) (hΓ : Γ.Nonempty)
    (hgraph : Set.InjOn Prod.fst (↑(diffs 4 Γ) : Set (ZMod p×ZMod p)))
    (score : ZMod p→ZMod p→ℝ) (hn : ∀ a ν, 0 ≤ score a ν)
    (b : ℝ) (hb : 0 ≤ b) (hBias : ∀ q∈Γ, b ≤ score q.1 q.2) :
    let H := Γ.image Prod.fst
    let r := Real.exp (-(64*logDensity H))/(4*Real.pi)
    ∃ (F : Finset (ZMod p)) (L : ZMod p→ZMod p) (a₀ ν : ZMod p),
      (F.card:ℝ) ≤ (2:ℝ)^37*(logDensity H)^5 ∧ (a₀,ν)∈Γ ∧
      (∀ x∈rowWindow F r, ∀ y∈rowWindow F r, x+y∈rowWindow F r → L (x+y)=L x+L y) ∧
      b*((H.card:ℝ)*((rowWindow F (r/8)).card:ℝ)/(p:ℝ)) ≤
        ∑ h∈rowWindow F (r/4), score (a₀+h) (ν+L h) := by
  classical
  let H := Γ.image Prod.fst
  let r := Real.exp (-(64*logDensity H))/(4*Real.pi)
  have hr : 0 < r := div_pos (Real.exp_pos _) (mul_pos (by norm_num) Real.pi_pos)
  obtain ⟨F,hF,hW⟩ := global_fourfold_circle_bohr_native χ hχ H (hΓ.image _)
  let W := rowWindow F r
  let X := rowWindow F (r/8)
  let Y := rowWindow F (r/4)
  have hYX : ∀ x∈X, ∀ y∈X, x-y∈Y := by
    intro x hx y hy
    have h := rowWindow_sub F hx hy
    rw [show r/8+r/8=r/4 by ring] at h
    exact h
  obtain ⟨L,_,hadd,hanchor⟩ := graph_lift_from_horizontal_differences Γ hΓ hgraph W
    (fun t ht => hW t ((mem_rowWindow F r t).mp ht))
  obtain ⟨a₀,ha₀,hsize⟩ := ambient_center_overlap H X Y (hΓ.image _)
    ⟨0,rowWindow_zero F (by linarith only [hr])⟩ hYX
  obtain ⟨q,hq,hq0⟩ := Finset.mem_image.mp ha₀
  refine ⟨F,L,a₀,q.2,hF,?_,hadd,?_⟩
  · exact (Prod.ext hq0 rfl : q=(a₀,q.2)) ▸ hq
  · let Good := Y.filter (fun h => a₀+h∈H)
    have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
    have hgood : (H.card:ℝ)*(X.card:ℝ)/(p:ℝ) ≤ (Good.card:ℝ) := by
      apply (div_le_iff₀ hp).2
      rw [mul_comm (Good.card:ℝ)]
      rw [ZMod.card] at hsize
      exact_mod_cast hsize
    have hh (h : ZMod p) (hh : h∈Good) : b ≤ score (a₀+h) (q.2+L h) := by
      obtain ⟨hhY,hhH⟩ := Finset.mem_filter.mp hh
      obtain ⟨u,hu,hu0⟩ := Finset.mem_image.mp hhH
      have ht : u.1-q.1=h := by rw [hu0,hq0]; abel
      have hw := rowWindow_mono F (by linarith only [hr] : r/4 ≤ r) hhY
      have hf := hanchor u hu q hq (ht.symm ▸ hw)
      rw [ht] at hf
      rw [← hu0,hf,show q.2+(u.2-q.2)=u.2 by abel]
      exact hBias u hu
    calc
      _ ≤ b*(Good.card:ℝ) := mul_le_mul_of_nonneg_left hgood hb
      _ = ∑ _h∈Good, b := by simp [mul_comm]
      _ ≤ ∑ h∈Good, score (a₀+h) (q.2+L h) := Finset.sum_le_sum hh
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ => hn _ _)


end Event142PrimeFreiman

/- Local proof component: CubeMoment. -/

open scoped BigOperators ComplexConjugate

namespace Event142PrimeFreiman
open Event142AnchoredTransport (cycleChar norm_character cycleChar_primitive conj_char_eq)

def finiteSignalDFT {p : ℕ} [NeZero p] (E : ZMod p→ℂ) (g : ZMod p→ℂ) (k : ZMod p) : ℂ :=
  ∑ x : ZMod p, g x*E (k*x)

theorem finiteSignal_parseval {p : ℕ} [NeZero p] (E : ZMod p→ℂ)
    (ha : ∀ x y, E (x+y)=E x*E y) (h0 : E 0=1)
    (hc : ∀ x, conj (E x)=E (-x)) (hp : ∀ k, E k=1→k=0) (g : ZMod p→ℂ) :
    (∑ k : ZMod p, ‖finiteSignalDFT E g k‖^2) = (p:ℝ)*∑ x : ZMod p, ‖g x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  simp only [Complex.ofReal_sum,finiteSignalDFT]
  simp_rw [square_sum_as_box,map_mul,hc]
  have he (k x y : ZMod p) :
      g x*E (k*x)*(conj (g y)*E (-(k*y))) =
        (g x*conj (g y))*E (k*(x-y)) := by
    rw [mul_sub,sub_eq_add_neg,ha]
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ k : ZMod p, (g x*conj (g y))*E (k*(x-y)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := by
      have hs (x y : ZMod p) :
          (∑ k : ZMod p,(g x*conj (g y))*E (k*(x-y))) =
            if x=y then (g x*conj (g x))*(p:ℂ) else 0 := by
        rw [← Finset.mul_sum,char_orthog_short E h0 ha hp]
        by_cases h : x=y
        · simp [h]
        · simp [h,show x-y≠0 from fun h' => h (sub_eq_zero.mp h')]
      have hdiag (x : ZMod p) :
          (∑ y : ZMod p, if x=y then (g x*conj (g x))*(p:ℂ) else 0) =
            (g x*conj (g x))*(p:ℂ) := by simp
      simp_rw [hs,hdiag,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ring

def realAuto {p : ℕ} [NeZero p] (g : ZMod p→ℝ) (i : ZMod p) : ℝ :=
  ∑ x : ZMod p, g x*g (x+i)

theorem finiteSignal_sq_real {p : ℕ} [NeZero p] (E : ZMod p→ℂ)
    (ha : ∀ x y, E (x+y)=E x*E y) (hc : ∀ x, conj (E x)=E (-x))
    (g : ZMod p→ℝ) (k : ZMod p) :
    ((‖finiteSignalDFT E (fun x => (g x:ℂ)) (-k)‖^2 : ℝ):ℂ) =
      finiteSignalDFT E (fun i => (realAuto g i:ℂ)) k := by
  rw [finiteSignalDFT,square_sum_as_box]
  have hs (x : ZMod p) :
      (∑ y : ZMod p, (g x:ℂ)*E (-k*x)*conj ((g y:ℂ)*E (-k*y))) =
      ∑ i : ZMod p, (g x:ℂ)*E (-k*x)*conj ((g (x+i):ℂ)*E (-k*(x+i))) :=
    (Equiv.sum_comp (Equiv.addLeft x) _).symm
  simp_rw [hs,map_mul,Complex.conj_ofReal,hc]
  have he (x i : ZMod p) :
      (g x:ℂ)*E (-k*x)*((g (x+i):ℂ)*E (-(-k*(x+i)))) =
        (g x:ℂ)*(g (x+i):ℂ)*E (k*i) := by
    rw [← show -k*x + -(-k*(x+i)) = k*i by ring,ha]
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [finiteSignalDFT,realAuto,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]

theorem realAuto_square_sum {p : ℕ} [NeZero p] (g : ZMod p→ℝ) :
    (∑ i : ZMod p, (realAuto g i)^2) =
      ∑ x : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p,
        g x*g (x+i)*g (x+j)*g (x+i+j) := by
  simp only [realAuto,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  have hs := (Equiv.sum_comp (Equiv.addLeft x)
    (fun y : ZMod p => (g y*g (y+i))*(g x*g (x+i)))).symm
  refine hs.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  change g (x+j)*g ((x+j)+i)*(g x*g (x+i)) = _
  rw [show x+j+i=x+i+j by abel]
  ring

theorem finiteSignal_fourth_real {p : ℕ} [NeZero p] (E : ZMod p→ℂ)
    (ha : ∀ x y, E (x+y)=E x*E y) (h0 : E 0=1)
    (hc : ∀ x, conj (E x)=E (-x)) (hp : ∀ k, E k=1→k=0) (g : ZMod p→ℝ) :
    (∑ k : ZMod p, ‖finiteSignalDFT E (fun x => (g x:ℂ)) (-k)‖^4) =
      (p:ℝ)*∑ x : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p,
        g x*g (x+i)*g (x+j)*g (x+i+j) := by
  have he (k : ZMod p) : ‖finiteSignalDFT E (fun x => (g x:ℂ)) (-k)‖^4 =
      ‖finiteSignalDFT E (fun i => (realAuto g i:ℂ)) k‖^2 := by
    rw [← finiteSignal_sq_real E ha hc g k,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),← pow_mul]
  simp_rw [he]
  rw [finiteSignal_parseval E ha h0 hc hp]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [realAuto_square_sum]

/-- Exact raw cube normalization (no Gowers API or formal inverse theorem). -/
theorem cubic_through_derivatives {p : ℕ} [NeZero p] (E : ZMod p→ℂ)
    (ha : ∀ x y, E (x+y)=E x*E y) (h0 : E 0=1)
    (hc : ∀ x, conj (E x)=E (-x)) (hp : ∀ k, E k=1→k=0) (f : ZMod p→ℝ) :
    (∑ h : ZMod p, ∑ k : ZMod p, ‖∑ x : ZMod p, (f x:ℂ)*(f (x+h):ℂ)*E (-(k*x))‖^4) =
      (p:ℝ)*∑ x : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p, ∑ h : ZMod p,
        f x*f (x+i)*f (x+j)*f (x+i+j)*f (x+h)*f (x+i+h)*f (x+j+h)*f (x+i+j+h) := by
  have hF (h : ZMod p) :
      (∑ k : ZMod p, ‖∑ x : ZMod p, (f x:ℂ)*(f (x+h):ℂ)*E (-(k*x))‖^4) =
          (p:ℝ)*∑ x : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p,
            (f x*f (x+h))*(f (x+i)*f (x+i+h))*(f (x+j)*f (x+j+h))*(f (x+i+j)*f (x+i+j+h)) := by
    simpa only [finiteSignalDFT,Complex.ofReal_mul,neg_mul] using
      finiteSignal_fourth_real E ha h0 hc hp (fun x => f x*f (x+h))
  simp_rw [hF,← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  ring

noncomputable def rawCube {p : ℕ} [NeZero p] (f : ZMod p→ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p, ∑ h : ZMod p,
    f x*f (x+i)*f (x+j)*f (x+i+j)*f (x+h)*f (x+i+h)*f (x+j+h)*f (x+i+j+h)

def derivativeRow {p : ℕ} [NeZero p] (E : ZMod p→ℂ) (f : ZMod p→ℝ) (h k : ZMod p) : ℂ :=
  ∑ x : ZMod p,(f x:ℂ)*(f (x+h):ℂ)*E (-(k*x))

/-- Direct raw registry cube premise to a genuine derivative graph:
every retained edge biases the actual derivative and energy is polynomial. -/
theorem actual_cube_selects_graph {p : ℕ} [NeZero p]
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (f : ZMod p→ℝ) (hf : ∀ x, |f x| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hcube : (p:ℝ)^4*δ^8 ≤ rawCube f) :
    ∃ Γ : Finset (ZMod p×ZMod p), Γ.Nonempty ∧ Set.InjOn Prod.fst (↑Γ : Set (ZMod p×ZMod p)) ∧
      (∀ q∈Γ, δ^4*(p:ℝ)/2 ≤ ‖derivativeRow (cycleChar χ) f q.1 q.2‖) ∧
      δ^32*(p:ℝ)^3/16 ≤ ((additiveQuadruples Γ).card:ℝ) := by
  classical
  let E : AddChar (ZMod p) ℂ := cycleChar χ
  have hNorm (t : ZMod p) : ‖E t‖=1 := norm_character χ hχ (ZMod.toAddCircle t)
  have hPrim (t : ZMod p) (h : E t=1) : t=0 := cycleChar_primitive χ hχ h
  have hConj := conj_char_eq E hNorm
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hfN (x : ZMod p) : ‖(f x:ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf x
  have hparse (h : ZMod p) : (∑ k : ZMod p, ‖derivativeRow E f h k‖^2) ≤ (p:ℝ)^2 := by
    have he (k : ZMod p) : derivativeRow E f h k =
        finiteSignalDFT E (fun x => (f x:ℂ)*(f (x+h):ℂ)) (-k) := by
      simp only [derivativeRow,finiteSignalDFT,neg_mul]
    simp_rw [he]
    let U (k : ZMod p) := ‖finiteSignalDFT E (fun x => (f x:ℂ)*(f (x+h):ℂ)) k‖^2
    have hsum : (∑ k : ZMod p, U (-k)) = ∑ k : ZMod p, U k :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) U
    change (∑ k : ZMod p, U (-k)) ≤ _
    rw [hsum]
    unfold U
    rw [finiteSignal_parseval E E.map_add_eq_mul E.map_zero_eq_one hConj hPrim]
    rw [pow_two]
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc
      _ ≤ ∑ _x : ZMod p,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _)
          ((norm_mul (_:ℂ) (_:ℂ)).le.trans (mul_le_one₀ (hfN x) (norm_nonneg _) (hfN (x+h)))) 2
      _ = _ := by simp [ZMod.card]
  have hm : δ^8*(p:ℝ)^5 ≤ ∑ h : ZMod p, ∑ k : ZMod p, ‖derivativeRow E f h k‖^4 := by
    unfold derivativeRow
    rw [cubic_through_derivatives E E.map_add_eq_mul E.map_zero_eq_one hConj hPrim]
    change δ^8*(p:ℝ)^5 ≤ (p:ℝ)*rawCube f
    have hb := mul_le_mul_of_nonneg_left hcube hp.le
    nlinarith only [hb]
  obtain ⟨H,ξ,hBias,hEnergy⟩ := selected_graph_from_moments E E.map_zero_eq_one E.map_add_eq_mul
    hConj hNorm hPrim (fun x => (f x:ℂ)) (fun x => (f x:ℂ)) hfN hfN δ hδ.le
    (derivativeRow E f) (fun _ _ => rfl) hparse hm
  let Γ := H.image (fun h => (h,ξ h))
  have hΓ : Γ.Nonempty := by
    by_contra h
    have hz : Γ=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change δ^32*(p:ℝ)^3/16 ≤ ((additiveQuadruples Γ).card:ℝ) at hEnergy
    rw [hz] at hEnergy
    have he : additiveQuadruples (∅ : Finset (ZMod p×ZMod p)) = ∅ := by simp [additiveQuadruples]
    rw [he,Finset.card_empty,Nat.cast_zero] at hEnergy
    exact (not_le_of_gt (div_pos (mul_pos (pow_pos hδ _) (pow_pos hp _)) (by norm_num))) hEnergy
  refine ⟨Γ,hΓ,?_,?_,hEnergy⟩
  · intro a ha b hb hab
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (fun h => (h,ξ h)) hab
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact hBias x hx


end Event142PrimeFreiman

/- Local proof component: PopularSkewRows. -/

open scoped BigOperators ComplexConjugate

namespace Event142PrimeFreiman

/-- The second Cauchy–Schwarz step of the local symmetry argument,
including the hot-row selection and its explicit squared loss. -/
theorem popular_difference_rows {G : Type*} [Sub G]
    (B : Finset G) (hB : B.Nonempty) (a : G→ℂ) (ha : ∀ x∈B, ‖a x‖ ≤ 1)
    (Φ : G→G→ℂ) (hΦ : ∀ x∈B, ∀ y∈B, ∀ z∈B, Φ x y*conj (Φ x z)=Φ x (y-z))
    (hu : ∀ x∈B, ∀ y∈B, ∀ z∈B, ‖Φ x (y-z)‖ ≤ 1)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hq : θ*(B.card:ℝ)^2 ≤ ‖∑ x∈B, ∑ y∈B, a x*conj (a y)*Φ x y‖) :
    ∃ z∈B, ∃ A⊆B, (θ^2/2)*(B.card:ℝ) ≤ (A.card:ℝ) ∧
      ∀ y∈A, (θ^2/2)*(B.card:ℝ) ≤ ‖∑ x∈B,Φ x (y-z)‖ := by
  classical
  let N := (B.card:ℝ)
  have hN : 0 < N := by change 0 < (B.card:ℝ); exact_mod_cast Finset.card_pos.mpr hB
  let R (x : G) := ∑ y∈B, conj (a y)*Φ x y
  let S (w : G) := ∑ x∈B,Φ x w
  have hR : (∑ x∈B, ∑ y∈B,a x*conj (a y)*Φ x y)=∑ x∈B,a x*R x := by
    simp only [R,Finset.mul_sum,mul_assoc]
  have hcs := weighted_rows_sq B a R ha
  rw [hR] at hq
  have hpow := (pow_le_pow_left₀ (mul_nonneg hθ (sq_nonneg N)) hq 2).trans hcs
  have hexpand : ((∑ x∈B,‖R x‖^2 : ℝ):ℂ) =
      ∑ y∈B, ∑ z∈B, conj (a y)*a z*S (y-z) := by
    rw [Complex.ofReal_sum]
    simp_rw [R,square_sum_as_box]
    have hterm (x y z : G) (hx : x∈B) (hy : y∈B) (hz : z∈B) :
        conj (a y)*Φ x y*conj (conj (a z)*Φ x z) =
          conj (a y)*a z*Φ x (y-z) := by
      rw [map_mul, Complex.conj_conj,← hΦ x hx y hy z hz]
      ring
    have h1 : (∑ x∈B, ∑ y∈B, ∑ z∈B,conj (a y)*Φ x y*conj (conj (a z)*Φ x z)) =
        ∑ x∈B, ∑ y∈B, ∑ z∈B,conj (a y)*a z*Φ x (y-z) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
        Finset.sum_congr rfl fun z hz => hterm x y z hx hy hz
    rw [h1,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    simp only [S,Finset.mul_sum]
  have hr : (∑ x∈B,‖R x‖^2) ≤ ∑ y∈B,∑ z∈B,‖S (y-z)‖ := by
    have h0 := congrArg (norm : ℂ→ℝ) hexpand
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h0
    rw [h0]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro y hy
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro z hz
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (ha y hy) (norm_nonneg _) (ha z hz))
  have hT : θ^2*N^3 ≤ ∑ z∈B,∑ y∈B,‖S (y-z)‖ := by
    have h := hpow.trans (mul_le_mul_of_nonneg_left hr hN.le)
    rw [Finset.sum_comm] at h
    apply le_of_mul_le_mul_left _ hN
    change (θ*N^2)^2 ≤ N*(∑ z∈B,∑ y∈B,‖S (y-z)‖) at h
    linarith only [h]
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image B (fun z => ∑ y∈B,‖S (y-z)‖) hB
  have hbest : θ^2*N^2 ≤ ∑ y∈B,‖S (y-z)‖ := by
    have h := hT.trans (Finset.sum_le_sum hmax)
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    apply le_of_mul_le_mul_left _ hN
    change θ^2*N^3 ≤ N*(∑ y∈B,‖S (y-z)‖) at h
    linarith only [h]
  let γ := θ^2/2
  let A := B.filter (fun y => γ*N ≤ ‖S (y-z)‖)
  have hrow (y : G) (hy : y∈B) : ‖S (y-z)‖ ≤ N := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _x∈B,(1:ℝ) := Finset.sum_le_sum (fun x hx => hu x hx y hy z hz)
      _ = _ := by simp [N]
  have htot : (∑ y∈B,‖S (y-z)‖) ≤ (A.card:ℝ)*N+γ*N^2 := by
    calc
      _ ≤ ∑ y∈B, ((if y∈A then N else 0)+γ*N) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases h : y∈A
        · simpa [h] using (hrow y hy).trans
            (le_add_of_nonneg_right (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hN.le))
        · simp only [h,ite_false,zero_add]
          exact le_of_not_ge (fun hh => h (Finset.mem_filter.mpr ⟨hy,hh⟩))
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
        simp only [Finset.sum_const,nsmul_eq_mul]
        change (A.card:ℝ)*N+N*(γ*N) = _
        ring
  refine ⟨z,hz,A,Finset.filter_subset _ _,?_,fun y hy => (Finset.mem_filter.mp hy).2⟩
  change γ*N ≤ (A.card:ℝ)
  apply le_of_mul_le_mul_right _ hN
  have h := hbest.trans htot
  dsimp [γ] at h ⊢
  linarith only [h]


end Event142PrimeFreiman

/- Local proof component: GraphBSGFrontier. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AnchoredTransport (cycleChar)

/-- The only remaining small-growth input in the A.2 chain:
a polynomial-energy BSG–Plünnecke corollary, independent of f. -/
def PrimeGraphBSGGrowth : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧
    ∀ (p : ℕ) [Fact p.Prime] (Γ : Finset (ZMod p×ZMod p)),
      Set.InjOn Prod.fst (↑Γ : Set (ZMod p×ZMod p)) →
      ∀ K : ℝ, 2 ≤ K → (p:ℝ)^3 ≤ K*((additiveQuadruples Γ).card:ℝ) →
        ∃ Γ₁⊆Γ, (p:ℝ) ≤ K^q*(Γ₁.card:ℝ) ∧ ((extended Γ₁).card:ℝ) ≤ K^q*(p:ℝ)

theorem actual_cube_to_refined_graph (hBSG : PrimeGraphBSGGrowth) :
    ∃ q : ℕ, 1 ≤ q ∧
      ∀ (p : ℕ) [Fact p.Prime] (χ : AddChar (AddCircle (1:ℝ)) ℂ),
        (∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ))) →
        ∀ (f : ZMod p→ℝ), (∀ x, |f x| ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (p:ℝ)^4*δ^8 ≤ rawCube f →
            ∃ Γ : Finset (ZMod p×ZMod p), Γ.Nonempty ∧
              Set.InjOn Prod.fst (↑Γ : Set (ZMod p×ZMod p)) ∧
              Set.InjOn Prod.fst (↑(diffs 4 Γ) : Set (ZMod p×ZMod p)) ∧
              (p:ℝ) ≤ 16*(16/δ^32)^(3*q)*(Γ.card:ℝ) ∧
              ∀ a∈Γ, δ^4*(p:ℝ)/2 ≤ ‖derivativeRow (cycleChar χ) f a.1 a.2‖ := by
  obtain ⟨q,hq,hBSG⟩ := hBSG
  refine ⟨q,hq,?_⟩
  intro p hp χ hχ f hf δ hδ hδ1 hcube
  let K : ℝ := 16/δ^32
  have hδ32 : 0 < δ^32 := pow_pos hδ _
  have hK : 2 ≤ K := (le_div_iff₀ hδ32).2 (by
    have h1 : δ^32 ≤ 1 := pow_le_one₀ hδ.le hδ1
    linarith only [h1])
  have hK0 : 0 < K := by linarith only [hK]
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨Γ,_,hInj,hBias,hEnergy⟩ := actual_cube_selects_graph χ hχ f hf δ hδ hcube
  have hEnergy' : (p:ℝ)^3 ≤ K*((additiveQuadruples Γ).card:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hEnergy hK0.le
    calc
      _ = K*(δ^32*(p:ℝ)^3/16) := by dsimp [K]; field_simp [hδ.ne']
      _ ≤ _ := hh
  obtain ⟨Γ₁,hΓ₁,hSize,hGrowth⟩ := hBSG p Γ hInj K hK hEnergy'
  have hne₁ : Γ₁.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,mul_zero] at hSize
    exact (not_le_of_gt hp0) hSize
  obtain ⟨Γ₂,hΓ₂,hRefine,hProj⟩ := prime_freiman_refinement Γ₁ hne₁ (hInj.mono hΓ₁)
  have hRf : (Γ₁.card:ℝ)^2 ≤ 16*((extended Γ₁).card:ℝ)*(Γ₂.card:ℝ) := by exact_mod_cast hRefine
  have hΓ₂card : (p:ℝ) ≤ 16*K^(3*q)*(Γ₂.card:ℝ) := by
    have hpos : 0 ≤ (Γ₂.card:ℝ) := Nat.cast_nonneg _
    have hsq := pow_le_pow_left₀ hp0.le hSize 2
    have hG := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrowth (by norm_num : (0:ℝ) ≤ 16)) hpos
    apply le_of_mul_le_mul_right _ hp0
    calc
      (p:ℝ)*(p:ℝ) = (p:ℝ)^2 := by ring
      _ ≤ (K^q*(Γ₁.card:ℝ))^2 := hsq
      _ = (K^q)^2*(Γ₁.card:ℝ)^2 := mul_pow _ _ _
      _ ≤ (K^q)^2*(16*((extended Γ₁).card:ℝ)*(Γ₂.card:ℝ)) :=
        mul_le_mul_of_nonneg_left hRf (sq_nonneg _)
      _ ≤ (K^q)^2*(16*(K^q*(p:ℝ))*(Γ₂.card:ℝ)) :=
        mul_le_mul_of_nonneg_left hG (sq_nonneg _)
      _ = 16*K^(3*q)*(Γ₂.card:ℝ)*(p:ℝ) := by
        rw [show 3*q=q*2+q by omega,pow_add,pow_mul]
        ring
  have hne₂ : Γ₂.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,mul_zero] at hΓ₂card
    exact (not_le_of_gt hp0) hΓ₂card
  exact ⟨Γ₂,hne₂,hInj.mono (hΓ₂.trans hΓ₁),hProj,hΓ₂card,fun a ha => hBias a (hΓ₁ (hΓ₂ ha))⟩

/-- A.2 complete from the sole BSG/growth input, with exact chart rank,
radius, anchor and an absolute lower bound in terms of an inner window. -/
theorem linearized_actual_rows_from_growth (hBSG : PrimeGraphBSGGrowth) :
    ∃ q : ℕ, 1 ≤ q ∧
      ∀ (p : ℕ) [Fact p.Prime] (χ : AddChar (AddCircle (1:ℝ)) ℂ),
        (∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ))) →
        ∀ (f : ZMod p→ℝ), (∀ x, |f x| ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (p:ℝ)^4*δ^8 ≤ rawCube f →
            let Q : ℝ := 16*(16/δ^32)^(3*q)
            ∃ (F : Finset (ZMod p)) (r : ℝ) (L : ZMod p→ZMod p) (a₀ ν : ZMod p),
              (F.card:ℝ) ≤ (2:ℝ)^37*(1+Real.log Q)^5 ∧
              Real.exp (-(64*(1+Real.log Q)))/(4*Real.pi) ≤ r ∧
              (∀ x∈rowWindow F r, ∀ y∈rowWindow F r, x+y∈rowWindow F r → L (x+y)=L x+L y) ∧
              δ^4/(2*Q)*(p:ℝ)*((rowWindow F (r/8)).card:ℝ) ≤
                ∑ h∈rowWindow F (r/4), ‖derivativeRow (cycleChar χ) f (a₀+h) (ν+L h)‖ := by
  classical
  obtain ⟨q,hq,h⟩ := actual_cube_to_refined_graph hBSG
  refine ⟨q,hq,?_⟩
  intro p hp χ hχ f hf δ hδ hδ1 hcube Q
  obtain ⟨Γ,hΓ,hg,hg4,hcard,hscore⟩ := h p χ hχ f hf δ hδ hδ1 hcube
  let H := Γ.image Prod.fst
  let P := Event142AlmostPeriodicBohr.logDensity H
  let r := Real.exp (-(64*P))/(4*Real.pi)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hHpos : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hΓ.image Prod.fst)
  have hHQ : (p:ℝ) ≤ Q*(H.card:ℝ) := by
    have he : H.card=Γ.card := Finset.card_image_of_injOn hg
    rwa [he]
  have hQ : 0 < Q := by
    by_contra h
    exact (not_le_of_gt (hp0.trans_le hHQ)) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hHpos.le)
  have hPH : P ≤ 1+Real.log Q := by
    have h1 : (p:ℝ)/(H.card:ℝ) ≤ Q := (div_le_iff₀ hHpos).2 hHQ
    have hh := Real.log_le_log (div_pos hp0 hHpos) h1
    dsimp [P,Event142AlmostPeriodicBohr.logDensity]
    linarith only [hh]
  have hP0 : 0 ≤ P := by
    have hcard : H.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ H
    have h1 : 1 ≤ (p:ℝ)/(H.card:ℝ) := (le_div_iff₀ hHpos).2
      (by simpa only [one_mul] using (show (H.card:ℝ) ≤ p by exact_mod_cast hcard))
    have h2 := Real.log_nonneg h1
    dsimp [P,Event142AlmostPeriodicBohr.logDensity]
    linarith only [h2]
  obtain ⟨F,L,a₀,ν,hF,_,hadd,hrows⟩ :=
    actual_graph_to_local_row_mass χ hχ Γ hΓ hg4
      (fun a k => ‖derivativeRow (cycleChar χ) f a k‖) (fun _ _ => norm_nonneg _)
      (δ^4*(p:ℝ)/2) (div_nonneg (mul_nonneg (pow_nonneg hδ.le _) hp0.le) (by norm_num)) hscore
  refine ⟨F,r,L,a₀,ν,?_,?_,hadd,?_⟩
  · exact hF.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPH 5) (by norm_num))
  · apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) Real.pi_pos.le)
    apply Real.exp_le_exp.mpr
    linarith only [hPH]
  · let M := ((rowWindow F (r/8)).card:ℝ)
    have hM : 0 ≤ M := Nat.cast_nonneg _
    have hRatio : (p:ℝ)/Q ≤ (H.card:ℝ) := (div_le_iff₀ hQ).2 (by
      simpa only [mul_comm (H.card:ℝ)] using hHQ)
    have hl := mul_le_mul_of_nonneg_right hRatio hM
    have hδ4 : 0 ≤ δ^4/2 := div_nonneg (pow_nonneg hδ.le _) (by norm_num)
    change δ^4/(2*Q)*(p:ℝ)*M ≤ _
    refine le_trans ?_ hrows
    calc
      δ^4/(2*Q)*(p:ℝ)*M = (δ^4/2)*((p:ℝ)/Q*M) := by ring
      _ ≤ (δ^4/2)*((H.card:ℝ)*M) := mul_le_mul_of_nonneg_left hl hδ4
      _ = δ^4*(p:ℝ)/2*((H.card:ℝ)*M/(p:ℝ)) := by field_simp [hp0.ne']


end Event142PrimeFreiman

/- Local proof component: ClosedStrip. -/

open scoped BigOperators

namespace Event142PrimeFreiman

lemma card_nat_window (T : Finset ℕ) (A B : ℝ) (hAB : A ≤ B)
    (ht : ∀ x ∈ T, A ≤ (x:ℝ) ∧ (x:ℝ) ≤ B) : (T.card:ℝ) ≤ B-A+1 := by
  classical
  by_cases h : T.Nonempty
  · let lo := T.min' h
    let hi := T.max' h
    have hlo : lo ∈ T := Finset.min'_mem _ _
    have hhi : hi ∈ T := Finset.max'_mem _ _
    have hle : lo ≤ hi := Finset.min'_le _ _ hhi
    have hsub : T ⊆ Finset.Icc lo hi := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcr : (T.card:ℝ) ≤ ((hi + 1 - lo : ℕ):ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (show lo ≤ hi+1 by omega), Nat.cast_add, Nat.cast_one] at hcr
    linarith only [hcr, (ht lo hlo).1, (ht hi hhi).2]
  · have hz := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hz]
    linarith

lemma card_val_window {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s ≠ 0)
    (A B : ℝ) (hAB : A ≤ B) :
    ((Finset.univ.filter (fun x : ZMod p => A ≤ (s*x).val ∧ ((s*x).val:ℝ) ≤ B)).card:ℝ)
      ≤ B-A+1 := by
  classical
  let U := Finset.univ.filter (fun x : ZMod p => A ≤ (s*x).val ∧ ((s*x).val:ℝ) ≤ B)
  let T := U.image (fun x => (s*x).val)
  have hsval : 0 < s.val := Nat.pos_of_ne_zero (fun hz => hs ((ZMod.val_eq_zero s).mp hz))
  have hcop : s.val.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hsval (ZMod.val_lt s))).symm
  have hinv : s*s⁻¹ = 1 := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.coe_mul_inv_eq_one s.val hcop)
  have hunit : IsUnit s := isUnit_iff_exists_inv.mpr ⟨s⁻¹,hinv⟩
  have hinj : Function.Injective (fun x : ZMod p => (s*x).val) :=
    fun _ _ h => hunit.mul_left_cancel (ZMod.val_injective p h)
  have hc : T.card = U.card := Finset.card_image_of_injective _ hinj
  rw [show (Finset.univ.filter (fun x : ZMod p => A ≤ (s*x).val ∧ ((s*x).val:ℝ) ≤ B)).card =
    T.card by exact hc.symm]
  apply card_nat_window T A B hAB
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hy).2

lemma circle_norm_min {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ‖ZMod.toAddCircle x‖ = min ((x.val:ℝ)/p) (1-(x.val:ℝ)/p) := by
  rw [ZMod.toAddCircle_apply]
  let a := (x.val:ℝ)/p
  change ‖(a : AddCircle (1:ℝ))‖ = min a (1-a)
  have hpR : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hpR.le
  have ha1 : a < 1 := (div_lt_one hpR).2 (by exact_mod_cast ZMod.val_lt x)
  by_cases hh : a ≤ 1/2
  · have hv : |a| ≤ (|1|:ℝ)/2 := by simpa [abs_of_nonneg ha0] using hh
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hv, abs_of_nonneg ha0, min_eq_left (by linarith)]
  · have he : (a : AddCircle (1:ℝ)) = ((a-1 : ℝ) : AddCircle (1:ℝ)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hv : |a-1| ≤ (|1|:ℝ)/2 := by
      rw [abs_of_nonpos (by linarith only [ha1])]
      norm_num
      linarith only [not_le.mp hh]
    rw [he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hv, abs_of_nonpos (by linarith only [ha1]),
      min_eq_right (by linarith only [not_le.mp hh])]
    ring

lemma card_boundary_closed {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s≠0) (r u : ℝ)
    (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun x : ZMod p => r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧
      ‖ZMod.toAddCircle (s*x)‖ ≤ r)).card:ℝ) ≤ 2*((p:ℝ)*u+1) := by
  classical
  have hpR : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let L := Finset.univ.filter (fun x : ZMod p =>
    (r-u)*(p:ℝ) ≤ ((s*x).val:ℝ) ∧ ((s*x).val:ℝ) ≤ r*(p:ℝ))
  let R := Finset.univ.filter (fun x : ZMod p =>
    (1-r)*(p:ℝ) ≤ ((s*x).val:ℝ) ∧ ((s*x).val:ℝ) ≤ (1-r+u)*(p:ℝ))
  have hL : (L.card:ℝ) ≤ r*(p:ℝ)-(r-u)*(p:ℝ)+1 :=
    card_val_window s hs _ _ (mul_le_mul_of_nonneg_right (by linarith) hpR.le)
  have hR : (R.card:ℝ) ≤ (1-r+u)*(p:ℝ)-(1-r)*(p:ℝ)+1 :=
    card_val_window s hs _ _ (mul_le_mul_of_nonneg_right (by linarith) hpR.le)
  have hsub : (Finset.univ.filter (fun x : ZMod p => r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧
        ‖ZMod.toAddCircle (s*x)‖ ≤ r)) ⊆ L ∪ R := by
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    rw [circle_norm_min] at hh
    let a := ((s*x).val:ℝ)/(p:ℝ)
    change r-u ≤ min a (1-a) ∧ min a (1-a) ≤ r at hh
    by_cases ha : a ≤ 1-a
    · rw [min_eq_left ha] at hh
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (le_div_iff₀ hpR).1 hh.1, (div_le_iff₀ hpR).1 hh.2⟩
    · rw [min_eq_right (not_le.mp ha).le] at hh
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_div_iff₀ hpR).1 ?_,
        (div_le_iff₀ hpR).1 ?_⟩
      · change 1-r ≤ a
        linarith only [hh.2]
      · change a ≤ 1-r+u
        linarith only [hh.1]
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
  have h2 : (↑(Finset.univ.filter (fun x : ZMod p => r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧
      ‖ZMod.toAddCircle (s*x)‖ ≤ r)).card:ℝ) ≤ (L.card:ℝ)+(R.card:ℝ) := by exact_mod_cast h
  nlinarith only [hL,hR,h2]

/-- No regularity of the radius is needed for this absolute boundary estimate. -/
theorem translated_rowWindow_boundary {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p))
    (r u : ℝ) (hr : 0 < r) (hu : 0 ≤ u) (t : ZMod p)
    (ht : ∀ s ∈ F, ‖ZMod.toAddCircle (s*t)‖ ≤ u) :
    let B := rowWindow F r
    let C := B.map (Equiv.addRight t).toEmbedding
    ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ 4*(F.card:ℝ)*((p:ℝ)*u+1) := by
  classical
  let B := rowWindow F r
  let C := B.map (Equiv.addRight t).toEmbedding
  change ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ _
  let band (s : ZMod p) := Finset.univ.filter fun x : ZMod p =>
    r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧ ‖ZMod.toAddCircle (s*x)‖ ≤ r
  let Fn := F.erase 0
  have hsub : B\C ⊆ Fn.biUnion band := by
    intro x hx
    obtain ⟨hxb,hxc⟩ := Finset.mem_sdiff.mp hx
    have hxNB : x-t ∉ B := by
      intro hy
      apply hxc
      exact Finset.mem_map.mpr ⟨x-t,hy,sub_add_cancel x t⟩
    have hxGood : ∀ s ∈ F, ‖ZMod.toAddCircle (s*x)‖ ≤ r := by simpa [B,rowWindow] using hxb
    have hxBad : ¬ ∀ s ∈ F, ‖ZMod.toAddCircle (s*(x-t))‖ ≤ r := by simpa [B,rowWindow] using hxNB
    push Not at hxBad
    obtain ⟨s,hs,hb⟩ := hxBad
    have hs0 : s≠0 := by
      intro hz
      subst s
      simp at hb
      linarith only [hr,hb]
    have hn := norm_add_le (ZMod.toAddCircle (s*x)) (-ZMod.toAddCircle (s*t))
    rw [norm_neg, ← sub_eq_add_neg, ← map_sub, ← mul_sub] at hn
    have hnear : r-u ≤ ‖ZMod.toAddCircle (s*x)‖ := by linarith only [hb,hn,ht s hs]
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_erase.mpr ⟨hs0,hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnear,hxGood s hs⟩⟩
  have hC : C.card = B.card := Finset.card_map _
  have hequal : (B\C).card = (C\B).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, hC, Finset.inter_comm]
  have hbound : ((B\C).card:ℝ) ≤ (Fn.card:ℝ)*(2*((p:ℝ)*u+1)) := by
    calc
      _ ≤ ((∑ s ∈ Fn, (band s).card : ℕ):ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ (Fn.card:ℝ)*(2*((p:ℝ)*u+1)) := by
        simp only [Nat.cast_sum]
        have h := Finset.sum_le_sum (s := Fn) (fun s hs =>
          card_boundary_closed s (Finset.mem_erase.mp hs).1 r u hu)
        simpa only [band, Finset.sum_const, nsmul_eq_mul] using h
  have hFn : (Fn.card:ℝ) ≤ (F.card:ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 F)
  have hh := hbound.trans (mul_le_mul_of_nonneg_right hFn (by positivity))
  rw [← hequal]
  nlinarith only [hh]

lemma norm_same_box {p : ℕ} [Fact p.Prime] (x y s : ZMod p) (M : ℕ) (hM : 2 ≤ M)
    (htag : (s*x).val*M/p = (s*y).val*M/p) :
    ‖ZMod.toAddCircle (s*(x-y))‖ < 1/(M:ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hmR : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let X := (s*x).val
  let Y := (s*y).val
  let k := X*M/p
  change X*M/p = Y*M/p at htag
  have hlowX : k * p ≤ X * M := Nat.div_mul_le_self _ _
  have hlowY : k * p ≤ Y * M := by
    dsimp [k]
    rw [htag]
    exact Nat.div_mul_le_self _ _
  have hhiX : X * M < (k+1)*p :=
    (Nat.div_lt_iff_lt_mul hp).1 (by dsimp [k]; omega)
  have hhiY : Y * M < (k+1)*p :=
    (Nat.div_lt_iff_lt_mul hp).1 (by dsimp [k]; omega)
  have hlowXR : (k : ℝ)*p ≤ (X : ℝ)*M := by exact_mod_cast hlowX
  have hlowYR : (k : ℝ)*p ≤ (Y : ℝ)*M := by exact_mod_cast hlowY
  have hhiXR : (X : ℝ)*M < ((k : ℝ)+1)*p := by exact_mod_cast hhiX
  have hhiYR : (Y : ℝ)*M < ((k : ℝ)+1)*p := by exact_mod_cast hhiY
  have hab : |(X : ℝ)/p - (Y : ℝ)/p| < 1/(M : ℝ) := by
    rw [abs_lt]
    constructor
    · have hh : -(p : ℝ) < ((X : ℝ)-(Y : ℝ))*M := by nlinarith only [hlowXR, hhiYR]
      have hg : (-1 : ℝ) / M < ((X : ℝ)-(Y : ℝ))/p :=
        (div_lt_div_iff₀ hmR hpR).2 (by simpa only [neg_mul, one_mul] using hh)
      have hE : -1 / (M : ℝ) = -(1 / (M : ℝ)) := by ring
      rw [hE] at hg
      simpa only [sub_div] using hg
    · have hh : ((X : ℝ)-(Y : ℝ))*M < p := by nlinarith only [hlowYR, hhiXR]
      rw [← sub_div]
      exact (div_lt_div_iff₀ hpR hmR).2 (by simpa only [one_mul] using hh)
  have half : 1/(M : ℝ) ≤ (1 : ℝ)/2 := by
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    exact one_div_le_one_div_of_le (by norm_num) hMR
  rw [mul_sub, map_sub, ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, ← AddCircle.coe_sub]
  change ‖(((X : ℝ)/p - (Y : ℝ)/p : ℝ) : AddCircle (1 : ℝ))‖ < _
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2
    (by simpa using hab.le.trans half)]
  exact hab

/-- Translate each coordinate-grid fiber by a representative. All differences land
inside the *same* original Bohr set, giving a lower bound with no regularity. -/
lemma rowWindow_card_grid {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p)) (r : ℝ) (M : ℕ)
    (hM : 2 ≤ M) (hr : 1/(M:ℝ) ≤ r) :
    p ≤ M^F.card * (rowWindow F r).card := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let tag (x : ZMod p) (s : F) : Fin M :=
    ⟨(s.val*x).val*M/p, (Nat.div_lt_iff_lt_mul hp).2 (by
      simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right
        (ZMod.val_lt (s.val*x)) (show 0 < M by omega))⟩
  have hrep (τ : ↥F → Fin M) : ∃ x : ZMod p, (∃ y, tag y = τ) → tag x = τ := by
    by_cases h : ∃ y, tag y = τ
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose rep hrep using hrep
  have hdist (x : ZMod p) : x - rep (tag x) ∈ rowWindow F r := by
    simp only [rowWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs
    have hh := congrArg (fun v : ↥F → Fin M => (v ⟨s,hs⟩).val)
      (hrep (tag x) ⟨x,rfl⟩).symm
    exact (norm_same_box x (rep (tag x)) s M hM hh).le.trans hr
  let enc (x : ZMod p) : (↥F → Fin M) × ↥(rowWindow F r) :=
    ⟨tag x, ⟨x-rep (tag x),hdist x⟩⟩
  have hinj : Function.Injective enc := by
    intro x y he
    have ht : tag x = tag y := congrArg Prod.fst he
    have hx : x-rep (tag x) = y-rep (tag y) :=
      congrArg (fun a : (↥F → Fin M) × ↥(rowWindow F r) => (a.2 : ZMod p)) he
    rw [ht] at hx
    exact sub_left_inj.mp hx
  have hf := Fintype.card_le_of_injective enc hinj
  simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] using hf



end Event142PrimeFreiman

/- Local proof component: ThinSkewMean. -/

open scoped BigOperators

namespace Event142AnchoredTransport

lemma norm_translate_error {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (t : G) (w : G → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖(∑ x ∈ B, w (x+t)) - ∑ x ∈ B, w x‖ ≤
      ((B \ (B.map (Equiv.addRight t).toEmbedding)).card : ℝ) +
      (((B.map (Equiv.addRight t).toEmbedding) \ B).card : ℝ) := by
  let C := B.map (Equiv.addRight t).toEmbedding
  have heq : (∑ x ∈ B, w (x+t)) = ∑ x ∈ C, w x :=
    (Finset.sum_map B (Equiv.addRight t).toEmbedding w).symm
  rw [heq]
  have hB := Finset.sum_sdiff_eq_sub (f := w) (show B ∩ C ⊆ B from Finset.inter_subset_left)
  have hC := Finset.sum_sdiff_eq_sub (f := w) (show B ∩ C ⊆ C from Finset.inter_subset_right)
  have hb : B \ (B ∩ C) = B \ C := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hc : C \ (B ∩ C) = C \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hb] at hB
  rw [hc] at hC
  have hsub : (∑ x ∈ C, w x) - (∑ x ∈ B, w x) =
      (∑ x ∈ C \ B, w x) - ∑ x ∈ B \ C, w x := by rw [hB, hC]; abel
  rw [hsub]
  have hc' : ‖∑ x∈C\B, w x‖ ≤ ((C\B).card:ℝ) :=
    (norm_sum_le _ _).trans <| by simpa using (Finset.sum_le_sum (s := C\B) (fun x _ => hw x))
  have hb' : ‖∑ x∈B\C, w x‖ ≤ ((B\C).card:ℝ) :=
    (norm_sum_le _ _).trans <| by simpa using (Finset.sum_le_sum (s := B\C) (fun x _ => hw x))
  exact (norm_sub_le _ _).trans (by linarith only [hc',hb'])

/-- A large local character mean plus small translation defect forces the
phase increment close to 1, without a uniform symmetry input. -/
theorem increment_from_local_mean {G K : Type*}
    [AddCommGroup G] [DecidableEq G] [AddCommGroup K]
    (E : AddChar K ℂ) (hE : ∀ x, ‖E x‖=1) (B : Finset G) (t : G)
    (φ : G→K) (hφ : ∀ x∈B, φ (x+t)=φ x+φ t)
    (a ε : ℝ) (ha : 0 < a) (hmean : a ≤ ‖∑ x∈B, E (φ x)‖)
    (hcut : ((B\B.map (Equiv.addRight t).toEmbedding).card:ℝ) +
      ((B.map (Equiv.addRight t).toEmbedding\B).card:ℝ) ≤ ε*a) :
    ‖E (φ t)-1‖ ≤ ε := by
  have hT : (∑ x∈B, E (φ (x+t))) - ∑ x∈B, E (φ x) =
      (E (φ t)-1)*(∑ x∈B, E (φ x)) := by
    rw [mul_sub_right_distrib,one_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [hφ x hx,E.map_add_eq_mul,mul_comm]
  have hN := (norm_translate_error B t (fun x => E (φ x)) (fun _ => le_of_eq (hE _))).trans hcut
  rw [hT,norm_mul] at hN
  apply le_of_mul_le_mul_right _ ha
  exact (mul_le_mul_of_nonneg_left hmean (norm_nonneg _)).trans hN

def skew {p : ℕ} (M : ZMod p→ZMod p) (x z : ZMod p) : ZMod p := M x*z-M z*x

lemma skew_add_left {p : ℕ} [NeZero p] (M : ZMod p→ZMod p) (x t z : ZMod p)
    (h : M (x+t)=M x+M t) : skew M (x+t) z = skew M x z+skew M t z := by
  dsimp only [skew]
  rw [h]
  ring

theorem doubled_skew_increment_from_mean {p : ℕ} [NeZero p]
    (E : AddChar (ZMod p) ℂ) (hE : ∀ z, ‖E z‖=1)
    (M : ZMod p→ZMod p) (B : Finset (ZMod p)) (t z : ZMod p)
    (hM : ∀ x∈B, M (x+t)=M x+M t)
    (a ε : ℝ) (ha : 0 < a)
    (hmean : a ≤ ‖∑ x∈B, E (2*skew M x z)‖)
    (hcut : ((B\B.map (Equiv.addRight t).toEmbedding).card:ℝ) +
      ((B.map (Equiv.addRight t).toEmbedding\B).card:ℝ) ≤ ε*a) :
    ‖E (2*skew M t z)-1‖ ≤ ε := by
  apply increment_from_local_mean E hE B t (fun x => 2*skew M x z) _ a ε ha hmean hcut
  intro x hx
  rw [skew_add_left M x t z (hM x hx),mul_add]

/-- Exact factor-two removal, on any domain where the half direction and its
double are admitted. This is how one uses the doubled skew conclusion. -/
lemma undouble_skew_at_lift {p : ℕ} [NeZero p] (M : ZMod p→ZMod p)
    (s t z : ZMod p) (ht : t=s+s) (hM : M (s+s)=M s+M s) :
    skew M t z = 2*skew M s z := by
  rw [ht,skew_add_left M s s z hM]
  ring

lemma char_defect_add {K : Type*} [AddCommGroup K] (E : AddChar K ℂ)
    (hE : ∀ t, ‖E t‖=1) (x y : K) :
    ‖E (x+y)-1‖ ≤ ‖E x-1‖+‖E y-1‖ := by
  rw [E.map_add_eq_mul,show E x*E y-1=E x*(E y-1)+(E x-1) by ring]
  have h := norm_add_le (E x*(E y-1)) (E x-1)
  rw [norm_mul,hE,one_mul] at h
  rw [add_comm ‖E x-1‖ ‖E y-1‖]
  exact h

lemma char_defect_neg {K : Type*} [AddCommGroup K] (E : AddChar K ℂ)
    (hE : ∀ t, ‖E t‖=1) (x : K) : ‖E (-x)-1‖=‖E x-1‖ := by
  have hh : E x*(E (-x)-1) = -(E x-1) := by
    rw [mul_sub,← E.map_add_eq_mul,add_neg_cancel,E.map_zero_eq_one]
    ring
  have hr := congrArg norm hh
  simpa only [norm_mul,hE,one_mul,norm_neg] using hr

lemma skew_add_right {p : ℕ} [NeZero p] (M : ZMod p→ZMod p) (s x y : ZMod p)
    (hM : M (x+y)=M x+M y) : skew M s (x+y)=skew M s x+skew M s y := by
  dsimp only [skew]
  rw [hM]
  ring

/-- The finite part of symmetrization after relative Bogolyubov: four popular
skew rows control the undoubled skew at a passed half-shift. -/
theorem skew_on_double_difference {p : ℕ} [NeZero p]
    (E : AddChar (ZMod p) ℂ) (hE : ∀ x, ‖E x‖=1)
    (M : ZMod p→ZMod p) (s t a b c d z : ZMod p)
    (ht : t=s+s) (hz : z=a+b-c-d)
    (hs : M (s+s)=M s+M s) (hab : M (a+b)=M a+M b)
    (hcd : M (c+d)=M c+M d) (hzM : M (z+(c+d))=M z+M (c+d))
    (ε : ℝ)
    (ha : ‖E (2*skew M s a)-1‖ ≤ ε) (hb : ‖E (2*skew M s b)-1‖ ≤ ε)
    (hc : ‖E (2*skew M s c)-1‖ ≤ ε) (hd : ‖E (2*skew M s d)-1‖ ≤ ε) :
    ‖E (skew M t z)-1‖ ≤ 4*ε := by
  have he : z+(c+d)=a+b := by rw [hz]; abel
  have hrow := skew_add_right M s z (c+d) hzM
  rw [he,skew_add_right M s a b hab,skew_add_right M s c d hcd] at hrow
  have hf : skew M t z =
      (2*skew M s a + 2*skew M s b) + -((2*skew M s c)+(2*skew M s d)) := by
    rw [undouble_skew_at_lift M s t z ht hs]
    linear_combination -2*hrow
  rw [hf]
  have hab' := (char_defect_add E hE (2*skew M s a) (2*skew M s b)).trans (add_le_add ha hb)
  have hcd' := (char_defect_add E hE (2*skew M s c) (2*skew M s d)).trans (add_le_add hc hd)
  have hh := char_defect_add E hE (2*skew M s a+2*skew M s b)
    (-(2*skew M s c+2*skew M s d))
  rw [char_defect_neg E hE] at hh
  linarith only [hh,hab',hcd']

end Event142AnchoredTransport




/- Local proof component: PostPopularSkew. -/

open scoped BigOperators ComplexConjugate

namespace Event142PrimeFreiman
open Event142AnchoredTransport
open Event142ThinSampling (relative_fourfold_circle_bohr_native)

lemma rowWindow_add {p : ℕ} [NeZero p] (F : Finset (ZMod p)) {r s : ℝ} {x y : ZMod p}
    (hx : x∈rowWindow F r) (hy : y∈rowWindow F s) : x+y∈rowWindow F (r+s) := by
  apply (mem_rowWindow F (r+s) _).mpr
  intro f hf
  rw [mul_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add ((mem_rowWindow F r x).mp hx f hf) ((mem_rowWindow F s y).mp hy f hf))

def LocallyAdditiveOn {G : Type*} [Add G] (W : Finset G) (M : G→G) : Prop :=
  ∀ x∈W, ∀ y∈W, x+y∈W → M (x+y)=M x+M y

lemma norm_skew_row_flip {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ x, ‖E x‖=1) (B : Finset (ZMod p)) (M : ZMod p→ZMod p) (z : ZMod p) :
    ‖∑ x∈B,E (-(2*skew M x z))‖ = ‖∑ x∈B,E (2*skew M x z)‖ := by
  rw [← Complex.norm_conj (∑ x∈B,E (2*skew M x z)),map_sum]
  apply congrArg norm
  apply Finset.sum_congr rfl
  intro x _
  rw [conj_char_eq E hE]

lemma fourfold_skew_doubled {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ x, ‖E x‖=1) (M : ZMod p→ZMod p) (t a b c d z : ZMod p)
    (hz : z=a+b-c-d) (hab : M (a+b)=M a+M b)
    (hcd : M (c+d)=M c+M d) (hzM : M (z+(c+d))=M z+M (c+d))
    (ε : ℝ) (ha : ‖E (2*skew M t a)-1‖ ≤ ε) (hb : ‖E (2*skew M t b)-1‖ ≤ ε)
    (hc : ‖E (2*skew M t c)-1‖ ≤ ε) (hd : ‖E (2*skew M t d)-1‖ ≤ ε) :
    ‖E (2*skew M t z)-1‖ ≤ 4*ε := by
  have he : z+(c+d)=a+b := by rw [hz]; abel
  have hrow := skew_add_right M t z (c+d) hzM
  rw [he,skew_add_right M t a b hab,skew_add_right M t c d hcd] at hrow
  have hf : 2*skew M t z =
      (2*skew M t a + 2*skew M t b) + -((2*skew M t c)+(2*skew M t d)) := by
    linear_combination -2*hrow
  rw [hf]
  have hab' := (char_defect_add E hE (2*skew M t a) (2*skew M t b)).trans (add_le_add ha hb)
  have hcd' := (char_defect_add E hE (2*skew M t c) (2*skew M t d)).trans (add_le_add hc hd)
  have hh := char_defect_add E hE (2*skew M t a+2*skew M t b)
    (-(2*skew M t c+2*skew M t d))
  rw [char_defect_neg E hE] at hh
  linarith only [hh,hab',hcd']

/-- The second coordinate, not the small test coordinate, is doubled here.
The old frequencies are additionally retained to keep the test coordinate
in the already-chosen narrow window. -/
theorem post_popular_common_skew {p : ℕ} [Fact p.Prime] (h2 : (2:ZMod p)≠0)
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (F : Finset (ZMod p)) (R r u P γ ε : ℝ)
    (hu : 0 < u) (hur : u ≤ r) (hR : 4*r ≤ R)
    (hP : 2 ≤ P) (hF : (F.card:ℝ) ≤ P) (hγ : Real.exp (-P) ≤ γ)
    (M : ZMod p→ZMod p) (hM : LocallyAdditiveOn (rowWindow F R) M)
    (A : Finset (ZMod p)) (a₀ : ZMod p) :
    let B := rowWindow F r
    let E := cycleChar χ
    a₀∈B → A⊆B →
    (p:ℝ) ≤ Real.exp (2*P^2)*(B.card:ℝ) →
    γ*(B.card:ℝ) ≤ (A.card:ℝ) →
    (∀ y∈A, γ*(B.card:ℝ) ≤ ‖∑ x∈B,E (-(2*skew M x (y-a₀)))‖) →
    4*(F.card:ℝ)*((p:ℝ)*u+1) ≤ ε*(γ*(B.card:ℝ)) →
    ∃ S : Finset (ZMod p), F⊆S ∧ (S.card:ℝ) ≤ 2*P+(2:ℝ)^37*(3*P^2)^5 ∧
      let ρ := min u (Real.exp (-(192*P^2))/(4*Real.pi))
      let T := rowWindow S ρ
      0 < ρ ∧ 0∈T ∧ T⊆rowWindow F u ∧
      ∀ t∈T, ∀ z∈T, ‖E (skew M t z)-1‖ ≤ 4*ε := by
  classical
  intro B E ha₀ hAB hBmass hAmass hHot hcut
  have hr : 0 < r := hu.trans_le hur
  have hγ0 : 0 < γ := (Real.exp_pos _).trans_le hγ
  have hB0 : 0 < (B.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show B.Nonempty from ⟨a₀,ha₀⟩)
  have hA : A.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (mul_pos hγ0 hB0).trans_le hAmass
  have hE (x : ZMod p) : ‖E x‖=1 := norm_character χ hχ (ZMod.toAddCircle x)
  have hhot (t : ZMod p) (ht : t∈rowWindow F u) (y : ZMod p) (hy : y∈A) :
      ‖E (2*skew M t (y-a₀))-1‖ ≤ ε := by
    have htr (x : ZMod p) (hx : x∈B) : M (x+t)=M x+M t := by
      have hwide : r+u ≤ R := by linarith only [hR,hur,hr]
      exact hM x (rowWindow_mono F (by linarith only [hR,hr]) hx)
        t (rowWindow_mono F (by linarith only [hR,hur,hr]) ht)
        (rowWindow_mono F hwide (rowWindow_add F hx ht))
    have hc := translated_rowWindow_boundary F r u hr hu.le t ((mem_rowWindow F u t).mp ht)
    change ((B\B.map (Equiv.addRight t).toEmbedding).card:ℝ) +
      ((B.map (Equiv.addRight t).toEmbedding\B).card:ℝ) ≤ _ at hc
    have hm := hHot y hy
    rw [norm_skew_row_flip E hE B M (y-a₀)] at hm
    exact doubled_skew_increment_from_mean E hE M B t (y-a₀) htr _ ε (mul_pos hγ0 hB0) hm
      (hc.trans hcut)
  have hAexp : Real.exp (-P)*(B.card:ℝ) ≤ (A.card:ℝ) :=
    (mul_le_mul_of_nonneg_right hγ hB0.le).trans hAmass
  obtain ⟨U,hFU,hU,hContain⟩ :=
    relative_fourfold_circle_bohr_native χ hχ A B F hA P u hP hBmass hAexp hF
  let S := (U.image (fun a => a*(2:ZMod p)⁻¹)) ∪ F
  let ρ := min u (Real.exp (-(192*P^2))/(4*Real.pi))
  let T := rowWindow S ρ
  have hρ : 0 < ρ := lt_min hu (div_pos (Real.exp_pos _) (mul_pos (by norm_num) Real.pi_pos))
  have hρu : ρ ≤ u := min_le_left _ _
  have hFT : F⊆S := Finset.subset_union_right
  have hsRank : (S.card:ℝ) ≤ 2*P+(2:ℝ)^37*(3*P^2)^5 := by
    have h := (Finset.card_union_le (U.image (fun a => a*(2:ZMod p)⁻¹)) F).trans
      (Nat.add_le_add_right Finset.card_image_le F.card)
    have hh : (S.card:ℝ) ≤ (U.card:ℝ)+(F.card:ℝ) := by exact_mod_cast h
    linarith only [hh,hU,hF]
  have hsmall : T⊆rowWindow F u := by
    intro t ht
    apply (mem_rowWindow F u t).mpr
    intro f hf
    exact ((mem_rowWindow S ρ t).mp ht f (hFT hf)).trans hρu
  refine ⟨S,hFT,hsRank,hρ,rowWindow_zero S hρ.le,hsmall,?_⟩
  intro t ht z hz
  let w := z*(2:ZMod p)⁻¹
  have hinv : (2:ZMod p)*(2:ZMod p)⁻¹=1 := by
    have hv : 0 < (2:ZMod p).val :=
      Nat.pos_of_ne_zero (fun h => h2 ((ZMod.val_eq_zero _).mp h))
    have hc : (2:ZMod p).val.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hv (ZMod.val_lt _))).symm
    rw [ZMod.mul_inv_eq_gcd, Nat.Coprime.gcd_eq_one hc, Nat.cast_one]
  have hz2 : w+w=z := by
    calc
      _ = z*((2:ZMod p)*(2:ZMod p)⁻¹) := by dsimp [w]; ring
      _ = _ := by rw [hinv,mul_one]
  have hw (f : ZMod p) (hf : f∈U) : ‖ZMod.toAddCircle (f*w)‖ ≤ ρ := by
    have hmem : f*(2:ZMod p)⁻¹∈S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)
    have hh := (mem_rowWindow S ρ z).mp hz (f*(2:ZMod p)⁻¹) hmem
    change ‖ZMod.toAddCircle ((f*(2:ZMod p)⁻¹)*z)‖ ≤ ρ at hh
    rw [show (f*(2:ZMod p)⁻¹)*z=f*w by dsimp [w]; ring] at hh
    exact hh
  obtain ⟨hwF,a,ha,b,hb,c,hc,d,hd,habcd⟩ := hContain w hw
  have hw0 : w∈rowWindow F u := (mem_rowWindow F u w).mpr hwF
  have hWideU : u ≤ R := by linarith only [hur,hr,hR]
  have hadd : M (w+w)=M w+M w := by
    apply hM w (rowWindow_mono F hWideU hw0) w (rowWindow_mono F hWideU hw0)
    rw [hz2]
    exact rowWindow_mono F hWideU (hsmall hz)
  suffices hD : ‖E (2*skew M t w)-1‖ ≤ 4*ε by
    rw [← hz2,skew_add_right M t w w hadd,← two_mul]
    exact hD
  have hsub (y : ZMod p) (hy : y∈A) : y-a₀∈rowWindow F (2*r) := by
    have hh := rowWindow_sub F (hAB hy) ha₀
    simpa only [two_mul] using hh
  have hsum₁ : a-a₀+(c-a₀)∈rowWindow F (4*r) := by
    have h := rowWindow_add F (hsub a ha) (hsub c hc)
    simpa only [show 2*r+2*r=4*r by ring] using h
  have hsum₂ : b-a₀+(d-a₀)∈rowWindow F (4*r) := by
    have h := rowWindow_add F (hsub b hb) (hsub d hd)
    simpa only [show 2*r+2*r=4*r by ring] using h
  have hac : M (a-a₀+(c-a₀))=M (a-a₀)+M (c-a₀) :=
    hM _ (rowWindow_mono F (by linarith only [hr,hR]) (hsub a ha))
      _ (rowWindow_mono F (by linarith only [hr,hR]) (hsub c hc)) (rowWindow_mono F hR hsum₁)
  have hbd : M (b-a₀+(d-a₀))=M (b-a₀)+M (d-a₀) :=
    hM _ (rowWindow_mono F (by linarith only [hr,hR]) (hsub b hb))
      _ (rowWindow_mono F (by linarith only [hr,hR]) (hsub d hd)) (rowWindow_mono F hR hsum₂)
  have hDiff : w=(a-a₀)+(c-a₀)-(b-a₀)-(d-a₀) := by rw [← habcd]; abel
  have hAdd : M (w+(b-a₀+(d-a₀)))=M w+M (b-a₀+(d-a₀)) := by
    apply hM w (rowWindow_mono F hWideU hw0) _ (rowWindow_mono F hR hsum₂)
    rw [show w+(b-a₀+(d-a₀))=a-a₀+(c-a₀) by rw [hDiff]; abel]
    exact rowWindow_mono F hR hsum₁
  exact fourfold_skew_doubled E hE M t (a-a₀) (c-a₀) (b-a₀) (d-a₀) w hDiff hac hbd hAdd ε
    (hhot t (hsmall ht) a ha) (hhot t (hsmall ht) c hc) (hhot t (hsmall ht) b hb) (hhot t (hsmall ht) d hd)


end Event142PrimeFreiman

/- Local proof component: SkewScale. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AlmostPeriodicBohr (log_two_coarse)

lemma rowWindow_exp_mass {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p))
    (r P : ℝ) (hP : 2 ≤ P) (hF : (F.card:ℝ) ≤ P)
    (hrP : Real.exp (-P) ≤ r) (hr1 : r ≤ 1) :
    (p:ℝ) ≤ Real.exp (2*P^2)*((rowWindow F r).card:ℝ) := by
  have hr : 0 < r := (Real.exp_pos _).trans_le hrP
  let L := 1/r
  have hL : 1 ≤ L := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hr1)
  let M := ⌈L⌉₊+1
  have hceil : L ≤ (⌈L⌉₊:ℕ) := Nat.le_ceil _
  have hM2 : 2 ≤ M := by
    have h : (1:ℝ) ≤ (⌈L⌉₊:ℕ) := hL.trans hceil
    have hn : 1 ≤ ⌈L⌉₊ := by exact_mod_cast h
    omega
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM : L ≤ (M:ℝ) := by dsimp [M]; push_cast; linarith only [hceil]
  have hMr : 1/(M:ℝ) ≤ r := by
    apply (div_le_iff₀ hM0).2
    rw [mul_comm r]
    exact (div_le_iff₀ hr).1 hM
  have hM4 : (M:ℝ) ≤ 4*L := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hL)
    dsimp [M]
    push_cast
    linarith only [h,hL]
  have hlogL : Real.log L ≤ P := by
    have h := Real.log_le_log (Real.exp_pos _) hrP
    rw [Real.log_exp] at h
    dsimp [L]
    rw [Real.log_div one_ne_zero hr.ne',Real.log_one]
    linarith only [h]
  have hLogM : Real.log (M:ℝ) ≤ 2*P := by
    have h := Real.log_le_log hM0 hM4
    rw [Real.log_mul (by norm_num) (ne_of_gt (zero_lt_one.trans_le hL)),
      show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    norm_num at h
    linarith only [h,hlogL,log_two_coarse.2,hP]
  have hlogM0 : 0 ≤ Real.log (M:ℝ) := by
    have hM' : (1:ℝ) ≤ (M:ℝ) := hL.trans hM
    exact Real.log_nonneg hM'
  have hMPow : (M:ℝ)^F.card ≤ Real.exp (2*P^2) := by
    apply (Real.log_le_log_iff (pow_pos hM0 _) (Real.exp_pos _)).1
    rw [Real.log_pow,Real.log_exp]
    have h := mul_le_mul hF hLogM hlogM0 (by linarith only [hP] : 0 ≤ P)
    nlinarith only [h]
  have h := rowWindow_card_grid F r M hM2 hMr
  have hh : (p:ℝ) ≤ (M:ℝ)^F.card*((rowWindow F r).card:ℝ) := by exact_mod_cast h
  exact hh.trans (mul_le_mul_of_nonneg_right hMPow (Nat.cast_nonneg _))

lemma rowWindow_mass_inv {p : ℕ} [NeZero p] (B : Finset (ZMod p)) (P : ℝ)
    (hB : (p:ℝ) ≤ Real.exp (2*P^2)*(B.card:ℝ)) :
    Real.exp (-(2*P^2))*(p:ℝ) ≤ (B.card:ℝ) := by
  have h := mul_le_mul_of_nonneg_left hB (Real.exp_pos (-(2*P^2))).le
  rwa [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h

/-- Choose the thin testing radius using only the old chart size and the
already-fixed error budget. The later rank/radius do not enter the bound. -/
lemma choose_thin_skew_radius {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p))
    (r P E γ ε : ℝ) (hP : 2 ≤ P) (hE : 0 ≤ E) (hF : (F.card:ℝ) ≤ P)
    (hr : Real.exp (-P) ≤ r) (hγ : Real.exp (-P) ≤ γ) (hε : Real.exp (-E) ≤ ε)
    (hBmass : (p:ℝ) ≤ Real.exp (2*P^2)*((rowWindow F r).card:ℝ))
    (hpLarge : 8*P^2+E ≤ Real.log (p:ℝ)) :
    let u := Real.exp (-(8*P^2+E))
    0 < u ∧ u ≤ r ∧
      4*(F.card:ℝ)*((p:ℝ)*u+1) ≤ ε*(γ*((rowWindow F r).card:ℝ)) := by
  let u := Real.exp (-(8*P^2+E))
  have hu : 0 < u := Real.exp_pos _
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hPn : 0 ≤ P := by linarith only [hP]
  have hmul := mul_nonneg hPn (by linarith only [hP] : 0 ≤ P-2)
  have hur : u ≤ r := (Real.exp_le_exp.mpr (by nlinarith only [hE,hmul,hP])).trans hr
  refine ⟨hu,hur,?_⟩
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le.trans hε
  have hγ0 : 0 ≤ γ := (Real.exp_pos _).le.trans hγ
  have hpfloor : 1 ≤ (p:ℝ)*u := by
    have hh := mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr hpLarge).trans_eq (Real.exp_log hp)) hu.le
    dsimp only [u] at hh ⊢
    rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  have hexp : 8*P ≤ Real.exp (6*P^2-P) := by
    have h := Real.add_one_le_exp (6*P^2-P)
    nlinarith only [h,hmul,hP]
  have hrate : (8*(F.card:ℝ))*u ≤ ε*(γ*Real.exp (-(2*P^2))) := by
    calc
      _ ≤ (8*P)*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by norm_num)) hu.le
      _ ≤ Real.exp (6*P^2-P)*u := mul_le_mul_of_nonneg_right hexp hu.le
      _ = Real.exp (-E)*(Real.exp (-P)*Real.exp (-(2*P^2))) := by
        dsimp only [u]
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul hε (mul_le_mul_of_nonneg_right hγ (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hε0
  have hmass := rowWindow_mass_inv (rowWindow F r) P hBmass
  calc
    _ ≤ 4*(F.card:ℝ)*((p:ℝ)*u+(p:ℝ)*u) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl ((p:ℝ)*u)) hpfloor) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ = ((8*(F.card:ℝ))*u)*(p:ℝ) := by ring
    _ ≤ (ε*(γ*Real.exp (-(2*P^2))))*(p:ℝ) := mul_le_mul_of_nonneg_right hrate hp.le
    _ = ε*(γ*(Real.exp (-(2*P^2))*(p:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hγ0) hε0

lemma skew_output_radius_lower (P E : ℝ) (hE : 0 ≤ E) :
    Real.exp (-(200*P^2+E+|Real.log (4*Real.pi)|)) ≤
      min (Real.exp (-(8*P^2+E))) (Real.exp (-(192*P^2))/(4*Real.pi)) := by
  have hπ : 0 < 4*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hπ' : (4*Real.pi) ≤ Real.exp |Real.log (4*Real.pi)| := by
    calc
      _ = Real.exp (Real.log (4*Real.pi)) := (Real.exp_log hπ).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_abs_self _)
  apply le_min
  · apply Real.exp_le_exp.mpr
    linarith only [sq_nonneg P,abs_nonneg (Real.log (4*Real.pi))]
  · apply (le_div_iff₀ hπ).2
    calc
      _ ≤ Real.exp (-(200*P^2+E+|Real.log (4*Real.pi)|))*Real.exp |Real.log (4*Real.pi)| :=
        mul_le_mul_of_nonneg_left hπ' (Real.exp_pos _).le
      _ = Real.exp (-(200*P^2+E)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hE,sq_nonneg P])

lemma two_ne_zero_of_log_large {p : ℕ} [Fact p.Prime] (hp : 1 < Real.log (p:ℝ)) :
    (2:ZMod p)≠0 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt : 2 < p := by
    by_contra! h
    have h' : (p:ℝ) ≤ 2 := by exact_mod_cast h
    have hh := Real.log_le_log hp0 h'
    linarith only [hh,hp,log_two_coarse.2]
  intro h
  have hval : (2:ZMod p).val=2 := ZMod.val_ofNat_of_lt hlt
  simp [h] at hval

/-- The explicit terminal A.4 angular tolerance from the earlier derivative
host. This is chosen before the later common Bohr chart. -/
lemma early_host_skew_tolerance {p : ℕ} [NeZero p] (H : Finset (ZMod p)) (P β : ℝ)
    (hP : 2 ≤ P) (hβ : Real.exp (-P) ≤ β)
    (hH : (p:ℝ) ≤ Real.exp (2*P^2)*(H.card:ℝ)) :
    let ε := β*(H.card:ℝ)/(8*(p:ℝ))
    Real.exp (-(5*P^2)) ≤ ε ∧ 4*ε=β*(H.card:ℝ)/(2*(p:ℝ)) := by
  let ε := β*(H.card:ℝ)/(8*(p:ℝ))
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have h := rowWindow_mass_inv H P hH
  have hh : Real.exp (-(2*P^2)) ≤ (H.card:ℝ)/(p:ℝ) := (le_div_iff₀ hp).2 h
  have hratio := mul_le_mul hβ hh (Real.exp_pos _).le ((Real.exp_pos _).le.trans hβ)
  rw [← Real.exp_add] at hratio
  have hs : 8 ≤ Real.exp (3*P^2-P) := by
    have h1 := Real.add_one_le_exp (3*P^2-P)
    have h2 := mul_nonneg (show 0 ≤ P by linarith only [hP]) (show 0 ≤ P-2 by linarith only [hP])
    nlinarith only [h1,h2,hP]
  refine ⟨?_,?_⟩
  · have h3 := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-(5*P^2))).le
    rw [← Real.exp_add,show -(5*P^2)+(3*P^2-P)= -P + -(2*P^2) by ring] at h3
    have h4 := (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).2 (h3.trans hratio)
    exact h4.trans_eq (by ring)
  · ring


end Event142PrimeFreiman

/- Local proof component: QuantitativePostPopular. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AnchoredTransport

/-- Complete post-popular-row symmetry step with explicit noncircular
bounds. P is measured before constructing the new common window, and
E is the already fixed angular error exponent. -/
theorem quantitative_post_popular_skew {p : ℕ} [Fact p.Prime]
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (F : Finset (ZMod p)) (R r P E γ ε : ℝ)
    (hP : 2 ≤ P) (hE : 0 ≤ E) (hF : (F.card:ℝ) ≤ P)
    (hr : Real.exp (-P) ≤ r) (hr1 : r ≤ 1) (hR : 4*r ≤ R)
    (hγ : Real.exp (-P) ≤ γ) (hε : Real.exp (-E) ≤ ε)
    (hpLarge : 8*P^2+E ≤ Real.log (p:ℝ))
    (M : ZMod p→ZMod p) (hM : LocallyAdditiveOn (rowWindow F R) M)
    (A : Finset (ZMod p)) (a₀ : ZMod p) :
    let B := rowWindow F r
    let e := cycleChar χ
    a₀∈B → A⊆B → γ*(B.card:ℝ) ≤ (A.card:ℝ) →
    (∀ y∈A, γ*(B.card:ℝ) ≤ ‖∑ x∈B,e (-(2*skew M x (y-a₀)))‖) →
    ∃ S : Finset (ZMod p),
      F⊆S ∧ (S.card:ℝ) ≤ 2*P+(2:ℝ)^37*(3*P^2)^5 ∧
      let ρ := min (Real.exp (-(8*P^2+E))) (Real.exp (-(192*P^2))/(4*Real.pi))
      let T := rowWindow S ρ
      Real.exp (-(200*P^2+E+|Real.log (4*Real.pi)|)) ≤ ρ ∧ 0∈T ∧ T⊆B ∧
      ∀ x∈T, ∀ y∈T, ‖e (skew M x y)-1‖ ≤ 4*ε := by
  intro B e ha₀ hAB hAcard hRows
  let u := Real.exp (-(8*P^2+E))
  have hB := rowWindow_exp_mass F r P hP hF hr hr1
  have hp1 : 1 < Real.log (p:ℝ) := by
    have hP2 : 4 ≤ P^2 := by
      simpa only [show (2:ℝ)^2=4 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 2
    linarith only [hP2,hpLarge,hE]
  obtain ⟨hu,hur,hCut⟩ := choose_thin_skew_radius F r P E γ ε hP hE hF hr hγ hε hB hpLarge
  obtain ⟨S,hFS,hS,_,h0,hsub,hSkew⟩ :=
    post_popular_common_skew (two_ne_zero_of_log_large hp1) χ hχ F R r u P γ ε
      hu hur hR hP hF hγ M hM A a₀ ha₀ hAB hB hAcard hRows hCut
  exact ⟨S,hFS,hS,skew_output_radius_lower P E hE,h0,hsub.trans (rowWindow_mono F hur),hSkew⟩


end Event142PrimeFreiman

/- Local proof component: Fourier. -/

open scoped BigOperators ComplexConjugate

namespace Event142AnchoredTransport

theorem cycle_orthogonality {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, E z = 1 → z = 0) (t : ZMod p) :
    (∑ k : ZMod p, E (k*t)) = if t=0 then (p:ℂ) else 0 := by
  classical
  by_cases ht : t=0
  · simp [ht,ZMod.card]
  · rw [if_neg ht]
    let ψ : AddChar (ZMod p) ℂ := E.compAddMonoidHom
      {toFun := fun k => k*t
       map_zero' := zero_mul _
       map_add' := fun _ _ => add_mul _ _ _}
    change (∑ k : ZMod p, ψ k) = 0
    apply (AddChar.sum_eq_zero_iff_ne_zero).2
    intro hh
    apply ht
    apply hE t
    have hx := congrArg (fun f : AddChar (ZMod p) ℂ => f 1) hh
    simpa [ψ] using hx

noncomputable def fourier {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (f : ZMod p → ℂ) (k : ZMod p) : ℂ := ∑ x : ZMod p, f x * E (k*x)

theorem inversion_scaled {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z = 1 → z=0) (f : ZMod p → ℂ) (t : ZMod p) :
    (∑ k : ZMod p, fourier E f k * E (-(k*t))) = (p:ℂ)*f t := by
  classical
  simp only [fourier,Finset.sum_mul,mul_assoc,← E.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, cycle_orthogonality E he, sub_eq_zero]
  simp [mul_comm]

theorem parseval_scaled {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z = 1 → z=0) (hN : ∀ x, ‖E x‖=1) (f : ZMod p → ℂ) :
    (∑ k : ZMod p, ‖fourier E f k‖^2) = (p:ℝ)*(∑ x : ZMod p, ‖f x‖^2) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  have hconj (k : ZMod p) :
      conj (fourier E f k) = ∑ x : ZMod p, conj (f x) * E (-(k*x)) := by
    simp only [fourier,map_sum,map_mul,conj_char_eq E hN]
  simp_rw [hconj,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (x : ZMod p) :
      (∑ k : ZMod p, fourier E f k * (conj (f x)*E (-(k*x)))) =
        (p:ℂ)*(f x*conj (f x)) := by
    have ht : (∑ k : ZMod p, fourier E f k * (conj (f x)*E (-(k*x)))) =
        (∑ k : ZMod p, fourier E f k * E (-(k*x))) * conj (f x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [ht,inversion_scaled E he,mul_assoc]
  simp_rw [hs]

theorem convolution_scaled {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z = 1 → z=0) (u v w : ZMod p → ℂ) :
    (p:ℂ)*(∑ h : ZMod p, ∑ x : ZMod p, u h*v (h+x)*w x) =
      ∑ k : ZMod p, fourier E v k*fourier E u (-k)*fourier E w (-k) := by
  let A (k h x : ZMod p) := fourier E v k*(u h*E (-(k*h)))*(w x*E (-(k*x)))
  have hA (h x : ZMod p) :
      (p:ℂ)*(u h*v (h+x)*w x) = ∑ k : ZMod p, A k h x := by
    calc
      _ = u h*((p:ℂ)*v (h+x))*w x := by ring
      _ = u h*(∑ k : ZMod p, fourier E v k*E (-(k*(h+x))))*w x := by
        rw [inversion_scaled E he]
      _ = _ := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [A]
        rw [mul_add,neg_add,E.map_add_eq_mul]
        ring
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hA]
  have hswap (h : ZMod p) : (∑ x : ZMod p, ∑ k : ZMod p, A k h x) =
      ∑ k : ZMod p, ∑ x : ZMod p, A k h x := Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hsumX (h : ZMod p) :
      (∑ x : ZMod p, A k h x) =
        fourier E v k*(u h*E (-(k*h)))*fourier E w (-k) := by
    simp only [A,fourier,Finset.mul_sum,neg_mul]
  simp_rw [hsumX]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  simp only [fourier,neg_mul]

/-- Exact L2 loss for the terminal linear extraction (counting normalization). -/
theorem convolution_controls_by_fourier {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z = 1 → z=0) (hN : ∀ x, ‖E x‖=1)
    (u v w : ZMod p → ℂ) (M : ℝ) (hM : 0 ≤ M) (hct : ∀ k, ‖fourier E w k‖ ≤ M) :
    ‖∑ h : ZMod p, ∑ x : ZMod p, u h*v (h+x)*w x‖ ≤
      Real.sqrt ((∑ h : ZMod p, ‖u h‖^2)*(∑ h : ZMod p, ‖v h‖^2))*M := by
  let U := ∑ k : ZMod p, ‖u k‖^2
  let V := ∑ k : ZMod p, ‖v k‖^2
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : ‖(p:ℂ)*(∑ h : ZMod p, ∑ x : ZMod p, u h*v (h+x)*w x)‖ ≤
      M*(∑ k : ZMod p, ‖fourier E v k‖*‖fourier E u (-k)‖) := by
    rw [convolution_scaled E he,Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    simp only [norm_mul]
    have hr := mul_le_mul_of_nonneg_left (hct (-k)) (mul_nonneg (norm_nonneg (fourier E v k)) (norm_nonneg (fourier E u (-k))))
    linarith only [hr, (show ‖fourier E v k‖*‖fourier E u (-k)‖*M=M*(‖fourier E v k‖*‖fourier E u (-k)‖) by ring)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (ZMod p)) (fun k => ‖fourier E v k‖) (fun k => ‖fourier E u (-k)‖)
  have hn : (∑ k : ZMod p, ‖fourier E u (-k)‖^2) = ∑ k : ZMod p, ‖fourier E u k‖^2 :=
    Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
  rw [parseval_scaled E he hN v,hn,parseval_scaled E he hN u] at hcs
  have hs2 : (∑ k : ZMod p, ‖fourier E v k‖*‖fourier E u (-k)‖) ≤ (p:ℝ)*Real.sqrt (U*V) := by
    have hleft : 0 ≤ ∑ k : ZMod p, ‖fourier E v k‖*‖fourier E u (-k)‖ :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hright : 0 ≤ (p:ℝ)*Real.sqrt (U*V) := by positivity
    apply (sq_le_sq₀ hleft hright).1
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hU hV)]
    change (∑ k : ZMod p, ‖fourier E v k‖*‖fourier E u (-k)‖)^2 ≤ (p:ℝ)^2*(U*V)
    have heq : (p:ℝ)^2*(U*V) = ((p:ℝ)*V)*((p:ℝ)*U) := by ring
    rw [heq]
    exact hcs
  rw [norm_mul,Complex.norm_natCast] at hs
  have hh := hs.trans (mul_le_mul_of_nonneg_left hs2 hM)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hh]

end Event142AnchoredTransport




/- Local proof component: Transport. -/

open scoped BigOperators ComplexConjugate

namespace Event142AnchoredTransport

def diagonal {p : ℕ} (M : ZMod p → ZMod p) (x : ZMod p) : ZMod p := M x*x

def locallyAdditive {p : ℕ} (Ω : Set (ZMod p)) (M : ZMod p → ZMod p) : Prop :=
  ∀ x y, x∈Ω → y∈Ω → x+y∈Ω → M (x+y)=M x+M y

/-- On an anchored domain, linearity of M supplies quadraticity of the diagonal
without imposing a symmetric bilinear form as an extra hypothesis. -/
theorem diagonal_anchored {p : ℕ} [NeZero p] (Ω : Set (ZMod p)) (M : ZMod p → ZMod p)
    (hM : locallyAdditive Ω M) (y z : ZMod p)
    (h0 : z∈Ω) (h1 : z+z∈Ω) (h2 : y∈Ω) (h3 : y+z∈Ω) (h4 : y+z+z∈Ω) :
    let Q := fun x => ZMod.toAddCircle (diagonal M x)
    Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0 := by
  intro Q
  have hl : diagonal M (y+z+z)-diagonal M (y+z)-diagonal M (y+z)+diagonal M y =
      diagonal M (z+z)-diagonal M z-diagonal M z+diagonal M 0 := by
    dsimp only [diagonal]
    rw [hM _ _ h3 h0 h4,hM _ _ h2 h0 h3,hM _ _ h0 h0 h1]
    ring
  simpa only [Q,map_add,map_sub] using congrArg (fun x => ZMod.toAddCircle x) hl

lemma diagonal_integrates {p : ℕ} (M : ZMod p → ZMod p) (h x : ZMod p)
    (hadd : M (h+x)=M h+M x) :
    -(M h*x+M x*h) = diagonal M h - diagonal M (h+x) + diagonal M x := by
  dsimp only [diagonal]
  rw [hadd]
  ring

def mask {G : Type*} [DecidableEq G] (B : Finset G) (w : G → ℂ) (x : G) : ℂ :=
  if x∈B then w x else 0

lemma norm_energy_mask {G : Type*} [Fintype G] [DecidableEq G]
    (B : Finset G) (w : G → ℂ) (hw : ∀ x∈B, ‖w x‖ ≤ 1) :
    (∑ x : G, ‖mask B w x‖^2) ≤ (B.card:ℝ) := by
  have he (x : G) : ‖mask B w x‖^2 = if x∈B then ‖w x‖^2 else 0 := by
    by_cases h : x∈B <;> simp [mask,h]
  simp_rw [he]
  rw [Finset.sum_ite_mem,Finset.univ_inter]
  calc
    _ ≤ ∑ _x ∈ B, (1:ℝ) := Finset.sum_le_sum (fun x hx => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hw x hx) 2)
    _ = _ := by simp

lemma fourier_of_mask_phase {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (B : Finset (ZMod p)) (w : ZMod p→ℂ) (M : ZMod p→ZMod p) (k : ZMod p) :
    fourier E (mask B (fun x => w x*E (diagonal M x))) k =
      ∑ x ∈ B, w x*E (diagonal M x+k*x) := by
  simp only [fourier,mask,ite_mul,zero_mul]
  rw [Finset.sum_ite_mem,Finset.univ_inter]
  simp only [E.map_add_eq_mul,mul_assoc]

/-- Last (already symmetrized) extraction step of the localized quadratic argument.
A common Q is supplied by the definitional diagonal, not by an analytic inverse assumption. -/
theorem symmetric_packet_pointwise_support {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z=1 → z=0) (hE : ∀ z, ‖E z‖=1)
    (M : ZMod p→ZMod p) (H B C : Finset (ZMod p)) (u v w : ZMod p→ℂ)
    (hC : ∀ h∈H, ∀ x∈B, h+x∈C)
    (hM : ∀ h∈H, ∀ x∈B, M (h+x)=M h+M x)
    (hu : ∀ h∈H, ‖u h‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) :
    ∃ k : ZMod p,
      ‖∑ h ∈ H, ∑ x ∈ B, u h*v (h+x)*w x*E (-(M h*x+M x*h))‖ ≤
        Real.sqrt ((H.card:ℝ)*(C.card:ℝ)) * ‖∑ x ∈ B, w x*E (diagonal M x+k*x)‖ := by
  let U := mask H (fun h => u h*E (diagonal M h))
  let V := mask C (fun t => v t*E (-(diagonal M t)))
  let W := mask B (fun x => w x*E (diagonal M x))
  have hsum : (∑ h : ZMod p, ∑ x : ZMod p, U h*V (h+x)*W x) =
      ∑ h ∈ H, ∑ x ∈ B, u h*v (h+x)*w x*E (-(M h*x+M x*h)) := by
    have hrew (h x : ZMod p) : U h*V (h+x)*W x =
        if h∈H then (if x∈B then u h*v (h+x)*w x*E (-(M h*x+M x*h)) else 0) else 0 := by
      by_cases hh : h∈H <;> by_cases hx : x∈B
      · simp only [U,V,W,mask,hh,hx,hC h hh x hx,if_pos]
        rw [diagonal_integrates M h x (hM h hh x hx),sub_eq_add_neg,E.map_add_eq_mul,E.map_add_eq_mul]
        ring
      · simp [U,W,mask,hh,hx]
      · simp [U,mask,hh]
      · simp [U,mask,hh]
    simp_rw [hrew,Finset.sum_ite_irrel]
    simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const_zero]
  have hUb : (∑ h : ZMod p, ‖U h‖^2) ≤ (H.card:ℝ) :=
    norm_energy_mask H _ (fun h hh => by simpa [norm_mul,hE] using hu h hh)
  have hVb : (∑ t : ZMod p, ‖V t‖^2) ≤ (C.card:ℝ) :=
    norm_energy_mask C _ (fun t ht => by simpa [norm_mul,hE] using hv t)
  obtain ⟨k,hk,hK⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun k => ‖fourier E W k‖) ⟨0,Finset.mem_univ _⟩
  refine ⟨k,?_⟩
  rw [← hsum,← fourier_of_mask_phase E B w M k]
  have hh := convolution_controls_by_fourier E he hE U V W ‖fourier E W k‖ (norm_nonneg _)
    (fun j => hK j (Finset.mem_univ _))
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.sqrt_le_sqrt (mul_le_mul hUb hVb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg H.card))

theorem symmetric_packet_pointwise {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z=1 → z=0) (hE : ∀ z, ‖E z‖=1)
    (M : ZMod p→ZMod p) (H B : Finset (ZMod p)) (u v w : ZMod p→ℂ)
    (hM : ∀ h∈H, ∀ x∈B, M (h+x)=M h+M x)
    (hu : ∀ h∈H, ‖u h‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) :
    ∃ k : ZMod p,
      ‖∑ h ∈ H, ∑ x ∈ B, u h*v (h+x)*w x*E (-(M h*x+M x*h))‖ ≤
        Real.sqrt ((H.card:ℝ)*(p:ℝ)) * ‖∑ x ∈ B, w x*E (diagonal M x+k*x)‖ := by
  simpa only [Finset.card_univ,ZMod.card] using
    symmetric_packet_pointwise_support E he hE M H B Finset.univ u v w
      (fun _ _ _ _ => Finset.mem_univ _) hM hu hv

/-- Weighted skew error, before any summation in the base point. -/
theorem skew_error_pointwise {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, ‖E z‖=1) (M : ZMod p→ZMod p) (H B : Finset (ZMod p))
    (u v w : ZMod p→ℂ) :
    ‖∑ h∈H, ∑ x∈B, u h*v (h+x)*w x*E (-(2*M h*x))‖ ≤
      ‖∑ h∈H, ∑ x∈B, u h*v (h+x)*w x*E (-(M h*x+M x*h))‖ +
      ∑ h∈H, ∑ x∈B, ‖u h*v (h+x)*w x‖ * ‖E (M x*h-M h*x)-1‖ := by
  let A (h x : ZMod p) := u h*v (h+x)*w x
  let B₁ (h x : ZMod p) := E (-(2*M h*x))
  let B₂ (h x : ZMod p) := E (-(M h*x+M x*h))
  let E₀ (h x : ZMod p) := E (M x*h-M h*x)-1
  have he (h x : ZMod p) : B₁ h x - B₂ h x = B₂ h x * E₀ h x := by
    dsimp only [B₁,B₂,E₀]
    rw [mul_sub,← E.map_add_eq_mul,mul_one]
    congr 2
    ring
  change ‖∑ h∈H, ∑ x∈B, A h x*B₁ h x‖ ≤
    ‖∑ h∈H, ∑ x∈B, A h x*B₂ h x‖ + ∑ h∈H, ∑ x∈B, ‖A h x‖*‖E₀ h x‖
  have hr : (∑ h∈H, ∑ x∈B, A h x*B₁ h x) =
      (∑ h∈H, ∑ x∈B, A h x*B₂ h x) +
      ∑ h∈H, ∑ x∈B, A h x*(B₁ h x-B₂ h x) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    abel
  rw [hr]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [he]
  simp only [norm_mul,B₂,hE,one_mul,le_refl]

set_option maxHeartbeats 2000000 in
/-- A localized twisted packet plus weighted skew control produces exactly the local
Fourier correlation of an integrated diagonal. All sums have counting normalization. -/
theorem extract_terminal_packet {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (Ω : Set (ZMod p)) (M : ZMod p→ZMod p) (hM : locallyAdditive Ω M)
    (H B : Finset (ZMod p)) (hH : H.Nonempty)
    (hHΩ : (H:Set (ZMod p)) ⊆ Ω) (hBΩ : (B:Set (ZMod p)) ⊆ Ω)
    (hplus : ∀ h∈H, ∀ x∈B, h+x∈Ω)
    (u v : ZMod p→ZMod p→ℂ) (f : ZMod p→ℂ)
    (hu : ∀ a h, h∈H → ‖u a h‖ ≤ 1) (hv : ∀ a t, ‖v a t‖ ≤ 1)
    (L b : ℝ) (hL : 0 < L) (hbudget : (p:ℝ) ≤ L^2*(H.card:ℝ))
    (hb : b*(p:ℝ)*(H.card:ℝ)*(B.card:ℝ) ≤
      ∑ a : ZMod p, ‖∑ h∈H, ∑ x∈B,
        u a h*v a (h+x)*f (a+x)*cycleChar χ (-(2*M h*x))‖)
    (hskew : (∑ a : ZMod p, ∑ h∈H, ∑ x∈B,
      ‖u a h*v a (h+x)*f (a+x)‖*‖cycleChar χ (M x*h-M h*x)-1‖) ≤
        b*(p:ℝ)*(H.card:ℝ)*(B.card:ℝ)/2) :
    ∃ ξ : ZMod p→ZMod p,
      (b/(2*L))*(p:ℝ)*(B.card:ℝ) ≤
        ∑ a : ZMod p, ‖∑ x ∈ B, f (a+x)*
          χ (ZMod.toAddCircle (diagonal M x)+ZMod.toAddCircle (ξ a*x))‖ := by
  classical
  let E : AddChar (ZMod p) ℂ := cycleChar χ
  have hE (x : ZMod p) : ‖E x‖=1 := norm_character χ hχ (ZMod.toAddCircle x)
  have he : ∀ z : ZMod p, E z=1 → z=0 := fun _ hz => cycleChar_primitive χ hχ hz
  have hdiag (h : ZMod p) (hh : h∈H) (x : ZMod p) (hx : x∈B) :
      M (h+x)=M h+M x := hM h x (hHΩ hh) (hBΩ hx) (hplus h hh x hx)
  have hchosen (a : ZMod p) : ∃ k : ZMod p,
      ‖∑ h∈H, ∑ x∈B, u a h*v a (h+x)*f (a+x)*E (-(M h*x+M x*h))‖ ≤
        Real.sqrt ((H.card:ℝ)*(p:ℝ))*‖∑ x∈B, f (a+x)*E (diagonal M x+k*x)‖ :=
    symmetric_packet_pointwise E he hE M H B (u a) (v a) (fun x => f (a+x)) hdiag (hu a) (hv a)
  choose ξ hξ using hchosen
  refine ⟨ξ,?_⟩
  let W := ∑ a : ZMod p, ‖∑ x∈B, f (a+x)*E (diagonal M x+ξ a*x)‖
  have hp : 0 < (p:ℝ) := by exact_mod_cast (NeZero.pos p)
  have hc : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  have hroot : Real.sqrt ((H.card:ℝ)*(p:ℝ)) ≤ L*(H.card:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hL.le hc.le)).1
    rw [Real.sq_sqrt (mul_nonneg hc.le hp.le),mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hbudget hc.le]
  have hRow (a : ZMod p) :
      ‖∑ h∈H, ∑ x∈B, u a h*v a (h+x)*f (a+x)*E (-(2*M h*x))‖ ≤
        L*(H.card:ℝ)*‖∑ x∈B, f (a+x)*E (diagonal M x+ξ a*x)‖+
          ∑ h∈H, ∑ x∈B, ‖u a h*v a (h+x)*f (a+x)‖*‖E (M x*h-M h*x)-1‖ := by
    refine (skew_error_pointwise E hE M H B (u a) (v a) (fun x => f (a+x))).trans ?_
    exact add_le_add ((hξ a).trans (mul_le_mul_of_nonneg_right hroot (norm_nonneg _))) le_rfl
  have hall := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) => hRow a)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hall
  have hb' := hb.trans hall
  simp only [← map_add]
  change (b/(2*L))*(p:ℝ)*(B.card:ℝ) ≤ W
  · apply le_of_mul_le_mul_left _ (mul_pos hL hc)
    have heq : (L*(H.card:ℝ))*((b/(2*L))*(p:ℝ)*(B.card:ℝ)) =
      b*(p:ℝ)*(H.card:ℝ)*(B.card:ℝ)/2 := by
      field_simp [hL.ne']
    rw [heq]
    linarith only [hb',hskew]

set_option maxHeartbeats 2000000 in
/-- Direct quantitative extraction from the symmetrized packet displayed in
Leng A.4. There is no separate unsymmetrized-packet assumption in this version. -/
theorem extract_symmetric_packet {p : ℕ} [NeZero p] (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (M : ZMod p→ZMod p) (H B C : Finset (ZMod p)) (hH : H.Nonempty)
    (hC : ∀ h∈H, ∀ x∈B, h+x∈C)
    (hM : ∀ h∈H, ∀ x∈B, M (h+x)=M h+M x)
    (u v : ZMod p→ZMod p→ℂ) (f : ZMod p→ℂ)
    (hu : ∀ a h, h∈H → ‖u a h‖ ≤ 1) (hv : ∀ a t, ‖v a t‖ ≤ 1)
    (L b : ℝ) (hL : 0 < L) (hbudget : (C.card:ℝ) ≤ L^2*(H.card:ℝ))
    (hb : b*(p:ℝ)*(H.card:ℝ)*(B.card:ℝ) ≤
      ∑ a : ZMod p, ‖∑ h∈H, ∑ x∈B,
        u a h*v a (h+x)*f (a+x)*cycleChar χ (-(M h*x+M x*h))‖) :
    ∃ ξ : ZMod p→ZMod p,
      (b/L)*(p:ℝ)*(B.card:ℝ) ≤
        ∑ a : ZMod p, ‖∑ x ∈ B, f (a+x)*
          χ (ZMod.toAddCircle (diagonal M x)+ZMod.toAddCircle (ξ a*x))‖ := by
  classical
  let E : AddChar (ZMod p) ℂ := cycleChar χ
  have hE (x : ZMod p) : ‖E x‖=1 := norm_character χ hχ (ZMod.toAddCircle x)
  have he : ∀ z : ZMod p, E z=1 → z=0 := fun _ hz => cycleChar_primitive χ hχ hz
  have hchosen (a : ZMod p) : ∃ k : ZMod p,
      ‖∑ h∈H, ∑ x∈B, u a h*v a (h+x)*f (a+x)*E (-(M h*x+M x*h))‖ ≤
        Real.sqrt ((H.card:ℝ)*(C.card:ℝ))*‖∑ x∈B, f (a+x)*E (diagonal M x+k*x)‖ :=
    symmetric_packet_pointwise_support E he hE M H B C (u a) (v a) (fun x => f (a+x))
      hC hM (hu a) (hv a)
  choose ξ hξ using hchosen
  refine ⟨ξ,?_⟩
  have hc : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  have hroot : Real.sqrt ((H.card:ℝ)*(C.card:ℝ)) ≤ L*(H.card:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hL.le hc.le)).1
    rw [Real.sq_sqrt (mul_nonneg hc.le (Nat.cast_nonneg _)),mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hbudget hc.le]
  have hrow (a : ZMod p) := (hξ a).trans (mul_le_mul_of_nonneg_right hroot (norm_nonneg _))
  have hall := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) => hrow a)
  rw [← Finset.mul_sum] at hall
  simp only [← map_add]
  change (b/L)*(p:ℝ)*(B.card:ℝ) ≤
    ∑ a : ZMod p, ‖∑ x ∈ B, f (a+x)*E (diagonal M x+ξ a*x)‖
  apply le_of_mul_le_mul_left _ (mul_pos hL hc)
  have hh : (L*(H.card:ℝ))*((b/L)*(p:ℝ)*(B.card:ℝ)) =
      b*(p:ℝ)*(H.card:ℝ)*(B.card:ℝ) := by
    field_simp [hL.ne']
  rw [hh]
  exact hb.trans hall

end Event142AnchoredTransport






/- Local proof component: Anchor. -/

open scoped BigOperators

namespace Event142AnchoredTransport

theorem exact_translate_partition {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H A K B : Finset G) (F : G → G → ℂ)
    (hA : ∀ t∈H, ∀ h∈K, t-h∈A) :
    ((K.card:ℂ)*(B.card:ℂ)) * (∑ t∈H, ∑ x : G, F t x) =
      ∑ a∈A, ∑ b : G, ∑ h∈K, ∑ x∈B,
        if a+h∈H then F (a+h) (b+x) else 0 := by
  classical
  let g (a b h x : G) : ℂ := if a+h∈H then F (a+h) (b+x) else 0
  change _ = ∑ a∈A, ∑ b : G, ∑ h∈K, ∑ x∈B, g a b h x
  have hfull : (∑ a∈A, ∑ b : G, ∑ h∈K, ∑ x∈B, g a b h x) =
      ∑ a : G, ∑ b : G, ∑ h∈K, ∑ x∈B, g a b h x := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro h hh
    apply Finset.sum_eq_zero
    intro x _
    have hnot : a+h∉H := fun ht => ha (by simpa using hA (a+h) ht h hh)
    simp [g,hnot]
  rw [hfull]
  have hswap : (∑ a : G, ∑ b : G, ∑ h∈K, ∑ x∈B, g a b h x) =
      ∑ h∈K, ∑ x∈B, ∑ a : G, ∑ b : G, g a b h x := by
    calc
      _ = ∑ a : G, ∑ h∈K, ∑ b : G, ∑ x∈B, g a b h x := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ h∈K, ∑ a : G, ∑ b : G, ∑ x∈B, g a b h x := Finset.sum_comm
      _ = ∑ h∈K, ∑ a : G, ∑ x∈B, ∑ b : G, g a b h x := by
        apply Finset.sum_congr rfl
        intro h _
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h _
        exact Finset.sum_comm
  rw [hswap]
  have hh (h x : G) : (∑ a : G, ∑ b : G, g a b h x) = ∑ t∈H, ∑ y : G, F t y := by
    have hR (v : G) (f : G → ℂ) : (∑ z : G, f (z+v)) = ∑ z : G, f z := by
      exact Equiv.sum_comp (Equiv.addRight v) f
    simp only [g,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp_rw [hR x (F (_+h))]
    rw [hR h (fun t => if t∈H then ∑ y : G, F t y else 0)]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  simp_rw [hh]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

theorem anchor_packet {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (M : ZMod p → ZMod p) (H A K B : Finset (ZMod p))
    (u v f : ZMod p → ℂ)
    (hA : ∀ t∈H, ∀ h∈K, t-h∈A)
    (hadd : ∀ a∈A, ∀ h∈K, a+h∈H → M (a+h)=M a+M h) :
    ((K.card:ℂ)*(B.card:ℂ)) *
      (∑ t∈H, ∑ x : ZMod p, u t*v (t+x)*f x*E (-(2*M t*x))) =
      ∑ a∈A, ∑ b : ZMod p, ∑ h∈K, ∑ x∈B,
        mask H u (a+h)*E (-(2*M (a+h)*b))*v (a+b+(h+x))*
          (f (b+x)*E (-(2*M a*x)))*E (-(2*M h*x)) := by
  rw [exact_translate_partition H A K B _ hA]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro x _
  by_cases ht : a+h∈H
  · simp only [ht,if_true,mask]
    have hs : (a+h)+(b+x)=a+b+(h+x) := by abel
    have he : -(2*M (a+h)*(b+x)) = -(2*M (a+h)*b) + -(2*M a*x) + -(2*M h*x) := by
      rw [hadd a ha h hh ht]
      ring
    rw [hs,he,E.map_add_eq_mul,E.map_add_eq_mul]
    ring
  · simp [ht,mask]

theorem anchor_unsym_controls_fourier {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z=1 → z=0) (hE : ∀ z, ‖E z‖=1)
    (M : ZMod p → ZMod p) (H A K B C : Finset (ZMod p))
    (u v f : ZMod p → ℂ) (ε : ℝ)
    (hA : ∀ t∈H, ∀ h∈K, t-h∈A)
    (hadd : ∀ a∈A, ∀ h∈K, a+h∈H → M (a+h)=M a+M h)
    (hC : ∀ h∈K, ∀ x∈B, h+x∈C)
    (hM : ∀ h∈K, ∀ x∈B, M (h+x)=M h+M x)
    (hu : ∀ t∈H, ‖u t‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hskew : ∀ h∈K, ∀ x∈B, ‖E (M x*h-M h*x)-1‖ ≤ ε) :
    ∃ ξ : ZMod p → ZMod p,
      (K.card:ℝ)*(B.card:ℝ) * ‖∑ t∈H, ∑ x : ZMod p, u t*v (t+x)*f x*E (-(2*M t*x))‖ ≤
        (A.card:ℝ) * (Real.sqrt ((K.card:ℝ)*(C.card:ℝ)) *
          (∑ b : ZMod p, ‖∑ x∈B, f (b+x)*E (diagonal M x+ξ b*x)‖) +
          (p:ℝ)*(K.card:ℝ)*(B.card:ℝ)*ε) := by
  classical
  let U (a b h : ZMod p) := mask H u (a+h)*E (-(2*M (a+h)*b))
  let V (a b t : ZMod p) := v (a+b+t)
  let W (a b x : ZMod p) := f (b+x)*E (-(2*M a*x))
  let R (a b : ZMod p) := ∑ h∈K, ∑ x∈B,
    U a b h*V a b (h+x)*W a b x*E (-(2*M h*x))
  let Q (b k : ZMod p) := ‖∑ x∈B, f (b+x)*E (diagonal M x+k*x)‖
  have hchosen (b : ZMod p) : ∃ k, ∀ j, Q b j ≤ Q b k := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) (Q b)
      ⟨0,Finset.mem_univ _⟩
    exact ⟨k,fun j => hk j (Finset.mem_univ _)⟩
  choose ξ hξ using hchosen
  use ξ
  have hU (a b h : ZMod p) : ‖U a b h‖ ≤ 1 := by
    dsimp [U]
    rw [norm_mul,hE,mul_one]
    by_cases ht : a+h∈H <;> simp [mask,ht,hu]
  have hV (a b x : ZMod p) : ‖V a b x‖ ≤ 1 := hv _
  have hW (a b x : ZMod p) : ‖W a b x‖ ≤ 1 := by simpa [W,norm_mul,hE] using hf (b+x)
  have hr (a b : ZMod p) : ‖R a b‖ ≤
      Real.sqrt ((K.card:ℝ)*(C.card:ℝ))*Q b (ξ b) + (K.card:ℝ)*(B.card:ℝ)*ε := by
    change ‖∑ h∈K, ∑ x∈B, U a b h*V a b (h+x)*W a b x*E (-(2*M h*x))‖ ≤ _
    refine (skew_error_pointwise E hE M K B (U a b) (V a b) (W a b)).trans ?_
    apply add_le_add
    · obtain ⟨k,hk⟩ := symmetric_packet_pointwise_support E he hE M K B C
        (U a b) (V a b) (W a b) hC hM (fun h _ => hU a b h) (hV a b)
      refine hk.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have hrewrite : (∑ x∈B, W a b x*E (diagonal M x+k*x)) =
          ∑ x∈B, f (b+x)*E (diagonal M x+(k-2*M a)*x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [W]
        rw [mul_assoc,← E.map_add_eq_mul]
        congr 2
        ring
      rw [hrewrite]
      exact hξ b (k-2*M a)
    · calc
        _ ≤ ∑ h∈K, ∑ x∈B, ε := by
          apply Finset.sum_le_sum
          intro h hh
          apply Finset.sum_le_sum
          intro x hx
          have hnorm : ‖U a b h*V a b (h+x)*W a b x‖ ≤ 1 := by
            rw [norm_mul,norm_mul]
            exact mul_le_one₀ (mul_le_one₀ (hU a b h) (norm_nonneg _) (hV a b (h+x)))
              (norm_nonneg _) (hW a b x)
          exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans (hskew h hh x hx)
        _ = _ := by simp [mul_assoc]
  have hlocal := anchor_packet E M H A K B u v f hA hadd
  change _ = ∑ a∈A, ∑ b : ZMod p, R a b at hlocal
  have hnorm := congrArg (norm : ℂ → ℝ) hlocal
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at hnorm
  rw [hnorm]
  calc
    _ ≤ ∑ a∈A, ∑ b : ZMod p, ‖R a b‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => norm_sum_le _ _))
    _ ≤ ∑ a∈A, ∑ b : ZMod p,
        (Real.sqrt ((K.card:ℝ)*(C.card:ℝ))*Q b (ξ b) + (K.card:ℝ)*(B.card:ℝ)*ε) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hr a b))
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        nsmul_eq_mul,Finset.card_univ,ZMod.card,Q]
      ring

theorem global_packet_of_derivative_rows {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, ‖E z‖=1) (M : ZMod p→ZMod p) (H : Finset (ZMod p))
    (ν : ZMod p) (f g : ZMod p→ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ u v : ZMod p→ℂ, (∀ h∈H, ‖u h‖ ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
      (∑ h∈H, ‖∑ x : ZMod p, f x*g (h+x)*E (-((ν+2*M h)*x))‖) =
       ‖∑ h∈H, ∑ x : ZMod p, u h*v (h+x)*f x*E (-(2*M h*x))‖ := by
  let R (h : ZMod p) := ∑ x : ZMod p, f x*g (h+x)*E (-((ν+2*M h)*x))
  let phase (z : ℂ) := star z/(‖z‖:ℂ)
  have hp (z : ℂ) : ‖phase z‖ ≤ 1 := by
    by_cases hz : z=0
    · simp [phase,hz]
    · simp [phase,Complex.norm_real,norm_ne_zero_iff.mpr hz]
  have hR (z : ℂ) : phase z*z=(‖z‖:ℂ) := by
    by_cases hz : z=0
    · simp [phase,hz]
    · have h0 : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      unfold phase
      apply (div_mul_eq_mul_div _ _ _).trans
      apply (div_eq_iff h0).2
      rw [mul_comm (star z) z]
      change z * (starRingEnd ℂ) z = _
      rw [Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq,pow_two,Complex.ofReal_mul]
  let u (h : ZMod p) := phase (R h)*E (ν*h)
  let v (x : ZMod p) := g x*E (-(ν*x))
  refine ⟨u,v,fun h _ => by simpa [u,norm_mul,hE] using hp (R h),
    fun x => by simpa [v,norm_mul,hE] using hg x,?_⟩
  have he (h x : ZMod p) :
      ν*h + -(ν*(h+x)) + -(2*M h*x) = -((ν+2*M h)*x) := by ring
  have hrow (h : ZMod p) :
      (∑ x : ZMod p, u h*v (h+x)*f x*E (-(2*M h*x))) = phase (R h)*R h := by
    dsimp [R]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [u,v]
    rw [← he,E.map_add_eq_mul,E.map_add_eq_mul]
    ring
  simp_rw [hrow,hR]
  rw [← Complex.ofReal_sum,Complex.norm_real]
  change (∑ h∈H, ‖R h‖) = |∑ h∈H, ‖R h‖|
  exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm

theorem anchor_quantitative {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (he : ∀ z, E z=1 → z=0) (hE : ∀ z, ‖E z‖=1)
    (M : ZMod p → ZMod p) (H A K B C : Finset (ZMod p))
    (u v f : ZMod p → ℂ) (b D L : ℝ)
    (hD : 0 < D) (hL : 0 < L) (hH : H.Nonempty) (hK : K.Nonempty) (hB : B.Nonempty)
    (hDcard : (A.card:ℝ) ≤ D*(H.card:ℝ)) (hLcard : (C.card:ℝ) ≤ L^2*(K.card:ℝ))
    (hA : ∀ t∈H, ∀ h∈K, t-h∈A)
    (hadd : ∀ a∈A, ∀ h∈K, a+h∈H → M (a+h)=M a+M h)
    (hC : ∀ h∈K, ∀ x∈B, h+x∈C)
    (hM : ∀ h∈K, ∀ x∈B, M (h+x)=M h+M x)
    (hu : ∀ t∈H, ‖u t‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hb : b*(p:ℝ)*(H.card:ℝ) ≤ ‖∑ t∈H, ∑ x : ZMod p,
      u t*v (t+x)*f x*E (-(2*M t*x))‖)
    (hskew : ∀ h∈K, ∀ x∈B, ‖E (M x*h-M h*x)-1‖ ≤ b/(2*D)) :
    ∃ ξ : ZMod p → ZMod p,
      b/(2*D*L)*(p:ℝ)*(B.card:ℝ) ≤
        ∑ a : ZMod p, ‖∑ x∈B, f (a+x)*E (diagonal M x+ξ a*x)‖ := by
  obtain ⟨ξ,hξ⟩ := anchor_unsym_controls_fourier E he hE M H A K B C u v f (b/(2*D))
    hA hadd hC hM hu hv hf hskew
  refine ⟨ξ,?_⟩
  let Q := ∑ a : ZMod p, ‖∑ x∈B, f (a+x)*E (diagonal M x+ξ a*x)‖
  change _ ≤ Q
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hK0 : 0 < (K.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hK
  have hB0 : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have hε : 0 ≤ b/(2*D) := by
    obtain ⟨h,hh⟩ := hK
    obtain ⟨x,hx⟩ := hB
    exact (norm_nonneg _).trans (hskew h hh x hx)
  have hroot : Real.sqrt ((K.card:ℝ)*(C.card:ℝ)) ≤ L*(K.card:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hL.le hK0.le)).1
    rw [Real.sq_sqrt (mul_nonneg hK0.le (Nat.cast_nonneg _)),mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hLcard hK0.le]
  have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hK0.le hB0.le)
  have h2 := mul_le_mul_of_nonneg_right hDcard
    (show 0 ≤ Real.sqrt ((K.card:ℝ)*(C.card:ℝ))*Q +
            (p:ℝ)*(K.card:ℝ)*(B.card:ℝ)*(b/(2*D)) by positivity)
  have h3 := mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right hroot hQ)
      ((p:ℝ)*(K.card:ℝ)*(B.card:ℝ)*(b/(2*D)))) (mul_nonneg hD.le (Nat.cast_nonneg H.card))
  change _ ≤ _ * (_ * Q + _) at hξ
  have hall := h1.trans (hξ.trans (h2.trans h3))
  have hH0 : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  apply le_of_mul_le_mul_left _ (show 0 < D*(H.card:ℝ)*(L*(K.card:ℝ)) by positivity)
  have hscale : D*(H.card:ℝ)*(L*(K.card:ℝ))*(b/(2*D*L)*(p:ℝ)*(B.card:ℝ)) =
    b*(p:ℝ)*(H.card:ℝ)*(K.card:ℝ)*(B.card:ℝ)/2 := by
    field_simp [hD.ne',hL.ne']
  rw [hscale]
  have herror : D*(H.card:ℝ)*((p:ℝ)*(K.card:ℝ)*(B.card:ℝ)*(b/(2*D))) =
    b*(p:ℝ)*(H.card:ℝ)*(K.card:ℝ)*(B.card:ℝ)/2 := by
    field_simp [hD.ne']
  rw [mul_add,herror] at hall
  linarith only [hall]


end Event142AnchoredTransport


/- Local proof component: Alternating. -/

open scoped BigOperators ComplexConjugate

namespace Event142AnchoredTransport

theorem cauchy_expand_square {G : Type*} (H B : Finset G) (u : G → ℂ) (T : G → G → ℂ)
    (hu : ∀ h∈H, ‖u h‖ ≤ 1) :
    ‖∑ h∈H, u h*(∑ x∈B, T h x)‖^2 ≤
      (H.card:ℝ)*‖∑ h∈H, ∑ x∈B, ∑ y∈B, T h x*conj (T h y)‖ := by
  let t (h : G) := ∑ x∈B, T h x
  have hnorm : ‖∑ h∈H, u h*t h‖ ≤ ∑ h∈H, ‖t h‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro h hh
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu h hh)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun h => ‖t h‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hcs
  have hexp : (∑ h∈H, ∑ x∈B, ∑ y∈B, T h x*conj (T h y)) =
      ((∑ h∈H, ‖t h‖^2 : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,← map_sum]
    change t h*conj (t h)=_
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [hexp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

def alternFactor {p : ℕ} (E : AddChar (ZMod p) ℂ) (M : ZMod p→ZMod p)
    (v w : ZMod p→ℂ) (z x : ZMod p) : ℂ :=
  conj (v (z-x))*w x*E (2*(diagonal M x-M z*x))

lemma alternating_term {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, ‖E z‖=1) (M : ZMod p→ZMod p)
    (v w : ZMod p→ℂ) (h x y : ZMod p)
    (hM : M (h+(x+y))=M h+M x+M y) :
    (v (h+x)*w x*E (-(2*M h*x))) * conj (v (h+y)*w y*E (-(2*M h*y))) =
      alternFactor E M v w (h+(x+y)) x * conj (alternFactor E M v w (h+(x+y)) y) *
        E (-(2*skew M x y)) := by
  dsimp only [alternFactor]
  simp only [map_mul,conj_char_eq E hE,starRingEnd_self_apply]
  have hx : h+(x+y)-x=h+y := by abel
  have hy : h+(x+y)-y=h+x := by abel
  rw [hx,hy]
  have he : -(2*M h*x) + -(-(2*M h*y)) =
      2*(diagonal M x-M (h+(x+y))*x) + -(2*(diagonal M y-M (h+(x+y))*y)) + -(2*skew M x y) := by
    rw [hM]
    dsimp [diagonal,skew]
    ring
  have k := congrArg (fun t => E t) he
  simp only [E.map_add_eq_mul] at k
  linear_combination (v (h+x)*w x*conj (v (h+y))*conj (w y))*k

theorem alternating_shear {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, ‖E z‖=1) (M : ZMod p→ZMod p) (H B : Finset (ZMod p))
    (v w : ZMod p→ℂ)
    (hM : ∀ h∈H, ∀ x∈B, ∀ y∈B, M (h+(x+y))=M h+M x+M y) :
    (∑ h∈H, ∑ x∈B, ∑ y∈B,
      (v (h+x)*w x*E (-(2*M h*x))) * conj (v (h+y)*w y*E (-(2*M h*y)))) =
      ∑ x∈B, ∑ y∈B, ∑ z : ZMod p,
        if z-(x+y)∈H then alternFactor E M v w z x*conj (alternFactor E M v w z y)*
          E (-(2*skew M x y)) else 0 := by
  let L h x y := (v (h+x)*w x*E (-(2*M h*x))) * conj (v (h+y)*w y*E (-(2*M h*y)))
  let R z x y := alternFactor E M v w z x*conj (alternFactor E M v w z y)*E (-(2*skew M x y))
  change (∑ h∈H, ∑ x∈B, ∑ y∈B, L h x y) = ∑ x∈B, ∑ y∈B, ∑ z : ZMod p,
    if z-(x+y)∈H then R z x y else 0
  have hswap : (∑ h∈H, ∑ x∈B, ∑ y∈B, L h x y)=
      ∑ x∈B, ∑ y∈B, ∑ h∈H, L h x y := by
    calc
      _ = ∑ x∈B, ∑ h∈H, ∑ y∈B, L h x y := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Equiv.sum_comp (Equiv.addRight (x+y))]
  change _ = ∑ h : ZMod p, if h+(x+y)-(x+y)∈H then R (h+(x+y)) x y else 0
  simp only [add_sub_cancel_right,Finset.sum_ite_mem,Finset.univ_inter]
  exact Finset.sum_congr rfl (fun h hh => alternating_term E hE M v w h x y (hM h hh x hx y hy))

theorem mask_sum_boundary {G : Type*} [Fintype G] [DecidableEq G]
    (A C : Finset G) (F : G→ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) :
    ‖(∑ z∈A, F z)-(∑ z∈C,F z)‖ ≤ ((A\C).card:ℝ)+((C\A).card:ℝ) := by
  classical
  have hmask (S : Finset G) : (∑ z : G, mask S F z) = ∑ z∈S, F z := by
    simp only [mask,Finset.sum_ite_mem,Finset.univ_inter]
  rw [← hmask A,← hmask C,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hw (z : G) : ‖mask A F z-mask C F z‖ ≤
      (if z∈A\C then (1:ℝ) else 0)+(if z∈C\A then (1:ℝ) else 0) := by
    by_cases ha : z∈A <;> by_cases hc : z∈C <;> simp [mask,ha,hc,hF]
  apply (Finset.sum_le_sum (fun z _ => hw z)).trans
  simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one,le_refl]

theorem alternating_packet_with_explicit_boundary {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, ‖E z‖=1) (M : ZMod p→ZMod p) (H B : Finset (ZMod p))
    (u v w : ZMod p→ℂ) (e : ℝ)
    (hu : ∀ h∈H, ‖u h‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) (hw : ∀ x∈B, ‖w x‖ ≤ 1)
    (hM : ∀ h∈H, ∀ x∈B, ∀ y∈B, M (h+(x+y))=M h+M x+M y)
    (hbd : ∀ x∈B, ∀ y∈B,
      let C := H.map (Equiv.addRight (x+y)).toEmbedding
      ((C\H).card:ℝ)+((H\C).card:ℝ) ≤ e) :
    ‖∑ h∈H, ∑ x∈B, u h*v (h+x)*w x*E (-(2*M h*x))‖^2 ≤
      (H.card:ℝ)*((∑ z∈H, ‖∑ x∈B, ∑ y∈B,
        alternFactor E M v w z x*conj (alternFactor E M v w z y)*E (-(2*skew M x y))‖)
        +(B.card:ℝ)^2*e) := by
  classical
  let T (h x : ZMod p) := v (h+x)*w x*E (-(2*M h*x))
  let R (z x y : ZMod p) := alternFactor E M v w z x*conj (alternFactor E M v w z y)*
    E (-(2*skew M x y))
  have hl : (∑ h∈H, ∑ x∈B, u h*v (h+x)*w x*E (-(2*M h*x))) =
      ∑ h∈H, u h*(∑ x∈B, T h x) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [T]
    ring
  rw [hl]
  refine (cauchy_expand_square H B u T hu).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg H.card))
  have hshear := alternating_shear E hE M H B v w hM
  change (∑ h∈H, ∑ x∈B, ∑ y∈B, T h x*conj (T h y)) =
    ∑ x∈B, ∑ y∈B, ∑ z : ZMod p, if z-(x+y)∈H then R z x y else 0 at hshear
  rw [hshear]
  let P (x y : ZMod p) : ℂ := ∑ z : ZMod p, if z-(x+y)∈H then R z x y else 0
  let Q (x y : ZMod p) : ℂ := ∑ z∈H, R z x y
  change ‖∑ x∈B, ∑ y∈B, P x y‖ ≤ (∑ z∈H, ‖∑ x∈B, ∑ y∈B, R z x y‖)+(B.card:ℝ)^2*e
  have hc (x y : ZMod p) (hx : x∈B) (hy : y∈B) : ‖P x y-Q x y‖ ≤ e := by
    let C := H.map (Equiv.addRight (x+y)).toEmbedding
    have hc_mem (z : ZMod p) : z-(x+y)∈H ↔ z∈C := by
      constructor
      · intro hz
        exact Finset.mem_map.mpr ⟨z-(x+y),hz,by change z-(x+y)+(x+y)=z; exact sub_add_cancel z (x+y)⟩
      · intro hz
        obtain ⟨a,ha,haz⟩ := Finset.mem_map.mp hz
        change a+(x+y)=z at haz
        rw [← haz,add_sub_cancel_right]
        exact ha
    have hP : P x y=∑ z∈C, R z x y := by
      simp only [P,hc_mem,Finset.sum_ite_mem,Finset.univ_inter]
    rw [hP]
    apply (mask_sum_boundary C H (fun z => R z x y) ?_).trans (hbd x hx y hy)
    intro z
    have hX (a : ZMod p) (ha : a∈B) : ‖alternFactor E M v w z a‖ ≤ 1 := by
      simp only [alternFactor,norm_mul,Complex.norm_conj,hE,mul_one]
      exact mul_le_one₀ (hv _) (norm_nonneg _) (hw a ha)
    simp only [R,norm_mul,Complex.norm_conj,hE,mul_one]
    exact mul_le_one₀ (hX x hx) (norm_nonneg _) (hX y hy)
  have hsplit : (∑ x∈B, ∑ y∈B, P x y) =
      (∑ x∈B, ∑ y∈B, Q x y)+(∑ x∈B, ∑ y∈B, (P x y-Q x y)) := by
    simp_rw [Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hswap : (∑ x∈B, ∑ y∈B, Q x y) = ∑ z∈H, ∑ x∈B, ∑ y∈B, R z x y := by
      calc
        _ = ∑ x∈B, ∑ z∈H, ∑ y∈B, R z x y := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    exact norm_sum_le _ _
  · calc
      _ ≤ ∑ x∈B, ∑ y∈B, ‖P x y-Q x y‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => norm_sum_le _ _))
      _ ≤ ∑ x∈B, ∑ y∈B, e :=
        Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hc x y hx hy))
      _ = _ := by simp [pow_two,mul_assoc]

theorem localize_x_before_alternation {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, ‖E z‖=1) (M : ZMod p→ZMod p) (H B : Finset (ZMod p))
    (u v w : ZMod p→ℂ) (hu : ∀ h∈H, ‖u h‖ ≤ 1) :
    ∃ (b : ZMod p) (u' : ZMod p→ℂ), (∀ h∈H, ‖u' h‖ ≤ 1) ∧
      (B.card:ℝ)*‖∑ h∈H, ∑ x : ZMod p, u h*v (h+x)*w x*E (-(2*M h*x))‖ ≤
        (p:ℝ)*‖∑ h∈H, ∑ x∈B, u' h*v (b+(h+x))*w (b+x)*E (-(2*M h*x))‖ := by
  classical
  let F (h x : ZMod p) := u h*v (h+x)*w x*E (-(2*M h*x))
  let X (b h : ZMod p) := u h*E (-(2*M h*b))
  let R (b : ZMod p) := ∑ h∈H, ∑ x∈B, X b h*v (b+(h+x))*w (b+x)*E (-(2*M h*x))
  have hp := exact_translate_partition H H ({0}:Finset (ZMod p)) B F
    (by intro h hh s hs; simpa [(Finset.mem_singleton.mp hs)] using hh)
  simp only [Finset.card_singleton,Nat.cast_one,one_mul,Finset.sum_singleton,add_zero] at hp
  have hp' : (B.card:ℂ)*(∑ h∈H, ∑ x : ZMod p, F h x) = ∑ b : ZMod p, R b := by
    rw [hp,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro x _
    change (if h∈H then F h (b+x) else 0) = _
    rw [if_pos hh]
    dsimp only [F,R,X]
    rw [show h+(b+x)=b+(h+x) by abel,
        show -(2*M h*(b+x))=-(2*M h*b)+ -(2*M h*x) by ring,E.map_add_eq_mul]
    ring
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun b => ‖R b‖) ⟨0,Finset.mem_univ _⟩
  refine ⟨b,X b,fun h hh => by simpa [X,norm_mul,hE] using hu h hh,?_⟩
  change _ ≤ (p:ℝ)*‖R b‖
  have hnorm := congrArg (norm : ℂ → ℝ) hp'
  rw [norm_mul,Complex.norm_natCast] at hnorm
  rw [show (∑ h∈H, ∑ x : ZMod p, u h*v (h+x)*w x*E (-(2*M h*x))) =
      ∑ h∈H, ∑ x : ZMod p, F h x from rfl,hnorm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _y : ZMod p, ‖R b‖ := Finset.sum_le_sum hb
    _ = _ := by simp [ZMod.card]

theorem exists_alternating_packet {p : ℕ} [NeZero p] (E : AddChar (ZMod p) ℂ)
    (hE : ∀ z, ‖E z‖=1) (M : ZMod p→ZMod p) (H B : Finset (ZMod p))
    (u v w : ZMod p→ℂ) (β : ℝ) (hβ : 0 ≤ β) (hH : H.Nonempty)
    (hu : ∀ h∈H, ‖u h‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) (hw : ∀ x∈B, ‖w x‖ ≤ 1)
    (hM : ∀ h∈H, ∀ x∈B, ∀ y∈B, M (h+(x+y))=M h+M x+M y)
    (hbd : ∀ x∈B, ∀ y∈B,
      let C := H.map (Equiv.addRight (x+y)).toEmbedding
      ((C\H).card:ℝ)+((H\C).card:ℝ) ≤ β^2*(H.card:ℝ)/2)
    (hc : β*(H.card:ℝ)*(B.card:ℝ) ≤ ‖∑ h∈H, ∑ x∈B, u h*v (h+x)*w x*E (-(2*M h*x))‖) :
    ∃ a : ZMod p→ℂ, (∀ x∈B, ‖a x‖ ≤ 1) ∧
      β^2/2*(B.card:ℝ)^2 ≤
        ‖∑ x∈B, ∑ y∈B, a x*conj (a y)*E (-(2*skew M x y))‖ := by
  classical
  have hc2 := pow_le_pow_left₀
    (show 0 ≤ β*(H.card:ℝ)*(B.card:ℝ) by positivity) hc 2
  have h := hc2.trans (alternating_packet_with_explicit_boundary E hE M H B u v w _
    hu hv hw hM hbd)
  let A (z : ZMod p) := ‖∑ x∈B, ∑ y∈B, alternFactor E M v w z x*
    conj (alternFactor E M v w z y)*E (-(2*skew M x y))‖
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image H A hH
  have hsum : (∑ y∈H, A y) ≤ (H.card:ℝ)*A z := by
    calc
      _ ≤ ∑ _y∈H, A z := Finset.sum_le_sum hmax
      _ = _ := by simp
  have hH0 : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  have hi := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left hsum ((B.card:ℝ)^2*(β^2*(H.card:ℝ)/2))) hH0.le)
  refine ⟨alternFactor E M v w z, ?_,?_⟩
  · intro x hx
    simp only [alternFactor,norm_mul,Complex.norm_conj,hE,mul_one]
    exact mul_le_one₀ (hv _) (norm_nonneg _) (hw x hx)
  · change _ ≤ A z
    apply le_of_mul_le_mul_left _ (mul_pos hH0 hH0)
    linarith only [hi]


end Event142AnchoredTransport


/- Local proof component: FiniteBohr. -/

open scoped BigOperators

namespace Event142BohrRegularityFree

noncomputable def bohr {p : ℕ} [NeZero p] (F : Finset (ZMod p)) (r : ℝ) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun x => ∀ s ∈ F, ‖ZMod.toAddCircle (s*x)‖ < r

lemma card_nat_window (T : Finset ℕ) (A B : ℝ) (hAB : A ≤ B)
    (ht : ∀ x ∈ T, A ≤ (x:ℝ) ∧ (x:ℝ) ≤ B) : (T.card:ℝ) ≤ B-A+1 := by
  classical
  by_cases h : T.Nonempty
  · let lo := T.min' h
    let hi := T.max' h
    have hlo : lo ∈ T := Finset.min'_mem _ _
    have hhi : hi ∈ T := Finset.max'_mem _ _
    have hle : lo ≤ hi := Finset.min'_le _ _ hhi
    have hsub : T ⊆ Finset.Icc lo hi := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcr : (T.card:ℝ) ≤ ((hi + 1 - lo : ℕ):ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (show lo ≤ hi+1 by omega), Nat.cast_add, Nat.cast_one] at hcr
    linarith only [hcr, (ht lo hlo).1, (ht hi hhi).2]
  · have hz := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hz]
    linarith

lemma card_val_window {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s ≠ 0)
    (A B : ℝ) (hAB : A ≤ B) :
    ((Finset.univ.filter (fun x : ZMod p => A ≤ (s*x).val ∧ ((s*x).val:ℝ) ≤ B)).card:ℝ)
      ≤ B-A+1 := by
  classical
  let U := Finset.univ.filter (fun x : ZMod p => A ≤ (s*x).val ∧ ((s*x).val:ℝ) ≤ B)
  let T := U.image (fun x => (s*x).val)
  have hsval : 0 < s.val := Nat.pos_of_ne_zero (fun hz => hs ((ZMod.val_eq_zero s).mp hz))
  have hcop : s.val.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hsval (ZMod.val_lt s))).symm
  have hinv : s*s⁻¹ = 1 := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.coe_mul_inv_eq_one s.val hcop)
  have hunit : IsUnit s := isUnit_iff_exists_inv.mpr ⟨s⁻¹,hinv⟩
  have hinj : Function.Injective (fun x : ZMod p => (s*x).val) :=
    fun _ _ h => hunit.mul_left_cancel (ZMod.val_injective p h)
  have hc : T.card = U.card := Finset.card_image_of_injective _ hinj
  rw [show (Finset.univ.filter (fun x : ZMod p => A ≤ (s*x).val ∧ ((s*x).val:ℝ) ≤ B)).card =
    T.card by exact hc.symm]
  apply card_nat_window T A B hAB
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hy).2

lemma circle_norm_min {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ‖ZMod.toAddCircle x‖ = min ((x.val:ℝ)/p) (1-(x.val:ℝ)/p) := by
  rw [ZMod.toAddCircle_apply]
  let a := (x.val:ℝ)/p
  change ‖(a : AddCircle (1:ℝ))‖ = min a (1-a)
  have hpR : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hpR.le
  have ha1 : a < 1 := (div_lt_one hpR).2 (by exact_mod_cast ZMod.val_lt x)
  by_cases hh : a ≤ 1/2
  · have hv : |a| ≤ (|1|:ℝ)/2 := by simpa [abs_of_nonneg ha0] using hh
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hv, abs_of_nonneg ha0, min_eq_left (by linarith)]
  · have he : (a : AddCircle (1:ℝ)) = ((a-1 : ℝ) : AddCircle (1:ℝ)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hv : |a-1| ≤ (|1|:ℝ)/2 := by
      rw [abs_of_nonpos (by linarith only [ha1])]
      norm_num
      linarith only [not_le.mp hh]
    rw [he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hv, abs_of_nonpos (by linarith only [ha1]),
      min_eq_right (by linarith only [not_le.mp hh])]
    ring

lemma card_boundary {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s≠0) (r u : ℝ)
    (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun x : ZMod p => r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧
      ‖ZMod.toAddCircle (s*x)‖ < r)).card:ℝ) ≤ 2*((p:ℝ)*u+1) := by
  classical
  have hpR : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let L := Finset.univ.filter (fun x : ZMod p =>
    (r-u)*(p:ℝ) ≤ ((s*x).val:ℝ) ∧ ((s*x).val:ℝ) ≤ r*(p:ℝ))
  let R := Finset.univ.filter (fun x : ZMod p =>
    (1-r)*(p:ℝ) ≤ ((s*x).val:ℝ) ∧ ((s*x).val:ℝ) ≤ (1-r+u)*(p:ℝ))
  have hL : (L.card:ℝ) ≤ r*(p:ℝ)-(r-u)*(p:ℝ)+1 :=
    card_val_window s hs _ _ (mul_le_mul_of_nonneg_right (by linarith) hpR.le)
  have hR : (R.card:ℝ) ≤ (1-r+u)*(p:ℝ)-(1-r)*(p:ℝ)+1 :=
    card_val_window s hs _ _ (mul_le_mul_of_nonneg_right (by linarith) hpR.le)
  have hsub : (Finset.univ.filter (fun x : ZMod p => r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧
        ‖ZMod.toAddCircle (s*x)‖ < r)) ⊆ L ∪ R := by
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    rw [circle_norm_min] at hh
    let a := ((s*x).val:ℝ)/(p:ℝ)
    change r-u ≤ min a (1-a) ∧ min a (1-a) < r at hh
    by_cases ha : a ≤ 1-a
    · rw [min_eq_left ha] at hh
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (le_div_iff₀ hpR).1 hh.1, (div_le_iff₀ hpR).1 hh.2.le⟩
    · rw [min_eq_right (not_le.mp ha).le] at hh
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_div_iff₀ hpR).1 ?_,
        (div_le_iff₀ hpR).1 ?_⟩
      · change 1-r ≤ a
        linarith only [hh.2]
      · change a ≤ 1-r+u
        linarith only [hh.1]
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
  have h2 : (↑(Finset.univ.filter (fun x : ZMod p => r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧
      ‖ZMod.toAddCircle (s*x)‖ < r)).card:ℝ) ≤ (L.card:ℝ)+(R.card:ℝ) := by exact_mod_cast h
  nlinarith only [hL,hR,h2]

/-- No regularity of the radius is needed for this absolute boundary estimate. -/
theorem translated_bohr_boundary {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p))
    (r u : ℝ) (hr : 0 < r) (hu : 0 ≤ u) (t : ZMod p)
    (ht : ∀ s ∈ F, ‖ZMod.toAddCircle (s*t)‖ < u) :
    let B := bohr F r
    let C := B.map (Equiv.addRight t).toEmbedding
    ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ 4*(F.card:ℝ)*((p:ℝ)*u+1) := by
  classical
  let B := bohr F r
  let C := B.map (Equiv.addRight t).toEmbedding
  change ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ _
  let band (s : ZMod p) := Finset.univ.filter fun x : ZMod p =>
    r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧ ‖ZMod.toAddCircle (s*x)‖ < r
  let Fn := F.erase 0
  have hsub : B\C ⊆ Fn.biUnion band := by
    intro x hx
    obtain ⟨hxb,hxc⟩ := Finset.mem_sdiff.mp hx
    have hxNB : x-t ∉ B := by
      intro hy
      apply hxc
      exact Finset.mem_map.mpr ⟨x-t,hy,sub_add_cancel x t⟩
    have hxGood : ∀ s ∈ F, ‖ZMod.toAddCircle (s*x)‖ < r := by simpa [B,bohr] using hxb
    have hxBad : ¬ ∀ s ∈ F, ‖ZMod.toAddCircle (s*(x-t))‖ < r := by simpa [B,bohr] using hxNB
    push Not at hxBad
    obtain ⟨s,hs,hb⟩ := hxBad
    have hs0 : s≠0 := by
      intro hz
      subst s
      simp [hr.not_ge] at hb
    have hn := norm_add_le (ZMod.toAddCircle (s*x)) (-ZMod.toAddCircle (s*t))
    rw [norm_neg, ← sub_eq_add_neg, ← map_sub, ← mul_sub] at hn
    have hnear : r-u ≤ ‖ZMod.toAddCircle (s*x)‖ := by linarith only [hb,hn,ht s hs]
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_erase.mpr ⟨hs0,hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnear,hxGood s hs⟩⟩
  have hC : C.card = B.card := Finset.card_map _
  have hequal : (B\C).card = (C\B).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, hC, Finset.inter_comm]
  have hbound : ((B\C).card:ℝ) ≤ (Fn.card:ℝ)*(2*((p:ℝ)*u+1)) := by
    calc
      _ ≤ ((∑ s ∈ Fn, (band s).card : ℕ):ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ (Fn.card:ℝ)*(2*((p:ℝ)*u+1)) := by
        simp only [Nat.cast_sum]
        have h := Finset.sum_le_sum (s := Fn) (fun s hs =>
          card_boundary s (Finset.mem_erase.mp hs).1 r u hu)
        simpa only [band, Finset.sum_const, nsmul_eq_mul] using h
  have hFn : (Fn.card:ℝ) ≤ (F.card:ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 F)
  have hh := hbound.trans (mul_le_mul_of_nonneg_right hFn (by positivity))
  rw [← hequal]
  nlinarith only [hh]

lemma norm_same_box {p : ℕ} [Fact p.Prime] (x y s : ZMod p) (M : ℕ) (hM : 2 ≤ M)
    (htag : (s*x).val*M/p = (s*y).val*M/p) :
    ‖ZMod.toAddCircle (s*(x-y))‖ < 1/(M:ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hmR : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let X := (s*x).val
  let Y := (s*y).val
  let k := X*M/p
  change X*M/p = Y*M/p at htag
  have hlowX : k * p ≤ X * M := Nat.div_mul_le_self _ _
  have hlowY : k * p ≤ Y * M := by
    dsimp [k]
    rw [htag]
    exact Nat.div_mul_le_self _ _
  have hhiX : X * M < (k+1)*p :=
    (Nat.div_lt_iff_lt_mul hp).1 (by dsimp [k]; omega)
  have hhiY : Y * M < (k+1)*p :=
    (Nat.div_lt_iff_lt_mul hp).1 (by dsimp [k]; omega)
  have hlowXR : (k : ℝ)*p ≤ (X : ℝ)*M := by exact_mod_cast hlowX
  have hlowYR : (k : ℝ)*p ≤ (Y : ℝ)*M := by exact_mod_cast hlowY
  have hhiXR : (X : ℝ)*M < ((k : ℝ)+1)*p := by exact_mod_cast hhiX
  have hhiYR : (Y : ℝ)*M < ((k : ℝ)+1)*p := by exact_mod_cast hhiY
  have hab : |(X : ℝ)/p - (Y : ℝ)/p| < 1/(M : ℝ) := by
    rw [abs_lt]
    constructor
    · have hh : -(p : ℝ) < ((X : ℝ)-(Y : ℝ))*M := by nlinarith only [hlowXR, hhiYR]
      have hg : (-1 : ℝ) / M < ((X : ℝ)-(Y : ℝ))/p :=
        (div_lt_div_iff₀ hmR hpR).2 (by simpa only [neg_mul, one_mul] using hh)
      have hE : -1 / (M : ℝ) = -(1 / (M : ℝ)) := by ring
      rw [hE] at hg
      simpa only [sub_div] using hg
    · have hh : ((X : ℝ)-(Y : ℝ))*M < p := by nlinarith only [hlowYR, hhiXR]
      rw [← sub_div]
      exact (div_lt_div_iff₀ hpR hmR).2 (by simpa only [one_mul] using hh)
  have half : 1/(M : ℝ) ≤ (1 : ℝ)/2 := by
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    exact one_div_le_one_div_of_le (by norm_num) hMR
  rw [mul_sub, map_sub, ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, ← AddCircle.coe_sub]
  change ‖(((X : ℝ)/p - (Y : ℝ)/p : ℝ) : AddCircle (1 : ℝ))‖ < _
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2
    (by simpa using hab.le.trans half)]
  exact hab

/-- Translate each coordinate-grid fiber by a representative. All differences land
inside the *same* original Bohr set, giving a lower bound with no regularity. -/
lemma bohr_card_grid {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p)) (r : ℝ) (M : ℕ)
    (hM : 2 ≤ M) (hr : 1/(M:ℝ) ≤ r) :
    p ≤ M^F.card * (bohr F r).card := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let tag (x : ZMod p) (s : F) : Fin M :=
    ⟨(s.val*x).val*M/p, (Nat.div_lt_iff_lt_mul hp).2 (by
      simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right
        (ZMod.val_lt (s.val*x)) (show 0 < M by omega))⟩
  have hrep (τ : ↥F → Fin M) : ∃ x : ZMod p, (∃ y, tag y = τ) → tag x = τ := by
    by_cases h : ∃ y, tag y = τ
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose rep hrep using hrep
  have hdist (x : ZMod p) : x - rep (tag x) ∈ bohr F r := by
    simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs
    have hh := congrArg (fun v : ↥F → Fin M => (v ⟨s,hs⟩).val)
      (hrep (tag x) ⟨x,rfl⟩).symm
    exact (norm_same_box x (rep (tag x)) s M hM hh).trans_le hr
  let enc (x : ZMod p) : (↥F → Fin M) × ↥(bohr F r) :=
    ⟨tag x, ⟨x-rep (tag x),hdist x⟩⟩
  have hinj : Function.Injective enc := by
    intro x y he
    have ht : tag x = tag y := congrArg Prod.fst he
    have hx : x-rep (tag x) = y-rep (tag y) :=
      congrArg (fun a : (↥F → Fin M) × ↥(bohr F r) => (a.2 : ZMod p)) he
    rw [ht] at hx
    exact sub_left_inj.mp hx
  have hf := Fintype.card_le_of_injective enc hinj
  simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] using hf

/-- The exact symmetric-difference requirement in the analytic Bohr packet follows
from elementary strip counting and grid mass, on the original radius. -/
theorem bohr_stable_at_original_radius {p : ℕ} [Fact p.Prime]
    (F : Finset (ZMod p)) (r u b : ℝ) (M : ℕ) (t : ZMod p)
    (hr : 0 < r) (hu : 0 ≤ u) (hb : 0 < b) (hM : 2 ≤ M) (hrM : 1/(M:ℝ) ≤ r)
    (hut : 16*((F.card:ℝ)+1)*(M:ℝ)^F.card*u ≤ b)
    (hpt : 16*((F.card:ℝ)+1)*(M:ℝ)^F.card ≤ b*(p:ℝ))
    (ht : ∀ s ∈ F, ‖ZMod.toAddCircle (s*t)‖ < u) :
    let B := bohr F r
    let C := B.map (Equiv.addRight t).toEmbedding
    ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ b*(B.card:ℝ)/2 := by
  let B := bohr F r
  let C := B.map (Equiv.addRight t).toEmbedding
  change ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ _
  have hM0 : (0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hp0 : (0:ℝ) ≤ (p:ℝ) := Nat.cast_nonneg _
  let m := (M:ℝ)^F.card
  let d := (F.card:ℝ)
  have hm : 0 < m := pow_pos hM0 _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hB : (p:ℝ) ≤ m*(B.card:ℝ) := by
    dsimp [m,B]
    exact_mod_cast bohr_card_grid F r M hM hrM
  have hbd := translated_bohr_boundary F r u hr hu t ht
  change ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ 4*d*((p:ℝ)*u+1) at hbd
  have hraw : m*(4*d*((p:ℝ)*u+1)) ≤ b*(p:ℝ)/2 := by
    have hup := mul_le_mul_of_nonneg_right hut hp0
    change 16*(d+1)*m*u*(p:ℝ) ≤ b*(p:ℝ) at hup
    change 16*(d+1)*m ≤ b*(p:ℝ) at hpt
    have hex : 0 ≤ m*((p:ℝ)*u+1) := mul_nonneg hm.le (by positivity)
    nlinarith only [hup,hpt,hex]
  have hpB := mul_le_mul_of_nonneg_left hB hb.le
  apply le_of_mul_le_mul_left _ hm
  have hh := (mul_le_mul_of_nonneg_left hbd hm.le).trans hraw
  linarith only [hh,hpB]

lemma mem_bohr_sum_doubled {p : ℕ} [NeZero p] (F : Finset (ZMod p))
    {r u : ℝ} (hu : u ≤ r) {x t : ZMod p}
    (hx : x ∈ bohr F r) (ht : t ∈ bohr F u) : x+t ∈ bohr F (2*r) := by
  classical
  simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and] at hx ht ⊢
  intro s hs
  rw [mul_add, map_add]
  exact (norm_add_le _ _).trans_lt (by linarith only [hx s hs, ht s hs, hu])

/-- Explicit quantitative interface: starting from any Bohr packet of radius and bias
at least exp(-P) and rank at most P, the exact stability and short-step budgets follow
on the original Bohr set at cost D >= 16 P^3. -/
theorem choose_original_radius_width {p : ℕ} [Fact p.Prime]
    (F : Finset (ZMod p)) (r b P D : ℝ)
    (hP : 2 ≤ P) (hd : (F.card:ℝ) ≤ P)
    (hr : Real.exp (-P) ≤ r) (hb : Real.exp (-P) ≤ b)
    (hD : 16*P^3 ≤ D) (hp : D ≤ Real.log (p:ℝ)) :
    ∃ u : ℝ, 0 < u ∧ u ≤ r ∧ u ≤ 1/8 ∧
      2*(max 1 F.card:ℕ)*Real.log (8/u) ≤ D ∧
      2*Real.exp (-D) ≤ b ∧
      4*(F.card:ℝ)*((p:ℝ)*u+1) ≤ b*((bohr F r).card:ℝ)/2 ∧
      ∀ t ∈ bohr F u,
        let B := bohr F r
        let C := B.map (Equiv.addRight t).toEmbedding
        ((B\C).card:ℝ) + ((C\B).card:ℝ) ≤ b*(B.card:ℝ)/2 := by
  have hP0 : 0 ≤ P := by linarith
  have hP2 : 4 ≤ P^2 := by nlinarith only [hP, sq_nonneg (P-2)]
  have hP2' : 2*P ≤ P^2 := by nlinarith only [mul_le_mul_of_nonneg_right hP hP0]
  have hP3 : 2*P^2 ≤ P^3 := by nlinarith only [mul_le_mul_of_nonneg_right hP (sq_nonneg P)]
  have hr0 : 0 < r := (Real.exp_pos _).trans_le hr
  have hb0 : 0 < b := (Real.exp_pos _).trans_le hb
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have heP : 2 ≤ Real.exp P := by linarith only [Real.add_one_le_exp P,hP]
  have hl2 : Real.log (2:ℝ) ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl8 : Real.log (8:ℝ) ≤ 3 := by
    rw [show (8:ℝ) = (2:ℝ)^3 by norm_num, Real.log_pow]
    norm_num
    linarith only [hl2]
  have hl16 : Real.log (16:ℝ) ≤ 4 := by
    rw [show (16:ℝ) = (2:ℝ)^4 by norm_num, Real.log_pow]
    norm_num
    linarith only [hl2]
  have hlogr : -P ≤ Real.log r := by
    have hh := Real.log_le_log (Real.exp_pos (-P)) hr
    simpa only [Real.log_exp] using hh
  have hlogb : -P ≤ Real.log b := by
    have hh := Real.log_le_log (Real.exp_pos (-P)) hb
    simpa only [Real.log_exp] using hh
  let X := max (2:ℝ) (1/r)
  let M := ⌈X⌉₊
  have hX0 : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
  have hMX : X ≤ (M:ℝ) := Nat.le_ceil X
  have hM2 : (2:ℝ) ≤ (M:ℝ) := (le_max_left _ _).trans hMX
  have hm : 2 ≤ M := by exact_mod_cast hM2
  have hM0 : (0:ℝ) < (M:ℝ) := by linarith
  have hrM : 1/(M:ℝ) ≤ r := by
    have hh : 1/r ≤ (M:ℝ) := (le_max_right _ _).trans hMX
    apply (div_le_iff₀ hM0).2
    have ht := (div_le_iff₀ hr0).1 hh
    simpa only [mul_comm] using ht
  have hXexp : X ≤ Real.exp P := by
    apply max_le heP
    have hh := one_div_le_one_div_of_le (Real.exp_pos (-P)) hr
    simpa only [Real.exp_neg, one_div, inv_inv] using hh
  have hMexp : (M:ℝ) ≤ 2*Real.exp P := by
    have hh := Nat.ceil_lt_add_one hX0
    linarith only [hh,hXexp,heP]
  have hlogM : Real.log (M:ℝ) ≤ 2*P := by
    have hh := Real.log_le_log hM0 hMexp
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hh
    linarith only [hh,hl2,hP]
  let d := (F.card:ℝ)
  let A := 16*(d+1)*(M:ℝ)^F.card
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hAlog : Real.log A ≤ 4*P^2 := by
    change Real.log ((16*(d+1))*(M:ℝ)^F.card) ≤ _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    change Real.log 16 + Real.log (d+1) + d*Real.log (M:ℝ) ≤ 4*P^2
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < d+1)
    have h2 := mul_le_mul_of_nonneg_left hlogM hd0
    have h3 := mul_le_mul_of_nonneg_right hd hP0
    nlinarith only [hl16,h1,h2,h3,hd,hP2,hP2']
  let u := min r (min (1/8:ℝ) (b/A))
  have hu0 : 0 < u := lt_min hr0 (lt_min (by norm_num) (div_pos hb0 hA0))
  have hur : u ≤ r := min_le_left _ _
  have hu8 : u ≤ (1:ℝ)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hub : u ≤ b/A := (min_le_right _ _).trans (min_le_right _ _)
  have hlogu : -5*P^2 ≤ Real.log u := by
    have hm8 : -5*P^2 ≤ Real.log ((1:ℝ)/8) := by
      rw [one_div, Real.log_inv]
      linarith only [hl8,hP2]
    have hmb : -5*P^2 ≤ Real.log (b/A) := by
      rw [Real.log_div hb0.ne' hA0.ne']
      nlinarith only [hAlog,hlogb,hP2']
    have hmr : -5*P^2 ≤ Real.log r := by
      nlinarith only [hP2',hP0,hlogr]
    apply (Real.le_log_iff_exp_le hu0).2
    exact le_min ((Real.le_log_iff_exp_le hr0).1 hmr)
      (le_min ((Real.le_log_iff_exp_le (by norm_num : 0 < (1:ℝ)/8)).1 hm8)
        ((Real.le_log_iff_exp_le (div_pos hb0 hA0)).1 hmb))
  have hlog8u : Real.log (8/u) ≤ 6*P^2 := by
    rw [Real.log_div (by norm_num) hu0.ne']
    linarith only [hl8,hlogu,hP2]
  have hmax : ((max 1 F.card : ℕ):ℝ) ≤ P := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hP]) hd
  have hbudget : 2*(max 1 F.card:ℕ)*Real.log (8/u) ≤ D := by
    have hh := mul_le_mul hmax hlog8u (Real.log_nonneg ((le_div_iff₀ hu0).2 (by linarith only [hu8])))
      hP0
    nlinarith only [hh,hD,sq_nonneg P,mul_nonneg hP0 (sq_nonneg P)]
  have hblow : 2*Real.exp (-D) ≤ b := by
    have hh : Real.log (2*Real.exp (-D)) ≤ Real.log b := by
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      nlinarith only [hl2,hD,hP3,hP2,hP2',hlogb]
    exact (Real.log_le_log_iff (by positivity) hb0).1 hh
  have hpt : A ≤ b*(p:ℝ) := by
    have hh : Real.log A ≤ Real.log (b*(p:ℝ)) := by
      rw [Real.log_mul hb0.ne' hp0.ne']
      nlinarith only [hAlog,hlogb,hp,hD,hP3,hP2']
    exact (Real.log_le_log_iff hA0 (mul_pos hb0 hp0)).1 hh
  have hut : A*u ≤ b := by
    have hh := (le_div_iff₀ hA0).1 hub
    simpa only [mul_comm] using hh
  have habsolute : 4*(F.card:ℝ)*((p:ℝ)*u+1) ≤ b*((bohr F r).card:ℝ)/2 := by
    let m := (M:ℝ)^F.card
    have hm0 : 0 < m := pow_pos hM0 _
    have hB : (p:ℝ) ≤ m*((bohr F r).card:ℝ) := by
      dsimp [m]
      exact_mod_cast bohr_card_grid F r M hm hrM
    have hup := mul_le_mul_of_nonneg_right hut hp0.le
    change 16*(d+1)*m*u*(p:ℝ) ≤ b*(p:ℝ) at hup
    change 16*(d+1)*m ≤ b*(p:ℝ) at hpt
    have hex : 0 ≤ m*((p:ℝ)*u+1) := mul_nonneg hm0.le (by positivity)
    have hraw : m*(4*d*((p:ℝ)*u+1)) ≤ b*(p:ℝ)/2 := by nlinarith only [hup,hpt,hex]
    apply le_of_mul_le_mul_left _ hm0
    have hpB := mul_le_mul_of_nonneg_left hB hb0.le
    linarith only [hraw,hpB]
  refine ⟨u,hu0,hur,hu8,hbudget,hblow,habsolute,?_⟩
  intro t ht
  classical
  simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact bohr_stable_at_original_radius F r u b M t hr0 hu0.le hb0 hm hrM hut hpt ht

lemma bohr_mono_radius {p : ℕ} [NeZero p] (F : Finset (ZMod p)) {r r' : ℝ} (hr : r ≤ r') :
    bohr F r ⊆ bohr F r' := by
  classical
  intro x hx
  simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact fun s hs => (hx s hs).trans_le hr

lemma bohr_inner_cut_card {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p)) (r u : ℝ)
    (hu : 0 ≤ u) (hur : u < r) :
    (((bohr F r)\(bohr F (r-u))).card:ℝ) ≤ 2*(F.card:ℝ)*((p:ℝ)*u+1) := by
  classical
  let band (s : ZMod p) := Finset.univ.filter fun x : ZMod p =>
    r-u ≤ ‖ZMod.toAddCircle (s*x)‖ ∧ ‖ZMod.toAddCircle (s*x)‖ < r
  let Fn := F.erase 0
  have hsub : (bohr F r)\(bohr F (r-u)) ⊆ Fn.biUnion band := by
    intro x hx
    obtain ⟨hxb,hxc⟩ := Finset.mem_sdiff.mp hx
    simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and] at hxb hxc
    push Not at hxc
    obtain ⟨s,hs,hb⟩ := hxc
    have hs0 : s≠0 := by
      intro hz
      subst s
      simp at hb
      linarith only [hb,hur]
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨hs0,hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hxb s hs⟩⟩
  have hbound : (((bohr F r)\(bohr F (r-u))).card:ℝ) ≤ (Fn.card:ℝ)*(2*((p:ℝ)*u+1)) := by
    calc
      _ ≤ ((∑ s ∈ Fn, (band s).card : ℕ):ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ (Fn.card:ℝ)*(2*((p:ℝ)*u+1)) := by
        simp only [Nat.cast_sum]
        have h := Finset.sum_le_sum (s := Fn) (fun s hs =>
          card_boundary s (Finset.mem_erase.mp hs).1 r u hu)
        simpa only [band, Finset.sum_const, nsmul_eq_mul] using h
  have hFn : (Fn.card:ℝ) ≤ (F.card:ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 F)
  have hh := hbound.trans (mul_le_mul_of_nonneg_right hFn (by positivity))
  linarith only [hh]

lemma mem_bohr_sum {p : ℕ} [NeZero p] (F : Finset (ZMod p))
    {r u : ℝ} {x t : ZMod p}
    (hx : x ∈ bohr F r) (ht : t ∈ bohr F u) : x+t ∈ bohr F (r+u) := by
  classical
  simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and] at hx ht ⊢
  intro s hs
  rw [mul_add, map_add]
  exact (norm_add_le _ _).trans_lt (add_lt_add (hx s hs) (ht s hs))

lemma packet_restrict_error {A G : Type*} [Fintype A] [DecidableEq G]
    (B B' : Finset G) (hsub : B'⊆B) (w : A → G → ℂ) (hw : ∀ a x, ‖w a x‖ ≤ 1) :
    (∑ a : A, ‖∑ x ∈ B, w a x‖) ≤
      (∑ a : A, ‖∑ x ∈ B', w a x‖) + (Fintype.card A:ℝ)*((B\B').card:ℝ) := by
  have hloc (a : A) : ‖∑ x ∈ B, w a x‖ ≤
      ‖∑ x ∈ B', w a x‖ + ((B\B').card:ℝ) := by
    rw [← Finset.sum_sdiff (f := w a) hsub]
    have hh : ‖∑ x ∈ B\B', w a x‖ ≤ ((B\B').card:ℝ) := (norm_sum_le _ _).trans <| by
      simpa using (Finset.sum_le_sum (s := B\B') fun x _ => hw a x)
    have hi := (norm_add_le (∑ x ∈ B\B', w a x) (∑ x ∈ B', w a x)).trans (add_le_add_left hh _)
    linarith only [hi]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun a _ => hloc a)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end Event142BohrRegularityFree






/- Local proof component: LiteralRaw. -/

open scoped BigOperators



namespace Event142BohrRegularityFree

/-- The true remaining analytic content: a correlated phase on its own arbitrary
Bohr set, with quasipoly rank/radius/bias parameters. No regularity and no phase extension. -/
def RawBohrInverse : Prop := by
  classical
  exact ∃ (A : ℝ) (K : ℕ), 2 ≤ A ∧ 1 ≤ K ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let P := A * Real.log (3/δ)^K
      128*P^3 ≤ Real.log (p:ℝ) →
      (p:ℝ)^4*δ^8 ≤ ∑ x : ZMod p, ∑ i : ZMod p, ∑ j : ZMod p, ∑ k : ZMod p,
        f x*f (x+i)*f (x+j)*f (x+i+j)*f (x+k)*f (x+i+k)*f (x+j+k)*f (x+i+j+k) →
      ∀ χ : AddChar (AddCircle (1:ℝ)) ℂ,
      (∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ))) →
      ∃ (F : Finset (ZMod p)) (r b : ℝ) (Q : ZMod p → AddCircle (1:ℝ)) (ξ : ZMod p → ZMod p),
        let B := bohr F r
        2 ≤ P ∧ (F.card:ℝ) ≤ P ∧ Real.exp (-P) ≤ r ∧ Real.exp (-P) ≤ b ∧ b ≤ 1 ∧
        (∀ y z : ZMod p, z ∈ B → z+z ∈ B → y ∈ B → y+z ∈ B → y+z+z ∈ B →
          Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0) ∧
        b*(p:ℝ)*(B.card:ℝ) ≤
          ∑ a : ZMod p, ‖∑ x ∈ B, (f (a+x):ℂ)*χ (Q x+ZMod.toAddCircle (ξ a*x))‖

lemma norm_standard_lift (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (z : AddCircle (1:ℝ)) : ‖χ z‖ = 1 := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  change ‖χ (x : AddCircle (1:ℝ))‖ = 1
  rw [hχ]
  have hx : 2*(Real.pi:ℂ)*Complex.I*(x:ℂ) = ((2*Real.pi*x:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [hx,Complex.norm_exp_ofReal_mul_I]

theorem regularity_free_to_literal_child (hRaw : RawBohrInverse) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1.H1 := by
  classical
  obtain ⟨A,K,hA,hK,hraw⟩ := hRaw
  have hA0 : 0 ≤ A := by linarith
  have hA3 : (2:ℝ)^3 ≤ A^3 := pow_le_pow_left₀ (by norm_num) hA 3
  refine ⟨128*A^3,3*K,by nlinarith only [hA3],by omega,?_⟩
  intro p hp f hf δ hδ hδ1 D hlarge hcube χ hχ
  let P := A*Real.log (3/δ)^K
  have hDeq : 128*P^3 = D := by
    dsimp [P,D]
    rw [mul_pow, ← pow_mul, Nat.mul_comm K 3]
    ring
  have hpD : D ≤ Real.log (p:ℝ) := hlarge
  have hrawD : 128*P^3 ≤ Real.log (p:ℝ) := hDeq.trans_le hpD
  obtain ⟨F,r,b,Q,ξ,hP,hRank,hr,hb,hb1,hQ,hmass⟩ :=
    hraw p f hf δ hδ hδ1 hrawD hcube χ hχ
  have hr0 := (Real.exp_pos _).trans_le hr
  have hb0 := (Real.exp_pos _).trans_le hb
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hExp : 2 ≤ Real.exp P := by linarith only [Real.add_one_le_exp P,hP]
  have hNeg : Real.exp (-P) ≤ (1:ℝ)/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hExp
  have hDbl : 2*Real.exp (-(2*P)) ≤ Real.exp (-P) := by
    rw [show -(2*P) = -P + -P by ring, Real.exp_add]
    have hh := mul_le_mul_of_nonneg_right hNeg (Real.exp_pos (-P)).le
    linarith only [hh]
  have hmr : Real.exp (-(2*P)) ≤ r/2 := by linarith only [hDbl,hr]
  have hmb : Real.exp (-(2*P)) ≤ b/2 := by linarith only [hDbl,hb]
  have hgD : 16*(2*P)^3 ≤ D := by
    rw [← hDeq]
    ring_nf
    exact le_rfl
  obtain ⟨u,hu,hur2,hu8,hbudget,hblow,habsolute,_⟩ :=
    choose_original_radius_width F (r/2) (b/2) (2*P) D
      (by linarith only [hP]) (by linarith only [hP,hRank]) hmr hmb hgD hpD
  let B := bohr F r
  let T := bohr F (r-u)
  let V := bohr F u
  have hur : u < r := by linarith only [hr0,hur2]
  have hTB : T ⊆ B := bohr_mono_radius F (by linarith only [hu])
  have hmid : (bohr F (r/2)).card ≤ T.card :=
    Finset.card_le_card (bohr_mono_radius F (by linarith only [hur2]))
  have hmidR : ((bohr F (r/2)).card:ℝ) ≤ (T.card:ℝ) := by exact_mod_cast hmid
  have habsT : 4*(F.card:ℝ)*((p:ℝ)*u+1) ≤ (b/2)*(T.card:ℝ)/2 := by
    have hh := mul_le_mul_of_nonneg_left hmidR (by positivity : 0 ≤ b/2)
    linarith only [habsolute,hh]
  have HC : ((B\T).card:ℝ) ≤ b*(T.card:ℝ)/8 := by
    have hh := bohr_inner_cut_card F r u hu.le hur
    change ((B\T).card:ℝ) ≤ _ at hh
    linarith only [hh,habsT]
  let w (a x : ZMod p) := (f (a+x):ℂ)*χ (Q x+ZMod.toAddCircle (ξ a*x))
  have hwb (a x : ZMod p) : ‖w a x‖ ≤ 1 := by
    simpa [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_standard_lift χ hχ] using hf (a+x)
  have hrestr := packet_restrict_error B T hTB w hwb
  rw [ZMod.card] at hrestr
  have hmass0 : b*(p:ℝ)*(B.card:ℝ) ≤ ∑ a : ZMod p, ‖∑ x ∈ B, w a x‖ := hmass
  have hmass1 := hmass0.trans hrestr
  have hBTR : (T.card:ℝ) ≤ (B.card:ℝ) := by exact_mod_cast Finset.card_le_card hTB
  have hps := mul_le_mul_of_nonneg_left HC hp0.le
  have hpb := mul_le_mul_of_nonneg_left hBTR (mul_nonneg hb0.le hp0.le)
  have hmassT : (b/2)*(p:ℝ)*(T.card:ℝ) ≤ ∑ a : ZMod p, ‖∑ x ∈ T, w a x‖ := by
    have hn : 0 ≤ b*(p:ℝ)*(T.card:ℝ) := by positivity
    nlinarith only [hmass1,hps,hpb,hn]
  -- The literal target defines its own filtration; these definitional equalities are exact.
  refine ⟨F,r-u,u,b/2,Q,ξ,hu,by linarith only [hur2],hu8,by positivity,
    by linarith only [hb1],hbudget,hblow,?_,?_,hmassT⟩
  · intro y z hz hz2 hy hy1 hy2
    have hwide : ∀ v : ZMod p, (∃ x ∈ T, ∃ t ∈ V, v=x+t) → v∈B := by
      rintro v ⟨x,hx,t,ht,rfl⟩
      have hh := mem_bohr_sum F hx ht
      rwa [sub_add_cancel] at hh
    exact hQ y z (hwide _ hz) (hwide _ hz2) (hwide _ hy) (hwide _ hy1) (hwide _ hy2)
  · intro t ht
    have htV : t ∈ V := ht
    simp only [V,bohr,Finset.mem_filter,Finset.mem_univ,true_and] at htV
    exact (translated_bohr_boundary F (r-u) u (by linarith only [hur]) hu.le t htV).trans habsT

end Event142BohrRegularityFree



/- Local proof component: SymmetryAssembly. -/

open scoped BigOperators ComplexConjugate

namespace Event142PrimeFreiman
open Event142AnchoredTransport

/-- A.3, from the genuine anchored derivative packet to one common chart.
Old-host correlation selects the angular error before any shrinking. -/
theorem quantitative_symmetry_from_global_packet {p : ℕ} [Fact p.Prime]
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (F : Finset (ZMod p)) (R rH P₀ β : ℝ)
    (hP : 2 ≤ P₀) (hF : (F.card:ℝ) ≤ P₀)
    (hrH : Real.exp (-P₀) ≤ rH) (hrH1 : rH ≤ 1) (hR : 4*rH ≤ R)
    (hβ : Real.exp (-P₀) ≤ β)
    (hpLarge : 4096*P₀^4 ≤ Real.log (p:ℝ))
    (M : ZMod p→ZMod p) (hM : LocallyAdditiveOn (rowWindow F R) M)
    (u v f : ZMod p→ℂ) :
    let H := rowWindow F rH
    let E := cycleChar χ
    (∀ h∈H, ‖u h‖ ≤ 1) → (∀ t, ‖v t‖ ≤ 1) → (∀ x, ‖f x‖ ≤ 1) →
    β*(p:ℝ)*(H.card:ℝ) ≤ ‖∑ h∈H, ∑ x : ZMod p,u h*v (h+x)*f x*E (-(2*M h*x))‖ →
    let P := 16*P₀^2
    let D := 5*P₀^2
    ∃ (S : Finset (ZMod p)) (ρ : ℝ),
      F⊆S ∧ (S.card:ℝ) ≤ 2*P+(2:ℝ)^37*(3*P^2)^5 ∧
      Real.exp (-(200*P^2+D+|Real.log (4*Real.pi)|)) ≤ ρ ∧ ρ ≤ 1 ∧
      let T := rowWindow S ρ
      0∈T ∧ T⊆H ∧
      (∀ h∈H, ∀ x∈T, h-x∈rowWindow F R) ∧
      (∀ x∈T, ∀ y∈T, x+y∈rowWindow F R) ∧
      ∀ x∈T, ∀ y∈T, ‖E (skew M x y)-1‖ ≤ β*(H.card:ℝ)/(2*(p:ℝ)) := by
  classical
  intro H E hu hv hf hPacket P D
  have hrH0 : 0 < rH := (Real.exp_pos _).trans_le hrH
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hH : H.Nonempty := ⟨0,rowWindow_zero F hrH0.le⟩
  have hE (x : ZMod p) : ‖E x‖=1 := norm_character χ hχ (ZMod.toAddCircle x)
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le.trans hβ
  have hp0 : 0 ≤ P₀ := by linarith only [hP]
  have hP0sq : 4 ≤ P₀^2 := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 2
  have hm0 := mul_nonneg hp0 (show 0 ≤ P₀-2 by linarith only [hP])
  have hP2 : 2 ≤ P := by change 2 ≤ 16*P₀^2; linarith only [hP0sq]
  have hD : 0 ≤ D := by change 0 ≤ 5*P₀^2; linarith only [hP0sq]
  have hF' : (F.card:ℝ) ≤ P := by
    apply hF.trans
    change P₀ ≤ 16*P₀^2
    nlinarith only [hm0,hP]
  have hP04 : P₀^2 ≤ P₀^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ P₀^2 by positivity) (show 0 ≤ P₀^2-1 by linarith only [hP0sq])]
  have hLog : 8*P^2+D ≤ Real.log (p:ℝ) := by
    change 8*(16*P₀^2)^2+5*P₀^2 ≤ Real.log (p:ℝ)
    nlinarith only [hpLarge,hP04,hP0sq]
  have hLogH : 8*P₀^2+2*P₀ ≤ Real.log (p:ℝ) := by
    nlinarith only [hpLarge,hP04,hm0,hP]
  have hβhalf : Real.exp (-(2*P₀)) ≤ β/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    have hh : 2 ≤ Real.exp P₀ := by linarith only [Real.add_one_le_exp P₀,hP]
    have h := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(2*P₀))).le
    rw [← Real.exp_add,show -(2*P₀)+P₀= -P₀ by ring] at h
    exact h.trans hβ
  have hHmass := rowWindow_exp_mass F rH P₀ hP hF hrH hrH1
  let u₀ := Real.exp (-(8*P₀^2+2*P₀))
  let r := u₀/2
  let B := rowWindow F r
  obtain ⟨hu₀,huH,hCut⟩ := choose_thin_skew_radius F rH P₀ (2*P₀) β (β/2)
    hP (by linarith only [hP]) hF hrH hβ hβhalf hHmass hLogH
  have hr : 0 < r := div_pos hu₀ (by norm_num)
  have hrH' : r ≤ rH := by change u₀/2 ≤ rH; linarith only [hu₀,huH]
  have hr1 : r ≤ 1 := hrH'.trans hrH1
  have hBr : Real.exp (-P) ≤ r := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    have h₂ : 2 ≤ Real.exp (8*P₀^2-2*P₀) := by
      have h := Real.add_one_le_exp (8*P₀^2-2*P₀)
      nlinarith only [h,hP,hm0]
    have h := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-P)).le
    rw [← Real.exp_add] at h
    change Real.exp (-P)*2 ≤ u₀
    exact h.trans_eq (by dsimp [P,u₀]; congr 1; ring)
  have hB : B.Nonempty := ⟨0,rowWindow_zero F hr.le⟩
  have hadd (h : ZMod p) (hh : h∈H) (x : ZMod p) (hx : x∈B) (y : ZMod p) (hy : y∈B) :
      M (h+(x+y))=M h+M x+M y := by
    have hsum := rowWindow_add F hx hy
    have hsumH := rowWindow_add F hh hsum
    have h₁ := hM x (rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hx)
      y (rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hy)
      (rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hsum)
    have h₂ := hM h (rowWindow_mono F (by linarith only [hrH0,hR]) hh)
      (x+y) (rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hsum)
      (rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hsumH)
    rw [h₂,h₁,add_assoc]
  have hbd (x : ZMod p) (hx : x∈B) (y : ZMod p) (hy : y∈B) :
      let C := H.map (Equiv.addRight (x+y)).toEmbedding
      ((C\H).card:ℝ)+((H\C).card:ℝ) ≤ β^2*(H.card:ℝ)/2 := by
    have hsum := rowWindow_add F hx hy
    have huSum : x+y∈rowWindow F u₀ :=
      rowWindow_mono F (show r+r ≤ u₀ by change u₀/2+u₀/2 ≤ u₀; linarith) hsum
    have h := (translated_rowWindow_boundary F rH u₀ hrH0 hu₀.le (x+y)
      ((mem_rowWindow F u₀ _).mp huSum)).trans hCut
    intro C
    change ((H\C).card:ℝ)+((C\H).card:ℝ) ≤ (β/2)*(β*(H.card:ℝ)) at h
    linarith only [h]
  obtain ⟨b,u',hu',hLocal⟩ := localize_x_before_alternation E hE M H B u v f hu
  have hLocal' : β*(H.card:ℝ)*(B.card:ℝ) ≤
      ‖∑ h∈H,∑ x∈B,u' h*v (b+(h+x))*f (b+x)*E (-(2*M h*x))‖ := by
    apply le_of_mul_le_mul_left _ hp
    have h := (mul_le_mul_of_nonneg_left hPacket (Nat.cast_nonneg (α := ℝ) B.card)).trans hLocal
    linarith only [h]
  obtain ⟨a,ha,hAlt⟩ := exists_alternating_packet E hE M H B u'
    (fun t => v (b+t)) (fun x => f (b+x)) β hβ0 hH hu'
    (fun t => hv _) (fun x _ => hf _) hadd hbd hLocal'
  let Φ (x y : ZMod p) : ℂ := E (-(2*skew M x y))
  have hΦ (x : ZMod p) (hx : x∈B) (y : ZMod p) (hy : y∈B) (z : ZMod p) (hz : z∈B) :
      Φ x y*conj (Φ x z)=Φ x (y-z) := by
    have hsub := rowWindow_sub F hy hz
    have hM' : M ((y-z)+z)=M (y-z)+M z := by
      apply hM _ (rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hsub)
        _ (rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hz)
      rw [sub_add_cancel]
      exact rowWindow_mono F (by linarith only [hrH',hrH0,hR]) hy
    have hSk := skew_add_right M x (y-z) z hM'
    rw [sub_add_cancel] at hSk
    dsimp only [Φ]
    rw [conj_char_eq E hE,← E.map_add_eq_mul]
    congr 1
    linear_combination -2*hSk
  let θ := β^2/2
  let γ := θ^2/2
  obtain ⟨a₀,ha₀,A,hAB,hA,hRows⟩ := popular_difference_rows B hB a ha Φ hΦ
    (fun x _ y _ z _ => le_of_eq (hE _)) θ (div_nonneg (sq_nonneg _) (by norm_num)) hAlt
  have hγ : Real.exp (-P) ≤ γ := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos (-P₀)).le hβ 4
    have h8 : 8 ≤ Real.exp (P-4*P₀) := by
      have h := Real.add_one_le_exp (P-4*P₀)
      change 16*P₀^2-4*P₀+1 ≤ Real.exp (P-4*P₀) at h
      nlinarith only [h,hm0,hP]
    have hsmall := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (-P)).le
    have hexp : Real.exp (4*(-P₀))=(Real.exp (-P₀))^4 := by
      rw [show 4*(-P₀)=(-P₀)+(-P₀)+(-P₀)+(-P₀) by ring]
      simp only [Real.exp_add]
      ring
    rw [← Real.exp_add,show -P+(P-4*P₀)=4*(-P₀) by ring,hexp] at hsmall
    have hlim := hsmall.trans hpow
    dsimp [γ,θ]
    nlinarith only [hlim]
  let ε := β*(H.card:ℝ)/(8*(p:ℝ))
  obtain ⟨hε,hεEq⟩ := early_host_skew_tolerance H P₀ β hP hβ hHmass
  obtain ⟨S,hFS,hS,hRad,hZero,hSmall,hSkew⟩ :=
    quantitative_post_popular_skew χ hχ F R r P D γ ε hP2 hD hF' hBr hr1
      (by linarith only [hrH',hR]) hγ hε hLog M hM A a₀ ha₀ hAB hA hRows
  let ρ := min (Real.exp (-(8*P^2+D))) (Real.exp (-(192*P^2))/(4*Real.pi))
  let T := rowWindow S ρ
  have hTH : T⊆H := hSmall.trans (rowWindow_mono F hrH')
  refine ⟨S,ρ,hFS,hS,hRad,?_,hZero,hTH,?_,?_,?_⟩
  · exact (min_le_left _ _).trans (Real.exp_le_one_iff.mpr (by nlinarith only [hD,sq_nonneg P]))
  · intro h hh x hx
    exact rowWindow_mono F (by linarith only [hrH0,hR]) (rowWindow_sub F hh (hTH hx))
  · intro x hx y hy
    exact rowWindow_mono F (by linarith only [hrH0,hR]) (rowWindow_add F (hTH hx) (hTH hy))
  · intro x hx y hy
    exact (hSkew x hx y hy).trans_eq hεEq


end Event142PrimeFreiman

/- Local proof component: SymmetryTerminal. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AnchoredTransport

noncomputable def terminalChartBudget (P₀ : ℝ) : ℝ :=
  let P := 16*P₀^2
  2*P+(2:ℝ)^37*(3*P^2)^5+(200*P^2+5*P₀^2+|Real.log (4*Real.pi)|)+P₀+2

set_option maxHeartbeats 800000 in
/-- A.3 and A.4 together. The local derivative graph slope is L; unlike in
the large-cube inverse problem it is already supplied on the outer chart. -/
theorem local_quadratic_from_linearized_rows {p : ℕ} [Fact p.Prime]
    (χ : AddChar (AddCircle (1:ℝ)) ℂ)
    (hχ : ∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ)))
    (F : Finset (ZMod p)) (R rH P₀ β : ℝ)
    (hP : 2 ≤ P₀) (hF : (F.card:ℝ) ≤ P₀) (hrH : Real.exp (-P₀) ≤ rH)
    (hrH1 : rH ≤ 1) (hR : 4*rH ≤ R) (hβ : Real.exp (-P₀) ≤ β)
    (hpLarge : 4096*P₀^4 ≤ Real.log (p:ℝ))
    (Λ : ZMod p→ZMod p) (hΛ : LocallyAdditiveOn (rowWindow F R) Λ)
    (a₀ ν : ZMod p) (f : ZMod p→ℝ) (hf : ∀ x, |f x| ≤ 1) :
    let W := rowWindow F R
    let H := rowWindow F rH
    let E := cycleChar χ
    let P := terminalChartBudget P₀
    β*(p:ℝ)*(H.card:ℝ) ≤ ∑ h∈H,‖derivativeRow E f (a₀+h) (ν+Λ h)‖ →
    ∃ (S : Finset (ZMod p)) (r : ℝ) (Q : ZMod p→AddCircle (1:ℝ)) (ξ : ZMod p→ZMod p),
      (S.card:ℝ) ≤ P ∧ Real.exp (-P) ≤ r ∧ r ≤ 1 ∧
      let B := rowWindow S r
      (∀ y z : ZMod p, z∈B → z+z∈B → y∈B → y+z∈B → y+z+z∈B →
        Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0) ∧
      Real.exp (-(4*P^2))*(p:ℝ)*(B.card:ℝ) ≤
        ∑ a : ZMod p, ‖∑ x∈B,(f (a+x):ℂ)*χ (Q x+ZMod.toAddCircle (ξ a*x))‖ := by
  classical
  intro W H E P hRows
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 < Real.log (p:ℝ) := by
    have hp04 : 16 ≤ P₀^4 := by
      simpa only [show (2:ℝ)^4=16 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 4
    linarith only [hp04,hpLarge]
  have h2 : (2:ZMod p)≠0 := two_ne_zero_of_log_large hp1
  let M (x : ZMod p) := (2:ZMod p)⁻¹*Λ x
  have hinv : (2:ZMod p)*(2:ZMod p)⁻¹=1 := by
    have hv : 0 < (2:ZMod p).val :=
      Nat.pos_of_ne_zero (fun h => h2 ((ZMod.val_eq_zero _).mp h))
    have hc : (2:ZMod p).val.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hv (ZMod.val_lt _))).symm
    rw [ZMod.mul_inv_eq_gcd,Nat.Coprime.gcd_eq_one hc,Nat.cast_one]
  have hM : LocallyAdditiveOn W M := by
    intro x hx y hy hxy
    simp only [M,hΛ x hx y hy hxy,mul_add]
  have h2M (x : ZMod p) : 2*M x=Λ x := by simp only [M,← mul_assoc,hinv,one_mul]
  have hE (x : ZMod p) : ‖E x‖=1 := norm_character χ hχ (ZMod.toAddCircle x)
  have he (x : ZMod p) (h : E x=1) : x=0 := cycleChar_primitive χ hχ h
  have hf' (x : ZMod p) : ‖(f x:ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf x
  obtain ⟨u,v,hu,hv,hrow⟩ := global_packet_of_derivative_rows E hE M H ν
    (fun x => (f x:ℂ)) (fun x => (f (a₀+x):ℂ)) (fun x => hf' (a₀+x))
  have hOriginal : (∑ h∈H,‖derivativeRow E f (a₀+h) (ν+Λ h)‖) =
      ∑ h∈H, ‖∑ x : ZMod p, (f x:ℂ)*(f (a₀+(h+x)):ℂ)*E (-((ν+2*M h)*x))‖ := by
    apply Finset.sum_congr rfl
    intro h _
    unfold derivativeRow
    rw [h2M h]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [show x+(a₀+h)=a₀+(h+x) by abel]
  have hPacket := hRows.trans_eq (hOriginal.trans hrow)
  obtain ⟨S,r,_,hS,hr,hr1,h0,hTH,hminus,hplus,hskew⟩ :=
    quantitative_symmetry_from_global_packet χ hχ F R rH P₀ β hP hF hrH hrH1 hR hβ hpLarge
      M hM u v (fun x => (f x:ℂ)) hu hv hf' hPacket
  let T := rowWindow S r
  have hhr : 0 < rH := (Real.exp_pos _).trans_le hrH
  have hH : H.Nonempty := ⟨0,rowWindow_zero F hhr.le⟩
  have hT : T.Nonempty := ⟨0,h0⟩
  have hH0 : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  have hPA : P₀ ≤ P := by
    change P₀ ≤ terminalChartBudget P₀
    unfold terminalChartBudget
    have hsum : 0 ≤ 2*(16*P₀^2)+(2:ℝ)^37*(3*(16*P₀^2)^2)^5+
        (200*(16*P₀^2)^2+5*P₀^2+|Real.log (4*Real.pi)|) := by positivity
    linarith only [hsum]
  have hP2 : 2 ≤ P := hP.trans hPA
  have hRank : (S.card:ℝ) ≤ P := by
    change (S.card:ℝ) ≤ _
    have hsum : 0 ≤ (200*(16*P₀^2)^2+5*P₀^2+|Real.log (4*Real.pi)|)+P₀+2 := by positivity
    dsimp only [P,terminalChartBudget]
    linarith only [hS,hsum]
  have hrad : Real.exp (-P) ≤ r := by
    apply le_trans _ hr
    apply Real.exp_le_exp.mpr
    have hsum : 0 ≤ 2*(16*P₀^2)+(2:ℝ)^37*(3*(16*P₀^2)^2)^5+P₀+2 := by positivity
    dsimp only [P,terminalChartBudget]
    linarith only [hsum]
  let D := (p:ℝ)/(H.card:ℝ)
  let L := Real.exp (P^2)
  have hD : 0 < D := div_pos hp hH0
  have hL : 0 < L := Real.exp_pos _
  have hAb : ((Finset.univ : Finset (ZMod p)).card:ℝ) ≤ D*(H.card:ℝ) := by
    rw [Finset.card_univ,ZMod.card]
    dsimp [D]
    rw [div_mul_cancel₀ _ hH0.ne']
  have hCo : ((Finset.univ : Finset (ZMod p)).card:ℝ) ≤ L^2*(T.card:ℝ) := by
    rw [Finset.card_univ,ZMod.card]
    have hh := rowWindow_exp_mass S r P hP2 hRank hrad hr1
    simpa only [L,pow_two,← Real.exp_add,← two_mul] using hh
  have hD' : D ≤ Real.exp (2*P^2) := by
    have h := (div_le_iff₀ hH0).2 (rowWindow_exp_mass F rH P₀ hP hF hrH hrH1)
    exact h.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hP]) hPA 2) (by norm_num)))
  have hAngular (h : ZMod p) (hh : h∈T) (x : ZMod p) (hx : x∈T) :
      ‖E (M x*h-M h*x)-1‖ ≤ β/(2*D) := by
    have hs := hskew x hx h hh
    change ‖E (M x*h-M h*x)-1‖ ≤ β*(H.card:ℝ)/(2*(p:ℝ)) at hs
    refine hs.trans_eq ?_
    dsimp [D]
    field_simp [hp.ne',hH0.ne']
  have hHW : H⊆W := rowWindow_mono F (by linarith only [hhr,hR])
  have hTW : T⊆W := hTH.trans hHW
  have hadd (a h : ZMod p) (hh : h∈T) (ht : a+h∈H) : M (a+h)=M a+M h := by
    have ha : a∈W := by simpa only [add_sub_cancel_right] using hminus (a+h) ht h hh
    exact hM a ha h (hTW hh) (hHW ht)
  obtain ⟨ξ,hξ⟩ := anchor_quantitative E he hE M H Finset.univ T T Finset.univ u v
    (fun x => (f x:ℂ)) β D L hD hL hH hT hT hAb hCo
    (fun _ _ _ _ => Finset.mem_univ _) (fun a _ h => hadd a h)
    (fun _ _ _ _ => Finset.mem_univ _) (fun h hh x hx => hM h (hTW hh) x (hTW hx) (hplus h hh x hx))
    hu hv hf' hPacket hAngular
  have hBias : Real.exp (-(4*P^2)) ≤ β/(2*D*L) := by
    apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hD) hL)).2
    have hPGap : P ≤ P^2-1 := by
      have h := mul_nonneg (show 0 ≤ P by linarith only [hP2]) (show 0 ≤ P-2 by linarith only [hP2])
      nlinarith only [h,hP2]
    have hh : 2 ≤ Real.exp (P^2-P) := by
      have hx := Real.add_one_le_exp (P^2-P)
      linarith only [hx,hPGap]
    have hmon := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(P^2))).le
    rw [← Real.exp_add,show -(P^2)+(P^2-P)= -P by ring] at hmon
    calc
      _ ≤ Real.exp (-(4*P^2))*(2*Real.exp (2*P^2)*L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD' (by norm_num)) hL.le) (Real.exp_pos _).le
      _ = Real.exp (-(P^2))*2 := by
        dsimp [L]
        calc
          _ = (Real.exp (-(4*P^2))*Real.exp (2*P^2)*Real.exp (P^2))*2 := by ring
          _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := hmon.trans ((Real.exp_le_exp.mpr (by linarith only [hPA])).trans hβ)
  refine ⟨S,r,fun x => ZMod.toAddCircle (diagonal M x),ξ,hRank,hrad,hr1,?_,?_⟩
  · intro y z hz hz2 hy hy1 hy2
    exact diagonal_anchored (↑W : Set (ZMod p)) M (fun a b ha hb hab => hM a ha b hb hab) y z (hTW hz) (hTW hz2) (hTW hy) (hTW hy1) (hTW hy2)
  · simp only [← map_add]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBias hp.le) (Nat.cast_nonneg _)).trans hξ


end Event142PrimeFreiman

/- Local proof component: GraphBoundedRows. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AnchoredTransport (cycleChar)

/-- A.2 complete from the sole BSG/growth input, with exact chart rank,
radius, anchor and an absolute lower bound in terms of an inner window. -/
theorem linearized_actual_rows_from_growth_bounded (hBSG : PrimeGraphBSGGrowth) :
    ∃ q : ℕ, 1 ≤ q ∧
      ∀ (p : ℕ) [Fact p.Prime] (χ : AddChar (AddCircle (1:ℝ)) ℂ),
        (∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ))) →
        ∀ (f : ZMod p→ℝ), (∀ x, |f x| ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (p:ℝ)^4*δ^8 ≤ rawCube f →
            let Q : ℝ := 16*(16/δ^32)^(3*q)
            ∃ (F : Finset (ZMod p)) (r : ℝ) (L : ZMod p→ZMod p) (a₀ ν : ZMod p),
              (F.card:ℝ) ≤ (2:ℝ)^37*(1+Real.log Q)^5 ∧
              Real.exp (-(64*(1+Real.log Q)))/(4*Real.pi) ≤ r ∧ r ≤ 1 ∧
              (∀ x∈rowWindow F r, ∀ y∈rowWindow F r, x+y∈rowWindow F r → L (x+y)=L x+L y) ∧
              δ^4/(2*Q)*(p:ℝ)*((rowWindow F (r/8)).card:ℝ) ≤
                ∑ h∈rowWindow F (r/4), ‖derivativeRow (cycleChar χ) f (a₀+h) (ν+L h)‖ := by
  classical
  obtain ⟨q,hq,h⟩ := actual_cube_to_refined_graph hBSG
  refine ⟨q,hq,?_⟩
  intro p hp χ hχ f hf δ hδ hδ1 hcube Q
  obtain ⟨Γ,hΓ,hg,hg4,hcard,hscore⟩ := h p χ hχ f hf δ hδ hδ1 hcube
  let H := Γ.image Prod.fst
  let P := Event142AlmostPeriodicBohr.logDensity H
  let r := Real.exp (-(64*P))/(4*Real.pi)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hHpos : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hΓ.image Prod.fst)
  have hHQ : (p:ℝ) ≤ Q*(H.card:ℝ) := by
    have he : H.card=Γ.card := Finset.card_image_of_injOn hg
    rwa [he]
  have hQ : 0 < Q := by
    by_contra h
    exact (not_le_of_gt (hp0.trans_le hHQ)) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hHpos.le)
  have hPH : P ≤ 1+Real.log Q := by
    have h1 : (p:ℝ)/(H.card:ℝ) ≤ Q := (div_le_iff₀ hHpos).2 hHQ
    have hh := Real.log_le_log (div_pos hp0 hHpos) h1
    dsimp [P,Event142AlmostPeriodicBohr.logDensity]
    linarith only [hh]
  have hP0 : 0 ≤ P := by
    have hcard : H.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ H
    have h1 : 1 ≤ (p:ℝ)/(H.card:ℝ) := (le_div_iff₀ hHpos).2
      (by simpa only [one_mul] using (show (H.card:ℝ) ≤ p by exact_mod_cast hcard))
    have h2 := Real.log_nonneg h1
    dsimp [P,Event142AlmostPeriodicBohr.logDensity]
    linarith only [h2]
  obtain ⟨F,L,a₀,ν,hF,_,hadd,hrows⟩ :=
    actual_graph_to_local_row_mass χ hχ Γ hΓ hg4
      (fun a k => ‖derivativeRow (cycleChar χ) f a k‖) (fun _ _ => norm_nonneg _)
      (δ^4*(p:ℝ)/2) (div_nonneg (mul_nonneg (pow_nonneg hδ.le _) hp0.le) (by norm_num)) hscore
  refine ⟨F,r,L,a₀,ν,?_,?_,?_,hadd,?_⟩
  · exact hF.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPH 5) (by norm_num))
  · apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) Real.pi_pos.le)
    apply Real.exp_le_exp.mpr
    linarith only [hPH]
  · apply (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).2
    have h := Real.exp_le_one_iff.mpr (show -(64*P) ≤ 0 by linarith only [hP0])
    linarith only [h,Real.two_le_pi]
  · let M := ((rowWindow F (r/8)).card:ℝ)
    have hM : 0 ≤ M := Nat.cast_nonneg _
    have hRatio : (p:ℝ)/Q ≤ (H.card:ℝ) := (div_le_iff₀ hQ).2 (by
      simpa only [mul_comm (H.card:ℝ)] using hHQ)
    have hl := mul_le_mul_of_nonneg_right hRatio hM
    have hδ4 : 0 ≤ δ^4/2 := div_nonneg (pow_nonneg hδ.le _) (by norm_num)
    change δ^4/(2*Q)*(p:ℝ)*M ≤ _
    refine le_trans ?_ hrows
    calc
      δ^4/(2*Q)*(p:ℝ)*M = (δ^4/2)*((p:ℝ)/Q*M) := by ring
      _ ≤ (δ^4/2)*((H.card:ℝ)*M) := mul_le_mul_of_nonneg_left hl hδ4
      _ = δ^4*(p:ℝ)/2*((H.card:ℝ)*M/(p:ℝ)) := by field_simp [hp0.ne']


end Event142PrimeFreiman

/- Local proof component: ClosedInverse. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AnchoredTransport

noncomputable def graphWindowScale (Q : ℝ) : ℝ :=
  let T := 1+Real.log Q
  2+(2:ℝ)^37*T^5+64*T+|Real.log (32*Real.pi)|

noncomputable def preSymmetryBudget (Q δ : ℝ) : ℝ :=
  let X := graphWindowScale Q
  X+2*X^2+|Real.log (2*Q)|+4*|Real.log δ|+2

set_option maxHeartbeats 1000000 in
/-- Full finite inverse assembly on a closed Bohr chart, from the sole
polynomial BSG/growth input. The logs may be replaced by a coarse power
budget without changing the underlying phase. -/
theorem closed_local_inverse_from_growth (hBSG : PrimeGraphBSGGrowth) :
    ∃ q : ℕ, 1 ≤ q ∧
      ∀ (p : ℕ) [Fact p.Prime] (χ : AddChar (AddCircle (1:ℝ)) ℂ),
        (∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ))) →
        ∀ (f : ZMod p→ℝ), (∀ x, |f x| ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (p:ℝ)^4*δ^8 ≤ rawCube f →
            let Q₀ : ℝ := 16*(16/δ^32)^(3*q)
            let P₀ := preSymmetryBudget Q₀ δ
            let P := terminalChartBudget P₀
            4096*P₀^4 ≤ Real.log (p:ℝ) →
            ∃ (S : Finset (ZMod p)) (r : ℝ) (Q : ZMod p→AddCircle (1:ℝ)) (ξ : ZMod p→ZMod p),
              (S.card:ℝ) ≤ P ∧ Real.exp (-P) ≤ r ∧ r ≤ 1 ∧
              let B := rowWindow S r
              (∀ y z : ZMod p, z∈B → z+z∈B → y∈B → y+z∈B → y+z+z∈B →
                Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0) ∧
              Real.exp (-(4*P^2))*(p:ℝ)*(B.card:ℝ) ≤
                  ∑ a : ZMod p, ‖∑ x∈B,(f (a+x):ℂ)*χ (Q x+ZMod.toAddCircle (ξ a*x))‖ := by
  obtain ⟨q,hq,hInv⟩ := linearized_actual_rows_from_growth_bounded hBSG
  refine ⟨q,hq,?_⟩
  intro p hp χ hχ f hf δ hδ hδ1 hCube Q₀ P₀ P hLg
  let T := 1+Real.log Q₀
  let X := graphWindowScale Q₀
  have hδ32 : 0 < δ^32 := pow_pos hδ _
  have hK : 1 ≤ 16/δ^32 := by
    apply (le_div_iff₀ hδ32).2
    have h := pow_le_one₀ hδ.le hδ1 (n := 32)
    linarith only [h]
  have hQ : 1 ≤ Q₀ := by
    change 1 ≤ 16*(16/δ^32)^(3*q)
    have h := one_le_pow₀ hK (n := 3*q)
    linarith only [h]
  have hQ0 : 0 < Q₀ := zero_lt_one.trans_le hQ
  have hT : 1 ≤ T := by dsimp [T]; linarith only [Real.log_nonneg hQ]
  have hTp : 0 ≤ T := zero_le_one.trans hT
  have hX : 2 ≤ X := by
    dsimp [X,graphWindowScale]
    change 2 ≤ 2+(2:ℝ)^37*T^5+64*T+|Real.log (32*Real.pi)|
    have h1 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2^37) (pow_nonneg hTp 5)
    linarith only [h1,hTp,abs_nonneg (Real.log (32*Real.pi))]
  have hXrank : (2:ℝ)^37*T^5 ≤ X := by
    dsimp [X,graphWindowScale]
    change (2:ℝ)^37*T^5 ≤ 2+(2:ℝ)^37*T^5+64*T+|Real.log (32*Real.pi)|
    linarith only [hTp,abs_nonneg (Real.log (32*Real.pi))]
  have hXrad : 64*T+|Real.log (32*Real.pi)| ≤ X := by
    dsimp [X,graphWindowScale]
    change 64*T+|Real.log (32*Real.pi)| ≤ 2+(2:ℝ)^37*T^5+64*T+|Real.log (32*Real.pi)|
    have h1 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2^37) (pow_nonneg hTp 5)
    linarith only [h1]
  have hP₀X : X ≤ P₀ := by
    change X ≤ X+2*X^2+|Real.log (2*Q₀)|+4*|Real.log δ|+2
    linarith only [sq_nonneg X,abs_nonneg (Real.log (2*Q₀)),abs_nonneg (Real.log δ)]
  have hP₀ : 2 ≤ P₀ := hX.trans hP₀X
  obtain ⟨F,R,Λ,a₀,ν,hF,hRmin,hR1,hΛ,hMass⟩ := hInv p χ hχ f hf δ hδ hδ1 hCube
  have hF' : (F.card:ℝ) ≤ X := hF.trans hXrank
  let rH := R/4
  have hR8 : Real.exp (-X) ≤ R/8 := by
    have hπ : 0 < 32*Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hLG : Real.exp (-X) ≤ Real.exp (-(64*T))/(32*Real.pi) := by
      apply (le_div_iff₀ hπ).2
      calc
        _ = Real.exp (-X)*Real.exp (Real.log (32*Real.pi)) := by rw [Real.exp_log hπ]
        _ = Real.exp (-X+Real.log (32*Real.pi)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hXrad,le_abs_self (Real.log (32*Real.pi))])
    refine hLG.trans ?_
    have hEq : Real.exp (-(64*T))/(32*Real.pi) = (Real.exp (-(64*T))/(4*Real.pi))/8 := by ring
    rw [hEq]
    exact div_le_div_of_nonneg_right hRmin (by norm_num)
  have hR0 : 0 < R := by linarith only [(Real.exp_pos (-X)).trans_le hR8]
  have hrH : Real.exp (-P₀) ≤ rH := by
    refine (Real.exp_le_exp.mpr (by linarith only [hP₀X])).trans (hR8.trans ?_)
    change R/8 ≤ R/4
    linarith only [hR0]
  have hrH1 : rH ≤ 1 := by change R/4 ≤ 1; linarith only [hR1]
  have hChart : 4*rH ≤ R := by dsimp [rH]; linarith
  let W := rowWindow F (R/8)
  let H := rowWindow F rH
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmassW : (p:ℝ) ≤ Real.exp (2*X^2)*(W.card:ℝ) :=
    rowWindow_exp_mass F (R/8) X hX hF' hR8 (by linarith only [hR1])
  have hsmall : Real.exp (-P₀) ≤ (δ^4/(2*Q₀))*Real.exp (-(2*X^2)) := by
    have hδ4 : 0 < δ^4 := pow_pos hδ _
    have hQ2 : 0 < 2*Q₀ := mul_pos (by norm_num) hQ0
    have hFrac : 0 < δ^4/(2*Q₀) := div_pos hδ4 hQ2
    apply (Real.log_le_log_iff (Real.exp_pos _) (mul_pos hFrac (Real.exp_pos _))).1
    rw [Real.log_exp,Real.log_mul hFrac.ne' (Real.exp_ne_zero _),Real.log_div hδ4.ne' hQ2.ne',
      Real.log_pow, Real.log_exp]
    norm_num
    change 2*X^2 ≤ (X+2*X^2+|Real.log (2*Q₀)|+4*|Real.log δ|+2) +
      (4*Real.log δ-Real.log (2*Q₀))
    linarith only [hX, le_abs_self (Real.log (2*Q₀)), neg_le_abs (Real.log δ)]
  have hH : (H.card:ℝ) ≤ (p:ℝ) := by
    exact_mod_cast (by simpa only [ZMod.card] using Finset.card_le_univ H : H.card ≤ p)
  have hFrac : 0 ≤ δ^4/(2*Q₀) := div_nonneg (pow_nonneg hδ.le 4) (mul_nonneg (by norm_num) hQ0.le)
  have hRows : Real.exp (-P₀)*(p:ℝ)*(H.card:ℝ) ≤
      ∑ h∈H, ‖derivativeRow (cycleChar χ) f (a₀+h) (ν+Λ h)‖ := by
    calc
      _ ≤ ((δ^4/(2*Q₀))*Real.exp (-(2*X^2)))*(p:ℝ)*(H.card:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hp0.le) (Nat.cast_nonneg _)
      _ = (δ^4/(2*Q₀))*(Real.exp (-(2*X^2))*(p:ℝ))*(H.card:ℝ) := by ring
      _ ≤ (δ^4/(2*Q₀))*(W.card:ℝ)*(H.card:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rowWindow_mass_inv W X hmassW) hFrac)
          (Nat.cast_nonneg _)
      _ ≤ (δ^4/(2*Q₀))*(W.card:ℝ)*(p:ℝ) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hFrac (Nat.cast_nonneg _))
      _ = (δ^4/(2*Q₀))*(p:ℝ)*(W.card:ℝ) := by ring
      _ ≤ _ := hMass
  exact local_quadratic_from_linearized_rows χ hχ F R rH P₀ (Real.exp (-P₀)) hP₀
    (hF'.trans hP₀X) hrH hrH1 hChart le_rfl hLg Λ hΛ a₀ ν f hf hRows


end Event142PrimeFreiman

/- Local proof component: StrictWindowShift. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AnchoredTransport
open Event142BohrRegularityFree (bohr)

/-- A finite closed chart equals the strict chart at the next occurring
coordinate threshold. The chart itself and every correlation are unchanged. -/
theorem rowWindow_equals_strict {p : ℕ} [NeZero p] (F : Finset (ZMod p)) (r : ℝ) :
    ∃ r' : ℝ, r < r' ∧ rowWindow F r=bohr F r' := by
  classical
  let C := (Finset.univ.product F).image (fun q : ZMod p×ZMod p => ‖ZMod.toAddCircle (q.2*q.1)‖)
  let U := C.filter (fun y => r < y)
  have hc (x k : ZMod p) (hk : k∈F) : ‖ZMod.toAddCircle (k*x)‖∈C :=
    Finset.mem_image.mpr ⟨(x,k),Finset.mem_product.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩
  have hcongr (s : ℝ) (hs : r < s) (hgap : ∀ c∈C, c < s → c ≤ r) :
      rowWindow F r=bohr F s := by
    ext x
    rw [mem_rowWindow]
    simp only [bohr,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h k hk => (h k hk).trans_lt hs,fun h k hk => hgap _ (hc x k hk) (h k hk)⟩
  by_cases hU : U.Nonempty
  · let s := U.min' hU
    have hsU : s∈U := Finset.min'_mem _ _
    have hs : r < s := (Finset.mem_filter.mp hsU).2
    refine ⟨s,hs,hcongr s hs ?_⟩
    intro c hc' hlt
    by_contra! hh
    exact (not_le_of_gt hlt) (Finset.min'_le U c (Finset.mem_filter.mpr ⟨hc',hh⟩))
  · let s := r+1
    have hs : r < s := by dsimp [s]; linarith
    refine ⟨s,hs,hcongr s hs ?_⟩
    intro c hc' _
    by_contra! hh
    exact hU ⟨c,Finset.mem_filter.mpr ⟨hc',hh⟩⟩

set_option maxHeartbeats 600000 in
/-- The BSG-only finite assembly matches the exact strict-window shape of
RawBohrInverse. The only remaining venue adapter is a uniform one-variable
power bound for the explicit P₀ and P expressions. -/
theorem strict_local_inverse_from_growth (hBSG : PrimeGraphBSGGrowth) :
    ∃ q : ℕ, 1 ≤ q ∧
      ∀ (p : ℕ) [Fact p.Prime] (χ : AddChar (AddCircle (1:ℝ)) ℂ),
        (∀ x : ℝ, χ (x : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*Complex.I*(x:ℂ))) →
        ∀ (f : ZMod p→ℝ), (∀ x, |f x| ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (p:ℝ)^4*δ^8 ≤ rawCube f →
            let Q₀ : ℝ := 16*(16/δ^32)^(3*q)
            let P₀ := preSymmetryBudget Q₀ δ
            let P := terminalChartBudget P₀
            4096*P₀^4 ≤ Real.log (p:ℝ) →
            ∃ (S : Finset (ZMod p)) (r : ℝ) (Q : ZMod p→AddCircle (1:ℝ)) (ξ : ZMod p→ZMod p),
              (S.card:ℝ) ≤ P ∧ Real.exp (-P) ≤ r ∧
              let B := bohr S r
              (∀ y z : ZMod p, z∈B → z+z∈B → y∈B → y+z∈B → y+z+z∈B →
                Q (y+z+z)-Q (y+z)-Q (y+z)+Q y = Q (z+z)-Q z-Q z+Q 0) ∧
              Real.exp (-(4*P^2))*(p:ℝ)*(B.card:ℝ) ≤
                  ∑ a : ZMod p, ‖∑ x∈B,(f (a+x):ℂ)*χ (Q x+ZMod.toAddCircle (ξ a*x))‖ := by
  obtain ⟨q,hq,h⟩ := closed_local_inverse_from_growth hBSG
  refine ⟨q,hq,?_⟩
  intro p hp χ hχ f hf δ hδ hδ1 hc Q₀ P₀ P hlarge
  obtain ⟨S,r,Q,ξ,hS,hr,_,hQ,hBias⟩ := h p χ hχ f hf δ hδ hδ1 hc hlarge
  obtain ⟨r',hrr,heq⟩ := rowWindow_equals_strict S r
  rw [heq] at hQ hBias
  exact ⟨S,r',Q,ξ,hS,hr.trans hrr.le,hQ,hBias⟩


end Event142PrimeFreiman

/- Local proof component: FrontierPacking. -/

open scoped BigOperators

namespace Event142PrimeFreiman
open Event142AlmostPeriodicBohr (log_two_coarse)
open Event142BohrRegularityFree (RawBohrInverse bohr regularity_free_to_literal_child)

noncomputable def envelopeBase (δ : ℝ) : ℝ := 2*Real.log (3/δ)
def DeltaEnvelope (f : ℝ→ℝ) (n : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ f δ ∧ f δ ≤ C*envelopeBase δ^n

lemma envelope_base_ge (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ envelopeBase δ := by
  have h : (2:ℝ) ≤ 3/δ := (le_div_iff₀ hδ).2 (by linarith only [hδ1])
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2) h
  dsimp [envelopeBase]
  linarith only [hh,log_two_coarse.1]

lemma envelope_const (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : DeltaEnvelope (fun _ => a) n := by
  refine ⟨a+1,by linarith,fun δ hδ hδ1 => ⟨ha,?_⟩⟩
  exact (show a ≤ a+1 by linarith).trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (envelope_base_ge δ hδ hδ1)))

lemma envelope_pad {f : ℝ→ℝ} {m n : ℕ} (hf : DeltaEnvelope f m) (hmn : m ≤ n) :
    DeltaEnvelope f n := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun δ hδ hδ1 => ⟨(h δ hδ hδ1).1,(h δ hδ hδ1).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (envelope_base_ge δ hδ hδ1) hmn)
    (zero_le_one.trans hC)

lemma envelope_add {f g : ℝ→ℝ} {n : ℕ} (hf : DeltaEnvelope f n) (hg : DeltaEnvelope g n) :
    DeltaEnvelope (fun x => f x+g x) n := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,h'⟩ := hg
  refine ⟨C+D,by linarith,fun δ hδ hδ1 => ?_⟩
  have h1 := h δ hδ hδ1
  have h2 := h' δ hδ hδ1
  exact ⟨add_nonneg h1.1 h2.1,by rw [add_mul]; exact add_le_add h1.2 h2.2⟩

lemma envelope_scale {f : ℝ→ℝ} {n : ℕ} (a : ℝ) (ha : 0 ≤ a) (hf : DeltaEnvelope f n) :
    DeltaEnvelope (fun x => a*f x) n := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨(a+1)*C,le_mul_of_one_le_right (by linarith) hC |> (by linarith : (1:ℝ) ≤ a+1).trans,?_⟩
  intro δ hδ hδ1
  have h1 := h δ hδ hδ1
  refine ⟨mul_nonneg ha h1.1,(mul_le_mul_of_nonneg_left h1.2 ha).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (zero_le_one.trans hC)
    (pow_nonneg (zero_le_one.trans (envelope_base_ge δ hδ hδ1)) _))

lemma envelope_pow {f : ℝ→ℝ} {d : ℕ} (hf : DeltaEnvelope f d) (n : ℕ) :
    DeltaEnvelope (fun x => f x^n) (d*n) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C^n,one_le_pow₀ hC,fun δ hδ hδ1 => ?_⟩
  have h1 := h δ hδ hδ1
  refine ⟨pow_nonneg h1.1 _,(pow_le_pow_left₀ h1.1 h1.2 n).trans_eq ?_⟩
  rw [mul_pow,← pow_mul]

noncomputable def exactGrowthRatio (q : ℕ) (δ : ℝ) : ℝ := 16*(16/δ^32)^(3*q)

lemma envelope_abslogdelta : DeltaEnvelope (fun δ => |Real.log δ|) 1 := by
  refine ⟨1,le_rfl,fun δ hδ hδ1 => ⟨abs_nonneg _,?_⟩⟩
  have h := Real.log_nonpos hδ.le hδ1
  have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  change |Real.log δ| ≤ 1*envelopeBase δ^1
  rw [abs_of_nonpos h,pow_one,one_mul,envelopeBase,Real.log_div (by norm_num) hδ.ne']
  linarith only [h,h3]

lemma exactGrowthRatio_log (q : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Real.log (exactGrowthRatio q δ) =
      4*Real.log 2 + (3*(q:ℝ))*(4*Real.log 2-32*Real.log δ) := by
  unfold exactGrowthRatio
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ hδ.ne'))),
    Real.log_pow, Real.log_div (by norm_num) (pow_ne_zero _ hδ.ne'), Real.log_pow]
  rw [show (16:ℝ)=2^4 by norm_num, Real.log_pow]
  push_cast
  ring

lemma envelope_log_growth (q : ℕ) : DeltaEnvelope (fun δ => Real.log (exactGrowthRatio q δ)) 1 := by
  have hq : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
  refine ⟨4+108*(q:ℝ),by linarith only [hq],?_⟩
  intro δ hδ hδ1
  have h := Real.log_nonpos hδ.le hδ1
  have hb := envelope_base_ge δ hδ hδ1
  have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have hδB : -Real.log δ ≤ envelopeBase δ := by
    rw [envelopeBase,Real.log_div (by norm_num) hδ.ne']
    linarith only [h,h3]
  change 0 ≤ Real.log (exactGrowthRatio q δ) ∧ Real.log (exactGrowthRatio q δ) ≤ (4+108*(q:ℝ))*envelopeBase δ^1
  rw [exactGrowthRatio_log q δ hδ,pow_one]
  constructor
  · have hL : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
    exact add_nonneg (mul_nonneg (by norm_num) hL)
      (mul_nonneg (mul_nonneg (by norm_num) hq) (by linarith only [hL,h]))
  · have h2 := log_two_coarse.2
    have hs : 4*Real.log 2-32*Real.log δ ≤ 36*envelopeBase δ := by linarith only [hb,hδB,h2]
    have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hq)
    linarith only [hb,h2,hm]

lemma envelope_abs_log_twice_growth (q : ℕ) :
    DeltaEnvelope (fun δ => |Real.log (2*exactGrowthRatio q δ)|) 1 := by
  obtain ⟨C,hC,h⟩ := envelope_add (envelope_const (Real.log 2) (Real.log_nonneg (by norm_num)) 1)
    (envelope_log_growth q)
  refine ⟨C,hC,fun δ hδ hδ1 => ?_⟩
  have hp : 0 < exactGrowthRatio q δ := mul_pos (by norm_num)
    (pow_pos (div_pos (by norm_num) (pow_pos hδ _)) _)
  change 0 ≤ |Real.log (2*exactGrowthRatio q δ)| ∧ |Real.log (2*exactGrowthRatio q δ)| ≤ C*envelopeBase δ^1
  rw [Real.log_mul (by norm_num) hp.ne',abs_of_nonneg (h δ hδ hδ1).1]
  exact h δ hδ hδ1

lemma envelope_pre_symmetry (q : ℕ) :
    DeltaEnvelope (fun δ => preSymmetryBudget (exactGrowthRatio q δ) δ) 10 := by
  have hT := envelope_add (envelope_const 1 one_pos.le 1) (envelope_log_growth q)
  have hP5 : DeltaEnvelope (fun δ => graphWindowScale (exactGrowthRatio q δ)) 5 := by
    unfold graphWindowScale
    exact envelope_add
      (envelope_add
        (envelope_add (envelope_const 2 (by norm_num) 5)
          (envelope_scale _ (by norm_num) (envelope_pow hT 5)))
        (envelope_pad (envelope_scale 64 (by norm_num) hT) (by decide)))
      (envelope_const _ (abs_nonneg _) 5)
  unfold preSymmetryBudget
  exact envelope_add (envelope_add (envelope_add
    (envelope_add (envelope_pad hP5 (by decide)) (envelope_scale 2 (by norm_num) (envelope_pow hP5 2)))
    (envelope_pad (envelope_abs_log_twice_growth q) (by decide)))
    (envelope_pad (envelope_scale 4 (by norm_num) envelope_abslogdelta) (by decide)))
    (envelope_const 2 (by norm_num) 10)

lemma envelope_terminal (q : ℕ) :
    DeltaEnvelope (fun δ => terminalChartBudget (preSymmetryBudget (exactGrowthRatio q δ) δ)) 200 := by
  have hP := envelope_pre_symmetry q
  have hD := envelope_scale 16 (by norm_num) (envelope_pow hP 2)
  have hD2 := envelope_pow hD 2
  unfold terminalChartBudget
  exact envelope_add (envelope_add
    (envelope_add
      (envelope_add (envelope_pad (envelope_scale 2 (by norm_num) hD) (by decide))
        (envelope_scale _ (by norm_num) (envelope_pow (envelope_scale 3 (by norm_num) hD2) 5)))
      (envelope_add (envelope_add
        (envelope_pad (envelope_scale 200 (by norm_num) hD2) (by decide))
        (envelope_pad (envelope_scale 5 (by norm_num) (envelope_pow hP 2)) (by decide)))
        (envelope_const _ (abs_nonneg _) 200)))
    (envelope_pad hP (by decide)))
    (envelope_const 2 (by norm_num) 200)

set_option maxHeartbeats 900000 in
theorem raw_inverse_from_growth (hBSG : PrimeGraphBSGGrowth) : RawBohrInverse := by
  obtain ⟨q,hq,h⟩ := strict_local_inverse_from_growth hBSG
  obtain ⟨C,hC,hEnv⟩ := envelope_add
    (envelope_add (envelope_const 2 (by norm_num) 400)
      (envelope_add (envelope_pad (envelope_terminal q) (by decide))
        (envelope_scale 4 (by norm_num) (envelope_pow (envelope_terminal q) 2))))
    (envelope_pad (envelope_scale 4096 (by norm_num) (envelope_pow (envelope_pre_symmetry q) 4)) (by decide))
  refine ⟨C*2^400,400,?_,by decide,?_⟩
  · have h2 : (2:ℝ) ≤ 2^400 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 1 ≤ 400)
    calc
      _ ≤ _ := h2
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
  intro p hp f hf δ hδ hδ1 PBig hpLg hCube χ hχ
  let Q₀ := exactGrowthRatio q δ
  let P₀ := preSymmetryBudget Q₀ δ
  let P := terminalChartBudget P₀
  have hBound := (hEnv δ hδ hδ1).2
  change 2+(P+4*P^2)+4096*P₀^4 ≤ C*(2*Real.log (3/δ))^400 at hBound
  rw [mul_pow,← mul_assoc] at hBound
  change 2+(P+4*P^2)+4096*P₀^4 ≤ PBig at hBound
  have hPn := (show DeltaEnvelope (fun δ => terminalChartBudget (preSymmetryBudget (exactGrowthRatio q δ) δ)) 200 from
    envelope_terminal q)
  obtain ⟨_,_,hn⟩ := hPn
  have hP : 0 ≤ P := (hn δ hδ hδ1).1
  have hP04 : (0:ℝ) ≤ P₀^4 := by rw [show 4=2*2 by decide,pow_mul]; exact sq_nonneg _
  have hBig : 2 ≤ PBig := by linarith only [hBound,hP,sq_nonneg P,hP04]
  have hweak : 4096*P₀^4 ≤ Real.log (p:ℝ) := by
    change 128*PBig^3 ≤ Real.log (p:ℝ) at hpLg
    have hBig0 : 0 ≤ PBig := by linarith only [hBig]
    have hBig1 : 1 ≤ PBig := by linarith only [hBig]
    calc
      _ ≤ PBig := by linarith only [hBound,hP,sq_nonneg P]
      _ ≤ PBig*(PBig^2) := le_mul_of_one_le_right hBig0 (one_le_pow₀ hBig1)
      _ = PBig^3 := by ring
      _ ≤ 128*PBig^3 := by linarith only [pow_nonneg hBig0 3]
      _ ≤ _ := hpLg
  obtain ⟨S,r,Q,ξ,hS,hr,hQ,hBias⟩ := h p χ hχ f hf δ hδ hδ1 hCube hweak
  change (S.card:ℝ) ≤ P at hS
  change Real.exp (-P) ≤ r at hr
  refine ⟨S,r,Real.exp (-PBig),Q,ξ,hBig,?_,?_,le_rfl,?_,hQ,?_⟩
  · exact hS.trans (by linarith only [hBound,sq_nonneg P,hP04])
  · exact (Real.exp_le_exp.mpr (by linarith only [hBound,sq_nonneg P,hP04])).trans hr
  · exact Real.exp_le_one_iff.mpr (by linarith only [hBig])
  · have he := Real.exp_le_exp.mpr (show -PBig ≤ -(4*P^2) by
      linarith only [hBound,hP,hP04])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hBias

theorem literal_H1_from_growth (hBSG : PrimeGraphBSGGrowth) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1.H1 :=
  regularity_free_to_literal_child (raw_inverse_from_growth hBSG)


end Event142PrimeFreiman

/- Local proof component: BSGFromExact. -/

/-!
# Explicit symmetric Balog–Szemerédi–Gowers for the registry H3

The energy-to-popular-differences argument counts ordered quadruples as stated
by H3. Dependent random choice (as in the Fox–Sudakov approach) produces a
large set in which any two vertices have many four-edge paths. The four edge
differences encode the path and label the endpoint difference.

For prior formalizations of Balog–Szemerédi–Gowers with different constants,
see Adam McKenna's mathlib-only development:
https://github.com/mysticflounder/lean-formalizations/blob/main/lean/LeanFormalizations/Combinatorics/Additive/BalogSzemerediGowers.lean
The code below is an independent implementation of the explicit bound required
by this registry statement.
-/

namespace Event142BSG
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem popular_edges (A : Finset G) (hA : A.Nonempty) (c : ℝ) (hc : 0 < c)
    (hE : c * (A.card : ℝ)^3 ≤
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card) :
    ∃ D : Finset G, (D.card : ℝ) ≤ 2 * (A.card : ℝ) / c ∧
      c / 2 * (A.card : ℝ)^2 ≤
        (((A ×ˢ A).filter (fun q => q.1 - q.2 ∈ D)).card : ℝ) := by
  classical
  let S := A ×ˢ A
  let n : ℝ := A.card
  let df (z : G × G) := z.1 - z.2
  let r (d : G) : ℕ := (S.filter fun z => df z = d).card
  let R := S.image df
  let D := R.filter fun d => c * n / 2 ≤ (r d : ℝ)
  let P := S.filter fun z => df z ∈ D
  let J := S.filter fun z => df z ∉ D
  have hn : 0 < n := by
    change 0 < (A.card : ℝ)
    exact_mod_cast hA.card_pos
  have hS : (S.card : ℝ) = n^2 := by
    simp [S, n, pow_two]
  have rle (d : G) : (r d : ℝ) ≤ n := by
    have HH : r d ≤ A.card := by
      apply Finset.card_le_card_of_injOn (fun p : G × G => p.1)
      · intro z hz
        exact (mem_product.mp (mem_filter.mp hz).1).1
      · intro x hx y hy hxy
        have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        change x.1 - x.2 = y.1 - y.2 at he
        have hsum := sub_eq_sub_iff_add_eq_add.mp he
        change x.1 = y.1 at hxy
        rw [hxy] at hsum
        exact Prod.ext hxy (add_left_cancel hsum).symm
    change (r d : ℝ) ≤ (A.card : ℝ)
    exact_mod_cast HH
  have hDE : ((S ×ˢ S).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      ((S ×ˢ S).filter (fun q => df q.2 = df q.1)).card := by
    let f (q : (G × G) × (G × G)) := ((q.1.1,q.2.1),(q.2.2,q.1.2))
    let g (q : (G × G) × (G × G)) := ((q.1.1,q.2.2),(q.1.2,q.2.1))
    have hf (q : (G × G) × (G × G)) :
        df (f q).2 = df (f q).1 ↔ q.1.1 + q.1.2 = q.2.1 + q.2.2 := by
      change q.2.2 - q.1.2 = q.1.1 - q.2.1 ↔ _
      rw [sub_eq_sub_iff_add_eq_add, add_comm q.2.2 q.2.1, eq_comm]
    apply Finset.card_bij (fun q _ => f q)
    · intro q hq
      simp only [mem_filter, S, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1,hq.1.2.1⟩,⟨hq.1.2.2,hq.1.1.2⟩⟩, (hf q).mpr hq.2⟩
    · intro q hq z hz he
      have hg := congrArg g he
      simpa [f,g] using hg
    · intro q hq
      refine ⟨g q, ?_, ?_⟩
      · simp only [mem_filter, S, mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.1,hq.1.2.2⟩,⟨hq.1.1.2,hq.1.2.1⟩⟩, (hf (g q)).mp hq.2⟩
      · rfl
  have he_sum : (∑ x ∈ S, (r (df x) : ℝ)) =
      (((S ×ˢ S).filter (fun q => df q.2 = df q.1)).card : ℝ) := by
    have nat_h : (∑ x ∈ S, r (df x)) =
        ((S ×ˢ S).filter (fun q => df q.2 = df q.1)).card := by
      simp only [r, Finset.card_filter]
      exact (Finset.sum_product S S (fun q => if df q.2 = df q.1 then (1 : ℕ) else 0)).symm
    exact_mod_cast nat_h
  have hsum : c*n^3 ≤ ∑ x ∈ S, (r (df x) : ℝ) := by
    rw [he_sum, ← hDE]
    exact hE
  have hp : (∑ x ∈ P, (r (df x) : ℝ)) ≤ n * (P.card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ P, n := Finset.sum_le_sum (fun x _ => rle (df x))
      _ = _ := by simp [mul_comm]
  have hj : (∑ x ∈ J, (r (df x) : ℝ)) ≤ c*n/2 * (J.card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ J, c*n/2 := by
        apply Finset.sum_le_sum
        intro x hx
        have hv := mem_filter.mp hx
        have hin : df x ∈ R := mem_image_of_mem df hv.1
        by_contra! bad
        exact hv.2 (mem_filter.mpr ⟨hin, bad.le⟩)
      _ = _ := by simp [mul_comm]
  have hJsub : (J.card : ℝ) ≤ n^2 := by
    rw [← hS]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset (fun z => df z ∉ D) S))
  have hJ : c*n/2 * (J.card : ℝ) ≤ c*n/2*n^2 :=
    mul_le_mul_of_nonneg_left hJsub (by positivity)
  have hsplit : (∑ x ∈ P, (r (df x) : ℝ)) + (∑ x ∈ J, (r (df x) : ℝ)) =
      ∑ x ∈ S, (r (df x) : ℝ) :=
    Finset.sum_filter_add_sum_filter_not S (fun z => df z ∈ D) (fun x => (r (df x) : ℝ))
  have hP : c/2*n^2 ≤ (P.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [hp, hj, hJ, hsplit, hsum]
  have hPD : (∑ d ∈ D, (r d : ℝ)) = (P.card : ℝ) := by
    have hh : (∑ d ∈ D, r d) = P.card :=
      Finset.sum_card_fiberwise_eq_card_filter S D df
    exact_mod_cast hh
  have hDmass : c*n/2 * (D.card : ℝ) ≤ (P.card : ℝ) := by
    rw [← hPD]
    calc
      _ = ∑ d ∈ D, c*n/2 := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro d hd
        exact (mem_filter.mp hd).2
  have hPsub : (P.card : ℝ) ≤ n^2 := by
    rw [← hS]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset (fun z => df z ∈ D) S))
  have hD : (D.card : ℝ) ≤ 2*n/c := by
    apply (le_div_iff₀ hc).2
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [hDmass,hPsub]
  exact ⟨D,hD,hP⟩

end Event142BSG

namespace Event142BSG
open Finset
variable {X : Type*} [DecidableEq X]

noncomputable def nbr (A : Finset X) (e : X → X → Prop) (b : X) : Finset X := by
  classical exact A.filter (fun a => e a b)
noncomputable def common (A : Finset X) (e : X → X → Prop) (a b : X) : Finset X := by
  classical exact A.filter (fun s => e a s ∧ e b s)
def bad (A : Finset X) (e : X → X → Prop) (θ : ℝ) (a b : X) : Prop :=
  ((common A e a b).card : ℝ) < θ*A.card
noncomputable def badPairs (A W : Finset X) (e : X → X → Prop) (θ : ℝ) : Finset (X×X) := by
  classical exact (W ×ˢ W).filter (fun q => bad A e θ q.1 q.2)
noncomputable def badNbr (A W : Finset X) (e : X → X → Prop) (θ : ℝ) (u : X) : Finset X := by
  classical exact W.filter (bad A e θ u)

noncomputable def edgePairs (A : Finset X) (e : X → X → Prop) : Finset (X×X) := by
  classical exact (A ×ˢ A).filter (fun q : X×X => e q.1 q.2)
noncomputable def middle (A W : Finset X) (e : X → X → Prop) (θ : ℝ) (a b : X) : Finset X := by
  classical exact W.filter (fun t => ¬bad A e θ a t ∧ ¬bad A e θ b t)

theorem mem_nbr (A : Finset X) (e : X → X → Prop) (a b : X) :
    a∈nbr A e b ↔ a∈A ∧ e a b := by classical simp [nbr]
theorem mem_common (A : Finset X) (e : X → X → Prop) (a b s : X) :
    s∈common A e a b ↔ s∈A ∧ e a s ∧ e b s := by classical simp [common]

private theorem edge_sum (A : Finset X) (e : X → X → Prop) :
    (∑ b∈A, ((nbr A e b).card : ℝ)) = ((edgePairs A e).card : ℝ) := by
  classical
  norm_cast
  simp only [nbr,edgePairs,card_filter,sum_product]
  rw [sum_comm]

private theorem bad_count_sum (A : Finset X) (e : X → X → Prop) (θ : ℝ) (ht : 0 ≤ θ) :
    (∑ b∈A, ((badPairs A (nbr A e b) e θ).card : ℝ)) ≤ θ*(A.card:ℝ)^3 := by
  classical
  have split (b : X) : badPairs A (nbr A e b) e θ =
      (A ×ˢ A).filter (fun q => bad A e θ q.1 q.2 ∧ e q.1 b ∧ e q.2 b) := by
    ext q
    simp only [badPairs,mem_filter,mem_product,mem_nbr]
    tauto
  simp_rw [split,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ _q ∈ A ×ˢ A, θ*(A.card:ℝ) := by
      apply sum_le_sum
      intro q _
      by_cases hv : bad A e θ q.1 q.2
      · have he : (∑ b∈A, (if e q.1 b ∧ e q.2 b then (1:ℝ) else 0)) =
          ((common A e q.1 q.2).card : ℝ) := by
          norm_cast
          rw [common,card_filter]
        simp only [hv,true_and,he]
        exact hv.le
      · simp only [hv,false_and,ite_false,sum_const_zero]
        positivity
    _ = _ := by rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]; ring

private theorem bad_deg_sum (A W : Finset X) (e : X → X → Prop) (θ : ℝ) :
    (∑ u∈W, ((badNbr A W e θ u).card : ℝ)) = ((badPairs A W e θ).card : ℝ) := by
  classical
  norm_cast
  simp only [badPairs,badNbr,card_filter,sum_product]

/-- One-step dependent random choice. The graph has the same finite vertex
set on both sides, but no symmetry of the edge predicate is needed. -/
theorem drc (A : Finset X) (hA : A.Nonempty) (e : X → X → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hedge : δ*(A.card:ℝ)^2 ≤ ((edgePairs A e).card : ℝ)) :
    ∃ U W : Finset X, U ⊆ W ∧ W ⊆ A ∧ δ*(A.card:ℝ)/4 ≤ (U.card:ℝ) ∧
      δ*(A.card:ℝ)/2 ≤ (W.card:ℝ) ∧
      ∀ a∈U, ∀ b∈U,
        (W.card:ℝ)/2 ≤ ((middle A W e (δ^2/32) a b).card:ℝ) := by
  classical
  let n : ℝ := A.card
  let θ : ℝ := δ^2/32
  let deg : X → ℝ := fun b => (nbr A e b).card
  let p : X → ℝ := fun b => deg b ^ 2 - 16 * (badPairs A (nbr A e b) e θ).card
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hA.card_pos
  have H1 : δ*n^2 ≤ ∑ b∈A, deg b := by
    dsimp [n,deg]; rwa [edge_sum]
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun b => deg b) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hcs
  have hsq : δ^2*n^3 ≤ ∑ b∈A, (deg b)^2 := by
    have hb : (δ*n^2)^2 ≤ (∑ b∈A, deg b)^2 := pow_le_pow_left₀ (by positivity) H1 2
    apply (le_of_mul_le_mul_right _ hn)
    change (δ^2*n^3)*n ≤ (∑ b∈A, (deg b)^2)*n
    nlinarith only [hb,hcs]
  have hbad := bad_count_sum A e θ (by positivity : 0 ≤ θ)
  have hp : δ^2*n^3/2 ≤ ∑ b∈A, p b := by
    simp only [p,sum_sub_distrib,←mul_sum]
    change _ ≤ (∑ b∈A, (deg b)^2) - 16*(∑ b∈A, ((badPairs A (nbr A e b) e θ).card:ℝ))
    dsimp only [θ] at hbad
    nlinarith only [hbad,hsq]
  obtain ⟨z,hz,hpz⟩ : ∃ z∈A, δ^2*n^2/2 ≤ p z := by
    by_contra! h
    have ht := sum_lt_sum_of_nonempty hA (fun b hb => h b hb)
    simp only [sum_const,nsmul_eq_mul] at ht
    change (∑ b∈A, p b) < n*(δ^2*n^2/2) at ht
    nlinarith only [ht,hp]
  let W := nbr A e z
  let w : ℝ := W.card
  let B := badPairs A W e θ
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hb0 : (0:ℝ) ≤ B.card := by positivity
  change δ^2*n^2/2 ≤ w^2-16*B.card at hpz
  have hw : δ*n/2 ≤ w := by
    have hsq : (δ*n/2)^2 ≤ w^2 := by nlinarith only [hpz,hb0,sq_nonneg (δ*n)]
    exact (sq_le_sq₀ (by positivity) hw0).mp hsq
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hB : 16*(B.card:ℝ) ≤ w^2 := by nlinarith only [hpz,sq_nonneg (δ*n)]
  let U := W.filter (fun u => ((badNbr A W e θ u).card:ℝ) ≤ w/4)
  let J := W.filter (fun u => w/4 < ((badNbr A W e θ u).card:ℝ))
  have hpart : U.card+J.card=W.card := by
    simpa [U,J,not_le] using card_filter_add_card_filter_not (s:=W)
      (fun u => ((badNbr A W e θ u).card:ℝ) ≤ w/4)
  have hsJ : w/4*(J.card:ℝ) ≤ (B.card:ℝ) := by
    calc
      _ = ∑ _u∈J, w/4 := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ∑ u∈J, ((badNbr A W e θ u).card:ℝ) :=
        sum_le_sum fun u hu => (mem_filter.mp hu).2.le
      _ ≤ ∑ u∈W, ((badNbr A W e θ u).card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := bad_deg_sum A W e θ
  have hJ : (J.card:ℝ) ≤ w/4 := by
    apply (le_of_mul_le_mul_left _ (show 0 < w/4 by positivity))
    nlinarith only [hB,hsJ]
  have hpartR : (U.card:ℝ)+(J.card:ℝ)=w := by
    dsimp [w]
    exact_mod_cast hpart
  refine ⟨U,W,filter_subset _ _,filter_subset _ _,by linarith,hw,?_⟩
  intro a ha b hb
  let T := W.filter (fun t => ¬bad A e θ a t ∧ ¬bad A e θ b t)
  have hca : ((badNbr A W e θ a).card:ℝ) ≤ w/4 := (mem_filter.mp ha).2
  have hcb : ((badNbr A W e θ b).card:ℝ) ≤ w/4 := (mem_filter.mp hb).2
  have hs : W \ T ⊆ badNbr A W e θ a ∪ badNbr A W e θ b := by
    intro t ht
    obtain ⟨htW,htT⟩ := mem_sdiff.mp ht
    simp only [T,mem_filter,htW,true_and,not_and_or,not_not] at htT
    rcases htT with h | h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨htW,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨htW,h⟩))
  have hn := (card_le_card hs).trans (card_union_le _ _)
  have hnR : ((W\T).card:ℝ) ≤ (badNbr A W e θ a).card + (badNbr A W e θ b).card := by exact_mod_cast hn
  have ht := card_sdiff_add_card_eq_card (filter_subset (s:=W) (fun t => ¬bad A e θ a t ∧ ¬bad A e θ b t))
  have htR : ((W\T).card:ℝ)+(T.card:ℝ)=w := by
    dsimp [w,T]
    exact_mod_cast ht
  change w/2 ≤ (T.card:ℝ)
  linarith

end Event142BSG

namespace Event142BSG
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def diff (A : Finset G) : Finset G := (A ×ˢ A).image fun q => q.1-q.2
def words (D : Finset G) : Finset ((G×G)×(G×G)) := (D ×ˢ D) ×ˢ (D ×ˢ D)
def label (w : (G×G)×(G×G)) : G := w.1.1-w.1.2+w.2.1-w.2.2

noncomputable def paths (A T D : Finset G) (u w : G) : Finset (G × (G×G)) :=
  (T ×ˢ (A ×ˢ A)).filter (fun q =>
    u-q.2.1∈D ∧ q.1-q.2.1∈D ∧ w-q.2.2∈D ∧ q.1-q.2.2∈D)

private theorem path_mass (A T D : Finset G) (u w : G) :
    (paths A T D u w).card =
      ∑ z∈T, (common A (fun a b => a-b∈D) u z).card *
        (common A (fun a b => a-b∈D) w z).card := by
  classical
  simp only [paths,card_filter,sum_product]
  apply sum_congr rfl
  intro z hz
  have he : (A ×ˢ A).filter (fun q => u-q.1∈D ∧ z-q.1∈D ∧ w-q.2∈D ∧ z-q.2∈D) =
      common A (fun a b => a-b∈D) u z ×ˢ common A (fun a b => a-b∈D) w z := by
    ext q
    simp only [mem_filter,mem_product,mem_common]
    tauto
  simpa only [card_filter,sum_product,card_product] using congrArg Finset.card he

def enc (u w : G) (q : G × (G×G)) : (G×G)×(G×G) :=
  ((u-q.2.1,q.1-q.2.1),(q.1-q.2.2,w-q.2.2))

private theorem label_enc (u w : G) (q : G × (G×G)) : label (enc u w q) = u-w := by
  simp only [label,enc,sub_eq_add_neg,neg_add_rev,neg_neg]
  simp [add_assoc,add_left_comm,add_comm]

private theorem enc_inj (u w : G) : Function.Injective (enc u w) := by
  intro a b he
  have h1 : u-a.2.1=u-b.2.1 := congrArg (fun x : (G×G)×(G×G) => x.1.1) he
  have hb1 : a.2.1=b.2.1 := sub_right_inj.mp h1
  have h2 : a.1-a.2.1=b.1-b.2.1 := congrArg (fun x : (G×G)×(G×G) => x.1.2) he
  rw [hb1] at h2
  have hb2 : a.1=b.1 := sub_left_inj.mp h2
  have h3 : a.1-a.2.2=b.1-b.2.2 := congrArg (fun x : (G×G)×(G×G) => x.2.1) he
  rw [hb2] at h3
  exact Prod.ext hb2 (Prod.ext hb1 (sub_right_inj.mp h3))

private theorem paths_le_fiber (A T D : Finset G) (u w : G) :
    (paths A T D u w).card ≤ ((words D).filter (fun z => label z=u-w)).card := by
  apply card_le_card_of_injOn (enc u w)
  · intro q hq
    have hq' := (mem_filter.mp hq).2
    change enc u w q ∈ (words D).filter (fun z => label z=u-w)
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_product.mpr ⟨hq'.1,hq'.2.1⟩,
       mem_product.mpr ⟨hq'.2.2.2,hq'.2.2.1⟩⟩,label_enc u w q⟩
  · intro a _ b _ he
    exact enc_inj u w he

private theorem lower_fiber (A U W D : Finset G) (δ : ℝ) (hδ : 0 < δ)
    (hW : δ*(A.card:ℝ)/2 ≤ (W.card:ℝ))
    (hT : ∀ a∈U, ∀ b∈U, (W.card:ℝ)/2 ≤ ((middle A W (fun a b => a-b∈D) (δ^2/32) a b).card:ℝ)) :
    ∀ q∈diff U, δ^5*(A.card:ℝ)^3/4096 ≤ (((words D).filter (fun w => label w=q)).card:ℝ) := by
  classical
  intro q hq
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let e : G → G → Prop := fun a b => a-b∈D
  let T := W.filter (fun t => ¬bad A e (δ^2/32) a t ∧ ¬bad A e (δ^2/32) b t)
  have ht : δ*(A.card:ℝ)/4 ≤ (T.card:ℝ) := by
    have ht' : (W.card:ℝ)/2 ≤ (T.card:ℝ) := hT a ha b hb
    linarith
  have hm : ((T.card:ℝ))*((δ^2/32)*(A.card:ℝ))^2 ≤ ((paths A T D a b).card:ℝ) := by
    rw [path_mass,Nat.cast_sum]
    calc
      _ = ∑ _z∈T, ((δ^2/32)*(A.card:ℝ))^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
        have h1 : (δ^2/32)*(A.card:ℝ) ≤ (common A e a z).card := le_of_not_gt hz1
        have h2 : (δ^2/32)*(A.card:ℝ) ≤ (common A e b z).card := le_of_not_gt hz2
        rw [Nat.cast_mul,pow_two]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hup : ((paths A T D a b).card:ℝ) ≤ (((words D).filter (fun w => label w=a-b)).card:ℝ) := by
    exact_mod_cast paths_le_fiber A T D a b
  have hprod := mul_le_mul_of_nonneg_right ht (sq_nonneg ((δ^2/32)*(A.card:ℝ)))
  have hid : δ*(A.card:ℝ)/4*((δ^2/32)*(A.card:ℝ))^2 =
      δ^5*(A.card:ℝ)^3/4096 := by ring
  rw [hid] at hprod
  exact hprod.trans (hm.trans hup)

theorem path_count (A U W D : Finset G) (δ : ℝ) (hδ : 0 < δ)
    (hW : δ*(A.card:ℝ)/2 ≤ (W.card:ℝ))
    (hT : ∀ a∈U, ∀ b∈U, (W.card:ℝ)/2 ≤ ((middle A W (fun a b => a-b∈D) (δ^2/32) a b).card:ℝ)) :
    ((diff U).card:ℝ)*(δ^5*(A.card:ℝ)^3/4096) ≤ (D.card:ℝ)^4 := by
  classical
  have h := sum_le_sum (s:=diff U) (lower_fiber A U W D δ hδ hW hT)
  simp only [sum_const,nsmul_eq_mul,←Nat.cast_sum] at h
  have hl := sum_card_fiberwise_eq_card_filter (words D) (diff U) label
  rw [hl] at h
  have hm : (((words D).filter (fun w => label w∈diff U)).card:ℝ) ≤ ((words D).card:ℝ) := by
    exact_mod_cast card_filter_le (words D) (fun w => label w∈diff U)
  exact h.trans (hm.trans_eq (by simp only [words,card_product,Nat.cast_mul]; ring))

end Event142BSG

namespace Event142BSG
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem finish (A : Finset G) (hA : A.Nonempty) (c : ℝ) (hc : 0 < c)
    (D : Finset G) (hD : (D.card:ℝ) ≤ 2*(A.card:ℝ)/c)
    (hE : (c/2)*(A.card:ℝ)^2 ≤ ((edgePairs A (fun a b => a-b∈D)).card:ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ (c/8)*(A.card:ℝ) ≤ (A'.card:ℝ) ∧
      ((diff A').card:ℝ) ≤ (2:ℝ)^24/c^10*(A'.card:ℝ) := by
  obtain ⟨U,W,hUW,hWA,hu,hw,hT⟩ := drc A hA (fun a b => a-b∈D) (c/2) (by positivity) hE
  have hp := path_count A U W D (c/2) (by positivity) hw hT
  let n : ℝ := A.card
  let q : ℝ := (diff U).card
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hA.card_pos
  change q*((c/2)^5*n^3/4096) ≤ (D.card:ℝ)^4 at hp
  have hp' : q*((c/2)^5*n^3/4096) ≤ (2*n/c)^4 :=
    hp.trans (pow_le_pow_left₀ (by positivity) hD _)
  have hm := mul_le_mul_of_nonneg_right hp' (pow_nonneg hc.le 4)
  have he : (2*n/c)^4*c^4=(2*n)^4 := by
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]
  rw [he] at hm
  have hq : q*c^9 ≤ (2:ℝ)^21*n := by
    apply (le_of_mul_le_mul_right _ (pow_pos hn 3))
    norm_num at hm ⊢
    nlinarith only [hm]
  have hu' : c*n/8 ≤ (U.card:ℝ) := by
    change c/2*n/4 ≤ (U.card:ℝ) at hu
    linarith only [hu]
  refine ⟨U,hUW.trans hWA,?_,?_⟩
  · change (c/8)*n ≤ (U.card:ℝ)
    linarith only [hu']
  · change q ≤ (2:ℝ)^24/c^10*(U.card:ℝ)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hc _)).mpr
    have hq' := mul_le_mul_of_nonneg_right hq hc.le
    norm_num at hq' ⊢
    nlinarith only [hq',hu']

end Event142BSG


namespace Event142BSG
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- Standalone interface extracted from the previously checked H3 artifact.
The original finite proof is unchanged; no registry assumptions are used. -/
theorem symmetric_ordinary_fourfold (A : Finset G) (c : ℝ) (hA : A.Nonempty)
    (hc : 0 < c) (hEnergy : c*(A.card:ℝ)^3 ≤
       (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1+q.1.2=q.2.1+q.2.2)).card) :
    ∃ A' : Finset G, A'⊆A ∧ (c/8)*(A.card:ℝ) ≤ (A'.card:ℝ) ∧
      ((diff A').card:ℝ) ≤ (2:ℝ)^24/c^10*(A'.card:ℝ) := by
  obtain ⟨D,hD,hE⟩ := popular_edges A hA c hc hEnergy
  exact finish A hA c hc D hD (by simpa [edgePairs] using hE)


end Event142BSG

/- Local proof component: BSGGrowthProof. -/

open scoped BigOperators Pointwise

namespace Event142PrimeFreiman

/-- Exact reassociation of the finite energy count needed by the
pre-existing symmetric BSG proof. -/
lemma additiveQuadruples_card_as_pairs {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommMonoid G] (A : Finset G) :
    (additiveQuadruples A).card =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1+q.1.2=q.2.1+q.2.2)).card := by
  let e : (G×G×G×G) ≃ ((G×G)×(G×G)) :=
    ⟨fun q => ((q.1,q.2.1),(q.2.2.1,q.2.2.2)),
      fun q => (q.1.1,q.1.2,q.2.1,q.2.2),
      fun ⟨a,b,c,d⟩ => rfl,fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => rfl⟩
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext q
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp h
    rw [← he]
    rcases a with ⟨a,b,c,d⟩
    simpa [e,additiveQuadruples,Finset.mem_filter,Finset.mem_product,and_assoc] using ha
  · intro h
    refine Finset.mem_map.mpr ⟨e.symm q,?_,e.apply_symm_apply q⟩
    rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩
    simpa [e,additiveQuadruples,Finset.mem_filter,Finset.mem_product,and_assoc] using h

lemma additiveQuadruples_card_upper {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (A : Finset G) : (additiveQuadruples A).card ≤ A.card^3 := by
  let B := A ×ˢ (A ×ˢ A)
  have hc : B.card=A.card^3 := by simp only [B,Finset.card_product]; ring
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun t : G×G×G×G => (t.1,t.2.1,t.2.2.1))
  · rintro ⟨a,b,c,d⟩ h
    rcases (Finset.mem_filter.mp h).2 with ⟨ha,hb,hc,_,_⟩
    exact Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hb,hc⟩⟩
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' he
    change (a,b,c)=(a',b',c') at he
    have ha : a=a' := congrArg Prod.fst he
    have hb : b=b' := congrArg (fun t : G×G×G => t.2.1) he
    have hc : c=c' := congrArg (fun t : G×G×G => t.2.2) he
    subst a'
    subst b'
    subst c'
    have h1 : a+b=c+d := (Finset.mem_filter.mp h).2.2.2.2.2
    have h2 : a+b=c+d' := (Finset.mem_filter.mp h').2.2.2.2.2
    have hd : d=d' := add_left_cancel (h1.symm.trans h2)
    subst d'
    rfl

lemma tuple_sum_pointwise {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {n : ℕ} (a : Fin n→G) (ha : ∀ i, a i∈A) :
    (∑ i, a i)∈n • A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,succ_nsmul,add_comm (a 0)]
    exact Finset.add_mem_add (ih (fun i => a i.succ) (fun _ => ha _)) (ha 0)

lemma extended_subset_pointwise {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : extended A⊆9 • A-8 • A := by
  intro t ht
  obtain ⟨x,hx,h0⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h0
  obtain ⟨a,b,ha,hb,hs⟩ := (mem_diffs 8 A s).mp hs
  rw [← hs,← add_sub_assoc]
  apply Finset.sub_mem_sub
  · have h := Finset.add_mem_add hx (tuple_sum_pointwise A a ha)
    simpa only [show (9:ℕ)=8+1 by decide,succ_nsmul,add_comm A] using h
  · exact tuple_sum_pointwise A b hb

lemma exact_bsg_diff_eq_pointwise {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : Event142BSG.diff A = A-A := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_product.mp huv
    exact Finset.sub_mem_sub h.1 h.2
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_sub.mp hx
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩

lemma real_pluennecke_diff_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) :
    (((9 • A-8 • A).card:ℕ):ℝ) ≤ (((A-A).card:ℝ)/(A.card:ℝ))^17*(A.card:ℝ) := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A 9 8
  have h' := (NNRat.cast_le (K := ℝ)).2 h
  push_cast at h'
  exact h'

/-- Instantiate the single remaining theorem of the #52284 route.
The H3 argument is reused as an ordinary theorem, and the higher
difference growth is the Mathlib Plünnecke–Ruzsa inequality. -/
theorem prime_graph_bsg_growth_native : PrimeGraphBSGGrowth := by
  refine ⟨578,by decide,?_⟩
  intro p hp A hgraph K hK hEnergy
  have hpR : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hK0 : 0 < K := by linarith only [hK]
  have hK1 : 1 ≤ K := by linarith only [hK]
  have hAP : (A.card:ℝ) ≤ (p:ℝ) := by
    have hProj : (A.image Prod.fst).card=A.card := Finset.card_image_of_injOn hgraph
    have h := Finset.card_le_univ (A.image Prod.fst)
    rw [hProj,ZMod.card] at h
    exact_mod_cast h
  have hEnerCap : ((additiveQuadruples A).card:ℝ) ≤ (A.card:ℝ)^3 := by
    exact_mod_cast additiveQuadruples_card_upper A
  have hA : A.Nonempty := by
    by_contra h
    have hz : (A.card:ℝ)=0 := by rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
    have hc := mul_le_mul_of_nonneg_left hEnerCap hK0.le
    rw [hz,zero_pow (by decide),mul_zero] at hc
    exact (not_le_of_gt (pow_pos hpR 3)) (hEnergy.trans hc)
  have hsmall : (p:ℝ) ≤ K*(A.card:ℝ) := by
    have hh : (A.card:ℝ)^3 ≤ (p:ℝ)^2*(A.card:ℝ) := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAP 2) (Nat.cast_nonneg A.card)
      nlinarith only [h]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpR)
    exact (calc
      (p:ℝ)^2*(p:ℝ) = (p:ℝ)^3 := by ring
      _ ≤ K*((additiveQuadruples A).card:ℝ) := hEnergy
      _ ≤ K*((p:ℝ)^2*(A.card:ℝ)) := mul_le_mul_of_nonneg_left (hEnerCap.trans hh) hK0.le
      _ = (p:ℝ)^2*(K*(A.card:ℝ)) := by ring)
  let c : ℝ := 1/K
  have hc : 0 < c := div_pos one_pos hK0
  have hEnergy' : c*(A.card:ℝ)^3 ≤
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun t => t.1.1+t.1.2=t.2.1+t.2.2)).card := by
    rw [← additiveQuadruples_card_as_pairs]
    apply le_of_mul_le_mul_left _ hK0
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hAP 3
    have hKC : K*c=1 := by dsimp [c]; field_simp [hK0.ne']
    rw [← mul_assoc,hKC,one_mul]
    exact hh.trans hEnergy
  obtain ⟨A',hSub,hMass,hDiff⟩ := Event142BSG.symmetric_ordinary_fourfold A c hA hc hEnergy'
  have hA' : A'.Nonempty := by
    have hh : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
    have h := (mul_pos (div_pos hc (by norm_num)) hh).trans_le hMass
    exact Finset.card_pos.mp (by exact_mod_cast h)
  have hA'0 : 0 < (A'.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA'
  have hA'P : (A'.card:ℝ) ≤ (p:ℝ) := by
    exact (show (A'.card:ℝ) ≤ (A.card:ℝ) by exact_mod_cast Finset.card_le_card hSub).trans hAP
  have hK8 : (8:ℝ) ≤ K^3 := by
    simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 3
  have hMass5 : (p:ℝ) ≤ K^5*(A'.card:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hMass (show 0 ≤ 8*K^2 by positivity)
    have he : 8*K^2*((c/8)*(A.card:ℝ))=K*(A.card:ℝ) := by dsimp [c]; field_simp [hK0.ne']
    rw [he] at h
    refine hsmall.trans (h.trans ?_)
    apply mul_le_mul_of_nonneg_right _ hA'0.le
    calc
      _ ≤ K^3*K^2 := mul_le_mul_of_nonneg_right hK8 (sq_nonneg _)
      _ = _ := by ring
  have hDiff34 : ((A'-A').card:ℝ)/(A'.card:ℝ) ≤ K^34 := by
    rw [exact_bsg_diff_eq_pointwise] at hDiff
    apply (div_le_iff₀ hA'0).2
    refine hDiff.trans (mul_le_mul_of_nonneg_right ?_ hA'0.le)
    have hK24 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 24
    have he : (2:ℝ)^24/c^10=(2:ℝ)^24*K^10 := by
      dsimp [c]
      rw [one_div_pow,div_div_eq_mul_div,div_one]
    rw [he]
    exact (mul_le_mul_of_nonneg_right hK24 (pow_nonneg hK0.le _)).trans_eq (by rw [← pow_add])
  have hDnon : (0:ℝ) ≤ ((A'-A').card:ℝ)/(A'.card:ℝ) := div_nonneg (Nat.cast_nonneg _) hA'0.le
  refine ⟨A',hSub,hMass5.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by decide)) hA'0.le),?_⟩
  calc
    _ ≤ (((9 • A'-8 • A').card:ℕ):ℝ) := by exact_mod_cast Finset.card_le_card (extended_subset_pointwise A')
    _ ≤ (((A'-A').card:ℝ)/(A'.card:ℝ))^17*(A'.card:ℝ) := real_pluennecke_diff_bound A' hA'
    _ ≤ (K^34)^17*(A'.card:ℝ) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hDnon hDiff34 _) hA'0.le
    _ = K^578*(A'.card:ℝ) := by rw [← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hA'P (pow_nonneg hK0.le _)

theorem literal_H1_native :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1.H1 :=
  literal_H1_from_growth prime_graph_bsg_growth_native


end Event142PrimeFreiman
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1.H1 :=
  Event142PrimeFreiman.literal_H1_native
