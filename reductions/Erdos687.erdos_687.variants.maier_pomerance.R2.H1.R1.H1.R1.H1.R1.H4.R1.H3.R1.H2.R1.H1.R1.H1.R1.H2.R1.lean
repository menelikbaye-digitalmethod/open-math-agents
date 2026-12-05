import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! # A scalar recurrence for the normalized shell occupation -/
-- Credit: @carterleffen

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
 (∀ D : ℝ→ℕ→ℝ→ℝ, (∀ s u,D s 0 u=1) →
 (∀ s n x,D s (n+1) x=1+s*∫ t in (1:ℝ)..max 1 x,D s n (t-1)/max 1 t) →
 let d:=fun s u => D s ⌈u⌉₊ u;
 let p:=d (-1);
 let A:=2*exp eulerMascheroniConstant;
 let L:=fun s:ℝ=>1-(if s ≤ 2 then 0 else A*(d 1 (s-1)-p (s-1))/(2*s));
 let V:=fun s:ℝ=>A*(d 1 (s-1)+p (s-1))/(2*s)-1;
 (∃ δ:ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ s:ℝ, 1 ≤ s →
 δ*(L s+V s) < L s ∧ L s < (1-δ)*(L s+V s) ∧
 δ*(L s+V s) < V s ∧ V s < (1-δ)*(L s+V s)) ∧
 Tendsto L atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧
 (∀ s,0 < p s) ∧ Antitone p ∧ Tendsto p atTop (𝓝 0) ∧
 (∀ c:ℝ,∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → c ≤ p (u-1)/(u*p u)) ∧
 ∀ c:ℝ,∃ K:ℝ, 0 < K ∧ ∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → p u ≤ K*exp (-c*u)) →
 (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
 P 0 = Measure.dirac 0 → (∀ n, P (n+1) = (P n).conv μ) →
 (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k*r} ≠ 1) →
 MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
 (∫⁻ x, ENNReal.ofReal (exp (-(1*x))) ∂μ) < 1 →
 ((∀ H : ℝ → ℝ, Continuous H →
 (∑' k : ℤ, ⨆ x ∈ Set.Icc (k:ℝ) (k+1), ‖H x‖ₑ) ≠ ∞ →
 Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y-s) ∂P n)
 atTop (𝓝 ((∫ x, H x)/(∫ x, x ∂μ)))) ∧
 ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y+ell)) ≤ ENNReal.ofReal C)) → let Q:=Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞
 ∃ q : ℝ → ℝ → Q, ∃ M : ℝ, 0<M ∧ M≤8 ∧
 (∀ a b j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
 q a b j 0 i s R = (if i=j ∧ R∈Set.Icc a b ∧ 2*s<R then 1 else 0) ∧
 q a b j (n+1) i s R =
 ∫⁻ t in Set.Ici (if i then max 2 (s-1) else s-1), ENNReal.ofReal (1/(t+1)) *
 q a b j n (!i) t (R*t/(t+1))) ∧
 ∀ a b : ℝ, a≤b → ∀ j : Bool, ∀ U R : ℝ → ℝ, Tendsto U atTop atTop →
 Tendsto (fun z => R z/U z) atTop (𝓝 2) →
 Tendsto (fun z => ENNReal.ofReal ((U z)^2)*(∑' n : ℕ, q a b j n false (R z/U z) (R z))) atTop
 (𝓝 (ENNReal.ofReal (∫ r in a..b, if j then exp eulerMascheroniConstant/M*(max 0 (r-2))^2/2
 else exp eulerMascheroniConstant/M*max 0 r*max 0 (r/2-2))))

def H2 : Prop :=
  ∀ (q : Bool →  ℕ → Bool → ℝ → ℝ → ℝ≥0∞) (a b : ℝ),
  (∀ j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
   q j 0 i s R = (if i=j ∧ R∈Set.Icc a b ∧ 2*s<R then 1 else 0) ∧
   q j (n+1) i s R =
    ∫⁻ t in Set.Ici (if i then max 2 (s-1) else s-1), ENNReal.ofReal (1/(t+1)) *
      q j n (!i) t (R*t/(t+1))) →
  ∀ j : Bool, ∀ n : ℕ, ∀ R U : ℝ, 2<U → 0<R → 198/100≤R/U →
   q j n false (R/U) R =
    if decide (Odd n)=j then
     volume {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U) ∧
     (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R-∑ k ∈ Finset.univ.filter (· ≤ i),exp (y k)) ∧
     (R-∑ i,exp (y i))∈Set.Icc a b} else 0

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 conditions ren
  obtain ⟨q,M,hM,h8,rec,lim⟩ := h1 conditions ren
  refine ⟨M,hM,h8,?_⟩
  intro j h hh K ρ U R hU hR a b hab
  apply (lim a b hab j U R hU hR).congr'
  filter_upwards [hU.eventually_gt_atTop 2,hR.eventually (eventually_gt_nhds
    (show (198:ℝ)/100<2 by norm_num))] with z hz hs
  have hu : 0<U z := by linarith
  have hpos : 0<R z := by
    have := (lt_div_iff₀ hu).mp hs
    nlinarith
  congr 1
  apply tsum_congr
  intro n
  rw [h2 (q a b) a b (rec a b) j n (R z) (U z) hz hpos hs.le]
  subst h
  by_cases hn : decide (Odd n)=j <;> simp [hn]

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
