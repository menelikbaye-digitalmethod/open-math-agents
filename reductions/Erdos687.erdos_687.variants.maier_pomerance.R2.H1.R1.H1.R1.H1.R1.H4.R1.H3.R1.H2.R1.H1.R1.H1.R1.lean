import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! # Delay estimates and the regenerative occupation limit -/
-- Credit: @carterleffen

open Filter Finset Real MeasureTheory Set
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ D : ℝ→ℕ→ℝ→ℝ, (∀ s u,D s 0 u=1) →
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
  ∀ c:ℝ,∃ K:ℝ, 0 < K ∧ ∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → p u ≤ K*exp (-c*u)

def H2 : Prop :=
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
     ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y+ell)) ≤ ENNReal.ofReal C)) → ∃ M : ℝ, 0<M ∧ M≤8 ∧ ∀ i : Bool,
  ∀ h : ℕ → Prop, h=(fun n : ℕ => decide (Odd n)=i) →
  let K:=exp eulerMascheroniConstant/M
  let ρ:=fun r : ℝ => if i then K*(max 0 (r-2))^2/2 else K*(max 0 r)*(max 0 (r/2-2))
  ∀ U R : ℝ → ℝ, Tendsto U atTop atTop → Tendsto (fun z => R z/U z) atTop (𝓝 2) →
   ∀ a b : ℝ, a≤b → Tendsto (fun z => ENNReal.ofReal ((U z)^2)*(∑' n : ℕ, if h n then
    volume {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U z) ∧
     (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R z-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
     (R z-∑ i,exp (y i))∈Set.Icc a b} else 0)) atTop (𝓝 (ENNReal.ofReal (∫ t in a..b,ρ t)))

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := fun h hlim => hlim h

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
