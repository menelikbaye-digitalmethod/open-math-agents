import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib


-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H3.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H3
-- Credit: @carterleffen

/-! # Source scales and convergence of prime occupation against decaying radial tests -/

open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1

def H1 : Prop :=
  let w (z : ℝ) := log z/(log (log z))^2
  let Y (z : ℝ) := ⌊z^2/(log z)^2⌋₊
  let B (z : ℝ) := log z/log (w z)
  Tendsto w atTop atTop ∧ Tendsto B atTop atTop ∧
    (∀ᶠ z in atTop, log (B z) ≤ 2*log (w z)) ∧
    Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/B z) atTop (𝓝 2)

def H2 : Prop :=
  (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
    P 0 = Measure.dirac 0 → (∀ n, P (n+1) = (P n).conv μ) →
    (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k*r} ≠ 1) →
    MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
    (∫⁻ x, ENNReal.ofReal (exp (-(1*x))) ∂μ) < 1 →
    ((∀ H : ℝ → ℝ, Continuous H →
      (∑' k : ℤ, ⨆ x ∈ Set.Icc (k:ℝ) (k+1), ‖H x‖ₑ) ≠ ∞ →
      Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y-s) ∂P n)
        atTop (𝓝 ((∫ x, H x)/(∫ x, x ∂μ)))) ∧
     ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y+ell)) ≤ ENNReal.ofReal C)) → ∃ M : ℝ, 0 < M ∧ M ≤ 8 ∧ ∀ (w : ℝ → ℝ) (Y : ℝ → ℕ),
  let B (z : ℝ) := log z/log (w z)
  Tendsto w atTop atTop → Tendsto B atTop atTop →
  (∀ᶠ z in atTop, log (B z) ≤ 2*log (w z)) →
  Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/B z) atTop (𝓝 2) →
  ∀ v : Bool → ℝ → ℝ, (∀ i, ContinuousOn (v i) (Ici 2)) →
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r ≥ 2, ∀ i, |v i r| ≤ C*exp (-c*r)) →
  let J := (∫ r in Ioi (4:ℝ), r*(r/2-2)*v false r) -
    ∫ r in Ioi (2:ℝ), (r^2/2-2*r+2)*v true r
  Tendsto (fun z =>
    let e (p : ℕ) := log p/log (w z)
    let G (s : Finset ℕ) := log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100
    let P := (Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (w z)+2-1/100
    (B z)^2*∑ s ∈ T, (-1:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))*v (decide (Odd s.card)) (G s))
    atTop (𝓝 (exp eulerMascheroniConstant*(J/M)))

def H3 : Prop :=
  let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
    (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
  let A := 2*exp eulerMascheroniConstant
  let f (s : ℝ) := if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
  let F (s : ℝ) := A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
  let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
  let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
    ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
  let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
    (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - (if i then F (r/2) else f (r/2))/2
  ∀ i, ContinuousOn (h i) (Ici 2)

def H4 : Prop :=
  let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
    (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
  let A := 2*exp eulerMascheroniConstant
  let f (s : ℝ) := if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
  let F (s : ℝ) := A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
  let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
  let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
    ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
  let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
    (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - (if i then F (r/2) else f (r/2))/2
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r ≥ 2, ∀ i, |h i r| ≤ C*exp (-c*r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro geom occ cont expo ren
  let w (z : ℝ) := log z/(log (log z))^2
  let Y (z : ℝ) := ⌊z^2/(log z)^2⌋₊
  let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
    (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
  let A := 2*exp eulerMascheroniConstant
  let f (s : ℝ) := if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
  let F (s : ℝ) := A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
  let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
  let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
    ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
  let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
    (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - (if i then F (r/2) else f (r/2))/2
  obtain ⟨M,hM,h8,occ⟩ := occ ren
  obtain ⟨hw,hB,hcomp,ratio⟩ := geom
  exact ⟨M,hM,h8,occ w Y hw hB hcomp ratio h cont expo⟩

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
