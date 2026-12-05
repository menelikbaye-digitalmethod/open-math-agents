import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! # Compact radial occupation and removal of the terminal-gap cutoff -/
-- Credit: @carterleffen

open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop :=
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
  let L (v : Bool → ℝ → ℝ) : ℝ := (∫ r in Ioi (4:ℝ), r*(r/2-2)*v false r) -
    ∫ r in Ioi (2:ℝ), (r^2/2-2*r+2)*v true r
  let Q (u : Bool → ℝ → ℝ) (z : ℝ) :=
    let e (p : ℕ) := log p/log (w z)
    let G (s : Finset ℕ) := log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100
    let P := (Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (w z)+2-1/100
    (B z)^2*∑ s ∈ T, (-1:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))*u (decide (Odd s.card)) (G s)
  ∀ v : Bool → ℝ → ℝ, (∀ i, ContinuousOn (v i) (Ici 2)) →
  (∃ N : ℝ, ∀ r ≥ N, ∀ i, v i r = 0) →
  Tendsto (Q v) atTop (𝓝 (exp eulerMascheroniConstant*(L v/M)))

def H2 : Prop :=
  ∀ (w : ℝ → ℝ) (Y : ℝ → ℕ),
  let B (z : ℝ) := log z/log (w z)
  Tendsto w atTop atTop → Tendsto B atTop atTop →
  (∀ᶠ z in atTop, log (B z) ≤ 2*log (w z)) →
  Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/B z) atTop (𝓝 2) →
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ z : ℝ in atTop,
    let e (p : ℕ) := log p/log (w z)
    let G (s : Finset ℕ) := log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100
    let P := (Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (w z)+2-1/100
    (B z)^2*(∑ s ∈ T, |(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))| *
      (if (n:ℝ) < G s then exp (-c*G s) else 0)) ≤ ε

def H3 : Prop :=
  ∀ v : Bool → ℝ → ℝ, (∀ i, ContinuousOn (v i) (Ici 2)) →
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r ≥ 2, ∀ i, |v i r| ≤ C*exp (-c*r)) →
  let L (v : Bool → ℝ → ℝ) : ℝ := (∫ r in Ioi (4:ℝ), r*(r/2-2)*v false r) -
    ∫ r in Ioi (2:ℝ), (r^2/2-2*r+2)*v true r
  let χ (n : ℕ) (r : ℝ) := max 0 (min 1 ((n:ℝ)+1-r))
  Tendsto (fun n => L (fun i r => χ n r * v i r)) atTop (𝓝 (L v))

def H4 : Prop :=
  ∀ (T : Finset (Finset ℕ)) (a g : Finset ℕ → ℝ) (i : Finset ℕ → Bool)
    (v : Bool → ℝ → ℝ) (C c : ℝ) (n : ℕ), 0 ≤ C → 2 ≤ n →
    (∀ r ≥ 2, ∀ j, |v j r| ≤ C*exp (-c*r)) →
    let χ (r : ℝ) := max 0 (min 1 ((n:ℝ)+1-r))
    |(∑ s ∈ T, a s*v (i s) (g s)) - ∑ s ∈ T, a s*(χ (g s)*v (i s) (g s))| ≤
    C*∑ s ∈ T, |a s| *(if (n:ℝ) < g s then exp (-c*g s) else 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro compact tails radial finite ren
  obtain ⟨M,hM,h8,hm⟩ := compact ren
  refine ⟨M,hM,h8,?_⟩
  intro w Y B hw hB hcomp hratio v hv hdec
  let L (v : Bool → ℝ → ℝ) : ℝ := (∫ r in Ioi (4:ℝ), r*(r/2-2)*v false r) -
    ∫ r in Ioi (2:ℝ), (r^2/2-2*r+2)*v true r
  let Q (u : Bool → ℝ → ℝ) (z : ℝ) :=
    let e (p : ℕ) := log p/log (w z)
    let G (s : Finset ℕ) := log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100
    let P := (Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (w z)+2-1/100
    (B z)^2*∑ s ∈ T, (-1:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))*u (decide (Odd s.card)) (G s)
  let χ (n : ℕ) (r : ℝ) := max 0 (min 1 ((n:ℝ)+1-r))
  let u (n : ℕ) (i : Bool) (r : ℝ) := χ n r * v i r
  let A (n : ℕ) := exp eulerMascheroniConstant*(L (u n)/M)
  let a := exp eulerMascheroniConstant*(L v/M)
  have lim : Tendsto A atTop (𝓝 a) :=
    tendsto_const_nhds.mul ((radial v hv hdec).div_const M)
  obtain ⟨C,c,hC,hc,hv'⟩ := hdec
  change Tendsto (Q v) atTop (𝓝 a)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have eps3 : 0 < ε/3 := by positivity
  have h₁ := (Metric.tendsto_nhds.mp lim) (ε/3) eps3
  have h₂ := tails w Y hw hB hcomp hratio c (ε/(3*C)) hc (by positivity)
  obtain ⟨n,hn,hN,ht⟩ := ((eventually_ge_atTop (2:ℕ)).and (h₁.and h₂)).exists
  have hu (i : Bool) : ContinuousOn (u n i) (Ici 2) :=
    (show Continuous (χ n) by dsimp [χ]; fun_prop).continuousOn.mul (hv i)
  have hsupport : ∃ N : ℝ, ∀ r ≥ N, ∀ i, u n i r = 0 := by
    refine ⟨(n:ℝ)+1,?_⟩
    intro r hr i
    have h : min 1 ((n:ℝ)+1-r) ≤ 0 := (min_le_right _ _).trans (by linarith)
    simp [u,χ,max_eq_left h]
  have h₃ : Tendsto (Q (u n)) atTop (𝓝 (A n)) := hm w Y hw hB hcomp hratio (u n) hu hsupport
  filter_upwards [ht, Metric.tendsto_nhds.mp h₃ (ε/3) eps3] with z hz hz'
  let e (p : ℕ) := log p/log (w z)
  let G (s : Finset ℕ) := log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100
  let P := (Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
  let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
    Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (w z)+2-1/100
  let b (s : Finset ℕ) := (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))
  let i (s : Finset ℕ) := decide (Odd s.card)
  let tail := ∑ s ∈ T, |b s| *(if (n:ℝ) < G s then exp (-c*G s) else 0)
  change (B z)^2*tail ≤ ε/(3*C) at hz
  have diff := finite T b G i v C c n hC.le hn hv'
  have hdist : dist (Q v z) (Q (u n) z) ≤ ε/3 := by
    change |(B z)^2*(∑ s ∈ T,b s*v (i s) (G s)) - (B z)^2*(∑ s ∈ T,b s*(u n (i s) (G s)))| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (B z)^2*(C*tail) := mul_le_mul_of_nonneg_left diff (sq_nonneg _)
      _ = C*((B z)^2*tail) := by ring
      _ ≤ C*(ε/(3*C)) := mul_le_mul_of_nonneg_left hz hC.le
      _ = ε/3 := by field_simp
  linarith only [dist_triangle (Q v z) (Q (u n) z) a,
    dist_triangle (Q (u n) z) (A n) a,hdist,hz',hN]

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
