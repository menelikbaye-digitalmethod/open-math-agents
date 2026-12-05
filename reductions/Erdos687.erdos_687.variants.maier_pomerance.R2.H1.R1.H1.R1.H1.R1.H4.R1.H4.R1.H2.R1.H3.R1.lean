import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! # Short terminal gaps and transport of the signed reference benchmark -/

-- Credit: @carterleffen
open Filter Finset MeasureTheory Real
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
  (∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  let mass (z : ℝ) :=
    let L := log z
    let w := L/(log L)^2
    let Y := ⌊z^2/L^2⌋₊
    let B := L/log w
    let P (a b : ℝ) := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
    let e (p : ℕ) := log p/log w
    let G (s : Finset ℕ) := log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
    let T (a : ℝ) (v : Bool → ℝ → ℝ) :=
      let A := (P a z).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
        Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
      ∑ s ∈ A, (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))*v (decide (Odd s.card)) (G s)
    B^2*T (w^2) (fun i r => if r ≤ (log B)^2/2 then if i then -1 else 1 else 0)/(1+log B)^8
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, mass z ≤ D

def H2 : Prop :=
  (∃ c C w₀ : ℝ, 0 < c ∧ 0<C ∧ 1 < w₀ ∧
    ∀ w ≥ w₀, ∀ u v, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
    |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  (∃ c C x₀ : ℝ, 0 < c ∧ 0<C ∧ 2 ≤ x₀ ∧ ∀ x ≥ x₀,
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1-(1:ℝ)/p)) /
    (exp (-eulerMascheroniConstant)/log x)-1| ≤
    C*exp (-c*sqrt (log x))) →
  let E (z : ℝ) :=
   let L := log z
   let w := L/(log L)^2
   let Y := ⌊z^2/L^2⌋₊
   let B := L/log w
   let P (a b : ℝ) := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
   let e (p : ℕ) := log p/log w
   let G (s : Finset ℕ) := log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
   let T (a : ℝ) (v : Bool → ℝ → ℝ) :=
    let A := (P a z).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
    ∑ s ∈ A, (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))*v (decide (Odd s.card)) (G s)
   let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
    (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
   let A := 2*exp eulerMascheroniConstant
   let m (i : Bool) (s : ℝ) := if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
    else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
   let u := P w (w^2)
   let b (i : Bool) (r : ℝ) := (∑ s ∈ u.powerset.filter (fun s => ∀ p ∈ s,
    let t : Finset ℕ := s.filter (p ≤ ·)
    (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q),
    (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) -
    (∏ p ∈ u,(1-(p:ℝ)⁻¹))*m i (r/2)
   let r := (log (Y:ℝ)/log w+2-1/100)/B
   (B^2*T w (fun _ _ => 1)-(B*(∏ p ∈ P w z,(1-(p:ℝ)⁻¹)))*(B*(A*log (r-1)/r))-(B^2*T (w^2) b),
     B^2*T (w^2) (fun i r => if r ≤ (log B)^2/2 then if i then -1 else 1 else 0)/(1+log B)^8)
  (∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, (E z).2 ≤ D) → Tendsto (fun z => (E z).1) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro low transfer hPrime hProduct
  exact transfer hPrime hProduct (low hPrime)

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
