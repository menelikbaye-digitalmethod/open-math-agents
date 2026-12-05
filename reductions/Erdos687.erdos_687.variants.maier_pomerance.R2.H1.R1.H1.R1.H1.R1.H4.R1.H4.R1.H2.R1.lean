import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! # Discrete root residual and boundary anomaly replacement -/

-- Credit: @carterleffen
open Filter Finset MeasureTheory Real
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := Real.log p / Real.log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p : ℝ)⁻¹ else 0) - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))

def H2 : Prop :=
  ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1:ℝ) / p)) /
      (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤
      C * Real.exp (-c * Real.sqrt (Real.log x))

def H3 : Prop :=
  (∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  (∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1-(1:ℝ)/p)) /
    (exp (-eulerMascheroniConstant)/log x)-1| ≤
    C*exp (-c*sqrt (log x))) →
  Tendsto (fun z : ℝ =>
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
    B^2*T w (fun _ _ => 1)-(B*(∏ p ∈ P w z,(1-(p:ℝ)⁻¹)))*(B*(A*log (r-1)/r))-(B^2*T (w^2) b)) atTop (𝓝 0)

def H4 : Prop :=
  (∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  Tendsto (fun z : ℝ =>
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
    let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
    let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
      ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
    let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
      (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - m i (r/2)/2
    B^2*T (w^2) b-(B^2*T (w^2) h)) atTop (𝓝 0)

lemma subtract_remainders (s x w v q : ℝ → ℝ)
    (hr : Tendsto (fun z => s z-v z*q z-x z) atTop (𝓝 0))
    (ha : Tendsto (fun z => x z-w z) atTop (𝓝 0)) :
    Tendsto (fun z => s z-w z-v z*q z) atTop (𝓝 0) := by
  have he (z : ℝ) : (s z-v z*q z-x z)+(x z-w z)=s z-w z-v z*q z := by ring
  simpa only [he,zero_add] using hr.add ha

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro HP MP residual replacement
  let S (z : ℝ) :=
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
    B^2*T w (fun _ _ => 1)
  let X (z : ℝ) :=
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
    B^2*T (w^2) b
  let W (z : ℝ) :=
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
    let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
    let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
      ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
    let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
      (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - m i (r/2)/2
    B^2*T (w^2) h
  let V (z : ℝ) :=
    let L := log z
    let w := L/(log L)^2
    let Y := ⌊z^2/L^2⌋₊
    let B := L/log w
    let P (a b : ℝ) := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
    let e (p : ℕ) := log p/log w
    let G (s : Finset ℕ) := log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
    B*(∏ p ∈ P w z,(1-(p:ℝ)⁻¹))
  let Q (z : ℝ) :=
    let L := log z
    let w := L/(log L)^2
    let Y := ⌊z^2/L^2⌋₊
    let B := L/log w
    let P (a b : ℝ) := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
    let e (p : ℕ) := log p/log w
    let G (s : Finset ℕ) := log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
    let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
    let A := 2*exp eulerMascheroniConstant
    let m (i : Bool) (s : ℝ) := if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
      else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
    let r := (log (Y:ℝ)/log w+2-1/100)/B
    B*(A*log (r-1)/r)
  have hr : Tendsto (fun z => S z-V z*Q z-X z) atTop (𝓝 0) := residual HP MP
  have ha : Tendsto (fun z => X z-W z) atTop (𝓝 0) := replacement HP
  change Tendsto (fun z => S z-W z-V z*Q z) atTop (𝓝 0)
  exact subtract_remainders S X W V Q hr ha
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
