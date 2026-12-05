import Mathlib
/-! # Basic Definition and Notations in RWRE
Source: https://mathoverflow.net/questions/243062

The quenched laws may all be realized on the common canonical path space.
`Quenched` states the time-homogeneous transition rule on finite histories
(without division, so that null histories cause no difficulty). A starting
law is left unspecified, as in the question. The theorem gives the conditional
transition probabilities on positive histories, the inclusion of neighbor
laws into vertex laws, measurable coordinates, and the annealed mixture law.
-/
namespace OMA.S_mo_243062
open MeasureTheory ProbabilityTheory
abbrev Environment (V : Type*) [MeasurableSpace V] (E : V → V → Prop) :=
  (v : V) → ProbabilityMeasure {k : V // E v k}
def history {V : Type*} (n : ℕ) (h : ℕ → V) : Set (ℕ → V) :=
  {x | ∀ i ≤ n, x i = h i}
noncomputable def transition {V : Type*} [MeasurableSpace V] {E : V → V → Prop}
    (ω : Environment V E) (v : V) : Measure V :=
  Measure.map (fun k : {k : V // E v k} => (k : V)) (ω v)
def Quenched {V : Type*} [MeasurableSpace V] {E : V → V → Prop}
    (Q : Kernel (Environment V E) (ℕ → V)) : Prop :=
  ∀ ω n h B, MeasurableSet B →
    Q ω (history n h ∩ {x | x (n + 1) ∈ B}) =
      Q ω (history n h) * transition ω (h n) B
theorem main : ∀ (V : Type*) [MeasurableSpace V] [MeasurableSingletonClass V]
    (E : V → V → Prop)
    (P : Measure (Environment V E)) [IsProbabilityMeasure P]
    (Q : Kernel (Environment V E) (ℕ → V)) [IsMarkovKernel Q],
    Quenched Q →
    (∀ (ω : Environment V E) (v : V),
      IsProbabilityMeasure (transition ω v) ∧
      ∀ B, MeasurableSet B → transition ω v B =
        (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B}) ∧
    (∀ n : ℕ, Measurable (fun x : ℕ → V => x n)) ∧
    (∀ n : ℕ, Measurable (fun z : Environment V E × (ℕ → V) => z.2 n)) ∧
    (∀ ω n h k, Q ω (history n h) ≠ 0 →
      Q ω (history n h ∩ {x | x (n + 1) = k}) / Q ω (history n h) =
        (ω (h n) : Measure {k : V // E (h n) k}) {j | (j : V) = k}) ∧
    (Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω)) ∧
    (∀ A : Set (ℕ → V), MeasurableSet A →
      (Measure.map Prod.snd (P.compProd Q)) A = ∫⁻ ω, Q ω A ∂P) := by sorry
end OMA.S_mo_243062
