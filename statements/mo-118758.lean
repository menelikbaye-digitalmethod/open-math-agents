import Mathlib

/-!
# Question about entropy

Source: https://mathoverflow.net/questions/118758
Credit: @Aryan-Poonacha

Setting of the question: (X, A, ν) a probability space, T : X → X measure preserving, and a
measurable partition P = {P_0, ..., P_{k-1}}. The set I of itineraries is the set of sequences
(i_1, i_2, ...) in k^ℕ such that some x ∈ X has T^n(x) ∈ P_{i_n} for all n ∈ ℕ. Suppose I is
countably infinite. Is the entropy h(T, P) equal to 0? `main` states the answer yes.

Readings. The partition is given by the measurable labelling `a : X → Fin k`, with
P_i = {x | a x = i}. Itineraries are indexed from n = 1 as in the question, so the itinerary of
x is j ↦ a (T^[j + 1] x). The entropy h(T, P) is the limit of H_n / n, where H_n is the Shannon
entropy (with `Real.negMulLog q = -q log q`) of the partition P ∨ T⁻¹P ∨ ... ∨ T^{-(n-1)}P,
whose cells are the sets of points with given names at times 0, ..., n - 1.
-/

namespace OMA.S_mo_118758

open MeasureTheory Filter Topology

theorem main :
    ∀ {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (T : X → X),
      MeasurePreserving T ν ν → ∀ (k : ℕ) (a : X → Fin k),
      (∀ i : Fin k, MeasurableSet {x : X | a x = i}) →
      (Set.range (fun x : X => fun j : ℕ => a (T^[j + 1] x))).Countable →
      (Set.range (fun x : X => fun j : ℕ => a (T^[j + 1] x))).Infinite →
      Tendsto
        (fun n : ℕ => (∑ w : Fin n → Fin k,
          Real.negMulLog (ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}).toReal) / n)
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_118758
