import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3

-- Credit: @AmfixXx (Symetria)
-- A common scalar alphabet of squared distances gives an affine three-pin chart.
-- The first hypothesis is elementary geometry. The second isolates the
-- low-cardinality scalar-alphabet case of the non-lattice conjecture.
open Finset Filter EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1

/-- The three-pin representation also covers flat, singleton and empty sets.
The scalar alphabet can be the squared distance set together with zero. -/
def H1 : Prop :=
  let X := {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}
  ∀ S : Finset X, ∃ (o u v : Fin 2 → ℝ) (A : Finset ℝ),
    A.card ≤ distinctDistances S + 1 ∧
    ∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      ∀ i : Fin 2, x.val i = o i + (a - b) * u i + (a - c) * v i

/-- It suffices to handle minimizers that have no half-sized binary lattice
model and possess a three-pin chart with fewer than |S|/k scalar values. -/
def H2 : Prop :=
  let X := {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}
  ∃ C : ℕ, ∀ (S : Finset X) (k : ℕ), 0 < k →
    (S.card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    distinctDistances S = minimalDistinctDistances X S.card →
    (∀ T ⊆ S, S.card ≤ 2*T.card → ¬ (∃ (f : X → ℤ × ℤ) (a b c : ℝ),
      ∀ x ∈ T, ∀ y ∈ T,
        dist x y^2 = a*(f x-f y).1^2+b*(f x-f y).1*(f x-f y).2+c*(f x-f y).2^2)) →
    (∃ (o u v : Fin 2 → ℝ) (A : Finset ℝ),
      A.card ≤ distinctDistances S + 1 ∧ k*A.card < S.card ∧
      ∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        ∀ i : Fin 2, x.val i = o i + (a - b) * u i + (a - c) * v i) →
    S.card ≤ k*C*(distinctDistances S+1)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R1_H2_R3.H2 := by
  classical
  intro hchart hsmall
  obtain ⟨C, hbound⟩ := hsmall
  refine ⟨C + 1, ?_⟩
  intro S k hk hsize hmin hnolattice
  have hc : C ≤ C + 1 := Nat.le_succ C
  have hc1 : 1 ≤ C + 1 := by omega
  by_cases h : S.card ≤ k * (distinctDistances S + 1)
  · calc
      S.card ≤ k * (distinctDistances S + 1) := h
      _ = (k * 1) * (distinctDistances S + 1) := by simp
      _ ≤ (k * (C + 1)) * (distinctDistances S + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc1)
  · obtain ⟨o, u, v, A, hA, hrep⟩ := hchart S
    have hcard : k*A.card < S.card :=
      (Nat.mul_le_mul_left k hA).trans_lt (lt_of_not_ge h)
    have hb := hbound S k hk hsize hmin hnolattice ⟨o,u,v,A,hA,hcard,hrep⟩
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))

end OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1
