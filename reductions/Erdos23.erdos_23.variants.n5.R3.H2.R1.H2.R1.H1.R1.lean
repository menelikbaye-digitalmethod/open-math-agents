import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1

/-!
Split the 23-vertex, at-most-99-edge case according to whether the induced
core maps homomorphically to C₅. The C₅ case follows by averaging five cuts;
the two remaining hypotheses are the respective universal bounds restricted
to cores with no such homomorphism.

The C₅ relation here is the parent's `±1` relation on `Fin 5`. Its five cuts
use the color class `{i, i+2}`. (For a `±2` presentation of the cycle, the
corresponding pair class would instead be `{i, i+1}`.)
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

/-- C₅-homomorphic cores satisfy both cut bounds by averaging five cuts. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  ∀ U : Finset (Fin 25), U.card = 23 →
  (∃ g : Fin 25 → Fin 5, ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 174 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38) ∧
    ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 198 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 40)

/-- The remaining universal bounds for cores with no C₅ homomorphism. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  ∀ U : Finset (Fin 25), U.card = 23 →
  ¬ (∃ g : Fin 25 → Fin 5, ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 174 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38) ∧
    ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 198 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 40)

lemma c5_edge_mono_count (a b : Fin 5)
    (hab : a + 1 = b ∨ b + 1 = a) :
    (∑ i : Fin 5,
      if decide (a = i ∨ a = i + 2) = decide (b = i ∨ b = i + 2)
      then (1 : ℕ) else 0) = 1 := by
  decide +revert

theorem c5_hom_cut_bounds (G : SimpleGraph (Fin 25))
    (U : Finset (Fin 25)) (g : Fin 25 → Fin 5)
    (hhom : ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) :
    ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 174 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38) ∧
    ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 198 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 40) := by
  classical
  let paint (i : Fin 5) (u : Fin 25) : Bool := decide (g u = i ∨ g u = i + 2)
  let cost (i : Fin 5) : ℕ :=
    ∑ u ∈ U, ∑ v ∈ U,
      if G.Adj u v ∧ paint i u = paint i v then 1 else 0
  have hsum : (∑ i : Fin 5, cost i) =
      ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 := by
    calc
      _ = ∑ i : Fin 5, ∑ u ∈ U, ∑ v ∈ U,
          if G.Adj u v ∧ paint i u = paint i v then 1 else 0 := by
        simp only [cost]
      _ = ∑ u ∈ U, ∑ i : Fin 5, ∑ v ∈ U,
          if G.Adj u v ∧ paint i u = paint i v then 1 else 0 := by
        exact Finset.sum_comm (s := (univ : Finset (Fin 5))) (t := U)
          (f := fun i u => ∑ v ∈ U,
            if G.Adj u v ∧ paint i u = paint i v then 1 else 0)
      _ = ∑ u ∈ U, ∑ v ∈ U, ∑ i : Fin 5,
          if G.Adj u v ∧ paint i u = paint i v then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        exact Finset.sum_comm (s := (univ : Finset (Fin 5))) (t := U)
          (f := fun i v => if G.Adj u v ∧ paint i u = paint i v then 1 else 0)
      _ = ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hadj : G.Adj u v
        · have hcount := c5_edge_mono_count (g u) (g v) (hhom u v hu hv hadj)
          simp only [hadj, true_and, paint]
          simpa using hcount
        · simp [hadj]
  constructor
  · intro hvol
    by_contra hnone
    have hgt (i : Fin 5) : 38 < cost i := by
      by_contra h
      exact hnone ⟨paint i, by simpa [cost, paint] using h⟩
    have hlow : 5 * 39 ≤ ∑ i : Fin 5, cost i := by
      calc
        5 * 39 = ∑ i : Fin 5, 39 := by norm_num
        _ ≤ ∑ i : Fin 5, cost i :=
          Finset.sum_le_sum (fun i _ => Nat.succ_le_of_lt (hgt i))
    rw [hsum] at hlow
    omega
  · intro hvol
    by_contra hnone
    have hgt (i : Fin 5) : 40 < cost i := by
      by_contra h
      exact hnone ⟨paint i, by simpa [cost, paint] using h⟩
    have hlow : 5 * 41 ≤ ∑ i : Fin 5, cost i := by
      calc
        5 * 41 = ∑ i : Fin 5, 41 := by norm_num
        _ ≤ ∑ i : Fin 5, cost i :=
          Finset.sum_le_sum (fun i _ => Nat.succ_le_of_lt (hgt i))
    rw [hsum] at hlow
    omega

theorem main : H1 → H2 →
    OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1.H1 := by
  intro c5Case noC5Case G htri U hU
  constructor
  · intro hvol
    by_cases hC5 : ∃ g : Fin 25 → Fin 5, ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
        g u + 1 = g v ∨ g v + 1 = g u
    · exact (c5Case G htri U hU hC5).1 hvol
    · exact (noC5Case G htri U hU hC5).1 hvol
  · intro hvol
    by_cases hC5 : ∃ g : Fin 25 → Fin 5, ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
        g u + 1 = g v ∨ g v + 1 = g u
    · exact (c5Case G htri U hU hC5).2 hvol
    · exact (noC5Case G htri U hU hC5).2 hvol

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1
