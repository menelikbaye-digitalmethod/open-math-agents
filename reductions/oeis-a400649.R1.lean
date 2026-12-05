import OMAStatements.S_oeis_a400649

-- Credit: @manolosake

namespace OMA.R_oeis_a400649_R1

open OMA.S_oeis_a400649

/-- Unbounded odd-square crossings in the explicit, unrounded Newton formula. -/
def H1 : Prop :=
  let E := fun (Q t : ℕ) => 2*(Q:ℝ) / ((((Q:ℝ)+1)/((Q:ℝ)-1))^(2^t)-1)
  ∀ B : ℕ, ∃ q m t : ℕ, B<q ∧ 2≤q ∧ m^2=2*q+1 ∧
    ∀ Q : ℕ, Q=q ∨ Q=q+1 →
      E Q t ≤ (Q:ℝ)/8 ∧ (m:ℝ)+5/4 ≤ E Q (t+1) ∧ E Q (t+1) < (m:ℝ)+2

/-- Integer roundoff at any such crossing forces the adjacent drop in first-hit times. -/
def H2 : Prop :=
  let E := fun (Q t : ℕ) => 2*(Q:ℝ) / ((((Q:ℝ)+1)/((Q:ℝ)-1))^(2^t)-1)
  ∀ q m t : ℕ, 2≤q → m^2=2*q+1 →
    (∀ Q : ℕ, Q=q ∨ Q=q+1 →
      E Q t ≤ (Q:ℝ)/8 ∧ (m:ℝ)+5/4 ≤ E Q (t+1) ∧ E Q (t+1) < (m:ℝ)+2) →
    FirstHit q (t+3) ∧ FirstHit (q+1) (t+2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400649.main := by
  intro unbounded rounding
  change ¬ Set.Finite _ 
  intro finite
  obtain ⟨B,hB⟩ := finite.bddAbove
  obtain ⟨q,m,t,large,hq,square,window⟩ := unbounded B
  obtain ⟨a,b⟩ := rounding q m t hq square window
  have h := hB (show q ∈ {z : ℕ | 0<z ∧ ∃ k : ℕ, FirstHit z (k+1) ∧ FirstHit (z+1) k} from
    ⟨by omega,t+2,a,b⟩)
  omega

end OMA.R_oeis_a400649_R1
