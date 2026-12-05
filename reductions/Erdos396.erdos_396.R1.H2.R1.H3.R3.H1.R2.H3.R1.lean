import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3.R1 of step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3
/-! Bound the loss of starting positions when imposing the small-prime tests. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1

open Finset
open scoped Classical

/-- Upper density of runs passing only the large-prime valuation tests. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((range N).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ, k+2 < p →
        (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p).card

/-- For a fixed run length, windows spoiled by a bounded prime have density zero. -/
def H2 : Prop :=
  ∀ k D : ℕ, ∃ M : ℕ, ∀ N ≥ M, D *
    ((range N).filter fun a => ∃ i ∈ range (k+2), ∃ p ≤ k+2,
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2.H3 := by
  intro large small _ _ k hk witness
  obtain ⟨d,hd,frequent⟩ := large k hk witness
  refine ⟨2*d, by omega, fun M => ?_⟩
  obtain ⟨B,exceptional⟩ := small k (2*d)
  obtain ⟨N,hNM,hn⟩ := frequent (max B M)
  have hbad := exceptional N (le_trans (le_max_left ..) hNM)
  refine ⟨N,le_trans (le_max_right ..) hNM,?_⟩
  let G := (range N).filter fun a => ∀ i ∈ range (k+2), a+i+1 ∣ (a+i+1).centralBinom
  let E := (range N).filter fun a => ∃ i ∈ range (k+2), ∃ p ≤ k+2,
    (a+i+1).centralBinom.factorization p < (a+i+1).factorization p
  let L := (range N).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ, k+2 < p →
    (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p
  have sub : L ⊆ G ∪ E := by
    intro a ha
    simp only [L, mem_filter] at ha
    obtain ⟨ha,hl⟩ := ha
    by_cases bad : a ∈ E
    · exact mem_union_right _ bad
    apply mem_union_left
    simp only [G,mem_filter]
    refine ⟨ha,fun i hi => ?_⟩
    apply (Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_ne_zero _)).mp
    intro p
    by_cases hp : k+2 < p
    · exact hl i hi p hp
    · simp only [E,mem_filter] at bad
      exact le_of_not_gt fun h => bad ⟨ha,i,hi,p,by omega,h⟩
  have count := (card_le_card sub).trans (card_union_le G E)
  change N ≤ d * L.card at hn
  change 2*d*E.card ≤ N at hbad
  change N ≤ 2*d*G.card
  have twice := Nat.mul_le_mul_left (2*d) count
  rw [Nat.mul_add] at twice
  simp only [Nat.mul_assoc] at twice hbad ⊢
  omega


end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1
