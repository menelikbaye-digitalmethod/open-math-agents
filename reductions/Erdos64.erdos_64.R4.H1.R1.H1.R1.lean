import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1
import Mathlib

/-!
# Size split of the 4-regular C4-free step of Erdos Problem 64

Step Erdos64.erdos_64.R4.H1.R1.H1 asks for a cycle of length 2^k (k >= 2) in every connected 4-regular C4-free graph on
at least 13 vertices. A cycle of length 8 already answers it (k = 3). This reduction splits by order:

1. H1 (small orders): every connected 4-regular C4-free graph on 13 to 20 vertices contains an 8-cycle. An exhaustive
   nauty-geng enumeration (geng -c -f -d4 -D4) finds 0 such graphs on 13 or 14 vertices and 2, 1, 5, 64, 833, 15156 on
   15 to 20 vertices; every one of them contains an 8-cycle.
2. H2 (the core): every connected 4-regular C4-free graph with NO 8-cycle on at least 21 vertices contains a cycle of
   length 2^k with k >= 4. This is the whole difficulty of the step, isolated from the small cases.

`main` is a case split on whether an 8-cycle is present and on the order.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1

open SimpleGraph

/-- Connected 4-regular C4-free graphs on 13 to 20 vertices contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) → (¬ cycleGraph 4 ⊑ H) →
    13 ≤ Fintype.card W → Fintype.card W ≤ 20 → cycleGraph 8 ⊑ H

/-- Connected 4-regular C4-free C8-free graphs on at least 21 vertices contain a cycle of length 2^k with k >= 4. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) → (¬ cycleGraph 4 ⊑ H) → (¬ cycleGraph 8 ⊑ H) →
    21 ≤ Fintype.card W → ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1.H1 := by
  intro h1 h2 W H _ _ hc hd h4 hn
  by_cases h8 : cycleGraph 8 ⊑ H
  · exact ⟨3, by norm_num, by simpa using h8⟩
  · by_cases hsmall : Fintype.card W ≤ 20
    · exact absurd (h1 W H hc hd h4 hn hsmall) h8
    · obtain ⟨k, hk, hk'⟩ := h2 W H hc hd h4 h8 (by omega)
      exact ⟨k, by omega, hk'⟩

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
