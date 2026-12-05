import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2

/-! Separate the two next order-22 quotient sizes from the larger quotient cases. -/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- The 22-vertex cut bound for maximal graphs whose neighborhood quotient has order eleven. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  (univ.image (fun i => G.neighborFinset i)).card = 11 →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

/-- The corresponding bound for quotient order twelve. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  (univ.image (fun i => G.neighborFinset i)).card = 12 →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

/-- The upper bound for maximal extremizers with at least thirteen neighborhoods. -/
def H3 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  13 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2.H2 := by
  intro eleven twelve more G maximal
  dsimp only
  intro extreme count
  by_cases atEleven : (univ.image (fun i => G.neighborFinset i)).card = 11
  · exact eleven G maximal atEleven
  by_cases atTwelve : (univ.image (fun i => G.neighborFinset i)).card = 12
  · exact twelve G maximal atTwelve
  exact more G maximal extreme (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R1
