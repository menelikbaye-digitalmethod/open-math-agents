import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1

namespace OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (n : ℕ) (horder : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (f : V → Fin 5),
    (∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1_H1_R1.H1 := by
  intro hcore hbridge n V instV horder G hcf hmax hlo hhi hno3
  obtain ⟨f, hf⟩ := hcore n V horder G hcf hmax hlo hhi hno3
  exact hbridge (V:=V) n horder G f hf

end OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1
