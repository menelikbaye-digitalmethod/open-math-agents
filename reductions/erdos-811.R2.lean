import OMAStatements.S_erdos_811

open Finset OMA.S_erdos_811

namespace OMA.R_erdos_811_R2

def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → (∀ f, ¬ RainbowC6 c f) →
    ∀ H : Finset (Fin 6), H.card = 3 → ∀ side : Fin n → Bool, ∀ flip : Bool,
      δ ≤ (∑ x : Fin n, (∑ y : Fin n,
        if (decide (c s(x,y) ∈ H) != (side x ^^ side y ^^ flip)) then (1:ℝ) else 0) / n) / n

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → (∀ f, ¬ RainbowC6 c f) →
    ∃ (H : Finset (Fin 6)) (side : Fin n → Bool) (flip : Bool), H.card = 3 ∧
      (∑ x : Fin n, (∑ y : Fin n,
        if (decide (c s(x,y) ∈ H) != (side x ^^ side y ^^ flip)) then (1:ℝ) else 0) / n) / n < δ

theorem main : H1 → H2 → type_of% @OMA.S_erdos_811.main := by
  intro closed near
  obtain ⟨δ,hδ,N₁,large₁⟩ := closed
  obtain ⟨N₂,large₂⟩ := near δ hδ
  refine ⟨max N₁ N₂,fun n bound mod c bal => ?_⟩
  by_contra! no
  obtain ⟨H,side,flip,hH,separation⟩ := large₂ n ((le_max_right _ _).trans bound) mod c bal no
  exact separation.not_ge (large₁ n ((le_max_left _ _).trans bound) mod c bal no H hH side flip)

end OMA.R_erdos_811_R2
