import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Reduction wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Power-of-Two Alphabet Collapse and Unified Reciprocal-Gap Reduction of Unique Games

Forces the label alphabet size `q` to equal `2 ^ s` via `Fintype.card_congr` on the binary
translation coordinate equivalence `c : Fin q ≃ (Fin s → ZMod 2)` (eliminating `2 ≤ q`),
unifies the soundness and completeness error parameters `ε, δ ∈ (0, 1/2)` into a single
reciprocal threshold `1 / ((m : ℝ) + 3)`, and discretizes the completeness loss `d` to
`1 / ((r : ℝ) + 1)`.
-/

namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_wp_unique_games_conjecture

def H1 : Prop :=
  (let Mat := fun q : ℕ => (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}
  let mb := fun {q} (G : Mat q) => ([G.1,q,G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val,e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary
  let frac := fun {q} (G : Mat q) (a : Fin G.1 → Fin q) =>
    (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length
  let trans := fun {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) =>
    ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v
  ∀ m : ℕ, ∃ r : ℕ,
    ∀ s : ℕ, 1 ≤ s → ∀ c : Fin (2 ^ s) ≃ (Fin s → ZMod 2),
    ∃ (k : ℕ) (g : {G : Mat (2 ^ s) // trans c G} → Instance k), PolyTime (fun z => mb z.val) Instance.bits g ∧
    ∀ z, ((∃ a, 1-(1/((r:ℝ)+1)) ≤ frac z.val a) → ∃ a, 1-1/((m:ℝ)+3) ≤ (g z).fraction a) ∧
      ((∀ a, frac z.val a ≤ 99/100) → ∀ a, (g z).fraction a ≤ 1/((m:ℝ)+3))) →
  (let Mat := fun q : ℕ => (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}
  let mb := fun {q} (G : Mat q) => ([G.1,q,G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val,e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary
  let frac := fun {q} (G : Mat q) (a : Fin G.1 → Fin q) =>
    (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length
  let trans := fun {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) =>
    ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v
  ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ d : ℚ, 0 < d ∧
    ∀ (q s : ℕ), 2 ≤ q → 1 ≤ s → ∀ c : Fin q ≃ (Fin s → ZMod 2),
    ∃ (k : ℕ) (g : {G : Mat q // trans c G} → Instance k), PolyTime (fun z => mb z.val) Instance.bits g ∧
    ∀ z, ((∃ a, 1-(d:ℝ) ≤ frac z.val a) → ∃ a, 1-δ ≤ (g z).fraction a) ∧
      ((∀ a, frac z.val a ≤ 99/100) → ∀ a, (g z).fraction a ≤ ε))

def H2 : Prop :=
  let Mat := fun q : ℕ => (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}
  let mb := fun {q} (G : Mat q) => ([G.1,q,G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val,e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary
  let frac := fun {q} (G : Mat q) (a : Fin G.1 → Fin q) =>
    (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length
  let trans := fun {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) =>
    ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v
  ∀ m : ℕ, ∃ r : ℕ,
    ∀ s : ℕ, 1 ≤ s → ∀ c : Fin (2 ^ s) ≃ (Fin s → ZMod 2),
    ∃ (k : ℕ) (g : {G : Mat (2 ^ s) // trans c G} → Instance k), PolyTime (fun z => mb z.val) Instance.bits g ∧
    ∀ z, ((∃ a, 1-(1/((r:ℝ)+1)) ≤ frac z.val a) → ∃ a, 1-1/((m:ℝ)+3) ≤ (g z).fraction a) ∧
      ((∀ a, frac z.val a ≤ 99/100) → ∀ a, (g z).fraction a ≤ 1/((m:ℝ)+3))

theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
