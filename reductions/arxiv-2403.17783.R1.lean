import OMAStatements.S_arxiv_2403_17783

/-!
# arXiv 2403.17783: an integer core without the square root

The statement bounds `|S|` by `C |G_x| √n` with a real constant. `H2` is the integer core: a
natural `C` with `|S|^2 ≤ C |G_x|^2 n`. `H1` is the bridge: taking square roots gives
`|S| ≤ √C · |G_x| · √n`.
-/

-- Credit: @dogaozden

namespace OMA.R_arxiv_2403_17783_R1

open OMA.S_arxiv_2403_17783

/-- Integer core: a natural `C` with `|S|^2 ≤ C |G_x|^2 n`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))),
    Quasiprimitive G →
      ∀ (S : Finset G) (x : Fin n),
        (∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) →
          S.card ^ 2 ≤ C * Nat.card (MulAction.stabilizer G x) ^ 2 * n

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))),
    Quasiprimitive G →
      ∀ (S : Finset G) (x : Fin n),
        (∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) →
          S.card ^ 2 ≤ C * Nat.card (MulAction.stabilizer G x) ^ 2 * n) →
  ∃ C : ℝ, ∀ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))),
    Quasiprimitive G →
      ∀ (S : Finset G) (x : Fin n),
        (∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) →
          (S.card : ℝ) ≤
            C * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_17783.main := fun h1 h2 => h1 h2

end OMA.R_arxiv_2403_17783_R1
