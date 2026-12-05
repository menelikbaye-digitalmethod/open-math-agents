import OMAStatements.S_mo_350448

/-!
# MO 350448: an integer core for `c ≤ Sid(G)/√|G| ≤ C`

The target asks for real `0 < c < C` with `c ≤ Sid(G)/√|G| ≤ C` for every finite group `G`. `H2` is the
integer core: naturals `a ≥ 1` and `b` with `|G| ≤ a² Sid(G)²` and `Sid(G)² ≤ b² |G|` for every finite group.
`H1` is the bridge: taking square roots, `√|G| ≤ a Sid(G)` and `Sid(G) ≤ b √|G|`, so `c = 1/a` and `C = b + 2`
work (and `1/a ≤ 1 < b + 2`).
-/

-- Credit: @dogaozden

namespace OMA.R_mo_350448_R2

open Filter Asymptotics

/-- Bridge: the squared integer bounds give `1/a ≤ Sid(G)/√|G| ≤ b + 2`. -/
def H1 : Prop :=
  (∃ a b : ℕ, 0 < a ∧ ∀ (G : Type) [Group G] [Fintype G],
      Fintype.card G ≤ a ^ 2 * OMA.S_mo_350448.Sid G ^ 2 ∧
        OMA.S_mo_350448.Sid G ^ 2 ≤ b ^ 2 * Fintype.card G) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ (G : Type) [Group G] [Fintype G],
      c ≤ (OMA.S_mo_350448.Sid G : ℝ) / Real.sqrt (Fintype.card G) ∧
        (OMA.S_mo_350448.Sid G : ℝ) / Real.sqrt (Fintype.card G) ≤ C

/-- Integer core: naturals `a ≥ 1`, `b` with `|G| ≤ a² Sid(G)²` and `Sid(G)² ≤ b² |G|` for every finite group. -/
def H2 : Prop :=
  ∃ a b : ℕ, 0 < a ∧ ∀ (G : Type) [Group G] [Fintype G],
      Fintype.card G ≤ a ^ 2 * OMA.S_mo_350448.Sid G ^ 2 ∧
        OMA.S_mo_350448.Sid G ^ 2 ≤ b ^ 2 * Fintype.card G

theorem main : H1 → H2 → type_of% @OMA.S_mo_350448.main := fun h1 h2 => h1 h2

end OMA.R_mo_350448_R2
