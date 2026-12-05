import FormalConjectures.ErdosProblems.«544»

-- Credit: @ashwal

/-! Separated independent anchors in a possibly subcritical triangle-free host.
The order lost before selecting the host is charged against the gain. This includes
deleting common neighbours of candidate anchors. The one- and two-anchor cases
are related to Burr–Erdős–Faudree–Schelp (1989) and Zhu–Xu–Radziszowski (2016). -/
namespace OMA.R_Erdos544_erdos_544_parts_i_R2
open SimpleGraph Filter

/-- For every fixed d, eventually the number of separated anchors exceeds the
host's deficit from the current critical order by at least d−2. The entire
host is on o ordinary vertices plus r independent anchors. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, ∃ (o r : ℕ) (G : SimpleGraph (Fin o ⊕ Fin r)),
    G.CliqueFree 3 ∧ Gᶜ.CliqueFree k ∧
    (∀ a b : Fin r, ¬ G.Adj (.inr a) (.inr b)) ∧
    (∀ (x : Fin o) (a b : Fin r), G.Adj (.inl x) (.inr a) → G.Adj (.inl x) (.inr b) → a = b) ∧
    classicalRamsey 3 k + d ≤ (o+r+1)+(r+2)

/-- Replacing r anchors by two (r+1)-element parts with a missing matching
produces a graph on o+2r+2 vertices with independence number at most k. -/
def H2 : Prop :=
  ∀ (k o r : ℕ) (G : SimpleGraph (Fin o ⊕ Fin r)), G.CliqueFree 3 → Gᶜ.CliqueFree k →
    (∀ a b : Fin r, ¬ G.Adj (.inr a) (.inr b)) →
    (∀ (x : Fin o) (a b : Fin r), G.Adj (.inl x) (.inr a) → G.Adj (.inl x) (.inr b) → a = b) →
    o + 2*r + 2 < classicalRamsey 3 (k+1)

theorem main : H1 → H2 → type_of% @Erdos544.erdos_544.parts.i := by
  intro structural transfer
  apply tendsto_atTop.2
  intro x
  obtain ⟨d,hd⟩ := exists_nat_ge x
  filter_upwards [structural d] with k hk
  obtain ⟨o,r,G,tri,small,ind,sep,room⟩ := hk
  have h := transfer k o r G tri small ind sep
  have z : classicalRamsey 3 k+d ≤ classicalRamsey 3 (k+1) := by omega
  have zr : (classicalRamsey 3 k : ℝ) + d ≤ classicalRamsey 3 (k+1) := by exact_mod_cast z
  linarith
end OMA.R_Erdos544_erdos_544_parts_i_R2
