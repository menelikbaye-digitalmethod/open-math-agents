import OMAStatements.S_mo_444983
import Mathlib

/-!
# Finite deletion data for the extension census of a Young diagram

MathOverflow 444983, https://mathoverflow.net/questions/444983, asks whether
the counts of all extensions recover a diagram up to transpose. H1 is an
exact-degree triangular expansion in counts of deletion chains. H2 and H3
are finite separation problems at a specified size, expressed using a
single natural number. The split at one removable cell isolates rectangles.

The triangular relation comes from the differential-poset commutation for
Young's lattice. The November 29 desk notes at 17:51, 19:52, 20:04, and
23:47 UTC record the downward-profile approach. The November 30 desk
handoff at 03:05 UTC gives the first-deficit argument for rectangles. Credit for this submission: @masmt555.
-/

noncomputable section
namespace OMA.R_mo_444983_R1
open Finset OMA.S_mo_444983

/-- The deletion polynomial has exact degree equal to the area, and a single
unitriangular transform turns its coefficients into the extension counts. -/
def H1 : Prop :=
  let g (μ : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=μ ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  (∀ μ, 0 < g μ μ.cells.card ∧ ∀ k, μ.cells.card < k → g μ k = 0) ∧
  ∃ A : ℕ → ℕ → ℕ, ∀ μ k, ext μ k = g μ k + ∑ j ∈ range k, A k j * g μ j

/-- Finite separation for shapes with at most one removable cell. -/
def H2 : Prop :=
  let g (μ : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=μ ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let code (n : ℕ) (μ : YoungDiagram) : ℕ :=
    Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g μ))
  ∀ n (μ ν : YoungDiagram), μ.cells.card=n → ν.cells.card=n →
    g μ 1 ≤ 1 → g ν 1 ≤ 1 → code n μ=code n ν → ν=μ ∨ ν=μ.transpose

/-- Finite separation for shapes with at least two removable cells. -/
def H3 : Prop :=
  let g (μ : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=μ ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let code (n : ℕ) (μ : YoungDiagram) : ℕ :=
    Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g μ))
  ∀ n (μ ν : YoungDiagram), μ.cells.card=n → ν.cells.card=n →
    2 ≤ g μ 1 → 2 ≤ g ν 1 → code n μ=code n ν → ν=μ ∨ ν=μ.transpose

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_444983.main := by
  intro h₁ h₂ h₃ μ ν he
  let g (μ : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=μ ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let code (n : ℕ) (μ : YoungDiagram) : ℕ :=
    Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g μ))
  change (∀ μ, 0<g μ μ.cells.card ∧ ∀ k, μ.cells.card<k → g μ k=0) ∧
    ∃ A : ℕ → ℕ → ℕ, ∀ μ k, ext μ k=g μ k+∑ j ∈ range k, A k j*g μ j at h₁
  obtain ⟨support,A,tri⟩ := h₁
  have down (j : ℕ) : g μ j = g ν j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have e := he j
      rw [tri,tri] at e
      have lower : (∑ l ∈ range j, A j l*g μ l) = ∑ l ∈ range j, A j l*g ν l := by
        apply sum_congr rfl; intro l hl; rw [ih l (mem_range.mp hl)]
      rw [lower] at e
      exact Nat.add_right_cancel e
  have rank : ν.cells.card=μ.cells.card := by
    apply le_antisymm
    · by_contra! lt
      have hp := (support ν).1
      rw [←down, (support μ).2 _ lt] at hp; omega
    · by_contra! lt
      have hp := (support μ).1
      rw [down, (support ν).2 _ lt] at hp; omega
  have eqCode : code μ.cells.card μ=code μ.cells.card ν := by
    unfold code
    rw [show g μ=g ν from funext down]
  by_cases few : g μ 1≤1
  · have fewν : g ν 1 ≤ 1 := (down 1) ▸ few
    exact h₂ _ μ ν rfl rank few fewν eqCode
  · have many : 2 ≤ g μ 1 := by omega
    have manyν : 2 ≤ g ν 1 := (down 1) ▸ many
    exact h₃ _ μ ν rfl rank many manyν eqCode

end OMA.R_mo_444983_R1
