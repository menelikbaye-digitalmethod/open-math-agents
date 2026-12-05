import OMAReductions.R_Erdos99_erdos_99_R3

/-!
# Reduction Erdos99.erdos_99.R3.H1.R1: even vs odd configuration sizes

The parent bounds the number of ordered unit pairs in a triangle-free
`1`-separated set of size `n ≥ 3` by `4n - 8`. That family splits into even
`n` (H1) and odd `n` (H2).
-/

-- Credit: @josephabickel

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n → ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card ≤ 4 * n - 8

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card ≤ 4 * n - 8

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3.H1 := by
  intro heven hodd n hn A hcard hsep htri
  rcases Nat.even_or_odd n with h | h
  · exact heven n h hn A hcard hsep htri
  · exact hodd n h hn A hcard hsep htri

end OMA.R_Erdos99_erdos_99_R3_H1_R1
