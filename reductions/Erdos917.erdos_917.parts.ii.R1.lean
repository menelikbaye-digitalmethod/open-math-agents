import FormalConjectures.ErdosProblems.«917»

-- Reduction Erdos917.erdos_917.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos917_erdos_917_parts_ii_R1

open Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  (
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) →
    2 * m * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card ≤
      (m + 4) * n ^ 2) ∧
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) ∧
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) ∧
    m * n ^ 2 ≤
      2 * m * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card + 4 * n ^ 2)
  ) →
  (fun n : ℕ ↦ (Erdos917.f 6 n : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 / 4)

def H2 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) →
    2 * m * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card ≤
      (m + 4) * n ^ 2) ∧
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) ∧
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) ∧
    m * n ^ 2 ≤
      2 * m * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card + 4 * n ^ 2)

theorem main : H1 → H2 → type_of% @Erdos917.erdos_917.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos917_erdos_917_parts_ii_R1
