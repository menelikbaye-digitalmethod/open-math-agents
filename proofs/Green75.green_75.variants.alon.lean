import FormalConjectures.GreensOpenProblems.«75»

/-! The original proof is by @luciusacarr. This shortening simplifies the embedding argument.

An explicit set of twelve lattice points (invariant under the linear map of order three
`(a, b) ↦ (-b, a - b)`) such that every line through two of its points has imbalance at least
`2`. The side counts are computed over the integers and transported to the reals. -/

open scoped Finset

namespace OMA

def P : Finset (ℤ × ℤ) :=
  {(-3, -2), (2, -1), (1, 3), (3, -2), (2, 5), (-5, -3), (1, 0), (0, 1), (-1, -1), (1, -1),
    (1, 2), (-2, -1)}

def c (p q x : ℤ × ℤ) : ℤ := (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)

def E : (ℤ × ℤ) ↪ (ℝ × ℝ) :=
  ⟨fun p => (p.1, p.2), fun p q h => by simpa [Prod.ext_iff] using h⟩

lemma k (p q x : ℤ × ℤ) : Green75.cross (E p) (E q) (E x) = c p q x := by
  dsimp [Green75.cross, c, E]
  push_cast
  rfl

end OMA

theorem OMA.solution : type_of% @Green75.green_75.variants.alon := by
  refine ⟨OMA.P.map OMA.E, by simp [OMA.P], fun p hp q hq hpq => ?_⟩
  obtain ⟨p, hp', rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨q, hq', rfl⟩ := Finset.mem_map.mp hq
  have h : ∀ p ∈ OMA.P, ∀ q ∈ OMA.P, p ≠ q →
      2 ≤ |((#{x ∈ OMA.P | 0 < OMA.c p q x} : ℕ) : ℤ) - (#{x ∈ OMA.P | OMA.c p q x < 0} : ℕ)| := by
    decide
  simpa [Green75.imbalance, Green75.leftCount, Green75.rightCount, Finset.filter_map,
    Function.comp_def, OMA.k] using h p hp' q hq' (by aesop)
