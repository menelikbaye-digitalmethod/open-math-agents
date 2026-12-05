import FormalConjectures.GreensOpenProblems.«18»

-- Reduction Green18.green_18.R1 of Ben Green's Open Problem 18
-- Credit: @goncalomsdias
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by commutativity, with both halves stated for groups in `Type` (any finite group is
-- isomorphic to one on a copy of `Fin |G|`, and naive corners are an isomorphism invariant).
-- H2 (abelian groups) is the counting form of the corners theorem: with
-- t = {(x, y, x*y) : (x, y) ∈ A}, a triangle (a, b, c) of the tripartite graph of t gives the naive
-- corner (a, b, c*(a*b)⁻¹), and Mathlib's triangle removal lemma
-- (`FarFromTriangleFree.le_card_cliqueFinset`) gives at least
-- triangleRemovalBound (α/9) * (3|G|)^3 triangles.
-- H1 (non-abelian groups) is Austin's open question [Au16, Question 2]. Solymosi's argument
-- for BMZ corners needs a function f with f(gx, y) = f(x, gy), and that exists only when g
-- commutes with x and y.

open Finset

namespace OMA.R_Green18_green_18_R1

def H1 : Prop :=
  ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
      (∃ a b : G, a * b ≠ b * a) →
      Fintype.card G ≥ m₀ →
      (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
      (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

def H2 : Prop :=
  ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
      (∀ a b : G, a * b = b * a) →
      Fintype.card G ≥ m₀ →
      (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
      (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

/-- Naive corners are invariant under group isomorphism. -/
lemma numNaiveCorners_map {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (e : G ≃* H) (A : Finset (G × G)) :
    Green18.numNaiveCorners (A.map (e.toEquiv.prodCongr e.toEquiv).toEmbedding) =
      Green18.numNaiveCorners A := by
  unfold Green18.numNaiveCorners
  symm
  refine card_nbij' (fun q => (e q.1, e q.2.1, e q.2.2))
    (fun q => (e.symm q.1, e.symm q.2.1, e.symm q.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, g⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_map_equiv] at h ⊢
    simpa [map_mul] using h
  · rintro ⟨x, y, g⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_map_equiv] at h ⊢
    simpa [map_mul] using h
  · rintro ⟨x, y, g⟩ _; simp
  · rintro ⟨x, y, g⟩ _; simp

theorem main : H1 → H2 → type_of% @Green18.green_18 := by
  intro h1 h2 α hα
  obtain ⟨c₁, hc₁, m₁, k₁⟩ := h1 α hα
  obtain ⟨c₂, hc₂, m₂, k₂⟩ := h2 α hα
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max m₁ m₂, ?_⟩
  intro G _ _ _ A hn hA
  -- move `G` to the group structure it induces on a copy of `Fin |G|` in universe 0
  -- (a subtype, so that no other multiplication is in scope)
  let e : {i : Fin (Fintype.card G) // True} ≃ G :=
    (Equiv.subtypeUnivEquiv fun _ => trivial).trans (Fintype.equivFin G).symm
  letI : Group {i : Fin (Fintype.card G) // True} := e.group
  let f : {i : Fin (Fintype.card G) // True} ≃* G := e.mulEquiv
  have hnum := numNaiveCorners_map f.symm A
  have hB : (A.map (f.symm.toEquiv.prodCongr f.symm.toEquiv).toEmbedding).card = A.card :=
    card_map _
  have hcard : Fintype.card {i : Fin (Fintype.card G) // True} = Fintype.card G :=
    Fintype.card_congr e
  have hpow : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by positivity
  by_cases hcomm : ∀ a b : G, a * b = b * a
  · have := k₂ {i : Fin (Fintype.card G) // True} (A.map (f.symm.toEquiv.prodCongr f.symm.toEquiv).toEmbedding)
      (fun a b => f.injective (by rw [map_mul, map_mul, hcomm]))
      (by rw [hcard]; exact le_trans (le_max_right _ _) hn) (by rw [hB, hcard]; exact hA)
    rw [hnum, hcard] at this
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow) this
  · push_neg at hcomm
    obtain ⟨a, b, hab⟩ := hcomm
    have := k₁ {i : Fin (Fintype.card G) // True} (A.map (f.symm.toEquiv.prodCongr f.symm.toEquiv).toEmbedding)
      ⟨f.symm a, f.symm b, fun h => hab (f.symm.injective (by rw [map_mul, map_mul, h]))⟩
      (by rw [hcard]; exact le_trans (le_max_left _ _) hn) (by rw [hB, hcard]; exact hA)
    rw [hnum, hcard] at this
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow) this

end OMA.R_Green18_green_18_R1
