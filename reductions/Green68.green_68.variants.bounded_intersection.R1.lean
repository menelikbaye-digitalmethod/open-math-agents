import FormalConjectures.GreensOpenProblems.«68»

-- Reduction Green68.green_68.variants.bounded_intersection.R1 of Ben Green's Open Problem 68 — bounded intersection
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Extract an irreducible curve from any dense subset, and bound the size of a family of
pairwise nonassociated curves each containing many points of the original set. The product
of a largest such family covers all but a sparse subset: a dense remainder would supply
another curve for the family.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1

open Green68

/-- A set of density at least `ε` on the scale of `p` has at least `δ * p` points on
one irreducible curve. Its degree bound depends only on the line cap `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A → ε * p ≤ (A.card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, MvPolynomial.eval a F = 0

/-- The number of distinct irreducible curves of degree at most `d` each containing
at least `δ * p` points of `A` is bounded independently of `δ` for large primes. -/
def H2 : Prop :=
  ∀ k d : ℕ, ∃ M : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
        ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
          (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
          (∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
            ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, MvPolynomial.eval a F = 0) →
          S.card ≤ M

theorem main : H1 → H2 → type_of% @Green68.green_68.variants.bounded_intersection := by
  classical
  intro extract pack k
  obtain ⟨d, hd⟩ := extract k
  obtain ⟨M, hM⟩ := pack k d
  refine ⟨M * d, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, p₁, hp₁⟩ := hd ε hε
  obtain ⟨p₂, hp₂⟩ := hM δ hδ
  refine ⟨max p₁ p₂, ?_⟩
  intro p _ hp A hA
  let Good (F : MvPolynomial (Fin 2) (ZMod p)) : Prop :=
    Irreducible F ∧ F.totalDegree ≤ d ∧
      ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, MvPolynomial.eval a F = 0
  let Family (S : Finset (MvPolynomial (Fin 2) (ZMod p))) : Prop :=
    (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) ∧
      ∀ F ∈ S, Good F
  let HasSize (n : ℕ) : Prop :=
    ∃ S : Finset (MvPolynomial (Fin 2) (ZMod p)), S.card = n ∧ Family S
  have hEmpty : HasSize 0 := ⟨∅, rfl, by simp [Family]⟩
  obtain ⟨S, hSize, hPairwise, hGood⟩ := Nat.findGreatest_spec (Nat.zero_le M) hEmpty
  have hBound : ∀ T, Family T → T.card ≤ M := fun T hT ↦
    hp₂ p ((le_max_right p₁ p₂).trans hp) A hA T hT.1 hT.2
  let P := ∏ F ∈ S, F
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun F hF ↦ (hGood F hF).1.ne_zero
  have hDegree : P.totalDegree ≤ M * d := calc
    _ ≤ ∑ F ∈ S, F.totalDegree := MvPolynomial.totalDegree_finsetProd S id
    _ ≤ ∑ _F ∈ S, d := Finset.sum_le_sum fun F hF ↦ (hGood F hF).2.1
    _ = S.card * d := by simp
    _ ≤ M * d := Nat.mul_le_mul_right d (hBound S ⟨hPairwise, hGood⟩)
  refine ⟨P, hP, hDegree, ?_⟩
  by_contra! hOff
  let R := A.filter fun a ↦ MvPolynomial.eval a P ≠ 0
  have hRA : R ⊆ A := Finset.filter_subset _ _
  have hR : MeetsLinesInAtMost k R := fun s hs ↦ hA s (hs.trans hRA)
  obtain ⟨G, hIrred, hDegG, B, hBR, hB, hVanish⟩ :=
    hp₁ p ((le_max_left p₁ p₂).trans hp) R hR hOff.le
  have hGoodG : Good G := ⟨hIrred, hDegG, B, hBR.trans hRA, hB, hVanish⟩
  have hFresh : ∀ F ∈ S, ¬ Associated G F := by
    intro F hF hAssoc
    have hPos : 0 < δ * (p : ℝ) :=
      mul_pos hδ (by exact_mod_cast (Fact.out : p.Prime).pos)
    have hNonempty : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPos.trans_le hB)
    obtain ⟨a, ha⟩ := hNonempty
    have hOffP := (Finset.mem_filter.mp (hBR ha)).2
    have hDvd : G ∣ P := hAssoc.dvd.trans (Finset.dvd_prod_of_mem id hF)
    obtain ⟨Q, hQ⟩ := hDvd
    exact hOffP (by rw [hQ, MvPolynomial.eval_mul, hVanish a ha, zero_mul])
  have hNotMem : G ∉ S := fun hG ↦ hFresh G hG (Associated.refl G)
  have hInsert : Family (insert G S) := by
    constructor
    · rw [Finset.coe_insert]
      exact hPairwise.insert fun F hF _ ↦
        ⟨hFresh F hF, fun hAssoc ↦ hFresh F hF hAssoc.symm⟩
    · intro F hF
      rcases Finset.mem_insert.mp hF with rfl | hF
      · exact hGoodG
      · exact hGood F hF
  have hMax := Nat.le_findGreatest (hBound (insert G S) hInsert)
    (show HasSize (insert G S).card from ⟨insert G S, rfl, hInsert⟩)
  rw [Finset.card_insert_of_notMem hNotMem, hSize] at hMax
  omega

end OMA.R_Green68_green_68_variants_bounded_intersection_R1
