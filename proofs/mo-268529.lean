import OMAStatements.S_mo_268529

namespace PolynomialRecognition

open scoped Pointwise
open OMA.S_mo_268529

private theorem test_iff {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq P]
    (label : G → P) {k : ℕ} (p : Fin k → P) :
    polynomialTest label p = true ↔
      ∀ H : Subgroup G, (∀ i, ∃ g ∈ H, label g = p i) → H = ⊤ := by
  unfold polynomialTest
  rw [decide_eq_true_eq]
  constructor
  · intro test H hH
    choose x hx hlabel using hH
    let S := insert (1 : G) (Finset.univ.image x)
    have hS : (S : Set G) ⊆ H := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact H.one_mem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      exact hx i
    have hp := Subgroup.pow_subset (n := Fintype.card G) hS
    have hfull : S ^ Fintype.card G = Finset.univ := test x hlabel
    rw [← Finset.coe_pow, hfull, Finset.coe_univ] at hp
    exact top_unique (fun g _ => hp (Set.mem_univ g))
  · intro forces x hx
    let S := insert (1 : G) (Finset.univ.image x)
    have h1 : (1 : G) ∈ S := Finset.mem_insert_self _ _
    let H := powCardSubgroup (S : Set G) ⟨1, h1⟩
    have hS : (S : Set G) ⊆ H :=
      Set.subset_pow h1 (Fintype.card_ne_zero)
    have htop : H = ⊤ := forces H (fun i =>
      ⟨x i, hS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hx i⟩)
    apply Finset.coe_injective
    change ((S ^ Fintype.card G : Finset G) : Set G) = ↑(Finset.univ : Finset G)
    rw [Finset.coe_pow, Finset.coe_univ]
    exact congrArg (fun K : Subgroup G => (K : Set G)) htop

private abbrev F := ZMod 5
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) F

-- Stabilize the vectors whose quadratic norm is a nonzero square.
private def squareNorm (x y : F) : Prop :=
  x ^ 2 + 2 * y ^ 2 = 1 ∨ x ^ 2 + 2 * y ^ 2 = 4

private def level : Set (Fin 2 → F) := {v | squareNorm (v 0) (v 1)}

private def matrixOf (a b c d : F) (hd : a * d - b * c = 1) : SL :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hd⟩

private theorem mem_stabilizer (a b c d : F) (hd : a * d - b * c = 1) :
    matrixOf a b c d hd ∈ MulAction.stabilizer SL level ↔
      ∀ x y : F, squareNorm (a * x + b * y) (c * x + d * y) ↔ squareNorm x y := by
  rw [MulAction.mem_stabilizer_set]
  have coord (v : Fin 2 → F) :
      matrixOf a b c d hd • v ∈ level ↔
        squareNorm (a * v 0 + b * v 1) (c * v 0 + d * v 1) := by
    change squareNorm ((!![a, b; c, d]).mulVec v 0) ((!![a, b; c, d]).mulVec v 1) ↔ _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h x y
    simpa [level] using (coord ![x, y]).symm.trans (h ![x, y])
  · intro h v
    exact (coord v).trans (h (v 0) (v 1))

private theorem counterexample :
    ∃ H : Subgroup SL, H ≠ ⊤ ∧ ∀ g : SL, ∃ h ∈ H, h.1.charpoly = g.1.charpoly := by
  haveI : Nontrivial F := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨MulAction.stabilizer SL level, ?_, ?_⟩
  · intro heq
    have hu : matrixOf 1 1 0 1 (by decide) ∈ MulAction.stabilizer SL level := by
      rw [heq]
      exact Subgroup.mem_top _
    have h := (mem_stabilizer _ _ _ _ _).mp hu 1 1
    revert h
    unfold squareNorm
    decide
  · intro g
    have covers (t : F) : ∃ a b c d : F, a * d - b * c = 1 ∧ a + d = t ∧
        ∀ x y : F, squareNorm (a * x + b * y) (c * x + d * y) ↔ squareNorm x y := by
      unfold squareNorm
      fin_cases t
      · exact ⟨2, 0, 0, 3, by decide, by change (2 + 3 : F) = 0; decide, by decide⟩
      · exact ⟨3, 3, 1, 3, by decide, by change (3 + 3 : F) = 1; decide, by decide⟩
      · exact ⟨1, 0, 0, 1, by decide, by change (1 + 1 : F) = 2; decide, by decide⟩
      · exact ⟨4, 0, 0, 4, by decide, by change (4 + 4 : F) = 3; decide, by decide⟩
      · exact ⟨2, 3, 1, 2, by decide, by change (2 + 2 : F) = 4; decide, by decide⟩
    obtain ⟨a, b, c, d, hd, ht, hs⟩ := covers g.1.trace
    refine ⟨matrixOf a b c d hd, (mem_stabilizer _ _ _ _ hd).mpr hs, ?_⟩
    have htr : (matrixOf a b c d hd).1.trace = g.1.trace := by
      simpa [matrixOf, Matrix.trace, Fin.sum_univ_two] using ht
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, g.2, (matrixOf a b c d hd).2]

end PolynomialRecognition

theorem OMA.solution : type_of% @OMA.S_mo_268529.main := by
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ ρ _ p =>
    PolynomialRecognition.test_iff (fun g => (ρ g).charpoly) p,
    PolynomialRecognition.counterexample⟩
