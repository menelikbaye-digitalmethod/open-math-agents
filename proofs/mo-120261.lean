import OMAStatements.S_mo_120261
import Mathlib

open AlgebraicGeometry CategoryTheory Opposite

universe w

namespace OMA.P_mo_120261

open OMA.S_mo_120261

private lemma coeff_compat {X : Scheme.{w}} {r : ℕ} (E : LocalEndo X r) (m : ℕ) (i j : E.ι) :
    res (inf_le_left : E.U i ⊓ E.U j ≤ E.U i) ((E.A i).charpoly.coeff m) =
      res (inf_le_right : E.U i ⊓ E.U j ≤ E.U j) ((E.A j).charpoly.coeff m) := by
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map,
    E.compat i j, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

private lemma glue {X : Scheme.{w}} {r : ℕ} (E : LocalEndo X r) (m : ℕ) :
    ∃! s : Γ(X, ⊤), ∀ i, res (le_top : E.U i ≤ ⊤) s = (E.A i).charpoly.coeff m := by
  have h := X.sheaf.existsUnique_gluing' E.U ⊤ (fun i => homOfLE le_top) E.covers.ge
    (fun i => (E.A i).charpoly.coeff m) (fun i j => coeff_compat E m i j)
  exact h

private lemma part1 (X : Scheme.{w}) (r : ℕ) (E : LocalEndo X r) :
    ∃! P : Polynomial Γ(X, ⊤), ∀ i, P.map (res (le_top : E.U i ≤ ⊤)) = (E.A i).charpoly := by
  choose s hs huniq using fun m => glue E m
  have key : ∀ Q : Polynomial Γ(X, ⊤),
      (∀ i, Q.map (res (le_top : E.U i ≤ ⊤)) = (E.A i).charpoly) → ∀ m, Q.coeff m = s m := by
    intro Q hQ m
    apply huniq m
    intro i
    rw [← Polynomial.coeff_map, hQ i]
  refine ⟨∑ m ∈ Finset.range (r + 1), Polynomial.monomial m (s m), ?_, ?_⟩
  · intro i
    ext m
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (r + 1)) m s]
    split_ifs with hm
    · exact hs m i
    · rw [map_zero]
      rcases subsingleton_or_nontrivial Γ(X, E.U i) with hsub | hnt
      · exact Subsingleton.elim _ _
      · symm
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        simp only [Finset.mem_range, not_lt] at hm
        omega
  · intro Q hQ
    ext m
    rw [key Q hQ m]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (r + 1)) m s]
    split_ifs with hm
    · rfl
    · symm
      apply huniq m
      intro i
      rw [map_zero]
      rcases subsingleton_or_nontrivial Γ(X, E.U i) with hsub | hnt
      · exact Subsingleton.elim _ _
      · symm
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        simp only [Finset.mem_range, not_lt] at hm
        omega

private lemma part2 (k : Type w) [Field k] [IsAlgClosed k] (X : Scheme.{w}) [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) [IsProper π] (r : ℕ) (E : LocalEndo X r) :
    ∃ p : Polynomial k, ∀ i, p.map (const π (E.U i)) = (E.A i).charpoly := by
  obtain ⟨P, hP, -⟩ := part1 X r E
  let F : k →+* Γ(X, ⊤) := π.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hF : F.IsIntegral := by
    have : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appTop).hom.IsIntegral := by
      apply RingHom.isIntegral_respectsIso.2
        (e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv)
      exact isIntegral_appTop_of_universallyClosed π
    exact this
  have hsurj : Function.Surjective F := (IsAlgClosed.ringHom_bijective_of_isIntegral F hF).2
  obtain ⟨p, hp⟩ := Polynomial.map_surjective F hsurj P
  refine ⟨p, fun i => ?_⟩
  rw [show const π (E.U i) = (res (le_top : E.U i ≤ ⊤)).comp F from rfl, ← Polynomial.map_map,
    hp, hP i]

end OMA.P_mo_120261

open OMA.P_mo_120261 in
theorem OMA.solution : type_of% @OMA.S_mo_120261.main :=
  ⟨part1, fun k _ _ X _ π _ r E => part2 k X π r E⟩
