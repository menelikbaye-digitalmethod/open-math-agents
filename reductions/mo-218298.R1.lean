import OMAStatements.S_mo_218298

-- Credit: @perturbedmuffin

/-!
A sufficient certificate over Q[X] asks for an irreducible composition f(P)
dividing a second composition g(Q). To include a specified element x rather
than just one of its conjugates, use the minimal polynomial g of a primitive
generator of a finite normal extension containing x. All roots of g generate
the same embedded subfield.

For f the minimal polynomial of the current generator a, choose a preimage
b of a under P. The polynomial f(P) vanishes at b, hence its irreducibility
gives the precise new degree. The divisibility certificate puts Q(b) among
the roots of g, so x belongs to the new field. Iterating over an enumeration
of the algebraic numbers gives an exhaustive tower.
-/

namespace OMA.R_mo_218298_R1

open Polynomial

def H1 : Prop :=
  ∀ f g : ℚ[X], f.Monic → Irreducible f → g.Monic → Irreducible g →
    ∃ P Q : ℚ[X], 0 < P.natDegree ∧ Irreducible (f.comp P) ∧ f.comp P ∣ g.comp Q

def H2 : Prop :=
  ∀ x : AlgebraicClosure ℚ, ∃ g : ℚ[X], g.Monic ∧ Irreducible g ∧
    ∀ y : AlgebraicClosure ℚ, aeval y g = 0 → x ∈ IntermediateField.adjoin ℚ {y}

lemma transfer_polynomial_certificate (α x : AlgebraicClosure ℚ) (g P Q : ℚ[X])
    (hP : 0 < P.natDegree) (hirr : Irreducible ((minpoly ℚ α).comp P))
    (hdvd : (minpoly ℚ α).comp P ∣ g.comp Q)
    (hroots : ∀ y : AlgebraicClosure ℚ, aeval y g = 0 → x ∈ IntermediateField.adjoin ℚ {y}) :
    ∃ β : AlgebraicClosure ℚ, α = aeval β P ∧
      P.natDegree * (minpoly ℚ α).natDegree = (minpoly ℚ β).natDegree ∧
      x ∈ IntermediateField.adjoin ℚ {β} := by
  have hmap : (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).natDegree ≠ 0 := by
    simpa only [natDegree_map] using hP.ne'
  obtain ⟨β, hβ⟩ := IsAlgClosed.eval_surjective hmap α
  change (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval β = α at hβ
  rw [eval_map_algebraMap] at hβ
  have hroot : aeval β ((minpoly ℚ α).comp P) = 0 := by
    rw [aeval_comp, hβ, minpoly.aeval]
  refine ⟨β, hβ.symm, ?_, ?_⟩
  · rw [← minpoly.eq_of_irreducible hirr hroot,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hirr.ne_zero)), natDegree_comp,
      Nat.mul_comm]
  · have hQ := (hirr.dvd_iff_aeval_eq_zero hroot).mpr hdvd
    rw [aeval_comp] at hQ
    apply IntermediateField.adjoin_le_iff.mpr _ (hroots _ hQ)
    apply Set.singleton_subset_iff.mpr
    exact (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨Q, 1, by simp⟩

lemma tower_of_cofinal_extensions
    (step : ∀ a x : AlgebraicClosure ℚ, ∃ b : AlgebraicClosure ℚ, ∃ p : Polynomial ℚ,
      a = Polynomial.aeval b p ∧
      p.natDegree * (minpoly ℚ a).natDegree = (minpoly ℚ b).natDegree ∧
      x ∈ IntermediateField.adjoin ℚ {b}) :
    type_of% @OMA.S_mo_218298.main := by
  classical
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Countable (AlgebraicClosure ℚ) := Cardinal.mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  obtain ⟨enumerate, covers⟩ := exists_surjective_nat (AlgebraicClosure ℚ)
  choose next poly heval hdegree hadjoin using step
  let α : ℕ → AlgebraicClosure ℚ := Nat.rec 0 (fun n a => next a (enumerate n))
  refine ⟨α, fun n => poly (α n) (enumerate n), ?_, ?_⟩
  · exact fun n => ⟨heval (α n) (enumerate n), hdegree (α n) (enumerate n)⟩
  · intro x
    obtain ⟨n, rfl⟩ := covers x
    exact ⟨n + 1, hadjoin (α n) (enumerate n)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_218298.main := by
  intro certificates generators
  apply tower_of_cofinal_extensions
  intro a x
  obtain ⟨g, hg, girr, hroots⟩ := generators x
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have ha : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  obtain ⟨P, Q, hp, hi, hd⟩ :=
    certificates (minpoly ℚ a) g (minpoly.monic ha) (minpoly.irreducible ha) hg girr
  obtain ⟨b, hab, hdeg, hx⟩ := transfer_polynomial_certificate a x g P Q hp hi hd hroots
  exact ⟨b, P, hab, hdeg, hx⟩

end OMA.R_mo_218298_R1
