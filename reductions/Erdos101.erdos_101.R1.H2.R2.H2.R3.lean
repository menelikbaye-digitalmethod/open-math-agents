import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2

-- Reduction Erdos101.erdos_101.R1.H2.R2.H2.R3 of step Erdos101.erdos_101.R1.H2.R2.H2
-- Credit: @intellicoins1

/-!
# Regular and singular incidences for four-secants

Discard the tangent at each regular marked point, at a cost of at most the number
of marked points. Lines meeting only regular marked points survive restriction
to the regular locus. Every remaining line passes through a singular marked
point. Counting that intersection twice in the restricted polynomial shows
that the singular-incidence class can occur only in degree at least five.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset Polynomial

/-- Chain rule for a bivariate polynomial evaluated at two univariate polynomials. -/
lemma chain_rule (F : MvPolynomial (Fin 2) ℝ) (u : Fin 2 → Polynomial ℝ) :
    ((eval₂Hom Polynomial.C u) F).derivative =
      (u 0).derivative * (eval₂Hom Polynomial.C u) (pderiv 0 F) +
      (u 1).derivative * (eval₂Hom Polynomial.C u) (pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    simp at hf hg
    simp [hf,hg,mul_add]
    ring
  | mul_X f i hf =>
    simp at hf
    fin_cases i <;> simp [Polynomial.derivative_mul, hf, pderiv_X] <;> ring

lemma tangent_budget (W : Polynomial ℝ) (hn : W ≠ 0) (T : Finset ℝ)
    (hr : ∀ t ∈ T, W.eval t = 0) :
    T.card + (T.filter fun t => W.derivative.eval t = 0).card ≤ W.natDegree := by
  classical
  let B := T.filter fun t => W.derivative.eval t = 0
  have hle : T.val + B.val ≤ W.roots := by
    apply Multiset.le_iff_count.mpr
    intro t
    rw [Multiset.count_add, Polynomial.count_roots]
    by_cases ht : t ∈ T
    · rw [Multiset.count_eq_one_of_mem T.nodup ht]
      by_cases hb : t ∈ B
      · rw [Multiset.count_eq_one_of_mem B.nodup hb]
        exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hn).mpr
          ⟨hr t ht,(Finset.mem_filter.mp hb).2⟩
      · rw [Multiset.count_eq_zero.mpr hb, add_zero]
        exact (Polynomial.rootMultiplicity_pos hn).mpr (hr t ht)
    · have hb : t ∉ B := fun h => ht (Finset.mem_filter.mp h).1
      simp [Multiset.count_eq_zero.mpr ht, Multiset.count_eq_zero.mpr hb]
  simpa only [Multiset.card_add, Finset.card_val] using (Multiset.card_le_card hle).trans W.card_roots'

/-- A noncontained four-secant incident with a singular marked point costs at least
five degrees, counting the extra multiplicity of intersection at that point. -/
lemma degree_of_singular {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {F : MvPolynomial (Fin 2) ℝ} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hv : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hn : ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0)
    {p : ℝ²} (hp : p ∈ S) (hpL : p ∈ L) (hs : eval (fun i => p i) (pderiv 0 F) = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0) : 5 ≤ F.totalDegree := by
  obtain ⟨x, _, y, _, _, hxy⟩ := hL.1
  subst L
  let U := S.filter (fun q => q ∈ line[ℝ,x,y])
  have hu : U.card = 4 := four_points hL
  have hparam (q : ↥U) : ∃ t : ℝ, AffineMap.lineMap x y t = q.val :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp q.property).2
  let r (q : ↥U) := Classical.choose (hparam q)
  have hr (q : ↥U) : AffineMap.lineMap x y (r q) = q.val := Classical.choose_spec (hparam q)
  have inj : Function.Injective r := by
    intro a b h
    apply Subtype.ext
    rw [← hr a, ← hr b, h]
  let T := U.attach.image r
  have ht : T.card = 4 := by simpa [T, Finset.card_image_of_injective _ inj] using hu
  have hvan : ∀ t ∈ T, eval (fun i => (AffineMap.lineMap x y t) i) F = 0 := by
    intro t h
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
    rw [hr]
    exact hv q.val (Finset.mem_filter.mp q.property).1
  let v : ↥U := ⟨p, Finset.mem_filter.mpr ⟨hp,hpL⟩⟩
  have hvT : r v ∈ T := Finset.mem_image.mpr ⟨v, U.mem_attach v, rfl⟩
  let u (i : Fin 2) := Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)
  let W := (eval₂Hom Polynomial.C u) F
  have hu (t : ℝ) (i : Fin 2) : (u i).eval t = (AffineMap.lineMap x y t) i := by
    simp [u, AffineMap.lineMap_apply_module]
    ring
  have he (G : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
      ((eval₂Hom Polynomial.C u) G).eval t = eval (fun i => (AffineMap.lineMap x y t) i) G := by
    rw [eval_substitution, funext (hu t)]
  have hW : W ≠ 0 := by
    obtain ⟨q,hq,hneq⟩ := hn
    obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    intro h
    apply hneq
    rw [← he]
    change W.eval t = 0
    simp [h]
  have hzero : W.derivative.eval (r v) = 0 := by
    change Polynomial.eval _ (Polynomial.derivative ((eval₂Hom Polynomial.C u) F)) = 0
    rw [chain_rule, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, he, he, hr]
    change _ * eval (fun i => p i) (pderiv 0 F) +
      _ * eval (fun i => p i) (pderiv 1 F) = 0
    simp [hs.1,hs.2]
  have hpos : 0 < (T.filter fun t => W.derivative.eval t = 0).card :=
    Finset.card_pos.mpr ⟨r v, Finset.mem_filter.mpr ⟨hvT,hzero⟩⟩
  have hbudget := tangent_budget W hW T (fun t h => (he F t).trans (hvan t h))
  have hdeg : W.natDegree ≤ F.totalDegree := by
    apply degree_substitution
    intro i
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  omega

/-- The smooth-locus problem. Every marked point is regular and its tangent is excluded. -/
def H1 : Prop :=
  let Regular := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0
  let tangent := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    let dx : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
    let dy : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
    AffineSubspace.mk' p ((eval (fun i => p i) (pderiv 0 F) • dx +
      eval (fun i => p i) (pderiv 1 F) • dy).ker)
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
      ∀ p ∈ S, Regular F p → L ≠ tangent F p
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0 ∧ Regular F p) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, Good S F L) →
          (A.card : ℝ) ≤ ε * (n : ℝ)^2

/-- The singular-incidence problem. Each line passes through a singular marked point,
the curve has degree at least five and smooth tangent lines are excluded. -/
def H2 : Prop :=
  let Regular := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0
  let tangent := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    let dx : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
    let dy : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
    AffineSubspace.mk' p ((eval (fun i => p i) (pderiv 0 F) • dx +
      eval (fun i => p i) (pderiv 1 F) • dy).ker)
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
      ∀ p ∈ S, Regular F p → L ≠ tangent F p
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 5 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, Good S F L ∧ ∃ p ∈ S, p ∈ L ∧ ¬ Regular F p) →
          (A.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2.H2 := by
  let Regular := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0
  let tangent := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
    let dx : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
    let dy : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
    AffineSubspace.mk' p ((eval (fun i => p i) (pderiv 0 F) • dx +
      eval (fun i => p i) (pderiv 1 F) • dy).ker)
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
      ∀ p ∈ S, Regular F p → L ≠ tangent F p
  intro h1 h2 d ε hε
  obtain ⟨N1,h1⟩ := h1 d (ε/3) (by positivity)
  obtain ⟨N2,h2⟩ := h2 d (ε/3) (by positivity)
  refine ⟨max (max N1 N2) (⌈3/ε⌉₊+1), ?_⟩
  intro n hn S hS hnc F hF h4 hd hv A hA
  have hn1 := (le_max_left N1 N2).trans ((le_max_left _ _).trans hn)
  have hn2 := (le_max_right N1 N2).trans ((le_max_left _ _).trans hn)
  let T := S.filter (Regular F)
  let E := S.image (tangent F)
  let B := A \ E
  let I (L : AffineSubspace ℝ ℝ²) := ∃ p ∈ S, p ∈ L ∧ ¬ Regular F p
  let C := B.filter fun L => ¬ I L
  let D := B.filter I
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have good (L) (h : L ∈ B) : Good S F L := by
    obtain ⟨hLA,hex⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hl,hvL⟩ := hA L hLA
    refine ⟨hl,hvL,fun p hp _ he => hex ?_⟩
    exact Finset.mem_image.mpr ⟨p,hp,he.symm⟩
  have hC : (C.card : ℝ) ≤ ε/3 * (n:ℝ)^2 := by
    apply h1 n hn1 T ((Finset.card_le_card hTS).trans hS) (hnc.subset (by exact_mod_cast hTS))
      F hF h4 hd
    · intro p hp
      obtain ⟨hp',hreg⟩ := Finset.mem_filter.mp hp
      exact ⟨hv p hp',hreg⟩
    · intro L hL
      obtain ⟨hB, hall⟩ := Finset.mem_filter.mp hL
      obtain ⟨hl,hvL,htr⟩ := good L hB
      refine ⟨mem_after_restriction hTS hl ?_,hvL,fun p hp => htr p (hTS hp)⟩
      intro p hp hpl
      apply Finset.mem_filter.mpr
      exact ⟨hp,by_contra fun h => hall ⟨p,hp,hpl,h⟩⟩
  have hD : (D.card : ℝ) ≤ ε/3 * (n:ℝ)^2 := by
    by_cases hne : D.Nonempty
    · obtain ⟨L,hL⟩ := hne
      obtain ⟨hB,p,hp,hpL,hpS⟩ := Finset.mem_filter.mp hL
      have g := good L hB
      exact h2 n hn2 S hS hnc F hF (degree_of_singular g.1 hv g.2.1 hp hpL (by simpa [Regular, not_or] using hpS)) hd hv D
        (fun K hK => ⟨good K (Finset.mem_filter.mp hK).1, (Finset.mem_filter.mp hK).2⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      positivity
  have hsum : D.card+C.card = B.card := Finset.card_filter_add_card_filter_not _
  have hAE : A ⊆ E ∪ B := by
    intro L h
    by_cases he : L ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,he⟩)
  have hcards := (Finset.card_le_card hAE).trans (Finset.card_union_le E B)
  have hE : E.card ≤ n := Finset.card_image_le.trans hS
  have hparts : A.card ≤ n + C.card + D.card := by omega
  have hreal : (A.card:ℝ) ≤ (n:ℝ) + C.card + D.card := by exact_mod_cast hparts
  have hN : ⌈3/ε⌉₊+1 ≤ n := (le_max_right _ _).trans hn
  have hn' : (3:ℝ)/ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈3/ε⌉₊ ≤ n by omega))
  have he := (div_le_iff₀ hε).mp hn'
  have hlin := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)
  nlinarith only [hreal,hC,hD,hlin]

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3
