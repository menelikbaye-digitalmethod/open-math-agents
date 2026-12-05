import OMAStatements.S_wp_orchard_planting_problem

-- Reduction wp-orchard-planting-problem.R1 of Orchard-planting problem
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_orchard_planting_problem_R1

open OMA.S_wp_orchard_planting_problem
open scoped Classical BigOperators

private theorem collinearUnion {T U : Set Plane} (hT : Collinear ℝ T) (hU : Collinear ℝ U)
    {a b : Plane} (haT : a ∈ T) (hbT : b ∈ T) (haU : a ∈ U) (hbU : b ∈ U)
    (hab : a ≠ b) : Collinear ℝ (T ∪ U) := by
  have hline : Collinear ℝ (↑(affineSpan ℝ ({a, b} : Set Plane)) : Set Plane) := by
    rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
      direction_affineSpan]
    exact collinear_pair ℝ a b
  apply hline.subset
  intro x hx
  exact hx.elim (fun hx => hT.mem_affineSpan_of_mem_of_ne haT hbT hx hab)
    (fun hx => hU.mem_affineSpan_of_mem_of_ne haU hbU hx hab)

private lemma subsetOfExactLine {P T U e : Finset Plane}
    (hT : Collinear ℝ (T : Set Plane))
    (hMax : ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T)
    (hU : Collinear ℝ (U : Set Plane)) (hUP : U ⊆ P)
    (heT : e ⊆ T) (heU : e ⊆ U) (he : e.card = 2) : U ⊆ T := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  have ha : a ∈ ({a,b} : Finset Plane) := by simp
  have hb : b ∈ ({a,b} : Finset Plane) := by simp
  have hcol := collinearUnion hT hU (heT ha) (heT hb) (heU ha) (heU hb) hab
  intro x hx
  apply hMax x (hUP hx)
  apply hcol.subset
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact Or.inr hx
  · exact Or.inl hy

private lemma pairBudget (P : Finset Plane) :
    let pairs := P.powersetCard 2
    let ordinary := pairs.filter fun (e : Finset Plane) =>
      ∀ x ∈ P, Collinear ℝ (insert x (e : Set Plane)) → x ∈ e
    let rich := pairs.filter fun (e : Finset Plane) =>
      ∃ U : Finset Plane, U ⊆ P ∧ e ⊆ U ∧ 4 ≤ U.card ∧ Collinear ℝ (U : Set Plane)
    3 * threePointLines P + ordinary.card + rich.card ≤ P.card.choose 2 := by
  let pairs := P.powersetCard 2
  let ordinary := pairs.filter fun (e : Finset Plane) =>
    ∀ x ∈ P, Collinear ℝ (insert x (e : Set Plane)) → x ∈ e
  let rich := pairs.filter fun (e : Finset Plane) =>
    ∃ U : Finset Plane, U ⊆ P ∧ e ⊆ U ∧ 4 ≤ U.card ∧ Collinear ℝ (U : Set Plane)
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let left := pairs \ (ordinary ∪ rich)
  let domain := triples.sigma (fun T => T.powersetCard 2)
  let f : (Σ _ : Finset Plane, Finset Plane) → Finset Plane := fun t => t.2
  have htrip {T : Finset Plane} (ht : T ∈ triples) :
      T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T := by
    simpa only [triples, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using ht
  have hmissOrd {e U : Finset Plane} (he : e.card = 2) (heU : e ⊆ U)
      (hUP : U ⊆ P) (hcard : 3 ≤ U.card) (hcol : Collinear ℝ (U : Set Plane)) :
      e ∉ ordinary := by
    intro ho
    obtain ⟨x,hx,hxe⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show e.card < U.card by omega)
    refine hxe ((Finset.mem_filter.mp ho).2 x (hUP hx) (hcol.subset ?_))
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hx
    · exact heU hy
  have hdisj : Disjoint ordinary rich := by
    apply Finset.disjoint_left.mpr
    intro e he hr
    obtain ⟨U,hUP,heU,hU,hcol⟩ := (Finset.mem_filter.mp hr).2
    exact hmissOrd (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1).2
      heU hUP (by omega) hcol he
  have hmap : Set.MapsTo f (domain : Set (Σ _ : Finset Plane, Finset Plane)) (left : Set (Finset Plane)) := by
    rintro ⟨T,e⟩ hz
    obtain ⟨hT,he⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hTP,hcard,hcol,hmax⟩ := htrip hT
    obtain ⟨heT,hec⟩ := Finset.mem_powersetCard.mp he
    change e ∈ left
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨heT.trans hTP,hec⟩, ?_⟩
    intro hb
    rcases Finset.mem_union.mp hb with ho | hr
    · exact hmissOrd hec heT hTP (by omega) hcol ho
    · obtain ⟨U,hUP,heU,hU,hUcol⟩ := (Finset.mem_filter.mp hr).2
      have hUT := subsetOfExactLine hcol hmax hUcol hUP heT heU hec
      have := Finset.card_le_card hUT
      omega
  have hinj : (domain : Set (Σ _ : Finset Plane, Finset Plane)).InjOn f := by
    rintro ⟨T,e⟩ hTe ⟨U,e'⟩ hUe he
    change e = e' at he
    subst e'
    obtain ⟨hT,heT⟩ := Finset.mem_sigma.mp hTe
    obtain ⟨hU,heU⟩ := Finset.mem_sigma.mp hUe
    obtain ⟨_,hTc,hTcol,hTmax⟩ := htrip hT
    obtain ⟨hUP,hUc,hUcol,_⟩ := htrip hU
    have hUT := subsetOfExactLine hTcol hTmax hUcol hUP
      (Finset.mem_powersetCard.mp heT).1 (Finset.mem_powersetCard.mp heU).1
      (Finset.mem_powersetCard.mp heT).2
    have heq : U = T := Finset.eq_of_subset_of_card_le hUT (by rw [hTc, hUc])
    subst U
    rfl
  have hcardTriples : threePointLines P = triples.card := by
    have heq : {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T} = (triples : Set (Finset Plane)) := by
      ext T
      simp only [triples, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Set.mem_ofPred_eq, and_assoc]
    rw [threePointLines, heq, Set.ncard_coe_finset]
  have hd : domain.card = 3 * threePointLines P := by
    rw [hcardTriples]
    calc
      domain.card = ∑ T ∈ triples, (T.powersetCard 2).card := Finset.card_sigma _ _
      _ = ∑ _ ∈ triples, 3 := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [Finset.card_powersetCard, (htrip hT).2.1]
        decide
      _ = 3 * triples.card := by simp [Nat.mul_comm]
  have hcompare := Finset.card_le_card_of_injOn f hmap hinj
  have hsub : ordinary ∪ rich ⊆ pairs := by
    intro e he
    exact (Finset.mem_union.mp he).elim (fun h => (Finset.mem_filter.mp h).1)
      (fun h => (Finset.mem_filter.mp h).1)
  have hsr := Finset.card_le_card hsub
  have hunion := Finset.card_union_of_disjoint hdisj
  have hrem := Finset.card_sdiff_of_subset hsub
  change left.card = pairs.card - (ordinary ∪ rich).card at hrem
  have hpair : pairs.card = P.card.choose 2 := Finset.card_powersetCard _ _
  change 3 * threePointLines P + ordinary.card + rich.card ≤ P.card.choose 2
  omega

private lemma noTripleOnBigLine (P : Finset Plane) (hP : Collinear ℝ (P : Set Plane))
    (hc : 3 < P.card) : threePointLines P = 0 := by
  unfold threePointLines
  have hEmpty : {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨hsub,hcard,_,hmax⟩ := hT
    have hPT : P ⊆ T := by
      intro p hp
      exact hmax p hp (hP.subset (by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact hp
        · exact hsub hx))
    have hle := Finset.card_le_card hPT
    omega
  rw [hEmpty]
  simp

/-- The exact count from the cyclic cubic construction. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ P : Finset Plane, P.card = n ∧ threePointLines P = n*(n-3)/6+1

/-- The Csima–Sawyer ordinary-line lower bound, counting an ordinary
line by its pair of points. -/
def H2 : Prop :=
  ∀ P : Finset Plane, P.card ≠ 7 → ¬ Collinear ℝ (P : Set Plane) →
    let ordinary := (P.powersetCard 2).filter fun (e : Finset Plane) =>
      ∀ x ∈ P, Collinear ℝ (insert x (e : Set Plane)) → x ∈ e
    6 * P.card ≤ 13 * ordinary.card

/-- The remaining deficiency estimate is confined to configurations
where the ordinary-line theorem alone leaves too many triple pairs. -/
def H3 : Prop :=
  ∀ P : Finset Plane, 3 ≤ P.card → P.card ≠ 7 → P.card ≠ 11 → P.card ≠ 16 → P.card ≠ 19 →
    ¬ Collinear ℝ (P : Set Plane) →
    let pairs := P.powersetCard 2
    let ordinary := pairs.filter fun (e : Finset Plane) =>
      ∀ x ∈ P, Collinear ℝ (insert x (e : Set Plane)) → x ∈ e
    let rich := pairs.filter fun (e : Finset Plane) =>
      ∃ U : Finset Plane, U ⊆ P ∧ e ⊆ U ∧ 4 ≤ U.card ∧ Collinear ℝ (U : Set Plane)
    13 * rich.card + 39 < 7 * P.card → P.card - 3 ≤ ordinary.card + rich.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_orchard_planting_problem.main := by
  intro hconstruction hordinary hlow n hn h7 h11 h16 h19
  refine ⟨hconstruction n hn, ?_⟩
  intro P hp
  let pairs := P.powersetCard 2
  let ordinary := pairs.filter fun (e : Finset Plane) =>
    ∀ x ∈ P, Collinear ℝ (insert x (e : Set Plane)) → x ∈ e
  let rich := pairs.filter fun (e : Finset Plane) =>
    ∃ U : Finset Plane, U ⊆ P ∧ e ⊆ U ∧ 4 ≤ U.card ∧ Collinear ℝ (U : Set Plane)
  have hb : 3*threePointLines P + ordinary.card + rich.card ≤ n.choose 2 := by
    simpa only [hp] using pairBudget P
  by_cases hP : Collinear ℝ (P : Set Plane)
  · by_cases hTiny : n = 3
    · rw [hTiny] at hb ⊢
      norm_num at hb ⊢
      omega
    · rw [noTripleOnBigLine P hP (by omega : 3 < P.card)]
      omega
  have hdeficit : n-3 ≤ ordinary.card + rich.card := by
    by_cases hc : 13*rich.card+39 < 7*n
    · have hd : P.card-3 ≤ ordinary.card+rich.card :=
        hlow P (by omega) (by omega) (by omega) (by omega) (by omega) hP (by simpa only [hp] using hc)
      rwa [hp] at hd
    · have ho : 6*P.card ≤ 13*ordinary.card := hordinary P (by omega) hP
      omega
  rw [Nat.choose_two_right] at hb
  have hs : n*(n-1) = n*(n-3)+2*n := by
    rw [show n-1 = n-3+2 by omega, Nat.mul_add, Nat.mul_comm n 2]
  omega

end OMA.R_wp_orchard_planting_problem_R1
