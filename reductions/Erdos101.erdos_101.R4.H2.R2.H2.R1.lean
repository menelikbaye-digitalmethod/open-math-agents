import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2

/-!
Use the triple-line estimates for irreducible curves in the component argument
of Elekes and Szabó, On Triple Lines and Cubic Curves, Theorems 4.1 and 4.3.
For a linear component the no-five condition leaves at most four choices for
its marked point. The estimates count distinct lines, including when two of
the three marked points lie on the same component.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Pointwise
open OMA.R_Erdos101_erdos_101_R4
  (four_lines_finite four_points line_through line_mem_four_of_subset)
open OMA.R_Erdos101_erdos_101_R4_H2_R2 (four_lines_le_three_of_deg_le_three)

/-- Triple-line sparsity on a single irreducible curve of degree at least four. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
            line[ℝ,x,y] = L ∧ z ∈ L) → (A.card : ℝ) ≤ ε * (n : ℝ)^2

/-- Mixed triple-line sparsity. Two of the three marked points are assigned
to nonassociate irreducible factors. The third factor is unrestricted among
irreducibles of the given degree bound. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
            eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧
            eval (fun i => z i) H = 0 ∧ line[ℝ,x,y] = L ∧ z ∈ L) →
          (A.card : ℝ) ≤ ε * (n : ℝ)^2

/-- A nonconstant irreducible factor consumes at least one unit of total degree. -/
lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hn]
    have := irreducible_degree_pos hF
    have := ih hr
    omega

/-- The zero set of a nonzero polynomial of degree d is covered by at most
d irreducible factors. Their degrees and their number are controlled even
when the input has repeated factors. -/
lemma component_cover {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ G.totalDegree ≤ F.totalDegree) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0 := by
  classical
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  refine ⟨s.toFinset, (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
    (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)), ?_, ?_⟩
  · intro G hG
    have hm := Multiset.mem_toFinset.mp hG
    exact ⟨hirr G hm,
      totalDegree_le_of_dvd_of_isDomain ((Multiset.dvd_prod hm).trans hassoc.dvd) hF⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨G, hG, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨G, Multiset.mem_toFinset.mpr hG, he⟩

/-- Every four-point line belongs to one component, or has three
distinct marked points on components whose first two are nonassociate. -/
lemma classify_line {T : Finset ℝ²} {D : Finset (MvPolynomial (Fin 2) ℝ)}
    (hcover : ∀ p ∈ T, ∃ G ∈ D, eval (fun i => p i) G = 0)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (∃ G ∈ D, L ∈ linesWithPointsFor 4
      (↑(T.filter (fun p => eval (fun i => p i) G = 0)) : Set ℝ²)) ∨
    (∃ F ∈ D, ∃ G ∈ D, ∃ H ∈ D, ¬ Associated F G ∧
      ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
        eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧ eval (fun i => z i) H = 0 ∧
        line[ℝ,x,y] = L ∧ z ∈ L) := by
  let U := T.filter (fun p => p ∈ L)
  have hsize : U.card = 4 := four_points hL
  by_cases hall : ∃ G ∈ D, ∀ p ∈ U, eval (fun i => p i) G = 0
  · obtain ⟨G,hG,hall⟩ := hall
    left
    refine ⟨G,hG,line_mem_four_of_subset (Finset.filter_subset ..) hL ?_⟩
    exact fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hall p hp⟩
  · right
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    obtain ⟨hxT,hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨F,hF,hFx⟩ := hcover x hxT
    have hmiss : ∃ y ∈ U, eval (fun i => y i) F ≠ 0 := by
      by_contra! h
      exact hall ⟨F,hF,h⟩
    obtain ⟨y,hy,hFy⟩ := hmiss
    obtain ⟨hyT,hyL⟩ := Finset.mem_filter.mp hy
    obtain ⟨G,hG,hGy⟩ := hcover y hyT
    have hFG : ¬ Associated F G := fun h => hFy ((Associated.map (eval (fun i => y i)) h).eq_zero_iff.mpr hGy)
    have hxy : x ≠ y := by rintro rfl; exact hFy hFx
    have hy' := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
    have hleft : ((U.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx,hsize]
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < ((U.erase x).erase y).card by omega)
    obtain ⟨hzy,hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzx,hz''⟩ := Finset.mem_erase.mp hz'
    obtain ⟨hzT,hzL⟩ := Finset.mem_filter.mp hz''
    obtain ⟨H,hH,hHz⟩ := hcover z hzT
    exact ⟨F,hF,G,hG,H,hH,hFG,x,hxT,y,hyT,z,hzT,hxy,hzx,hzy,hFx,hGy,hHz,
      line_through hL hxL hyL hxy,hzL⟩

/-- For degrees at most three the unconditional bound is absorbed by the same
quadratic error used for the higher irreducible degrees. -/
lemma single_component_estimate (h₁ : H1) (d : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F : MvPolynomial (Fin 2) ℝ,
        Irreducible F → F.totalDegree ≤ d → (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ η * (n : ℝ)^2 := by
  obtain ⟨N,hN⟩ := h₁ d η hη
  obtain ⟨K,hK⟩ := exists_nat_gt (3/η)
  refine ⟨max N (max 1 K), ?_⟩
  intro n hn S hSn F hF hd hzero
  by_cases hlow : F.totalDegree ≤ 3
  · have hnK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hconst : (3 : ℝ) ≤ η * K := by linarith [(div_lt_iff₀ hη).mp hK]
    calc
      _ ≤ (3 : ℝ) := by exact_mod_cast
        four_lines_le_three_of_deg_le_three hF.ne_zero hlow hzero
      _ ≤ η * K := hconst
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hnK.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sub_nonneg.mpr hn₁)]))
        hη.le
  · let A := (four_lines_finite S).toFinset
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
    apply hN n ((le_max_left ..).trans hn) S hSn F hF (by omega) hd hzero A
    intro L hL
    have hm := (four_lines_finite S).mem_toFinset.mp hL
    have hc := four_points hm
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp
      (show 2 < (S.filter (fun p => p ∈ L)).card by omega)
    obtain ⟨hxS, hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyL⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzS, hzL⟩ := Finset.mem_filter.mp hz
    exact ⟨x, hxS, y, hyS, z, hzS, hxy, hxz.symm, hyz.symm, line_through hm hxL hyL hxy, hzL⟩

/-- A cover by at most d irreducible components needs at most d one-component
families and d cubed ordered families of mixed triple lines. -/
lemma component_estimate (h₁ : H1) (h₂ : H2) (d : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ T : Finset ℝ², T.card ≤ n →
      NonCollinearFor 5 (T : Set ℝ²) → ∀ D : Finset (MvPolynomial (Fin 2) ℝ), D.card ≤ d →
      (∀ G ∈ D, Irreducible G ∧ G.totalDegree ≤ d) →
      (∀ p ∈ T, ∃ G ∈ D, eval (fun i => p i) G = 0) →
      ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤
        ((d + d^3 : ℕ) : ℝ) * (η * (n : ℝ)^2) := by
  classical
  obtain ⟨N₁,hsingle⟩ := single_component_estimate h₁ d η hη
  obtain ⟨N₂,hmixed⟩ := h₂ d η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn T hT hcap D hnum hD hcover
  let A := (four_lines_finite T).toFinset
  let M (G : MvPolynomial (Fin 2) ℝ) :=
    (four_lines_finite (T.filter (fun p => eval (fun i => p i) G = 0))).toFinset
  let W := D ×ˢ D ×ˢ D
  let B (c : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) :=
    A.filter (fun L => ¬ Associated c.1 c.2.1 ∧ ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ eval (fun i => x i) c.1 = 0 ∧ eval (fun i => y i) c.2.1 = 0 ∧
      eval (fun i => z i) c.2.2 = 0 ∧ line[ℝ,x,y] = L ∧ z ∈ L)
  have hsub : A ⊆ D.biUnion M ∪ W.biUnion B := by
    intro L hL
    rcases classify_line hcover ((four_lines_finite T).mem_toFinset.mp hL) with h | h
    · obtain ⟨G,hG,hL'⟩ := h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G,hG,
        (four_lines_finite _).mem_toFinset.mpr hL'⟩)
    · obtain ⟨F,hF,G,hG,H,hH,hobs⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(F,G,H),
        Finset.mem_product.mpr ⟨hF, Finset.mem_product.mpr ⟨hG,hH⟩⟩,
        Finset.mem_filter.mpr ⟨hL,hobs⟩⟩)
  let b := η * (n : ℝ)^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hm (G) (hG : G ∈ D) : ((M G).card : ℝ) ≤ b := by
    rw [show (M G).card = (linesWithPointsFor 4
      (↑(T.filter (fun p => eval (fun i => p i) G = 0)) : Set ℝ²)).ncard from
      (Set.ncard_eq_toFinset_card _ (four_lines_finite _)).symm]
    exact hsingle n ((le_max_left ..).trans hn) _ ((Finset.card_filter_le ..).trans hT)
      G (hD G hG).1 (hD G hG).2 (fun _ hp => (Finset.mem_filter.mp hp).2)
  have ht (c) (hc : c ∈ W) : ((B c).card : ℝ) ≤ b := by
    obtain ⟨hF,hGH⟩ := Finset.mem_product.mp hc
    obtain ⟨hG,hH⟩ := Finset.mem_product.mp hGH
    by_cases he : Associated c.1 c.2.1
    · have hnil : B c = ∅ := Finset.filter_eq_empty_iff.mpr (fun _ _ h => h.1 he)
      simpa [hnil] using hb
    exact hmixed n ((le_max_right ..).trans hn) T hT hcap c.1 c.2.1 c.2.2
      (hD _ hF).1 (hD _ hG).1 (hD _ hH).1 he
      (hD _ hF).2 (hD _ hG).2 (hD _ hH).2 (B c)
      (fun _ h => (Finset.mem_filter.mp h).2.2)
  have hcount : A.card ≤ (∑ G ∈ D, (M G).card) + ∑ c ∈ W, (B c).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have hc : D.card + W.card ≤ d + d^3 := by
    have hw : W.card = D.card^3 := by simp [W]; ring
    rw [hw]
    exact Nat.add_le_add hnum (Nat.pow_le_pow_left hnum 3)
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
  calc
    (A.card : ℝ) ≤ (∑ G ∈ D, ((M G).card : ℝ)) + ∑ c ∈ W, ((B c).card : ℝ) := by exact_mod_cast hcount
    _ ≤ (∑ _ ∈ D, b) + ∑ _ ∈ W, b := add_le_add (Finset.sum_le_sum hm) (Finset.sum_le_sum ht)
    _ = ((D.card + W.card : ℕ) : ℝ) * b := by simp [add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2.H2 := by
  intro hsingle hmixed d c hc
  let k := d + d^3
  let ε := c / ((k : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := component_estimate hsingle hmixed d ε hε
  refine ⟨max N 1, ?_⟩
  intro S hn hcap F hF _ hd hzero
  obtain ⟨D, hnum, hD, hcover⟩ := component_cover hF
  have hb := hN S.card ((le_max_left ..).trans hn) S le_rfl hcap D (hnum.trans hd)
    (fun G hG => ⟨(hD G hG).1, (hD G hG).2.trans hd⟩) (fun p hp => hcover p (hzero p hp))
  have hscale : (k : ℝ) * ε < c := by
    have hden : (k : ℝ) + 1 ≠ 0 := by positivity
    have heq : ε * ((k : ℝ) + 1) = c := div_mul_cancel₀ _ hden
    linarith
  have hpos : 0 < S.card := by omega
  change _ ≤ (k : ℝ) * (ε * (S.card : ℝ)^2) at hb
  rw [← mul_assoc] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_right hscale (by positivity))

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1
