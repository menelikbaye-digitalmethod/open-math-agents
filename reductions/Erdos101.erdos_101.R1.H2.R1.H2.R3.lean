import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1

/-!
# Bezout separation and concurrent-quadruple energy for mixed nonlinear curves

Reduction of `Erdos101.erdos_101.R1.H2.R1.H2` (mixed-component triple-line bound for three
nonlinear irreducible plane curves `F, G, H` with `¬ Associated F G`) into:
1. `H1`: Bezout's finite intersection bound for two non-associate irreducible plane curves `F, G`
   of degree at most `d`.
2. `H2`: Disjoint-curve concurrent-quadruple energy bound on `Z(F) \ Z(G)`, `Z(G) \ Z(F)`, and
   `Z(H)` in the Raz-Sharir-de Zeeuw quadruple-incidence framework.

Given a dense family `A` of mixed `(F, G, H)` triple lines on `S`:
- By `H1`, the intersection `I = S ∩ Z(F) ∩ Z(G)` has size at most `C(d)`.
- Since distinct triple lines through a point `p ∈ S` cover disjoint subsets of `S \ {p}` of size
  at least two, at most `C(d) * n` lines of `A` pass through `I`.
- On every remaining line `L ∈ A_good`, the chosen witnesses `x ∈ Z(F)` and `y ∈ Z(G)` lie in the
  disjoint sets `U = S ∩ Z(F) \ Z(G)` and `V = S ∩ Z(G) \ Z(F)`, with `z ∈ W = S ∩ Z(H)`.
- Grouping `A_good` by its chosen point `z ∈ W` and applying Cauchy-Schwarz yields at least
  `(ε^2 / 8) * n^3` distinct ordered pairs of concurrent lines `(L₁, L₂)` whose witness quadruples
  `((x₁, x₂), (y₁, y₂)) ∈ (U × U) × (V × V)` injectively determine `(L₁, L₂, z)`, contradicting
  `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Bezout intersection bound: two non-associate irreducible plane curves of degree at most `d`
share at most `C(d)` points of any finite set `S`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ S : Finset ℝ²,
    ∀ F G : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → ¬ Associated F G →
      F.totalDegree ≤ d → G.totalDegree ≤ d →
      (S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G = 0)).card ≤ C

/-- Disjoint-curve concurrent-quadruple energy bound: for three nonlinear irreducible plane curves
`F, G, H` of degree at most `d` with `¬ Associated F G` and point sets `U ⊆ Z(F)`, `V ⊆ Z(G)`
disjoint and `W ⊆ Z(H)` of size at most `n` with no five collinear, the number of quadruples
`((x₁, x₂), (y₁, y₂)) ∈ (U × U) × (V × V)` with `x₁ ≠ x₂`, `y₁ ≠ y₂`, and distinct lines
`line[ℝ, x₁, y₁] ≠ line[ℝ, x₂, y₂]` concurrent at a point `z ∈ W` is `o(n^3)`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
        Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
        (∀ x ∈ U, eval (fun i => x i) F = 0) →
        (∀ y ∈ V, eval (fun i => y i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        ((((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
          ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
            z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) ≤ η * (n : ℝ) ^ 3

/-- Any two distinct points on a line `line[ℝ, a, b]` span that same line. -/
lemma line_eq_of_mem_of_mem {L : AffineSubspace ℝ ℝ²} {a b u v : ℝ²}
    (hL : line[ℝ, a, b] = L) (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) :
    line[ℝ, u, v] = L := by
  subst hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv hne

/-- Distinct triple lines in `S` through a fixed point `p ∈ S` cover disjoint subsets of `S \ {p}`
of size at least two, so at most `S.card` lines of `A` pass through `p`. -/
lemma pencil_card_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      line[ℝ, x, y] = L ∧ z ∈ L)
    {p : ℝ²} (hp : p ∈ S) :
    (A.filter (fun L => p ∈ L)).card ≤ S.card := by
  let P := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    obtain ⟨x₁, _, y₁, _, _, _, _, _, _, hLxy, _⟩ := hA L hLA
    obtain ⟨x₂, _, y₂, _, _, _, _, _, _, hMxy, _⟩ := hA M hMA
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    have h1 := line_eq_of_mem_of_mem hLxy hpL (Finset.mem_filter.mp hqL').2 hqp.symm
    have h2 := line_eq_of_mem_of_mem hMxy hpM (Finset.mem_filter.mp hqM').2 hqp.symm
    exact hne (h1.symm.trans h2)
  have hge2 : ∀ L ∈ P, 2 ≤ (others L).card := by
    intro L hL
    obtain ⟨hLA, _⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, hxS, y, hyS, z, hzS, hxy, hzx, hzy, hLxy, hzL⟩ := hA L hLA
    have hxL : x ∈ L := hLxy ▸ left_mem_affineSpan_pair ℝ x y
    have hyL : y ∈ L := hLxy ▸ right_mem_affineSpan_pair ℝ x y
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun q => q ∈ L) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxS, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hyS, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hzS, hzL⟩
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy.symm]
      · simp [hxy, hzx.symm]
    have hcard3 : 3 ≤ (S.filter (fun q => q ∈ L)).card := h3 ▸ Finset.card_le_card hsub
    have hmem : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hL).2⟩
    have her := Finset.card_erase_of_mem hmem
    dsimp [others]
    omega
  have hsub : P.biUnion others ⊆ S := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hqL).2).1
  have hsum : 2 * P.card ≤ S.card := calc
    2 * P.card = ∑ _L ∈ P, 2 := by simp [mul_comm]
    _ ≤ ∑ L ∈ P, (others L).card := Finset.sum_le_sum hge2
    _ = (P.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub
  change P.card ≤ S.card
  omega

/-- Every finite subset `I ⊆ S` is incident to at most `I.card * S.card` lines of `A`. -/
lemma incident_lines_card_le {S I : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hIS : I ⊆ S)
    (hA : ∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      line[ℝ, x, y] = L ∧ z ∈ L) :
    (A.filter (fun L => ∃ p ∈ I, p ∈ L)).card ≤ I.card * S.card := by
  have hsub : A.filter (fun L => ∃ p ∈ I, p ∈ L) ⊆
      I.biUnion (fun p => A.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨hLA, p, hpI, hpL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨p, hpI, Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
  calc
    (A.filter (fun L => ∃ p ∈ I, p ∈ L)).card
        ≤ (I.biUnion (fun p => A.filter (fun L => p ∈ L))).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ I, (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ I, S.card := Finset.sum_le_sum fun p hp => pencil_card_le hA (hIS hp)
    _ = I.card * S.card := by simp

lemma nat_sq_eq_mul_pred_add (m : ℕ) : m ^ 2 = m * (m - 1) + m := by
  cases m with
  | zero => simp
  | succ k => simp [Nat.pow_two]; ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨C, hC⟩ := h1 d
  let η : ℝ := ε ^ 2 / 16
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₂, hN₂⟩ := h2 d η hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 * (C : ℝ) + 4) / ε)
  refine ⟨max (max N₁ N₂) 1, ?_⟩
  intro n hn S hSn hcap F G H hF hG hH hFG h2F h2G h2H hdF hdG hdH A hA
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hnN1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hnN2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_contra! hgt
  let I := S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G = 0)
  have hIC : I.card ≤ C := hC S F G hF hG hFG hdF hdG
  let Abad := A.filter (fun L => ∃ p ∈ I, p ∈ L)
  let Agood := A.filter (fun L => ∀ p ∈ I, p ∉ L)
  have hA_triple : ∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      line[ℝ, x, y] = L ∧ z ∈ L := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, _, _, _, hLxy, hzL⟩ := hA L hL
    exact ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩
  have hbad_le : Abad.card ≤ C * n := by
    calc
      Abad.card ≤ I.card * S.card := incident_lines_card_le (Finset.filter_subset ..) hA_triple
      _ ≤ C * n := Nat.mul_le_mul hIC hSn
  have hcover : A ⊆ Abad ∪ Agood := by
    intro L hL
    by_cases h : ∃ p ∈ I, p ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h⟩)
    · push Not at h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h⟩)
  have hA_split : A.card ≤ Abad.card + Agood.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le ..)
  have hN1_bound : 4 * (C : ℝ) + 4 < ε * (n : ℝ) := by
    have h1' : 4 * (C : ℝ) + 4 < ε * (N₁ : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN₁
      linarith
    have h2' : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN1
    nlinarith [mul_le_mul_of_nonneg_left h2' hε.le]
  have hCn_bound : (C : ℝ) * (n : ℝ) ≤ (ε / 4) * (n : ℝ) ^ 2 := by
    nlinarith [hN1_bound, hn_pos]
  have hn_sq_bound : (n : ℝ) ≤ (ε / 4) * (n : ℝ) ^ 2 := by
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    nlinarith [hN1_bound, hn_pos, hC0]
  have hbad_real : (Abad.card : ℝ) ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hbad_le
  have hsplit_real : (A.card : ℝ) ≤ (Abad.card : ℝ) + (Agood.card : ℝ) := by exact_mod_cast hA_split
  have hgood_gt : (ε / 2) * (n : ℝ) ^ 2 < (Agood.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by positivity
    linarith only [hgt, hsplit_real, hbad_real, hCn_bound, hnn]
  let U := S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G ≠ 0)
  let V := S.filter (fun p => eval (fun i => p i) G = 0 ∧ eval (fun i => p i) F ≠ 0)
  let W := S.filter (fun p => eval (fun i => p i) H = 0)
  have hUV_disj : Disjoint U V := by
    refine Finset.disjoint_left.mpr fun p hpU hpV => ?_
    exact (Finset.mem_filter.mp hpU).2.2 (Finset.mem_filter.mp hpV).2.1
  have hUn : U.card ≤ n := (Finset.card_filter_le ..).trans hSn
  have hVn : V.card ≤ n := (Finset.card_filter_le ..).trans hSn
  have hWn : W.card ≤ n := (Finset.card_filter_le ..).trans hSn
  have hUVW_sub : U ∪ V ∪ W ⊆ S := by
    intro p hp
    simp only [Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hUVW_nc : NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr hUVW_sub) hcap
  have hwit_ex : ∀ L ∈ Agood, ∃ t : ℝ² × ℝ² × ℝ²,
      t.1 ∈ U ∧ t.2.1 ∈ V ∧ t.2.2 ∈ W ∧
      t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧
      line[ℝ, t.1, t.2.1] = L ∧ t.2.2 ∈ L := by
    intro L hL
    obtain ⟨hLA, hnoI⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, hxS, y, hyS, z, hzS, hxy, hzx, hzy, hFx, hGy, hHz, hLxy, hzL⟩ := hA L hLA
    have hxL : x ∈ L := hLxy ▸ left_mem_affineSpan_pair ℝ x y
    have hyL : y ∈ L := hLxy ▸ right_mem_affineSpan_pair ℝ x y
    have hGx : eval (fun i => x i) G ≠ 0 := by
      intro h0
      exact hnoI x (Finset.mem_filter.mpr ⟨hxS, hFx, h0⟩) hxL
    have hFy : eval (fun i => y i) F ≠ 0 := by
      intro h0
      exact hnoI y (Finset.mem_filter.mpr ⟨hyS, h0, hGy⟩) hyL
    exact ⟨(x, y, z),
      Finset.mem_filter.mpr ⟨hxS, hFx, hGx⟩,
      Finset.mem_filter.mpr ⟨hyS, hGy, hFy⟩,
      Finset.mem_filter.mpr ⟨hzS, hHz⟩,
      hxy, hzx, hzy, hLxy, hzL⟩
  let wit (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² × ℝ² :=
    if hL : L ∈ Agood then Classical.choose (hwit_ex L hL) else (0, 0, 0)
  have hwit (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Agood) :
      (wit L).1 ∈ U ∧ (wit L).2.1 ∈ V ∧ (wit L).2.2 ∈ W ∧
      (wit L).1 ≠ (wit L).2.1 ∧ (wit L).2.2 ≠ (wit L).1 ∧ (wit L).2.2 ≠ (wit L).2.1 ∧
      line[ℝ, (wit L).1, (wit L).2.1] = L ∧ (wit L).2.2 ∈ L := by
    simpa only [wit, dif_pos hL] using Classical.choose_spec (hwit_ex L hL)
  let xL := fun L => (wit L).1
  let yL := fun L => (wit L).2.1
  let zL := fun L => (wit L).2.2
  let fib := fun z : ℝ² => Agood.filter (fun L => zL L = z)
  have hmaps : Set.MapsTo zL (Agood : Set (AffineSubspace ℝ ℝ²)) (W : Set ℝ²) :=
    fun L hL => (hwit L hL).2.2.1
  have hsum_fib : ∑ z ∈ W, (fib z).card = Agood.card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  let enc := fun p : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² =>
    ((xL p.1, xL p.2), (yL p.1, yL p.2))
  let Qgen := W.biUnion (fun z => (fib z).offDiag.image enc)
  have hQdisj : (W : Set ℝ²).PairwiseDisjoint (fun z => (fib z).offDiag.image enc) := by
    intro z₁ _ z₂ _ hne
    apply Finset.disjoint_left.mpr
    intro q hq1 hq2
    obtain ⟨⟨L₁, L₂⟩, hL12, hqL⟩ := Finset.mem_image.mp hq1
    obtain ⟨⟨M₁, M₂⟩, hM12, hqM⟩ := Finset.mem_image.mp hq2
    have hL1 := Finset.mem_filter.mp (Finset.mem_offDiag.mp hL12).1
    have hM1 := Finset.mem_filter.mp (Finset.mem_offDiag.mp hM12).1
    have heq : enc (L₁, L₂) = enc (M₁, M₂) := hqL.trans hqM.symm
    have hx1 : xL L₁ = xL M₁ := congrArg (fun r => r.1.1) heq
    have hy1 : yL L₁ = yL M₁ := congrArg (fun r => r.2.1) heq
    have hL1M1 : L₁ = M₁ := by
      have h1 := (hwit L₁ hL1.1).2.2.2.2.2.2.1
      have h2 := (hwit M₁ hM1.1).2.2.2.2.2.2.1
      dsimp only [xL, yL] at hx1 hy1
      rw [← h1, ← h2, hx1, hy1]
    exact hne (hL1.2.symm.trans ((congrArg zL hL1M1).trans hM1.2))
  have hQinj : ∀ z ∈ W, Set.InjOn enc ((fib z).offDiag : Set _) := by
    intro z _ ⟨L₁, L₂⟩ hL ⟨M₁, M₂⟩ hM heq
    have hL1 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hL).1).1
    have hL2 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hL).2.1).1
    have hM1 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hM).1).1
    have hM2 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hM).2.1).1
    have hx1 : xL L₁ = xL M₁ := congrArg (fun r => r.1.1) heq
    have hx2 : xL L₂ = xL M₂ := congrArg (fun r => r.1.2) heq
    have hy1 : yL L₁ = yL M₁ := congrArg (fun r => r.2.1) heq
    have hy2 : yL L₂ = yL M₂ := congrArg (fun r => r.2.2) heq
    have h1 : L₁ = M₁ := by
      have e1 := (hwit L₁ hL1).2.2.2.2.2.2.1
      have e2 := (hwit M₁ hM1).2.2.2.2.2.2.1
      dsimp only [xL, yL] at hx1 hy1
      rw [← e1, ← e2, hx1, hy1]
    have h2 : L₂ = M₂ := by
      have e1 := (hwit L₂ hL2).2.2.2.2.2.2.1
      have e2 := (hwit M₂ hM2).2.2.2.2.2.2.1
      dsimp only [xL, yL] at hx2 hy2
      rw [← e1, ← e2, hx2, hy2]
    exact Prod.ext h1 h2
  have hQcard : Qgen.card = ∑ z ∈ W, (fib z).card * ((fib z).card - 1) := by
    rw [Finset.card_biUnion hQdisj]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.card_image_of_injOn (hQinj z hz), Finset.offDiag_card]
    have hsq := nat_sq_eq_mul_pred_add (fib z).card
    rw [Nat.pow_two] at hsq
    omega
  let Qtarget := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  have hQsub : Qgen ⊆ Qtarget := by
    intro q hq
    obtain ⟨z, hzW, hqz⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨⟨L₁, L₂⟩, hL12, rfl⟩ := Finset.mem_image.mp hqz
    obtain ⟨hL1f, hL2f, hLne⟩ := Finset.mem_offDiag.mp hL12
    obtain ⟨hL1, hz1⟩ := Finset.mem_filter.mp hL1f
    obtain ⟨hL2, hz2⟩ := Finset.mem_filter.mp hL2f
    have hw1 := hwit L₁ hL1
    have hw2 := hwit L₂ hL2
    have hL1eq : line[ℝ, xL L₁, yL L₁] = L₁ := hw1.2.2.2.2.2.2.1
    have hL2eq : line[ℝ, xL L₂, yL L₂] = L₂ := hw2.2.2.2.2.2.2.1
    have hzL1 : z ∈ L₁ := hz1 ▸ hw1.2.2.2.2.2.2.2
    have hzL2 : z ∈ L₂ := hz2 ▸ hw2.2.2.2.2.2.2.2
    have hzx1 : z ≠ xL L₁ := hz1 ▸ hw1.2.2.2.2.1
    have hzy1 : z ≠ yL L₁ := hz1 ▸ hw1.2.2.2.2.2.1
    have hzx2 : z ≠ xL L₂ := hz2 ▸ hw2.2.2.2.2.1
    have hzy2 : z ≠ yL L₂ := hz2 ▸ hw2.2.2.2.2.2.1
    have hxne : xL L₁ ≠ xL L₂ := by
      intro hx
      have hx1L1 : xL L₁ ∈ L₁ :=
        Eq.mp (congrArg (xL L₁ ∈ ·) hL1eq) (left_mem_affineSpan_pair ℝ (xL L₁) (yL L₁))
      have hx1L2 : xL L₁ ∈ L₂ := by
        rw [hx]
        exact Eq.mp (congrArg (xL L₂ ∈ ·) hL2eq) (left_mem_affineSpan_pair ℝ (xL L₂) (yL L₂))
      have e1 := line_eq_of_mem_of_mem hL1eq hzL1 hx1L1 hzx1
      have e2 := line_eq_of_mem_of_mem hL2eq hzL2 hx1L2 hzx1
      exact hLne (e1.symm.trans e2)
    have hyne : yL L₁ ≠ yL L₂ := by
      intro hy
      have hy1L1 : yL L₁ ∈ L₁ :=
        Eq.mp (congrArg (yL L₁ ∈ ·) hL1eq) (right_mem_affineSpan_pair ℝ (xL L₁) (yL L₁))
      have hy1L2 : yL L₁ ∈ L₂ := by
        rw [hy]
        exact Eq.mp (congrArg (yL L₂ ∈ ·) hL2eq) (right_mem_affineSpan_pair ℝ (xL L₂) (yL L₂))
      have e1 := line_eq_of_mem_of_mem hL1eq hzL1 hy1L1 hzy1
      have e2 := line_eq_of_mem_of_mem hL2eq hzL2 hy1L2 hzy1
      exact hLne (e1.symm.trans e2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hw1.1, hw2.1⟩, Finset.mem_product.mpr ⟨hw1.2.1, hw2.2.1⟩⟩,
      hxne, hyne, ?_, z, hzW, hzx1, hzy1, hzx2, hzy2, ?_, ?_⟩
    · rw [hL1eq, hL2eq]; exact hLne
    · rw [hL1eq]; exact hzL1
    · rw [hL2eq]; exact hzL2
  have hsum_sq : ∑ z ∈ W, (fib z).card ^ 2 = Qgen.card + Agood.card := by
    rw [hQcard, ← hsum_fib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => nat_sq_eq_mul_pred_add (fib z).card
  have hcs : ((∑ z ∈ W, ((fib z).card : ℝ)) ^ 2) ≤
      (W.card : ℝ) * ∑ z ∈ W, ((fib z).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_real : ∑ z ∈ W, ((fib z).card : ℝ) = (Agood.card : ℝ) := by exact_mod_cast hsum_fib
  have hsum_sq_real : ∑ z ∈ W, ((fib z).card : ℝ) ^ 2 = (Qgen.card : ℝ) + (Agood.card : ℝ) := by
    exact_mod_cast hsum_sq
  rw [hsum_real, hsum_sq_real] at hcs
  have hW_real : (W.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hWn
  have hcs_n : (Agood.card : ℝ) ^ 2 ≤ (n : ℝ) * ((Qgen.card : ℝ) + (Agood.card : ℝ)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hW_real (by positivity))
  have hQupper : (Qtarget.card : ℝ) ≤ η * (n : ℝ) ^ 3 :=
    hN₂ n hnN2 F G H hF hG hH hFG h2F h2G h2H hdF hdG hdH U V W hUn hVn hWn hUV_disj hUVW_nc
      (fun x hx => (Finset.mem_filter.mp hx).2.1)
      (fun y hy => (Finset.mem_filter.mp hy).2.1)
      (fun z hz => (Finset.mem_filter.mp hz).2)
  have hQgen_le : (Qgen.card : ℝ) ≤ (Qtarget.card : ℝ) := by exact_mod_cast Finset.card_le_card hQsub
  have hQ_ub : (Qgen.card : ℝ) ≤ (ε ^ 2 / 16) * (n : ℝ) ^ 3 := hQgen_le.trans hQupper
  have hdiff : (ε / 4) * (n : ℝ) ^ 2 < (Agood.card : ℝ) - (n : ℝ) := by
    linarith only [hgood_gt, hn_sq_bound]
  have hprod_lb : ((ε / 2) * (n : ℝ) ^ 2) * ((ε / 4) * (n : ℝ) ^ 2) <
      (Agood.card : ℝ) * ((Agood.card : ℝ) - (n : ℝ)) := by
    have h1' : (0 : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by positivity
    have h2' : (0 : ℝ) < (ε / 4) * (n : ℝ) ^ 2 := by positivity
    exact mul_lt_mul'' hgood_gt hdiff h1'.le h2'.le
  have hprod_ub : (Agood.card : ℝ) * ((Agood.card : ℝ) - (n : ℝ)) ≤ (n : ℝ) * (Qgen.card : ℝ) := by
    nlinarith only [hcs_n]
  have hfinal_ub : (n : ℝ) * (Qgen.card : ℝ) ≤ (ε ^ 2 / 16) * (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hQ_ub hn_pos.le
    linarith only [this]
  have hcontra : (ε ^ 2 / 8) * (n : ℝ) ^ 4 < (ε ^ 2 / 16) * (n : ℝ) ^ 4 := by
    have hlhs : ((ε / 2) * (n : ℝ) ^ 2) * ((ε / 4) * (n : ℝ) ^ 2) = (ε ^ 2 / 8) * (n : ℝ) ^ 4 := by
      ring
    linarith only [hlhs, hprod_lb, hprod_ub, hfinal_ub]
  have hpos4 : (0 : ℝ) < ε ^ 2 * (n : ℝ) ^ 4 := by positivity
  linarith only [hcontra, hpos4]

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3
