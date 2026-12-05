import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1

/-!
# Tight Anchor Pinch, 16-Witness Cleaning, Global Secant Matching, and Anchor-Budget Split
for `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2.R1.H1`

1. **Tight one-round anchor pinch & unconditional elimination of `C = 0, 1`**:
   Every anchor secant `line[ℝ, a, b]` (`a ≠ b ∈ B`) contains at most `2` points of `T \ B` by
   `NonCollinearFor 5 T`. Double-counting incidences of `T \ B` against the anchor-secant family
   proves `2 * (T \ B).card ≤ B.card * (B.card - 1)`, refuting `C ≤ 1` for `5 ≤ T.card` (`2 ≤ C`)
   and enforcing `4 ≤ B.card` for `7 ≤ T.card`.
2. **Axis-parallel & shared-witness-anchor line excision (`O(|T|^{3/2})`)**:
   Equips each `p ∈ T \ B` with `4` pairwise distinct witness anchors `w p : Fin 4 → ℝ²` in `B`
   and excises vertical, horizontal, and shared-witness-anchor lines (`≤ T.card + 8 * B.card * T.card`),
   retaining `T.card ^ 2 ≤ 8 * s * L₁.card` strictly oblique `16`-distinct-witness-anchor lines.
3. **Global secant-owner matching & minimum-degree core re-peeling**:
   Owner product averaging (`1 / 256`) followed by potential peeling (`1 / 2`) extracts a sparse
   core `Z ⊆ U ⊆ T \ B` (`2 * Z.card ≤ T.card`, `4 * Z.card ≤ B.card * (B.card - 1)`) and `L' ⊆ L₁`
   at scale `4096 * s` where distinct points of `Z` own globally disjoint pairs of `B`-secants.
4. **Anchor-budget regime split**:
   Splits `2 ≤ C` into the tight-anchor saturation regime `B.card ^ 2 ≤ 4 * T.card` (`H1`) versus
   the excess-anchor regime `4 * T.card < B.card ^ 2 ≤ C * T.card` with `5 ≤ C` (`H2`).
-/

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2.R1.H1.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2.R1.H1
-- Credit: @LiJiaHua1024

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1_H1_R1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma k_points {k : ℕ} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = k := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {k : ℕ} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma line_mem_four_of_subset {V S : Finset ℝ²} (hVS : V ⊆ S)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ V) :
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  have hcardS : (S.filter (fun p => p ∈ L)).card = 4 := k_points hL
  have hflt : V.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpV, hpL⟩ => ⟨hVS hpV, hpL⟩,
      fun ⟨hpS, hpL⟩ => ⟨hsub (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpL⟩⟩
  have hgt : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.«one_lt_card».«mp» hgt
  have hpL : p ∈ L := (Finset.mem_filter.«mp» hp).2
  have hqL : q ∈ L := (Finset.mem_filter.«mp» hq).2
  refine ⟨⟨p, hsub hp, q, hsub hq, hne, line_through hL hpL hqL hne⟩, ?_⟩
  have he : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext r
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset, hflt, hcardS]

private lemma line_cap_four {T : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  obtain ⟨W, hsub, hfive⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hnc (W : Set ℝ²) (Finset.coe_subset.mpr (hsub.trans (Finset.filter_subset _ _)))
    W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.«mp»
    (Finset.mem_filter.«mp» (hsub hp)).2
  exact ⟨u, hu.symm⟩

private lemma secant_nonanchor_le_two {T B : Finset ℝ²} (hBT : B ⊆ T)
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) {x y : ℝ²} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, x, y])).card ≤ 2 := by
  let K := (T \ B).filter (fun p => p ∈ line[ℝ, x, y])
  have hxK : x ∉ K := fun h => (Finset.mem_sdiff.«mp» (Finset.mem_filter.«mp» h).1).2 hx
  have hyK : y ∉ K := fun h => (Finset.mem_sdiff.«mp» (Finset.mem_filter.«mp» h).1).2 hy
  have hsub : insert x (insert y K) ⊆ T.filter (fun p => p ∈ line[ℝ, x, y]) := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with hpx | hpy | hpK
    · rw [hpx]; exact Finset.mem_filter.mpr ⟨hBT hx, left_mem_affineSpan_pair ℝ x y⟩
    · rw [hpy]; exact Finset.mem_filter.mpr ⟨hBT hy, right_mem_affineSpan_pair ℝ x y⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.«mp» (Finset.mem_filter.«mp» hpK).1).1,
        (Finset.mem_filter.«mp» hpK).2⟩
  have hcard : (insert x (insert y K)).card = K.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxK]), Finset.card_insert_of_notMem hyK]
  have hle := (Finset.card_le_card hsub).trans (line_cap_four hnc x y)
  change K.card ≤ 2
  omega

private lemma two_mul_secants_le_offDiag (B : Finset ℝ²) :
    2 * (B.«offDiag».image (fun ab => line[ℝ, ab.1, ab.2])).card ≤ B.card * (B.card - 1) := by
  let P := B.«offDiag»
  let E := P.image (fun ab => line[ℝ, ab.1, ab.2])
  have hfib : ∀ L ∈ E, 2 ≤ (P.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card := by
    intro L hL
    obtain ⟨⟨a, b⟩, habP, rfl⟩ := Finset.mem_image.«mp» hL
    obtain ⟨haB, hbB, hab_ne⟩ := Finset.mem_offDiag.«mp» habP
    have h1 : (a, b) ∈ P.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) :=
      Finset.mem_filter.mpr ⟨habP, rfl⟩
    have h2 : (b, a) ∈ P.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hbB, haB, hab_ne.symm⟩, ?_⟩
      rw [Set.pair_comm]
    have hne_pair : (a, b) ≠ (b, a) := fun h => hab_ne (congrArg Prod.«fst» h)
    have hsub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ⊆
        P.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) := by
      intro x hx
      rcases Finset.mem_insert.«mp» hx with rfl | hx'
      · exact h1
      · rw [Finset.mem_singleton.«mp» hx']; exact h2
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne_pair] at hle
  have hpart : P.card = ∑ L ∈ E, (P.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card := by
    simpa [eq_comm] using Finset.card_eq_sum_card_fiberwise
      (f := fun ab : ℝ² × ℝ² => line[ℝ, ab.1, ab.2]) (s := P) (t := E)
      (fun ab hab => Finset.mem_image_of_mem _ hab)
  have hP : P.card = B.card * (B.card - 1) := by
    dsimp only [P]
    rw [Finset.«offDiag_card», Nat.mul_sub_left_distrib, mul_one]
  calc 2 * E.card = ∑ _L ∈ E, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ E, (P.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card := Finset.sum_le_sum hfib
    _ = P.card := hpart.symm
    _ = B.card * (B.card - 1) := hP

private lemma anchor_pinch {T B : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    2 * (T \ B).card ≤ B.card * (B.card - 1) := by
  let E := B.«offDiag».image (fun ab => line[ℝ, ab.1, ab.2])
  have hE_ub : 2 * E.card ≤ B.card * (B.card - 1) := two_mul_secants_le_offDiag B
  have hdeg2 : ∀ p ∈ T \ B, 2 ≤ (E.filter (fun L => p ∈ L)).card := by
    intro p hp
    obtain ⟨hpT, hpnotB⟩ := Finset.mem_sdiff.«mp» hp
    rcases hgen p hpT with hpB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hLne, hp1, hp2⟩
    · exact absurd hpB hpnotB
    · have h1E : line[ℝ, a, b] ∈ E.filter (fun L => p ∈ L) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩, hp1⟩
      have h2E : line[ℝ, c, d] ∈ E.filter (fun L => p ∈ L) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c, d),
          Finset.mem_offDiag.mpr ⟨hc, hd, hcd⟩, rfl⟩, hp2⟩
      have hsub : ({line[ℝ, a, b], line[ℝ, c, d]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          E.filter (fun L => p ∈ L) := by
        intro L hL
        rcases Finset.mem_insert.«mp» hL with rfl | hL'
        · exact h1E
        · rw [Finset.mem_singleton.«mp» hL']; exact h2E
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hLne] at hle
  have hinc_lb : 2 * (T \ B).card ≤ ∑ p ∈ T \ B, (E.filter (fun L => p ∈ L)).card := by
    calc 2 * (T \ B).card = ∑ _p ∈ T \ B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ T \ B, (E.filter (fun L => p ∈ L)).card := Finset.sum_le_sum hdeg2
  have hswap : ∑ p ∈ T \ B, (E.filter (fun L => p ∈ L)).card =
      ∑ L ∈ E, ((T \ B).filter (fun p => p ∈ L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hinc_ub : ∑ L ∈ E, ((T \ B).filter (fun p => p ∈ L)).card ≤ 2 * E.card := by
    calc ∑ L ∈ E, ((T \ B).filter (fun p => p ∈ L)).card ≤ ∑ _L ∈ E, 2 := by
          refine Finset.sum_le_sum fun L hL => ?_
          obtain ⟨⟨a, b⟩, habP, rfl⟩ := Finset.mem_image.«mp» hL
          obtain ⟨haB, hbB, hab_ne⟩ := Finset.mem_offDiag.«mp» habP
          exact secant_nonanchor_le_two hBT hnc haB hbB hab_ne
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.«mp» hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.«sub_apply»]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h1.symm]
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 1 = p 1} := by
  have h0 : p 0 ≠ q 0 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.«mp» hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h1]
  · intro hz
    change z 1 = p 1 at hz
    let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.«sub_apply»]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h0.symm]
        ring
      · simp [h1, hz]
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma axis_line_eq (k : Fin 2) {p q : ℝ²} (hpq : p ≠ q) (hk : p k = q k) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z k = p k} := by
  fin_cases k
  · exact vertical_line_eq hpq hk
  · exact horizontal_line_eq hpq hk

private lemma axis_global_bound (k : Fin 2) (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²))
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    4 * (L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)).card ≤ U.card := by
  let V := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)
  have hfiber : ∀ l ∈ V, ∃ x : ℝ, (l : Set ℝ²) = {z : ℝ² | z k = x} := by
    intro l hl
    obtain ⟨hlL, a, _, b, _, hal, hbl, hab, hak⟩ := Finset.mem_filter.«mp» hl
    exact ⟨a k, (line_through (hL l hlL) hal hbl hab) ▸ axis_line_eq k hab hak⟩
  let pts (l : AffineSubspace ℝ ℝ²) := U.filter (fun p => p ∈ l)
  have hdisj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro l hl m hm hne
    apply Finset.disjoint_left.mpr
    intro z hzl hzm
    obtain ⟨x, hx⟩ := hfiber l hl
    obtain ⟨y, hy⟩ := hfiber m hm
    have hlz : z k = x := by
      have : z ∈ (l : Set ℝ²) := (Finset.mem_filter.«mp» hzl).2
      rwa [hx] at this
    have hmz : z k = y := by
      have : z ∈ (m : Set ℝ²) := (Finset.mem_filter.«mp» hzm).2
      rwa [hy] at this
    exact hne (SetLike.coe_injective (hx.trans ((hlz.symm.trans hmz) ▸ hy.symm)))
  calc 4 * V.card = ∑ _l ∈ V, 4 := by simp [Nat.mul_comm]
    _ = ∑ l ∈ V, (pts l).card := Finset.sum_congr rfl fun l hl =>
          (k_points (hL l (Finset.mem_filter.«mp» hl).1)).symm
    _ = (V.«biUnion» pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card fun z hz => by
          obtain ⟨l, _, hzl⟩ := Finset.mem_biUnion.«mp» hz
          exact (Finset.mem_filter.«mp» hzl).1

private lemma exists_four_witness_map {T B : Finset ℝ²}
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    ∃ w : ℝ² → Fin 4 → ℝ², ∀ p ∈ T \ B,
      Function.Injective (w p) ∧ (∀ i, w p i ∈ B) ∧
      line[ℝ, w p 0, w p 1] ≠ line[ℝ, w p 2, w p 3] ∧
      p ∈ line[ℝ, w p 0, w p 1] ∧ p ∈ line[ℝ, w p 2, w p 3] := by
  have hpoint : ∀ p : ℝ², ∃ f : Fin 4 → ℝ², p ∈ T \ B →
      Function.Injective f ∧ (∀ i, f i ∈ B) ∧
      line[ℝ, f 0, f 1] ≠ line[ℝ, f 2, f 3] ∧
      p ∈ line[ℝ, f 0, f 1] ∧ p ∈ line[ℝ, f 2, f 3] := by
    intro p
    by_cases hp : p ∈ T \ B
    · obtain ⟨hpT, hpnotB⟩ := Finset.mem_sdiff.«mp» hp
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hp1, hp2⟩ :=
        (hgen p hpT).resolve_left hpnotB
      have sep : ∀ x y : ℝ², x ∈ B → x ∈ line[ℝ, a, b] → y ∈ line[ℝ, c, d] → x ≠ y := by
        rintro x y hxB hx1 hy2 rfl
        have hxp : x ≠ p := fun h => hpnotB (h ▸ hxB)
        exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hx1 hp1 hxp).symm.trans
          (affineSpan_pair_eq_of_mem_of_mem_of_ne hy2 hp2 hxp))
      have hac := sep a c ha (left_mem_affineSpan_pair ℝ a b) (left_mem_affineSpan_pair ℝ c d)
      have had := sep a d ha (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ c d)
      have hbc := sep b c hb (right_mem_affineSpan_pair ℝ a b) (left_mem_affineSpan_pair ℝ c d)
      have hbd := sep b d hb (right_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ c d)
      let f : Fin 4 → ℝ² := fun i =>
        match i.val with
        | 0 => a
        | 1 => b
        | 2 => c
        | _ => d
      refine ⟨f, fun _ => ⟨?_, ?_, hne, hp1, hp2⟩⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first | rfl | exact absurd hij hab | exact absurd hij.symm hab |
          exact absurd hij hac | exact absurd hij.symm hac |
          exact absurd hij had | exact absurd hij.symm had |
          exact absurd hij hbc | exact absurd hij.symm hbc |
          exact absurd hij hbd | exact absurd hij.symm hbd |
          exact absurd hij hcd | exact absurd hij.symm hcd
      · intro i
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
        · exact hd
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose w hw using hpoint
  exact ⟨w, fun p hp => hw p hp⟩

private lemma shared_witness_lines_le {T B U : Finset ℝ²} (hUTB : U ⊆ T \ B)
    (hnc : NonCollinearFor 5 (T : Set ℝ²))
    {w : ℝ² → Fin 4 → ℝ²}
    (hw : ∀ p ∈ T \ B, Function.Injective (w p) ∧ (∀ i, w p i ∈ B) ∧
      line[ℝ, w p 0, w p 1] ≠ line[ℝ, w p 2, w p 3] ∧
      p ∈ line[ℝ, w p 0, w p 1] ∧ p ∈ line[ℝ, w p 2, w p 3])
    {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧
      ∃ i j, w p i = w q j)).card ≤ U.card * (16 * B.card) := by
  let joins (p : ℝ²) (i : Fin 4) (b : ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    (T.filter (fun q => q ∈ line[ℝ, w p i, b])).image (fun q => line[ℝ, p, q])
  let pencil (p : ℝ²) (i : Fin 4) : Finset (AffineSubspace ℝ ℝ²) :=
    B.«biUnion» (joins p i)
  let throughPt (p : ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    (Finset.«univ» : Finset (Fin 4)).«biUnion» (pencil p)
  let cands := U.«biUnion» throughPt
  have hincl : L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧
      ∃ i j, w p i = w q j) ⊆ cands := by
    intro l hl
    obtain ⟨hlL, p, hpU, q, hqU, hpL, hqL, hpq, i, j, hij⟩ := Finset.mem_filter.«mp» hl
    have hqTB : q ∈ T \ B := hUTB hqU
    have hqT : q ∈ T := (Finset.mem_sdiff.«mp» hqTB).1
    obtain ⟨_, hqB, _, hq01, hq23⟩ := hw q hqTB
    have hpartner : ∃ b ∈ B, q ∈ line[ℝ, w p i, b] := by
      rw [hij]
      fin_cases j
      · exact ⟨w q 1, hqB 1, hq01⟩
      · refine ⟨w q 0, hqB 0, ?_⟩; rw [Set.pair_comm]; exact hq01
      · exact ⟨w q 3, hqB 3, hq23⟩
      · refine ⟨w q 2, hqB 2, ?_⟩; rw [Set.pair_comm]; exact hq23
    obtain ⟨b, hbB, hqab⟩ := hpartner
    refine Finset.mem_biUnion.mpr ⟨p, hpU, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_image.mpr ⟨q,
        Finset.mem_filter.mpr ⟨hqT, hqab⟩, line_through (hL l hlL) hpL hqL hpq⟩⟩⟩⟩
  have hpencil : ∀ p i, (pencil p i).card ≤ B.card * 4 := fun p i =>
    calc (pencil p i).card ≤ ∑ b ∈ B, (joins p i b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, 4 := Finset.sum_le_sum fun b _ =>
            Finset.card_image_le.trans (line_cap_four hnc (w p i) b)
      _ = B.card * 4 := by simp
  have hpt : ∀ p, (throughPt p).card ≤ 16 * B.card := fun p =>
    calc (throughPt p).card ≤ ∑ i : Fin 4, (pencil p i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, B.card * 4 := Finset.sum_le_sum fun i _ => hpencil p i
      _ = 16 * B.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
  calc (L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧
          ∃ i j, w p i = w q j)).card
      ≤ cands.card := Finset.card_le_card hincl
    _ ≤ ∑ p ∈ U, (throughPt p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ U, 16 * B.card := Finset.sum_le_sum fun p _ => hpt p
    _ = U.card * (16 * B.card) := by simp

private lemma label_owners_pi_card_le {ι P : Type} [Fintype ι] [DecidableEq ι]
    (users t : ι → Finset P) (S : Finset ι)
    (h : ∀ i, (users i).card ≤ (if i ∈ S then 2 else 1) * (t i).card) :
    (Fintype.«piFinset» users).card ≤ 2 ^ S.card * (Fintype.«piFinset» t).card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  calc ∏ i, (users i).card ≤ ∏ i, ((if i ∈ S then 2 else 1) * (t i).card) :=
        Finset.«prod_le_prod'» (fun i _ => h i)
    _ = (∏ i, (if i ∈ S then 2 else 1)) * ∏ i, (t i).card := Finset.«prod_mul_distrib»
    _ = 2 ^ S.card * ∏ i, (t i).card := by
        congr 1
        rw [Finset.«prod_ite», Finset.«prod_const», Finset.«prod_const_one», mul_one]
        congr 1
        congr 1
        ext i
        simp

private lemma label_owners_thin {P D E : Type} [DecidableEq P] [DecidableEq D]
    (U : Finset P) (A : Finset E) (row : E → Finset P) (labels : P → Finset D)
    (hrow : ∀ e ∈ A, row e ⊆ U ∧ (row e).card = 4)
    (hlab : ∀ p ∈ U, (labels p).card = 2)
    (hcap : ∀ d, (U.filter (fun p => d ∈ labels p)).card ≤ 2)
    (hdisj : ∀ e ∈ A, ∀ p ∈ row e, ∀ q ∈ row e, p ≠ q → Disjoint (labels p) (labels q)) :
    ∃ V ⊆ U, (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (labels p) (labels q)) ∧
      ∃ F ⊆ A, (∀ e ∈ F, row e ⊆ V) ∧ A.card ≤ 256 * F.card := by
  let Lab : Finset D := U.«biUnion» labels
  let users : Lab → Finset P := fun d => U.filter (fun p => (d : D) ∈ labels p)
  let Ω : Finset (Lab → P) := Fintype.«piFinset» users
  let V : (Lab → P) → Finset P := fun ω =>
    U.filter (fun p => ∀ d : Lab, (d : D) ∈ labels p → ω d = p)
  have indep : ∀ ω, ∀ p ∈ V ω, ∀ q ∈ V ω, p ≠ q → Disjoint (labels p) (labels q) := by
    intro ω p hp q hq hne
    rw [Finset.disjoint_left]
    intro d hdp hdq
    have hpU := (Finset.mem_filter.«mp» hp).1
    have hdL : d ∈ Lab := Finset.mem_biUnion.mpr ⟨p, hpU, hdp⟩
    have h1 := (Finset.mem_filter.«mp» hp).2 ⟨d, hdL⟩ hdp
    have h2 := (Finset.mem_filter.«mp» hq).2 ⟨d, hdL⟩ hdq
    exact hne (h1.symm.trans h2)
  have key : ∀ e ∈ A, Ω.card ≤ 256 * (Ω.filter (fun ω => row e ⊆ V ω)).card := by
    intro e he
    obtain ⟨hsub, h4⟩ := hrow e he
    let L : Finset D := (row e).«biUnion» labels
    let t : Lab → Finset P := fun d =>
      if (d : D) ∈ L then (users d).filter (fun p => p ∈ row e) else users d
    have hL : L.card ≤ 8 := by
      calc L.card ≤ ∑ p ∈ row e, (labels p).card := Finset.card_biUnion_le
        _ = ∑ _p ∈ row e, 2 := Finset.sum_congr rfl (fun p hp => hlab p (hsub hp))
        _ = 8 := by rw [Finset.sum_const, h4, smul_eq_mul]
    let S : Finset Lab := Finset.«univ».filter (fun d : Lab => (d : D) ∈ L)
    have hS : S.card ≤ 8 := by
      refine le_trans ?_ hL
      refine Finset.card_le_card_of_injOn (fun d : Lab => (d : D)) ?_ ?_
      · intro d hd
        simpa [S] using hd
      · intro a _ b _ hab
        exact Subtype.ext hab
    have hpt : ∀ d, (users d).card ≤ (if d ∈ S then 2 else 1) * (t d).card := by
      intro d
      by_cases hd : (d : D) ∈ L
      · have hdS : d ∈ S := by simp [S, hd]
        rw [if_pos hdS]
        have ht : t d = (users d).filter (fun p => p ∈ row e) := by simp [t, hd]
        obtain ⟨p, hp, hdp⟩ := Finset.mem_biUnion.«mp» hd
        have hpos : 0 < (t d).card := by
          rw [ht]
          exact Finset.card_pos.mpr
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hp, hdp⟩, hp⟩⟩
        have hu : (users d).card ≤ 2 := hcap (d : D)
        omega
      · have hdS : d ∉ S := by simp [S, hd]
        rw [if_neg hdS]
        have ht : t d = users d := by simp [t, hd]
        rw [ht, one_mul]
    have hsubset : Fintype.«piFinset» t ⊆ Ω.filter (fun ω => row e ⊆ V ω) := by
      intro ω hω
      rw [Fintype.mem_piFinset] at hω
      have hωu : ∀ d, ω d ∈ users d := by
        intro d
        have := hω d
        by_cases hd : (d : D) ∈ L
        · simp only [t, hd, if_true] at this
          exact (Finset.mem_filter.«mp» this).1
        · simpa [t, hd] using this
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hωu, ?_⟩
      intro p hp
      refine Finset.mem_filter.mpr ⟨hsub hp, ?_⟩
      intro d hdp
      have hd : (d : D) ∈ L := Finset.mem_biUnion.mpr ⟨p, hp, hdp⟩
      have := hω d
      simp only [t, hd, if_true] at this
      obtain ⟨hq, hqr⟩ := Finset.mem_filter.«mp» this
      obtain ⟨_, hdq⟩ := Finset.mem_filter.«mp» hq
      by_contra hne
      exact Finset.disjoint_left.«mp» (hdisj e he (ω d) hqr p hp hne) hdq hdp
    calc Ω.card ≤ 2 ^ S.card * (Fintype.«piFinset» t).card := label_owners_pi_card_le users t S hpt
      _ ≤ 2 ^ 8 * (Fintype.«piFinset» t).card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hS)
      _ ≤ 256 * (Ω.filter (fun ω => row e ⊆ V ω)).card := by
          rw [show (2 : ℕ) ^ 8 = 256 by norm_num]
          exact Nat.mul_le_mul_left _ (Finset.card_le_card hsubset)
  have hsum : ∑ ω ∈ Ω, (A.filter (fun e => row e ⊆ V ω)).card =
      ∑ e ∈ A, (Ω.filter (fun ω => row e ⊆ V ω)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hΩ : Ω.Nonempty := by
    apply Fintype.«piFinset_nonempty».mpr
    intro d
    obtain ⟨p, hp, hd⟩ := Finset.mem_biUnion.«mp» d.2
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
  have hle : ∑ _ω ∈ Ω, A.card ≤ ∑ ω ∈ Ω, 256 * (A.filter (fun e => row e ⊆ V ω)).card := by
    rw [← Finset.mul_sum, hsum, Finset.mul_sum, Finset.sum_const, smul_eq_mul]
    calc Ω.card * A.card = ∑ _e ∈ A, Ω.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ A, 256 * (Ω.filter (fun ω => row e ⊆ V ω)).card := Finset.sum_le_sum key
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le hΩ hle
  exact ⟨V ω, Finset.filter_subset _ _, indep ω, A.filter (fun e => row e ⊆ V ω),
    Finset.filter_subset _ _, fun e he => (Finset.mem_filter.«mp» he).2, hω⟩

private lemma peel_core {P E : Type} [DecidableEq P] (V : Finset P) (F : Finset E)
    (row : E → Finset P) (n k : ℕ) (hVn : V.card ≤ n) (hF : n ^ 2 ≤ k * F.card)
    (hrow : ∀ e ∈ F, row e ⊆ V) :
    ∃ V' ⊆ V, ∃ F' ⊆ F, (∀ e ∈ F', row e ⊆ V') ∧ n ^ 2 ≤ 2 * k * F'.card ∧
      ∀ p ∈ V', n ≤ 2 * k * (F'.filter (fun e => p ∈ row e)).card := by
  set Fam := V.powerset.filter (fun X : Finset P =>
    n * X.card + n ^ 2 ≤ 2 * k * (F.filter (fun e => row e ⊆ X)).card) with hFam
  have hVF : V ∈ Fam := by
    rw [hFam]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset_self V, ?_⟩
    rw [Finset.filter_true_of_mem hrow]
    have h1 := Nat.mul_le_mul_left n hVn
    nlinarith
  obtain ⟨X, hXF, hXmin⟩ := Finset.exists_min_image Fam Finset.card ⟨V, hVF⟩
  rw [hFam] at hXF
  obtain ⟨hXV, hXpot⟩ := Finset.mem_filter.«mp» hXF
  have hXV' : X ⊆ V := Finset.mem_powerset.«mp» hXV
  refine ⟨X, hXV', F.filter (fun e => row e ⊆ X), Finset.filter_subset _ _,
    fun e he => (Finset.mem_filter.«mp» he).2, by omega, fun z hz => ?_⟩
  by_contra hlt
  have hlt' : 2 * k * ((F.filter (fun e => row e ⊆ X)).filter (fun e => z ∈ row e)).card < n :=
    not_le.«mp» hlt
  have hW' : F.filter (fun e => row e ⊆ X.erase z) =
      (F.filter (fun e => row e ⊆ X)).filter (fun e => ¬ z ∈ row e) := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨heF, hsub⟩ => ⟨⟨heF, hsub.trans (Finset.erase_subset z X)⟩,
        fun hz' => (Finset.«notMem_erase» z X) (hsub hz')⟩,
      fun ⟨⟨heF, heX⟩, hz'⟩ => ⟨heF, fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hz' (h ▸ hx), heX hx⟩⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := F.filter (fun e => row e ⊆ X)) (fun e => z ∈ row e)
  have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
  obtain ⟨x', hx'⟩ : ∃ x', X.card = x' + 1 := ⟨X.card - 1, by omega⟩
  have hmem : X.erase z ∈ Fam := by
    rw [hFam]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z X).trans hXV'), ?_⟩
    rw [hW', Finset.card_erase_of_mem hz, hx', Nat.add_sub_cancel]
    rw [hx', ← hsplit] at hXpot
    nlinarith
  have hle2 := hXmin (X.erase z) hmem
  rw [Finset.card_erase_of_mem hz] at hle2
  omega

private lemma twelve_card_le_offDiag {U : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    12 * L.card ≤ U.card * (U.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun l => (U.filter (fun p => p ∈ l)).«offDiag»
  have hdisj : (L : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro l1 hl1 l2 hl2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.«mp» hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.«mp» hpq2
    have h1 := line_through (hL4 l1 hl1) (Finset.mem_filter.«mp» hp1).2 (Finset.mem_filter.«mp» hq1).2 hpqne
    have h2 := line_through (hL4 l2 hl2) (Finset.mem_filter.«mp» hp2).2 (Finset.mem_filter.«mp» hq2).2 hpqne
    exact hne (h1.symm.trans h2)
  have h12 : ∀ l ∈ L, (pairs l).card = 12 := by
    intro l hl
    dsimp only [pairs]
    rw [Finset.«offDiag_card», k_points (hL4 l hl)]
  have hsub : L.«biUnion» pairs ⊆ U.«offDiag» := by
    intro pq hpq
    obtain ⟨l, _, hpql⟩ := Finset.mem_biUnion.«mp» hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.«mp» hpql
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.«mp» hp).1, (Finset.mem_filter.«mp» hq).1, hne⟩
  have hoff : U.«offDiag».card = U.card * (U.card - 1) := by
    rw [Finset.«offDiag_card», Nat.mul_sub_left_distrib, mul_one]
  calc 12 * L.card = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (pairs l).card := Finset.sum_congr rfl (fun l hl => (h12 l hl).symm)
    _ = (L.«biUnion» pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.«offDiag».card := Finset.card_le_card hsub
    _ = U.card * (U.card - 1) := hoff

/-- Tight-anchor saturation regime (`B.card ^ 2 ≤ 4 * T.card`, `13 ≤ s`) for oblique
`16`-witness-anchor cores with globally disjoint anchor-secant pairs. -/
def H1 : Prop :=
  ∀ s : ℕ, 13 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 4 ≤ B.card →
    2 * (T \ B).card ≤ B.card * (B.card - 1) → B.card ^ 2 ≤ 4 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
    ¬ ∃ (Z : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (w : ℝ² → Fin 4 → ℝ²),
      Z ⊆ T \ B ∧ 2 * Z.card ≤ T.card ∧ 4 * Z.card ≤ B.card * (B.card - 1) ∧
      T.card ≤ 4096 * s * Z.card ∧ T.card ^ 2 ≤ 4096 * s * L.card ∧
      12 * L.card ≤ Z.card * (Z.card - 1) ∧
      (∀ p ∈ Z, Function.Injective (w p) ∧ (∀ i, w p i ∈ B) ∧
        line[ℝ, w p 0, w p 1] ≠ line[ℝ, w p 2, w p 3] ∧
        p ∈ line[ℝ, w p 0, w p 1] ∧ p ∈ line[ℝ, w p 2, w p 3] ∧
        T.card ≤ 4096 * s * (L.filter (p ∈ ·)).card) ∧
      (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
        Disjoint ({line[ℝ, w p 0, w p 1], line[ℝ, w p 2, w p 3]} : Finset (AffineSubspace ℝ ℝ²))
          {line[ℝ, w q 0, w q 1], line[ℝ, w q 2, w q 3]}) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (Z : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧
        ∀ p ∈ Z, ∀ q ∈ Z, p ∈ l → q ∈ l → p ≠ q →
          p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ ∀ i j, w p i ≠ w q j)

/-- Excess-anchor regime (`4 * T.card < B.card ^ 2 ≤ C * T.card`, `5 ≤ C`, `13 ≤ s`) for oblique
`16`-witness-anchor cores with globally disjoint anchor-secant pairs. -/
def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 5 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 4 ≤ B.card →
    2 * (T \ B).card ≤ B.card * (B.card - 1) →
    4 * T.card < B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
    ¬ ∃ (Z : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (w : ℝ² → Fin 4 → ℝ²),
      Z ⊆ T \ B ∧ 2 * Z.card ≤ T.card ∧ 4 * Z.card ≤ B.card * (B.card - 1) ∧
      T.card ≤ 4096 * s * Z.card ∧ T.card ^ 2 ≤ 4096 * s * L.card ∧
      12 * L.card ≤ Z.card * (Z.card - 1) ∧
      (∀ p ∈ Z, Function.Injective (w p) ∧ (∀ i, w p i ∈ B) ∧
        line[ℝ, w p 0, w p 1] ≠ line[ℝ, w p 2, w p 3] ∧
        p ∈ line[ℝ, w p 0, w p 1] ∧ p ∈ line[ℝ, w p 2, w p 3] ∧
        T.card ≤ 4096 * s * (L.filter (p ∈ ·)).card) ∧
      (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
        Disjoint ({line[ℝ, w p 0, w p 1], line[ℝ, w p 2, w p 3]} : Finset (AffineSubspace ℝ ℝ²))
          {line[ℝ, w q 0, w q 1], line[ℝ, w q 2, w q 3]}) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (Z : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧
        ∀ p ∈ Z, ∀ q ∈ Z, p ∈ l → q ∈ l → p ≠ q →
          p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ ∀ i j, w p i ≠ w q j)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 s C hs
  by_cases hC2 : 2 ≤ C
  · obtain ⟨N₁, hN₁⟩ := h1 s hs
    let M0 : ℕ := max 7 (16384 * s ^ 2 * C + 16 * s + 1)
    have hextract : ∀ (T B U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
        M0 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
        (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
        U ⊆ T → Disjoint U B → 2 * U.card ≤ T.card → T.card ^ 2 ≤ 4 * s * L.card →
        (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) →
        4 ≤ B.card ∧ 2 * (T \ B).card ≤ B.card * (B.card - 1) ∧
        ∃ (Z : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (w : ℝ² → Fin 4 → ℝ²),
          Z ⊆ T \ B ∧ 2 * Z.card ≤ T.card ∧ 4 * Z.card ≤ B.card * (B.card - 1) ∧
          T.card ≤ 4096 * s * Z.card ∧ T.card ^ 2 ≤ 4096 * s * G.card ∧
          12 * G.card ≤ Z.card * (Z.card - 1) ∧
          (∀ p ∈ Z, Function.Injective (w p) ∧ (∀ i, w p i ∈ B) ∧
            line[ℝ, w p 0, w p 1] ≠ line[ℝ, w p 2, w p 3] ∧
            p ∈ line[ℝ, w p 0, w p 1] ∧ p ∈ line[ℝ, w p 2, w p 3] ∧
            T.card ≤ 4096 * s * (G.filter (p ∈ ·)).card) ∧
          (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
            Disjoint ({line[ℝ, w p 0, w p 1], line[ℝ, w p 2, w p 3]} : Finset (AffineSubspace ℝ ℝ²))
              {line[ℝ, w q 0, w q 1], line[ℝ, w q 2, w q 3]}) ∧
          (∀ l ∈ G, l ∈ linesWithPointsFor 4 (Z : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧
            ∀ p ∈ Z, ∀ q ∈ Z, p ∈ l → q ∈ l → p ≠ q →
              p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ ∀ i j, w p i ≠ w q j) := by
      intro T B U L hTM hnc hBT hBC hgen hUT hdisj h2U hLcard hL4
      have hT7 : 7 ≤ T.card := (le_max_left _ _).trans hTM
      have hTbig : 16384 * s ^ 2 * C + 16 * s + 1 ≤ T.card := (le_max_right _ _).trans hTM
      have hpinch : 2 * (T \ B).card ≤ B.card * (B.card - 1) := anchor_pinch hnc hBT hgen
      have hpartT : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
      have hB4 : 4 ≤ B.card := by
        by_contra hlt4
        have hBle3 : B.card ≤ 3 := by omega
        have hBprod : B.card * (B.card - 1) ≤ 6 := by
          have : B.card - 1 ≤ 2 := by omega
          exact Nat.mul_le_mul hBle3 this
        omega
      have hUTB : U ⊆ T \ B := fun p hp =>
        Finset.mem_sdiff.mpr ⟨hUT hp, Finset.disjoint_left.«mp» hdisj hp⟩
      obtain ⟨w, hw⟩ := exists_four_witness_map hgen
      let Lv := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0)
      let Lh := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1)
      let Ls := L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧
        ∃ i j, w p i = w q j)
      let L₁ := L.filter (fun l => ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ ∀ i j, w p i ≠ w q j)
      have hcov : L ⊆ Lv ∪ Lh ∪ Ls ∪ L₁ := by
        intro l hl
        by_cases hv : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, hv⟩)))
        · by_cases hh : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hh⟩)))
          · by_cases hsh : ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧ ∃ i j, w p i = w q j
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hl, hsh⟩))
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, ?_⟩)
              intro p hp q hq hpl hql hpq
              exact ⟨fun h0 => hv ⟨p, hp, q, hq, hpl, hql, hpq, h0⟩,
                fun h1 => hh ⟨p, hp, q, hq, hpl, hql, hpq, h1⟩,
                fun i j hij => hsh ⟨p, hp, q, hq, hpl, hql, hpq, i, j, hij⟩⟩
      have hLcov_card : L.card ≤ Lv.card + Lh.card + Ls.card + L₁.card := by
        have c1 := (Finset.card_le_card hcov).trans (Finset.card_union_le (Lv ∪ Lh ∪ Ls) L₁)
        have c2 := Finset.card_union_le (Lv ∪ Lh) Ls
        have c3 := Finset.card_union_le Lv Lh
        omega
      have hv_ub : 4 * Lv.card ≤ U.card := axis_global_bound 0 U L (fun l hl => (hL4 l hl).1)
      have hh_ub : 4 * Lh.card ≤ U.card := axis_global_bound 1 U L (fun l hl => (hL4 l hl).1)
      have hs_ub : Ls.card ≤ U.card * (16 * B.card) :=
        shared_witness_lines_le hUTB hnc hw (fun l hl => (hL4 l hl).1)
      have hs_ubT : Ls.card ≤ 8 * B.card * T.card := by
        calc Ls.card ≤ U.card * (16 * B.card) := hs_ub
          _ = 8 * B.card * (2 * U.card) := by ring
          _ ≤ 8 * B.card * T.card := Nat.mul_le_mul_left _ h2U
      have hB_small : 2 * (64 * s * B.card) ≤ T.card := by
        have hsq : (2 * (64 * s * B.card)) ^ 2 ≤ T.card ^ 2 := by
          calc (2 * (64 * s * B.card)) ^ 2 = 16384 * s ^ 2 * B.card ^ 2 := by ring
            _ ≤ 16384 * s ^ 2 * (C * T.card) := Nat.mul_le_mul_left _ hBC
            _ = (16384 * s ^ 2 * C) * T.card := by ring
            _ ≤ T.card * T.card := Nat.mul_le_mul_right _ (by omega)
            _ = T.card ^ 2 := by ring
        nlinarith
      have hbad_lt : 8 * s * (Lv.card + Lh.card + Ls.card) ≤ T.card ^ 2 := by
        have hvh : Lv.card + Lh.card ≤ T.card := by omega
        have hlin : 8 * s + 64 * s * B.card ≤ T.card := by omega
        calc 8 * s * (Lv.card + Lh.card + Ls.card)
            ≤ 8 * s * (T.card + 8 * B.card * T.card) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hvh hs_ubT)
          _ = (8 * s + 64 * s * B.card) * T.card := by ring
          _ ≤ T.card * T.card := Nat.mul_le_mul_right _ hlin
          _ = T.card ^ 2 := (sq T.card).symm
      have hL₁_dense : T.card ^ 2 ≤ 8 * s * L₁.card := by
        have h2L : 2 * T.card ^ 2 ≤ 8 * s * L.card := by linarith
        have hsplit8 : 8 * s * L.card ≤
            8 * s * (Lv.card + Lh.card + Ls.card) + 8 * s * L₁.card := by
          have := Nat.mul_le_mul_left (8 * s) hLcov_card
          linarith
        omega
      let labels : ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
        fun p => {line[ℝ, w p 0, w p 1], line[ℝ, w p 2, w p 3]}
      let row : AffineSubspace ℝ ℝ² → Finset ℝ² := fun l => U.filter (fun p => p ∈ l)
      have hlab_card : ∀ p ∈ U, (labels p).card = 2 := fun p hp =>
        Finset.card_pair (hw p (hUTB hp)).2.2.1
      have hlab_cap : ∀ K, (U.filter (fun p => K ∈ labels p)).card ≤ 2 := by
        intro K
        by_cases hne : (U.filter (fun p => K ∈ labels p)).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          obtain ⟨hp₀U, hp₀K⟩ := Finset.mem_filter.«mp» hp₀
          obtain ⟨hinj₀, hb₀, _, _, _⟩ := hw p₀ (hUTB hp₀U)
          have hsec : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K = line[ℝ, a, b] := by
            rcases Finset.mem_insert.«mp» hp₀K with rfl | hK2
            · exact ⟨w p₀ 0, hb₀ 0, w p₀ 1, hb₀ 1, fun h => absurd (hinj₀ h) (by decide), rfl⟩
            · rw [Finset.mem_singleton.«mp» hK2]
              exact ⟨w p₀ 2, hb₀ 2, w p₀ 3, hb₀ 3, fun h => absurd (hinj₀ h) (by decide), rfl⟩
          obtain ⟨a, haB, b, hbB, hab, rfl⟩ := hsec
          refine (Finset.card_le_card ?_).trans (secant_nonanchor_le_two hBT hnc haB hbB hab)
          intro q hq
          obtain ⟨hqU, hqK⟩ := Finset.mem_filter.«mp» hq
          obtain ⟨_, _, _, hq1, hq2⟩ := hw q (hUTB hqU)
          refine Finset.mem_filter.mpr ⟨hUTB hqU, ?_⟩
          rcases Finset.mem_insert.«mp» hqK with h1 | h2
          · rwa [h1]
          · rwa [Finset.mem_singleton.«mp» h2]
        · rw [Finset.«not_nonempty_iff_eq_empty».«mp» hne, Finset.card_empty]
          exact Nat.«zero_le» 2
      have hrow_disj : ∀ l ∈ L₁, ∀ p ∈ row l, ∀ q ∈ row l, p ≠ q →
          Disjoint (labels p) (labels q) := by
        intro l hl p hp q hq hpq
        have hlL : l ∈ L := (Finset.mem_filter.«mp» hl).1
        obtain ⟨hpU, hpl⟩ := Finset.mem_filter.«mp» hp
        obtain ⟨hqU, hql⟩ := Finset.mem_filter.«mp» hq
        apply Finset.disjoint_left.mpr
        intro K hpK hqK
        obtain ⟨_, hbp, _, hp1, hp2⟩ := hw p (hUTB hpU)
        obtain ⟨_, _, _, hq1, hq2⟩ := hw q (hUTB hqU)
        have hp_on_K : p ∈ K := by
          rcases Finset.mem_insert.«mp» hpK with rfl | h2
          · exact hp1
          · rw [Finset.mem_singleton.«mp» h2]; exact hp2
        have hq_on_K : q ∈ K := by
          rcases Finset.mem_insert.«mp» hqK with rfl | h2
          · exact hq1
          · rw [Finset.mem_singleton.«mp» h2]; exact hq2
        have hK_anchor : ∃ b ∈ B, b ∈ K := by
          rcases Finset.mem_insert.«mp» hpK with rfl | h2
          · exact ⟨w p 0, hbp 0, left_mem_affineSpan_pair ℝ _ _⟩
          · rw [Finset.mem_singleton.«mp» h2]
            exact ⟨w p 2, hbp 2, left_mem_affineSpan_pair ℝ _ _⟩
        obtain ⟨b, hbB, hbK⟩ := hK_anchor
        have heq_l : line[ℝ, p, q] = l := line_through (hL4 l hlL).1 hpl hql hpq
        have heq_K : line[ℝ, p, q] = K := by
          rcases Finset.mem_insert.«mp» hpK with rfl | h2
          · exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp_on_K hq_on_K hpq
          · rw [Finset.mem_singleton.«mp» h2] at hp_on_K hq_on_K ⊢
            exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp_on_K hq_on_K hpq
        exact (hL4 l hlL).2 b hbB (heq_l ▸ heq_K ▸ hbK)
      obtain ⟨V, hVU, hVdisj, F, hFL₁, hFV, hretain⟩ := label_owners_thin U L₁ row labels
        (fun l hl => ⟨Finset.filter_subset _ _, k_points (hL4 l (Finset.mem_filter.«mp» hl).1).1⟩)
        hlab_card hlab_cap hrow_disj
      have hF_dense : T.card ^ 2 ≤ (2048 * s) * F.card := by
        calc T.card ^ 2 ≤ 8 * s * L₁.card := hL₁_dense
          _ ≤ 8 * s * (256 * F.card) := Nat.mul_le_mul_left _ hretain
          _ = (2048 * s) * F.card := by ring
      have hVT : V.card ≤ T.card := Finset.card_le_card (hVU.trans hUT)
      obtain ⟨Z, hZV, G, hGF, hGrows, hGsize, hGmin⟩ :=
        peel_core V F row T.card (2048 * s) hVT hF_dense hFV
      have hZU : Z ⊆ U := hZV.trans hVU
      have hZTB : Z ⊆ T \ B := hZU.trans hUTB
      have h2Z : 2 * Z.card ≤ T.card :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hZU)).trans h2U
      have hcoef : 2 * (2048 * s) = 4096 * s := by ring
      rw [hcoef] at hGsize hGmin
      have hGL₁ : G ⊆ L₁ := hGF.trans hFL₁
      have hG4Z : ∀ l ∈ G, l ∈ linesWithPointsFor 4 (Z : Set ℝ²) := fun l hl =>
        line_mem_four_of_subset hZU (hL4 l (Finset.mem_filter.«mp» (hGL₁ hl)).1).1 (hGrows l hl)
      have hGdeg : ∀ p ∈ Z, T.card ≤ 4096 * s * (G.filter (p ∈ ·)).card := by
        intro p hpZ
        have hflt_eq : G.filter (fun l => p ∈ row l) = G.filter (p ∈ ·) := by
          ext l
          simp only [row, Finset.mem_filter, hZU hpZ, true_and]
        simpa only [hflt_eq] using hGmin p hpZ
      have hTZ : T.card ≤ 4096 * s * Z.card := by
        have hGpos : 0 < G.card := by
          by_contra h0
          have hc0 : G.card = 0 := by omega
          rw [hc0, mul_zero] at hGsize
          have : 0 < T.card ^ 2 := by positivity
          omega
        obtain ⟨l₀, hl₀⟩ := Finset.card_pos.«mp» hGpos
        have hc4 := k_points (hG4Z l₀ hl₀)
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.«mp» (show 0 < (Z.filter (fun p => p ∈ l₀)).card by omega)
        have hp₀Z : p₀ ∈ Z := (Finset.mem_filter.«mp» hp₀).1
        have hpick : ∀ l : AffineSubspace ℝ ℝ², ∃ q : ℝ²,
            l ∈ G.filter (p₀ ∈ ·) → q ∈ Z ∧ q ∈ l ∧ q ≠ p₀ := by
          intro l
          by_cases hl : l ∈ G.filter (p₀ ∈ ·)
          · have h4' := k_points (hG4Z l (Finset.mem_filter.«mp» hl).1)
            obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne
              (show 1 < (Z.filter (fun p => p ∈ l)).card by omega) p₀
            exact ⟨q, fun _ => ⟨(Finset.mem_filter.«mp» hq).1, (Finset.mem_filter.«mp» hq).2, hqp⟩⟩
          · exact ⟨p₀, fun h => absurd h hl⟩
        choose f hf using hpick
        have hdeg_le_Z : (G.filter (p₀ ∈ ·)).card ≤ Z.card := by
          refine Finset.card_le_card_of_injOn f (fun l hl => (hf l hl).1) ?_
          intro l1 h1 l2 h2 h12
          have m1 := Finset.mem_filter.«mp» (Finset.mem_coe.«mp» h1)
          have m2 := Finset.mem_filter.«mp» (Finset.mem_coe.«mp» h2)
          have g1 := hf l1 (Finset.mem_coe.«mp» h1)
          have g2 := hf l2 (Finset.mem_coe.«mp» h2)
          exact (line_through (hG4Z l1 m1.1) m1.2 g1.2.1 g1.2.2.symm).symm.trans
            (h12 ▸ line_through (hG4Z l2 m2.1) m2.2 g2.2.1 g2.2.2.symm)
        exact (hGdeg p₀ hp₀Z).trans (Nat.mul_le_mul_left _ hdeg_le_Z)
      have h4Z_B : 4 * Z.card ≤ B.card * (B.card - 1) := by
        let E := B.«offDiag».image (fun ab => line[ℝ, ab.1, ab.2])
        have hZdisj : (Z : Set ℝ²).PairwiseDisjoint labels :=
          fun p hp q hq hpq => hVdisj p (hZV hp) q (hZV hq) hpq
        have hsubE : Z.«biUnion» labels ⊆ E := by
          intro K hK
          obtain ⟨p, hpZ, hpK⟩ := Finset.mem_biUnion.«mp» hK
          obtain ⟨hinj, hbp, _, _, _⟩ := hw p (hZTB hpZ)
          rcases Finset.mem_insert.«mp» hpK with rfl | h2
          · exact Finset.mem_image.mpr ⟨(w p 0, w p 1),
              Finset.mem_offDiag.mpr ⟨hbp 0, hbp 1, fun h => absurd (hinj h) (by decide)⟩, rfl⟩
          · rw [Finset.mem_singleton.«mp» h2]
            exact Finset.mem_image.mpr ⟨(w p 2, w p 3),
              Finset.mem_offDiag.mpr ⟨hbp 2, hbp 3, fun h => absurd (hinj h) (by decide)⟩, rfl⟩
        have h2ZE : 2 * Z.card ≤ E.card := by
          calc 2 * Z.card = ∑ _p ∈ Z, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ p ∈ Z, (labels p).card :=
                  Finset.sum_congr rfl (fun p hp => (hlab_card p (hZU hp)).symm)
            _ = (Z.«biUnion» labels).card := (Finset.card_biUnion hZdisj).symm
            _ ≤ E.card := Finset.card_le_card hsubE
        have h22 : 2 * (2 * Z.card) ≤ B.card * (B.card - 1) :=
          (Nat.mul_le_mul_left 2 h2ZE).trans (two_mul_secants_le_offDiag B)
        omega
      have h12G : 12 * G.card ≤ Z.card * (Z.card - 1) := twelve_card_le_offDiag hG4Z
      refine ⟨hB4, hpinch, Z, G, w, hZTB, h2Z, h4Z_B, hTZ, hGsize, h12G, ?_, ?_, ?_⟩
      · intro p hpZ
        obtain ⟨h1', h2', h3', h4', h5'⟩ := hw p (hZTB hpZ)
        exact ⟨h1', h2', h3', h4', h5', hGdeg p hpZ⟩
      · intro p hpZ q hqZ hpq
        exact hVdisj p (hZV hpZ) q (hZV hqZ) hpq
      · intro l hlG
        have hlL₁ := Finset.mem_filter.«mp» (hGL₁ hlG)
        exact ⟨hG4Z l hlG, (hL4 l hlL₁.1).2, fun p hpZ q hqZ hpl hql hpq =>
          hlL₁.2 p (hZU hpZ) q (hZU hqZ) hpl hql hpq⟩
    by_cases hC5 : 5 ≤ C
    · obtain ⟨N₂, hN₂⟩ := h2 s C hs hC5
      refine ⟨max (max N₁ N₂) M0, ?_⟩
      intro T B hT hnc hBT hBC hgen hclos h2V ⟨U, L, hUT, hdisj, h2U, _, _, _, _, hLcard, hL4, _⟩
      obtain ⟨hB4, hpinch, hwit⟩ :=
        hextract T B U L ((le_max_right _ _).trans hT) hnc hBT hBC hgen hUT hdisj h2U hLcard hL4
      by_cases hB4T : B.card ^ 2 ≤ 4 * T.card
      · exact hN₁ T B (((le_max_left _ _).trans (le_max_left _ _)).trans hT)
          hnc hBT hB4 hpinch hB4T hgen hclos h2V hwit
      · exact hN₂ T B (((le_max_right _ _).trans (le_max_left _ _)).trans hT)
          hnc hBT hB4 hpinch (by omega) hBC hgen hclos h2V hwit
    · refine ⟨max N₁ M0, ?_⟩
      intro T B hT hnc hBT hBC hgen hclos h2V ⟨U, L, hUT, hdisj, h2U, _, _, _, _, hLcard, hL4, _⟩
      obtain ⟨hB4, hpinch, hwit⟩ :=
        hextract T B U L ((le_max_right _ _).trans hT) hnc hBT hBC hgen hUT hdisj h2U hLcard hL4
      have hB4T : B.card ^ 2 ≤ 4 * T.card :=
        hBC.trans (Nat.mul_le_mul_right T.card (by omega))
      exact hN₁ T B ((le_max_left _ _).trans hT)
        hnc hBT hB4 hpinch hB4T hgen hclos h2V hwit
  · refine ⟨5, ?_⟩
    intro T B hT hnc hBT hBC hgen _ _ _
    have hpinch : 2 * (T \ B).card ≤ B.card * (B.card - 1) := anchor_pinch hnc hBT hgen
    have hpartT : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
    have hB2_le_T : B.card ^ 2 ≤ T.card :=
      hBC.trans (by simpa using Nat.mul_le_mul_right T.card (show C ≤ 1 by omega))
    have hprod_le_sq : B.card * (B.card - 1) ≤ B.card ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.«sub_le» _ _)
    have hT_le_2B : T.card ≤ 2 * B.card := by omega
    have hTsq : T.card ^ 2 ≤ 4 * T.card := by nlinarith
    nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1_H1_R1
