import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable extra geometry, combinatorics, and algebra lemmas for Wave-6B Erdos101 reductions
-/

namespace Scratch101W6B

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

private lemma line_eq_of_mem_of_ne {p q r : ℝ²} (_hpq : p ≠ q) (hpr : p ≠ r)
    (hr : r ∈ line[ℝ, p, q]) : line[ℝ, p, q] = line[ℝ, p, r] :=
  (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hr hpr).symm

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

-- ============================================================================
-- Group A & B (B1, B2, B3): Irreducible polynomial & four-point line lemmas
-- ============================================================================
theorem b_irred_deg2_props :
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree →
      F ≠ 0 ∧ 1 ≤ F.totalDegree := by
  intro F hFi h2
  exact ⟨hFi.ne_zero, by omega⟩

theorem b_irred_deg4_props :
    ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      F ≠ 0 ∧ 1 ≤ F.totalDegree ∧ 4 ≤ d := by
  intro d F hFi h4 hd
  exact ⟨hFi.ne_zero, by omega, by omega⟩

theorem b_pderiv0_deg :
    ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 0 F).totalDegree ≤ F.totalDegree := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single 0 1) F ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have hmem : s + Finsupp.single 0 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single 0 1).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single 0 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

theorem b_lines4_finite :
    ∀ S : Finset ℝ², (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  intro S
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun p => line[ℝ, p.1, p.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub

theorem b_lines4_nonempty_of_pos :
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℝ²,
      ε * (n : ℝ) ^ 2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      (linesWithPointsFor 4 (S : Set ℝ²)).Nonempty ∧ 4 ≤ S.card := by
  intro ε hε n hn S hlt
  have hposR : (0 : ℝ) < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) :=
    lt_trans (by positivity) hlt
  have hpos : 0 < (linesWithPointsFor 4 (S : Set ℝ²)).ncard := Nat.cast_pos.mp hposR
  have hne : (linesWithPointsFor 4 (S : Set ℝ²)).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨L, hL1, hnc⟩ := hne
  have hle : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard ≤ (S : Set ℝ²).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right (Finset.finite_toSet S)
  rw [hnc, Set.ncard_coe_finset] at hle
  exact ⟨⟨L, hL1, hnc⟩, hle⟩

-- ============================================================================
-- Group C (B4, B5): EqvGen monotonicity for (b e / a e)
-- ============================================================================
theorem b_eqv_mono_ba :
    ∀ S : Finset ℝ², ∀ (U₁ U₂ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      U₁ ⊆ U₂ →
      ∀ p q : ℝ² × ℝˣ,
        Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
          ∃ e ∈ U₁, (e.1 : ℝ²) = u.1 ∧ (e.2.1 : ℝ²) = v.1 ∧ b e / a e = v.2 / u.2) p q →
        Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
          ∃ e ∈ U₂, (e.1 : ℝ²) = u.1 ∧ (e.2.1 : ℝ²) = v.1 ∧ b e / a e = v.2 / u.2) p q := by
  intro S U₁ U₂ a b hsub p q h
  induction h with
  | rel u v huv =>
    obtain ⟨e, he, h1, h2, h3⟩ := huv
    exact Relation.EqvGen.rel u v ⟨e, hsub he, h1, h2, h3⟩
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm u v ih
  | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans u v w ih1 ih2

-- ============================================================================
-- Group D (B6, B7): General tripartite (no x-distinctness assumption)
-- ============================================================================
theorem b_trip_distinct :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3) →
        ∀ e ∈ T', (e.1 : ℝ²) ≠ e.2.1 ∧ (e.1 : ℝ²) ≠ e.2.2 ∧ (e.2.1 : ℝ²) ≠ e.2.2 := by
  intro S S1 S2 S3 ⟨d12, d13, d23⟩ T' hT e he
  obtain ⟨h1, h2, h3⟩ := hT e he
  exact ⟨fun h => Finset.disjoint_left.mp d12 h1 (h ▸ h2),
    fun h => Finset.disjoint_left.mp d13 h1 (h ▸ h3),
    fun h => Finset.disjoint_left.mp d23 h2 (h ▸ h3)⟩

theorem b_trip_unique_t_gen :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∀ e ∈ T', ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧
          (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) ∧
          ∀ t' : ℝ, (e.2.2 : ℝ²) = (1 - t') • (e.1 : ℝ²) + t' • (e.2.1 : ℝ²) → t' = t := by
  intro S S1 S2 S3 hdisj T' hT e he
  obtain ⟨hne12, hne13, hne23⟩ := b_trip_distinct S S1 S2 S3 hdisj T' (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1, (hT x hx).2.2.1⟩) e he
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line (hT e he).2.2.2
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp at hlin; exact hne13 (congrArg Subtype.val hlin.symm)
  have ht1 : t ≠ 1 := by intro h1; subst h1; simp at hlin; exact hne23 (congrArg Subtype.val hlin.symm)
  refine ⟨t, ht0, ht1, hlin, fun t' ht' => ?_⟩
  have hdiff : (t' - t) • ((e.2.1 : ℝ²) - (e.1 : ℝ²)) = 0 := by
    have h0 : ((1 - t') • (e.1 : ℝ²) + t' • (e.2.1 : ℝ²)) - ((1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²)) = 0 := by
      rw [← ht', ← hlin, sub_self]
    rw [← h0]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rcases smul_eq_zero.mp hdiff with hs | hv
  · linarith
  · exact absurd (sub_eq_zero.mp hv).symm hne12

theorem b_trip_pair_cap_gen :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        T'.card ≤ S1.card * S2.card ∧ T'.card ≤ S1.card * S3.card ∧ T'.card ≤ S2.card * S3.card := by
  intro S S1 S2 S3 hdisj T' hinj hT
  have hd := b_trip_distinct S S1 S2 S3 hdisj T' (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1, (hT x hx).2.2.1⟩)
  have h12 : T'.card ≤ S1.card * S2.card := by
    calc T'.card = (T'.image (fun e => ((e.1 : ℝ²), (e.2.1 : ℝ²)))).card :=
          (Finset.card_image_of_injOn fun a ha b hb hab => by
            simp only [Prod.mk.injEq] at hab; exact hinj ha hb (by dsimp only; rw [hab.1, hab.2])).symm
      _ ≤ (S1 ×ˢ S2).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.1⟩
      _ = S1.card * S2.card := Finset.card_product S1 S2
  have h13 : T'.card ≤ S1.card * S3.card := by
    calc T'.card = (T'.image (fun e => ((e.1 : ℝ²), (e.2.2 : ℝ²)))).card :=
          (Finset.card_image_of_injOn fun a ha b hb hab => by
            simp only [Prod.mk.injEq] at hab
            have da := hd a (Finset.mem_coe.mp ha); have db := hd b (Finset.mem_coe.mp hb)
            have hLa := line_eq_of_mem_of_ne da.1 da.2.1 (hT a (Finset.mem_coe.mp ha)).2.2.2
            have hLb := line_eq_of_mem_of_ne db.1 db.2.1 (hT b (Finset.mem_coe.mp hb)).2.2.2
            exact hinj ha hb (by dsimp only; rw [hLa, hLb, hab.1, hab.2])).symm
      _ ≤ (S1 ×ˢ S3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.2.1⟩
      _ = S1.card * S3.card := Finset.card_product S1 S3
  have h23 : T'.card ≤ S2.card * S3.card := by
    calc T'.card = (T'.image (fun e => ((e.2.1 : ℝ²), (e.2.2 : ℝ²)))).card :=
          (Finset.card_image_of_injOn fun a ha b hb hab => by
            simp only [Prod.mk.injEq] at hab
            have da := hd a (Finset.mem_coe.mp ha); have db := hd b (Finset.mem_coe.mp hb)
            have hLa : line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (a.2.1 : ℝ²), (a.2.2 : ℝ²)] := by
              rw [Set.pair_comm]; exact line_eq_of_mem_of_ne da.1.symm da.2.2
                (by rw [Set.pair_comm]; exact (hT a (Finset.mem_coe.mp ha)).2.2.2)
            have hLb : line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] = line[ℝ, (b.2.1 : ℝ²), (b.2.2 : ℝ²)] := by
              rw [Set.pair_comm]; exact line_eq_of_mem_of_ne db.1.symm db.2.2
                (by rw [Set.pair_comm]; exact (hT b (Finset.mem_coe.mp hb)).2.2.2)
            exact hinj ha hb (by dsimp only; rw [hLa, hLb, hab.1, hab.2])).symm
      _ ≤ (S2 ×ˢ S3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).2.1, (hT e he).2.2.1⟩
      _ = S2.card * S3.card := Finset.card_product S2 S3
  exact ⟨h12, h13, h23⟩

-- ============================================================================
-- Group E (B8, B9): Anchor-block set-difference & nonemptiness lemmas
-- ============================================================================
theorem b_sdiff_card :
    ∀ W B : Finset ℝ², B ⊆ W → (W \ B).card + B.card = W.card :=
  fun _ _ h => Finset.card_sdiff_add_card_eq_card h

theorem b_nonempty_of_dense_lines :
    ∀ η : ℝ, 0 < η → ∀ W : Finset ℝ², 1 ≤ W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A.card →
      A.Nonempty := by
  intro η hη W hW A hA
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr (by omega)
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hA
  exact Finset.card_pos.mp (Nat.cast_pos.mp hApos)

theorem b_anchor_B_card_ge16 :
    ∀ B : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
      (∀ L ∈ A, ∃ S16 : Finset ℝ², S16 ⊆ B ∧ S16.card = 16) →
      16 ≤ B.card := by
  intro B A ⟨L, hL⟩ hA
  obtain ⟨S16, hsub, hcard⟩ := hA L hL
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem b_disjoint_B_lines :
    ∀ W B : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, ∀ q ∈ B, q ∉ L) →
      ∀ L ∈ A, W.filter (fun p => p ∈ L) ⊆ W \ B := by
  intro W B A hA L hL p hp
  obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_sdiff.mpr ⟨hpW, fun hpB => hA L hL p hpB hpL⟩

-- ============================================================================
-- Group F (B10: #48548): Tripartite ℝ² × ℝ² × ℝ² without x-distinctness
-- ============================================================================
theorem b_w10_distinct_and_line :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, e.1, e.2.1] = line[ℝ, e.1, e.2.2] := by
  intro W1 W2 W3 d12 d13 d23 T hT e he
  obtain ⟨h1, h2, h3, hmem⟩ := hT e he
  have h12 : e.1 ≠ e.2.1 := fun h => Finset.disjoint_left.mp d12 h1 (h ▸ h2)
  have h13 : e.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp d13 h1 (h ▸ h3)
  have h23 : e.2.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp d23 h2 (h ▸ h3)
  exact ⟨h12, h13, h23, line_eq_of_mem_of_ne h12 h13 hmem⟩

theorem b_w10_bary_param :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        ∀ e ∈ T, ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ e.2.2 = (1 - t) • e.1 + t • e.2.1 := by
  intro W1 W2 W3 d12 d13 d23 T hT e he
  obtain ⟨h1, h2, h3, hmem⟩ := hT e he
  have h13 : e.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp d13 h1 (h ▸ h3)
  have h23 : e.2.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp d23 h2 (h ▸ h3)
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hmem
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp at hlin; exact h13 hlin.symm
  have ht1 : t ≠ 1 := by intro h1'; subst h1'; simp at hlin; exact h23 hlin.symm
  exact ⟨t, ht0, ht1, hlin⟩

theorem b_w10_pair_card_cap :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        T.card ≤ W1.card * W2.card ∧ T.card ≤ W1.card * W3.card ∧ T.card ≤ W2.card * W3.card := by
  intro W1 W2 W3 d12 d13 d23 T hT hinj
  have hd := b_w10_distinct_and_line W1 W2 W3 d12 d13 d23 T hT
  have h12 : T.card ≤ W1.card * W2.card := by
    calc T.card = (T.image (fun e => (e.1, e.2.1))).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          simp only [Prod.mk.injEq] at hab; exact hinj ha hb (by dsimp only; rw [hab.1, hab.2])).symm
      _ ≤ (W1 ×ˢ W2).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.1⟩
      _ = W1.card * W2.card := Finset.card_product W1 W2
  have h13 : T.card ≤ W1.card * W3.card := by
    calc T.card = (T.image (fun e => (e.1, e.2.2))).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          simp only [Prod.mk.injEq] at hab
          have da := hd a (Finset.mem_coe.mp ha); have db := hd b (Finset.mem_coe.mp hb)
          exact hinj ha hb (by dsimp only; rw [da.2.2.2, db.2.2.2, hab.1, hab.2])).symm
      _ ≤ (W1 ×ˢ W3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.2.1⟩
      _ = W1.card * W3.card := Finset.card_product W1 W3
  have h23 : T.card ≤ W2.card * W3.card := by
    calc T.card = (T.image (fun e => (e.2.1, e.2.2))).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          simp only [Prod.mk.injEq] at hab
          have da := hd a (Finset.mem_coe.mp ha); have db := hd b (Finset.mem_coe.mp hb)
          have hLa : line[ℝ, a.1, a.2.1] = line[ℝ, a.2.1, a.2.2] := by
            rw [Set.pair_comm]; exact line_eq_of_mem_of_ne da.1.symm da.2.2.1
              (by rw [Set.pair_comm]; exact (hT a (Finset.mem_coe.mp ha)).2.2.2)
          have hLb : line[ℝ, b.1, b.2.1] = line[ℝ, b.2.1, b.2.2] := by
            rw [Set.pair_comm]; exact line_eq_of_mem_of_ne db.1.symm db.2.2.1
              (by rw [Set.pair_comm]; exact (hT b (Finset.mem_coe.mp hb)).2.2.2)
          exact hinj ha hb (by dsimp only; rw [hLa, hLb, hab.1, hab.2])).symm
      _ ≤ (W2 ×ˢ W3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).2.1, (hT e he).2.2.1⟩
      _ = W2.card * W3.card := Finset.card_product W2 W3
  exact ⟨h12, h13, h23⟩

theorem b_w10_star_W1 :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∀ p ∈ W1, (T.filter (fun e => e.1 = p)).card ≤ W2.card ∧
          (T.filter (fun e => e.1 = p)).card ≤ W3.card := by
  intro W1 W2 W3 d12 d13 d23 T hT hinj p _
  have hd := b_w10_distinct_and_line W1 W2 W3 d12 d13 d23 T hT
  let Fp := T.filter (fun e => e.1 = p)
  refine ⟨?_, ?_⟩
  · calc Fp.card = (Fp.image (fun e => e.2.1)).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨haT, hap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          exact hinj haT hbT (by dsimp only; rw [hap, hbp, hab])).symm
      _ ≤ W2.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).2.1
  · calc Fp.card = (Fp.image (fun e => e.2.2)).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨haT, hap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          exact hinj haT hbT (by dsimp only; rw [(hd a haT).2.2.2, (hd b hbT).2.2.2, hap, hbp, hab])).symm
      _ ≤ W3.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).2.2.1

theorem b_w10_star_W2 :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∀ q ∈ W2, (T.filter (fun e => e.2.1 = q)).card ≤ W1.card ∧
          (T.filter (fun e => e.2.1 = q)).card ≤ W3.card := by
  intro W1 W2 W3 d12 d13 d23 T hT hinj q _
  have hd := b_w10_distinct_and_line W1 W2 W3 d12 d13 d23 T hT
  let Fq := T.filter (fun e => e.2.1 = q)
  refine ⟨?_, ?_⟩
  · calc Fq.card = (Fq.image (fun e => e.1)).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨haT, haq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          exact hinj haT hbT (by dsimp only; rw [haq, hbq, hab])).symm
      _ ≤ W1.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).1
  · calc Fq.card = (Fq.image (fun e => e.2.2)).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨haT, haq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          have da := hd a haT; have db := hd b hbT
          have hLa : line[ℝ, a.1, a.2.1] = line[ℝ, a.2.1, a.2.2] := by
            rw [Set.pair_comm]; exact line_eq_of_mem_of_ne da.1.symm da.2.2.1
              (by rw [Set.pair_comm]; exact (hT a haT).2.2.2)
          have hLb : line[ℝ, b.1, b.2.1] = line[ℝ, b.2.1, b.2.2] := by
            rw [Set.pair_comm]; exact line_eq_of_mem_of_ne db.1.symm db.2.2.1
              (by rw [Set.pair_comm]; exact (hT b hbT).2.2.2)
          exact hinj haT hbT (by dsimp only; rw [hLa, hLb, haq, hbq, hab])).symm
      _ ≤ W3.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).2.2.1

theorem b_w10_nonempty_parts :
    ∀ η : ℝ, 0 < η → ∀ W1 W2 W3 : Finset ℝ², 1 ≤ (W1 ∪ W2 ∪ W3).card →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²), η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T.card →
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3) →
        1 ≤ W1.card ∧ 1 ≤ W2.card ∧ 1 ≤ W3.card := by
  intro η hη W1 W2 W3 hW T hcard hT
  have hWpos : (0 : ℝ) < (W1 ∪ W2 ∪ W3).card := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hTpos)
  obtain ⟨h1, h2, h3⟩ := hT e he
  exact ⟨Finset.card_pos.mpr ⟨_, h1⟩, Finset.card_pos.mpr ⟨_, h2⟩, Finset.card_pos.mpr ⟨_, h3⟩⟩

theorem b_w10_line_card_eq :
    ∀ T : Finset (ℝ² × ℝ² × ℝ²),
      (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
      (T.image (fun e => line[ℝ, e.1, e.2.1])).card = T.card :=
  fun _ hinj => Finset.card_image_of_injOn hinj

end Scratch101W6B

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H2 := Scratch101W6B.b_irred_deg2_props
