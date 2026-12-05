import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1

/-!
# Quartic Anchor-Secant Bound and Heavy-Core Occupancy Dichotomy

Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1.H2` by proving four
universal geometric-combinatorial bounds unconditionally and splitting the heavy-point
line core `Ahi` by exact `W`-occupancy:

1. Twelve-color anchor witness bound (`12 ≤ B.card`), closing `C = 0` unconditionally.
2. Three-point pair packing (`6 * A.card ≤ (W \ B).card * ((W \ B).card - 1)`), closing
   all `1 / 6 ≤ ρ` unconditionally.
3. Sharp twelve-color quartic anchor-secant bound (`5184 * A.card ≤ B.card ^ 4`):
   each anchor secant `line[ℝ, x, y]` (`x ≠ y` in `B`) contains at most two points of
   `W \ B` by `NonCollinearFor 5 W`, so any two secant color-pairs determine at most
   `2 * 2 = 4` lines of `A`; averaging across the three four-color blocks gives
   `5184 * A.card ≤ B.card ^ 4` (`5184 = 12 ^ 4 / 4`) and closes `5184 * ρ > C ^ 2`
   unconditionally.
4. Heavy-core linear size (`(4 * ρ / 3) * W.card ≤ Uhi.card`) from the three-point
   pencil bound `2 * deg_A(p) ≤ (W \ B).card - 1` and double counting on `Ahi`.
5. Exact three-point vs four-point line split of `Ahi`:
   - `H1`: heavy exact three-point lines (`|W ∩ L| = 3`), using four-color block
     involution symmetry on `χ` to pin `p₁ ∈ Uhi` on `(ρ / 9) * W.card ^ 2` lines.
   - `H2`: heavy four-point lines (`L ∈ linesWithPointsFor 4 W`) on `(ρ / 3) * W.card ^ 2`
     lines meeting `Uhi`.
-/

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R1.H2.R2 of step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma line_cap_four {W : Finset ℝ²} (hcap : NonCollinearFor 5 (W : Set ℝ²))
    (a b : ℝ²) :
    (W.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨U, hsub, hfive⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (W.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hsub.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (Finset.mem_filter.mp (hsub hp)).2
  exact ⟨u, hu.symm⟩

private lemma off_anchor_secant_le_two {W B : Finset ℝ²} (hBW : B ⊆ W)
    (hcap : NonCollinearFor 5 (W : Set ℝ²)) {x y : ℝ²} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    ((W \ B).filter (fun p => p ∈ line[ℝ, x, y])).card ≤ 2 := by
  let K := (W \ B).filter (fun p => p ∈ line[ℝ, x, y])
  have hxK : x ∉ K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hx
  have hyK : y ∉ K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hy
  have hsub : insert x (insert y K) ⊆ W.filter (fun p => p ∈ line[ℝ, x, y]) := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with hpx | hpy | hpK
    · rw [hpx]; exact Finset.mem_filter.mpr ⟨hBW hx, left_mem_affineSpan_pair ℝ x y⟩
    · rw [hpy]; exact Finset.mem_filter.mpr ⟨hBW hy, right_mem_affineSpan_pair ℝ x y⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hpK).1).1,
        (Finset.mem_filter.mp hpK).2⟩
  have hcard : (insert x (insert y K)).card = K.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxK]), Finset.card_insert_of_notMem hyK]
  have hle := (Finset.card_le_card hsub).trans (line_cap_four hcap x y)
  change K.card ≤ 2
  omega

private lemma two_secant_pairs_bound {W B : Finset ℝ²} (hBW : B ⊆ W)
    (hcap : NonCollinearFor 5 (W : Set ℝ²)) (χ : ℝ² → Fin 12)
    {i₁ i₂ j₁ j₂ : Fin 12} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ q₁ ∈ W \ B, ∃ q₂ ∈ W \ B, L = line[ℝ, q₁, q₂] ∧
      (∃ a₁ ∈ B, ∃ a₂ ∈ B, χ a₁ = i₁ ∧ χ a₂ = i₂ ∧ q₁ ∈ line[ℝ, a₁, a₂]) ∧
      (∃ b₁ ∈ B, ∃ b₂ ∈ B, χ b₁ = j₁ ∧ χ b₂ = j₂ ∧ q₂ ∈ line[ℝ, b₁, b₂])) :
    A.card ≤ 4 * (((B.filter (fun b => χ b = i₁)).card * (B.filter (fun b => χ b = i₂)).card) *
      ((B.filter (fun b => χ b = j₁)).card * (B.filter (fun b => χ b = j₂)).card)) := by
  let Bc : Fin 12 → Finset ℝ² := fun k => B.filter (fun b => χ b = k)
  let pts : ℝ² → ℝ² → Finset ℝ² := fun x y => (W \ B).filter (fun p => p ∈ line[ℝ, x, y])
  let Q := (Bc i₁ ×ˢ Bc i₂) ×ˢ (Bc j₁ ×ˢ Bc j₂)
  let linesOf : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Finset (AffineSubspace ℝ ℝ²) :=
    fun ab => (pts ab.1.1 ab.1.2 ×ˢ pts ab.2.1 ab.2.2).image (fun pq => line[ℝ, pq.1, pq.2])
  have hsub : A ⊆ Q.biUnion linesOf := by
    intro L hL
    obtain ⟨q₁, hq₁, q₂, hq₂, hLeq, ⟨a₁, ha₁, a₂, ha₂, hχa₁, hχa₂, hq₁L⟩,
      ⟨b₁, hb₁, b₂, hb₂, hχb₁, hχb₂, hq₂L⟩⟩ := hA L hL
    refine Finset.mem_biUnion.mpr ⟨((a₁, a₂), (b₁, b₂)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha₁, hχa₁⟩,
        Finset.mem_filter.mpr ⟨ha₂, hχa₂⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb₁, hχb₁⟩,
        Finset.mem_filter.mpr ⟨hb₂, hχb₂⟩⟩⟩
    · exact Finset.mem_image.mpr ⟨(q₁, q₂),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq₁, hq₁L⟩,
          Finset.mem_filter.mpr ⟨hq₂, hq₂L⟩⟩, hLeq.symm⟩
  have hle4 : ∀ ab ∈ Q, (linesOf ab).card ≤ 4 := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hab
    obtain ⟨hab₁, hab₂⟩ := Finset.mem_product.mp hab
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hab₁
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hab₂
    have hnea : a₁ ≠ a₂ := fun h => hi ((Finset.mem_filter.mp ha₁).2.symm.trans
      (h ▸ (Finset.mem_filter.mp ha₂).2))
    have hneb : b₁ ≠ b₂ := fun h => hj ((Finset.mem_filter.mp hb₁).2.symm.trans
      (h ▸ (Finset.mem_filter.mp hb₂).2))
    have hc₁ : (pts a₁ a₂).card ≤ 2 := off_anchor_secant_le_two hBW hcap
      (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1 hnea
    have hc₂ : (pts b₁ b₂).card ≤ 2 := off_anchor_secant_le_two hBW hcap
      (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hneb
    calc (linesOf ((a₁, a₂), (b₁, b₂))).card
        ≤ (pts a₁ a₂ ×ˢ pts b₁ b₂).card := Finset.card_image_le
      _ = (pts a₁ a₂).card * (pts b₁ b₂).card := Finset.card_product _ _
      _ ≤ 2 * 2 := Nat.mul_le_mul hc₁ hc₂
      _ = 4 := rfl
  calc A.card ≤ (Q.biUnion linesOf).card := Finset.card_le_card hsub
    _ ≤ ∑ ab ∈ Q, (linesOf ab).card := Finset.card_biUnion_le
    _ ≤ ∑ _ab ∈ Q, 4 := Finset.sum_le_sum hle4
    _ = Q.card * 4 := by simp
    _ = 4 * (((Bc i₁).card * (Bc i₂).card) * ((Bc j₁).card * (Bc j₂).card)) := by
        simp [Q, Finset.card_product, mul_comm]

private lemma block_min_le_sixteen (a b c d : ℕ) :
    16 * (if a + b ≤ c + d then a * b else c * d) ≤ (a + b + c + d) ^ 2 := by
  split_ifs with h
  · zify at h ⊢
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  · push Not at h
    zify at h ⊢
    nlinarith [sq_nonneg ((c : ℤ) - (d : ℤ))]

private lemma quartic_anchor_bound {W B : Finset ℝ²} (hBW : B ⊆ W)
    (hcap : NonCollinearFor 5 (W : Set ℝ²)) (χ : ℝ² → Fin 12)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ w : Fin 12 → ℝ², (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
        p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
        p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
        p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]) :
    5184 * A.card ≤ B.card ^ 4 := by
  let c : Fin 12 → ℕ := fun k => (B.filter (fun b => χ b = k)).card
  have hsumB : (∑ k : Fin 12, c k) = B.card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := χ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hsum12 : c 0 + c 1 + c 2 + c 3 + (c 4 + c 5 + c 6 + c 7) +
      (c 8 + c 9 + c 10 + c 11) = B.card := by
    have hexp : (∑ k : Fin 12, c k) = c 0 + c 1 + c 2 + c 3 + (c 4 + c 5 + c 6 + c 7) +
        (c 8 + c 9 + c 10 + c 11) := by
      have huniv : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
      rw [huniv]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      ring
    exact hexp.symm.trans hsumB
  let s₁ := c 0 + c 1 + c 2 + c 3
  let s₂ := c 4 + c 5 + c 6 + c 7
  let s₃ := c 8 + c 9 + c 10 + c 11
  let u₁ := if c 0 + c 1 ≤ c 2 + c 3 then c 0 * c 1 else c 2 * c 3
  let u₂ := if c 4 + c 5 ≤ c 6 + c 7 then c 4 * c 5 else c 6 * c 7
  let u₃ := if c 8 + c 9 ≤ c 10 + c 11 then c 8 * c 9 else c 10 * c 11
  have hu₁ : 16 * u₁ ≤ s₁ ^ 2 := block_min_le_sixteen (c 0) (c 1) (c 2) (c 3)
  have hu₂ : 16 * u₂ ≤ s₂ ^ 2 := block_min_le_sixteen (c 4) (c 5) (c 6) (c 7)
  have hu₃ : 16 * u₃ ≤ s₃ ^ 2 := block_min_le_sixteen (c 8) (c 9) (c 10) (c 11)
  have hpair12 : ∀ (i₁ i₂ j₁ j₂ : Fin 12),
      ((i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 2 ∧ i₂ = 3)) →
      ((j₁ = 4 ∧ j₂ = 5) ∨ (j₁ = 6 ∧ j₂ = 7)) →
      A.card ≤ 4 * ((c i₁ * c i₂) * (c j₁ * c j₂)) := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hne_i : i₁ ≠ i₂ := by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hne_j : j₁ ≠ j₂ := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    apply two_secant_pairs_bound hBW hcap χ hne_i hne_j
    intro L hL
    obtain ⟨p₁, hp₁, p₂, hp₂, _p₃, _hp₃, _h12, _h13, _h23, hLeq, _hp₃L, w, hw,
      hp₁a, hp₁b, hp₂a, hp₂b, _⟩ := hA L hL
    refine ⟨p₁, hp₁, p₂, hp₂, hLeq, ?_, ?_⟩
    · rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w 0, (hw 0).1, w 1, (hw 1).1, (hw 0).2, (hw 1).2, hp₁a⟩
      · exact ⟨w 2, (hw 2).1, w 3, (hw 3).1, (hw 2).2, (hw 3).2, hp₁b⟩
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w 4, (hw 4).1, w 5, (hw 5).1, (hw 4).2, (hw 5).2, hp₂a⟩
      · exact ⟨w 6, (hw 6).1, w 7, (hw 7).1, (hw 6).2, (hw 7).2, hp₂b⟩
  have hpair13 : ∀ (i₁ i₂ j₁ j₂ : Fin 12),
      ((i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 2 ∧ i₂ = 3)) →
      ((j₁ = 8 ∧ j₂ = 9) ∨ (j₁ = 10 ∧ j₂ = 11)) →
      A.card ≤ 4 * ((c i₁ * c i₂) * (c j₁ * c j₂)) := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hne_i : i₁ ≠ i₂ := by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hne_j : j₁ ≠ j₂ := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    apply two_secant_pairs_bound hBW hcap χ hne_i hne_j
    intro L hL
    obtain ⟨p₁, hp₁, p₂, _hp₂, p₃, hp₃, _h12, h13, _h23, hLeq, hp₃L, w, hw,
      hp₁a, hp₁b, _hp₂a, _hp₂b, hp₃a, hp₃b⟩ := hA L hL
    have hp₁L : p₁ ∈ L := hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂
    have hLeq13 : L = line[ℝ, p₁, p₃] := by
      rw [hLeq] at hp₁L hp₃L ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁L hp₃L h13).symm
    refine ⟨p₁, hp₁, p₃, hp₃, hLeq13, ?_, ?_⟩
    · rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w 0, (hw 0).1, w 1, (hw 1).1, (hw 0).2, (hw 1).2, hp₁a⟩
      · exact ⟨w 2, (hw 2).1, w 3, (hw 3).1, (hw 2).2, (hw 3).2, hp₁b⟩
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w 8, (hw 8).1, w 9, (hw 9).1, (hw 8).2, (hw 9).2, hp₃a⟩
      · exact ⟨w 10, (hw 10).1, w 11, (hw 11).1, (hw 10).2, (hw 11).2, hp₃b⟩
  have hpair23 : ∀ (i₁ i₂ j₁ j₂ : Fin 12),
      ((i₁ = 4 ∧ i₂ = 5) ∨ (i₁ = 6 ∧ i₂ = 7)) →
      ((j₁ = 8 ∧ j₂ = 9) ∨ (j₁ = 10 ∧ j₂ = 11)) →
      A.card ≤ 4 * ((c i₁ * c i₂) * (c j₁ * c j₂)) := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hne_i : i₁ ≠ i₂ := by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hne_j : j₁ ≠ j₂ := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    apply two_secant_pairs_bound hBW hcap χ hne_i hne_j
    intro L hL
    obtain ⟨p₁, _hp₁, p₂, hp₂, p₃, hp₃, _h12, _h13, h23, hLeq, hp₃L, w, hw,
      _hp₁a, _hp₁b, hp₂a, hp₂b, hp₃a, hp₃b⟩ := hA L hL
    have hp₂L : p₂ ∈ L := hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂
    have hLeq23 : L = line[ℝ, p₂, p₃] := by
      rw [hLeq] at hp₂L hp₃L ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂L hp₃L h23).symm
    refine ⟨p₂, hp₂, p₃, hp₃, hLeq23, ?_, ?_⟩
    · rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w 4, (hw 4).1, w 5, (hw 5).1, (hw 4).2, (hw 5).2, hp₂a⟩
      · exact ⟨w 6, (hw 6).1, w 7, (hw 7).1, (hw 6).2, (hw 7).2, hp₂b⟩
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w 8, (hw 8).1, w 9, (hw 9).1, (hw 8).2, (hw 9).2, hp₃a⟩
      · exact ⟨w 10, (hw 10).1, w 11, (hw 11).1, (hw 10).2, (hw 11).2, hp₃b⟩
  have hAu12 : A.card ≤ 4 * (u₁ * u₂) := by
    dsimp only [u₁, u₂]
    split_ifs <;> [exact hpair12 0 1 4 5 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩);
      exact hpair12 0 1 6 7 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩);
      exact hpair12 2 3 4 5 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩);
      exact hpair12 2 3 6 7 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)]
  have hAu13 : A.card ≤ 4 * (u₁ * u₃) := by
    dsimp only [u₁, u₃]
    split_ifs <;> [exact hpair13 0 1 8 9 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩);
      exact hpair13 0 1 10 11 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩);
      exact hpair13 2 3 8 9 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩);
      exact hpair13 2 3 10 11 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)]
  have hAu23 : A.card ≤ 4 * (u₂ * u₃) := by
    dsimp only [u₂, u₃]
    split_ifs <;> [exact hpair23 4 5 8 9 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩);
      exact hpair23 4 5 10 11 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩);
      exact hpair23 6 7 8 9 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩);
      exact hpair23 6 7 10 11 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)]
  have h64_12 : 64 * A.card ≤ (s₁ * s₂) ^ 2 := by
    calc 64 * A.card ≤ 64 * (4 * (u₁ * u₂)) := Nat.mul_le_mul_left 64 hAu12
      _ = (16 * u₁) * (16 * u₂) := by ring
      _ ≤ s₁ ^ 2 * s₂ ^ 2 := Nat.mul_le_mul hu₁ hu₂
      _ = (s₁ * s₂) ^ 2 := by ring
  have h64_13 : 64 * A.card ≤ (s₁ * s₃) ^ 2 := by
    calc 64 * A.card ≤ 64 * (4 * (u₁ * u₃)) := Nat.mul_le_mul_left 64 hAu13
      _ = (16 * u₁) * (16 * u₃) := by ring
      _ ≤ s₁ ^ 2 * s₃ ^ 2 := Nat.mul_le_mul hu₁ hu₃
      _ = (s₁ * s₃) ^ 2 := by ring
  have h64_23 : 64 * A.card ≤ (s₂ * s₃) ^ 2 := by
    calc 64 * A.card ≤ 64 * (4 * (u₂ * u₃)) := Nat.mul_le_mul_left 64 hAu23
      _ = (16 * u₂) * (16 * u₃) := by ring
      _ ≤ s₂ ^ 2 * s₃ ^ 2 := Nat.mul_le_mul hu₂ hu₃
      _ = (s₂ * s₃) ^ 2 := by ring
  have ham3 : 3 * (s₁ * s₂ + s₁ * s₃ + s₂ * s₃) ≤ B.card ^ 2 := by
    have hsum_s : s₁ + s₂ + s₃ = B.card := hsum12
    rw [← hsum_s]
    zify
    nlinarith [sq_nonneg ((s₁ : ℤ) - (s₂ : ℤ)), sq_nonneg ((s₁ : ℤ) - (s₃ : ℤ)),
      sq_nonneg ((s₂ : ℤ) - (s₃ : ℤ))]
  have hmin9 : 9 * (s₁ * s₂) ≤ B.card ^ 2 ∨ 9 * (s₁ * s₃) ≤ B.card ^ 2 ∨
      9 * (s₂ * s₃) ≤ B.card ^ 2 := by omega
  rcases hmin9 with h9 | h9 | h9
  · calc 5184 * A.card = 81 * (64 * A.card) := by ring
      _ ≤ 81 * (s₁ * s₂) ^ 2 := Nat.mul_le_mul_left 81 h64_12
      _ = (9 * (s₁ * s₂)) ^ 2 := by ring
      _ ≤ (B.card ^ 2) ^ 2 := Nat.pow_le_pow_left h9 2
      _ = B.card ^ 4 := by ring
  · calc 5184 * A.card = 81 * (64 * A.card) := by ring
      _ ≤ 81 * (s₁ * s₃) ^ 2 := Nat.mul_le_mul_left 81 h64_13
      _ = (9 * (s₁ * s₃)) ^ 2 := by ring
      _ ≤ (B.card ^ 2) ^ 2 := Nat.pow_le_pow_left h9 2
      _ = B.card ^ 4 := by ring
  · calc 5184 * A.card = 81 * (64 * A.card) := by ring
      _ ≤ 81 * (s₂ * s₃) ^ 2 := Nat.mul_le_mul_left 81 h64_23
      _ = (9 * (s₂ * s₃)) ^ 2 := by ring
      _ ≤ (B.card ^ 2) ^ 2 := Nat.pow_le_pow_left h9 2
      _ = B.card ^ 4 := by ring

private lemma card_ge_three_of_distinct {S : Finset ℝ²} {p₁ p₂ p₃ : ℝ²}
    (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    3 ≤ S.card := by
  have hsub : ({p₁, p₂, p₃} : Finset ℝ²) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({p₁, p₂, p₃} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  calc 3 = ({p₁, p₂, p₃} : Finset ℝ²).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma pencil_sdiff_bound {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ p₁ ∈ U, ∃ p₂ ∈ U, ∃ p₃ ∈ U,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L)
    {p : ℝ²} (hp : p ∈ U) :
    2 * (A.filter (fun L => p ∈ L)).card ≤ U.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (U.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    obtain ⟨a₁, _, a₂, _, _, _, _, _, _, rfl, _⟩ := hA L hLA
    obtain ⟨b₁, _, b₂, _, _, _, _, _, _, rfl, _⟩ := hA M hMA
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    have h1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hpL (Finset.mem_filter.mp hqL').2 hqp.symm
    have h2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hpM (Finset.mem_filter.mp hqM').2 hqp.symm
    exact hne (h1.symm.trans h2)
  have hcard : ∀ L ∈ pencil, 2 ≤ (others L).card := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩ := hA L hLA
    have h3 : 3 ≤ (U.filter (fun q => q ∈ L)).card :=
      card_ge_three_of_distinct
        (Finset.mem_filter.mpr ⟨hp₁, hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂⟩)
        (Finset.mem_filter.mpr ⟨hp₂, hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂⟩)
        (Finset.mem_filter.mpr ⟨hp₃, hp₃L⟩) h12 h13 h23
    have hmem : p ∈ U.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    dsimp only [others]
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hsub : pencil.biUnion others ⊆ U.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc 2 * pencil.card = ∑ _L ∈ pencil, 2 := by simp [mul_comm]
    _ ≤ ∑ L ∈ pencil, (others L).card := Finset.sum_le_sum hcard
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.erase p).card := Finset.card_le_card hsub
    _ = U.card - 1 := Finset.card_erase_of_mem hp

private lemma six_card_le_offDiag {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ p₁ ∈ U, ∃ p₂ ∈ U, ∃ p₃ ∈ U,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) :
    6 * A.card ≤ U.card * (U.card - 1) := by
  have hcount : (∑ L ∈ A, (U.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : 3 * A.card ≤ ∑ L ∈ A, (U.filter (fun p => p ∈ L)).card := by
    calc 3 * A.card = ∑ _L ∈ A, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A, (U.filter (fun p => p ∈ L)).card := Finset.sum_le_sum fun L hL => by
        obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩ := hA L hL
        exact card_ge_three_of_distinct
          (Finset.mem_filter.mpr ⟨hp₁, hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂⟩)
          (Finset.mem_filter.mpr ⟨hp₂, hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂⟩)
          (Finset.mem_filter.mpr ⟨hp₃, hp₃L⟩) h12 h13 h23
  calc 6 * A.card = 2 * (3 * A.card) := by ring
    _ ≤ 2 * ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card := by
        rw [← hcount]; exact Nat.mul_le_mul_left 2 h3
    _ = ∑ p ∈ U, 2 * (A.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ U, (U.card - 1) := Finset.sum_le_sum fun p hp => pencil_sdiff_bound hA hp
    _ = U.card * (U.card - 1) := by simp

private lemma heavy_core_linear_size {W B Uhi : Finset ℝ²} {ρ : ℝ}
    (hW : 1 ≤ W.card) (hU : Uhi ⊆ W \ B)
    {A Ahi : Finset (AffineSubspace ℝ ℝ²)} (hAA : Ahi ⊆ A)
    (hAhicard : (2 * ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi.card : ℝ))
    (hAhimeet : ∀ L ∈ Ahi, ∃ p ∈ Uhi, p ∈ L)
    (hA3 : ∀ L ∈ A, ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) :
    (4 * ρ / 3) * (W.card : ℝ) ≤ (Uhi.card : ℝ) := by
  have hcount : (∑ L ∈ Ahi, (Uhi.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ Uhi, (Ahi.filter (fun L => p ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : Ahi.card ≤ ∑ L ∈ Ahi, (Uhi.filter (fun p => p ∈ L)).card := by
    calc Ahi.card = ∑ _L ∈ Ahi, 1 := by simp
      _ ≤ ∑ L ∈ Ahi, (Uhi.filter (fun p => p ∈ L)).card := Finset.sum_le_sum fun L hL => by
        obtain ⟨p, hpU, hpL⟩ := hAhimeet L hL
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpU, hpL⟩⟩
  have h2 : 2 * Ahi.card ≤ Uhi.card * W.card := by
    have hsdiffW : (W \ B).card - 1 ≤ W.card :=
      (Nat.sub_le _ _).trans (Finset.card_le_card Finset.sdiff_subset)
    calc 2 * Ahi.card ≤ 2 * ∑ p ∈ Uhi, (Ahi.filter (fun L => p ∈ L)).card := by
          rw [← hcount]; exact Nat.mul_le_mul_left 2 h1
      _ = ∑ p ∈ Uhi, 2 * (Ahi.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
      _ ≤ ∑ p ∈ Uhi, 2 * (A.filter (fun L => p ∈ L)).card := Finset.sum_le_sum fun p _ =>
          Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset_filter _ hAA))
      _ ≤ ∑ _p ∈ Uhi, ((W \ B).card - 1) := Finset.sum_le_sum fun p hp =>
          pencil_sdiff_bound hA3 (hU hp)
      _ ≤ ∑ _p ∈ Uhi, W.card := Finset.sum_le_sum fun _ _ => hsdiffW
      _ = Uhi.card * W.card := by simp
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
  have h2r : 2 * (Ahi.card : ℝ) ≤ (Uhi.card : ℝ) * (W.card : ℝ) := by exact_mod_cast h2
  have hmul : ((4 * ρ / 3) * (W.card : ℝ)) * (W.card : ℝ) ≤ (Uhi.card : ℝ) * (W.card : ℝ) := by
    calc ((4 * ρ / 3) * (W.card : ℝ)) * (W.card : ℝ)
        = 2 * ((2 * ρ / 3) * (W.card : ℝ) ^ 2) := by ring
      _ ≤ 2 * (Ahi.card : ℝ) := by linarith
      _ ≤ (Uhi.card : ℝ) * (W.card : ℝ) := h2r
  exact le_of_mul_le_mul_right hmul hWpos

private lemma anchor_card_ge_12 {W B : Finset ℝ²} {ρ : ℝ} (hρ : 0 < ρ) (hW : 1 ≤ W.card)
    {χ : ℝ² → Fin 12} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hAcard : ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ))
    (h12 : ∀ L ∈ A, ∃ w : Fin 12 → ℝ², Function.Injective w ∧ ∀ i, w i ∈ B ∧ χ (w i) = i) :
    12 ≤ B.card := by
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
  have hpos : (0 : ℝ) < (A.card : ℝ) := by
    have : (0 : ℝ) < ρ * (W.card : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨L, hL⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨w, hinj, hw⟩ := h12 L hL
  have hsub : Finset.univ.image w ⊆ B := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hw i).1
  have hcard : (Finset.univ.image w).card = 12 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  calc 12 = (Finset.univ.image w).card := hcard.symm
    _ ≤ B.card := Finset.card_le_card hsub

private lemma mem_linesWithPointsFor_four {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {p₁ p₂ : ℝ²} (hp₁ : p₁ ∈ W) (hp₂ : p₂ ∈ W) (h12 : p₁ ≠ p₂) (hLeq : L = line[ℝ, p₁, p₂])
    (hcard4 : (W.filter (fun p => p ∈ L)).card = 4) :
    L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
  refine ⟨⟨p₁, hp₁, p₂, hp₂, h12, hLeq.symm⟩, ?_⟩
  have heq : ((L : Set ℝ²) ∩ (W : Set ℝ²)) = ((W.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [heq, Set.ncard_coe_finset]
  exact hcard4

private lemma mem_triple_of_card_three {W Uhi : Finset ℝ²} (hUW : Uhi ⊆ W)
    {L : AffineSubspace ℝ ℝ²} {p₁ p₂ p₃ : ℝ²}
    (hp₁ : p₁ ∈ W) (hp₂ : p₂ ∈ W) (hp₃ : p₃ ∈ W)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hLeq : L = line[ℝ, p₁, p₂]) (hp₃L : p₃ ∈ L)
    (hcard3 : (W.filter (fun p => p ∈ L)).card = 3)
    (hmeet : ∃ p ∈ Uhi, p ∈ L) :
    p₁ ∈ Uhi ∨ p₂ ∈ Uhi ∨ p₃ ∈ Uhi := by
  have hsub : ({p₁, p₂, p₃} : Finset ℝ²) ⊆ W.filter (fun p => p ∈ L) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h1 | h2 | h3
    · rw [h1]; exact Finset.mem_filter.mpr ⟨hp₁, hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂⟩
    · rw [h2]; exact Finset.mem_filter.mpr ⟨hp₂, hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂⟩
    · rw [h3]; exact Finset.mem_filter.mpr ⟨hp₃, hp₃L⟩
  have h3 : ({p₁, p₂, p₃} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have heq : ({p₁, p₂, p₃} : Finset ℝ²) = W.filter (fun p => p ∈ L) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨p, hpU, hpL⟩ := hmeet
  have hp_mem : p ∈ ({p₁, p₂, p₃} : Finset ℝ²) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨hUW hpU, hpL⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl
  · exact Or.inl hpU
  · exact Or.inr (Or.inl hpU)
  · exact Or.inr (Or.inr hpU)

def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 6 → 5184 * ρ ≤ (C : ℝ) ^ 2 →
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B Uhi : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
    Uhi ⊆ W \ B → (4 * ρ / 3) * (W.card : ℝ) ≤ (Uhi.card : ℝ) →
    ∀ χ : ℝ² → Fin 12,
    ∀ A A3 : Finset (AffineSubspace ℝ ℝ²), A3 ⊆ A →
      ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      (ρ / 9) * (W.card : ℝ) ^ 2 ≤ (A3.card : ℝ) →
      5184 * A.card ≤ B.card ^ 4 →
      6 * A.card ≤ (W \ B).card * ((W \ B).card - 1) →
      (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
        ∑ p ∈ W \ B, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
      (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ L ∈ A3, (W.filter (fun p => p ∈ L)).card = 3) →
      (∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
        ∃ p₁ ∈ W \ B, (L ∈ A3 → p₁ ∈ Uhi) ∧ ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
            line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
            line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
            line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 6 → 5184 * ρ ≤ (C : ℝ) ^ 2 →
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B Uhi : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
    Uhi ⊆ W \ B → (4 * ρ / 3) * (W.card : ℝ) ≤ (Uhi.card : ℝ) →
    ∀ χ : ℝ² → Fin 12,
    ∀ A A4 : Finset (AffineSubspace ℝ ℝ²), A4 ⊆ A →
      ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      (ρ / 3) * (W.card : ℝ) ^ 2 ≤ (A4.card : ℝ) →
      5184 * A.card ≤ B.card ^ 4 →
      6 * A.card ≤ (W \ B).card * ((W \ B).card - 1) →
      (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
        ∑ p ∈ W \ B, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
      (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ L ∈ A4, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∃ p ∈ Uhi, p ∈ L) →
      (∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
            line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
            line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
            line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 C ρ hρ
  by_cases hvalid : 1 ≤ C ∧ ρ < 1 / 6 ∧ 5184 * ρ ≤ (C : ℝ) ^ 2
  · obtain ⟨hC1, hρ6, hρC⟩ := hvalid
    obtain ⟨d1, c1, hc1, N1, hH1⟩ := h1 C hC1 ρ hρ hρ6 hρC
    obtain ⟨d2, c2, hc2, N2, hH2⟩ := h2 C hC1 ρ hρ hρ6 hρC
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max 1 (max N1 N2), ?_⟩
    intro W B Uhi hW hcap hBW hBC hU χ A Ahi hAA hAcard hAhicard hcherry hUdeg hAhimeet hA _hAsq
    have hW1 : 1 ≤ W.card := le_trans (le_max_left 1 _) hW
    have hWN1 : N1 ≤ W.card := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hW
    have hWN2 : N2 ≤ W.card := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hW
    have hB12 : 12 ≤ B.card := anchor_card_ge_12 hρ hW1 hAcard fun L hL => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, w, hinj, hw, _⟩ := hA L hL
      exact ⟨w, hinj, hw⟩
    have hA3_wit : ∀ L ∈ A, ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L := fun L hL => by
      obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, _⟩ := hA L hL
      exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩
    have h6 : 6 * A.card ≤ (W \ B).card * ((W \ B).card - 1) := six_card_le_offDiag hA3_wit
    have h5184 : 5184 * A.card ≤ B.card ^ 4 := quartic_anchor_bound hBW hcap χ fun L hL => by
      obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L,
        w, _, hw, _, hp₁a, hp₁b, _, hp₂a, hp₂b, _, hp₃a, hp₃b⟩ := hA L hL
      exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L,
        w, hw, hp₁a, hp₁b, hp₂a, hp₂b, hp₃a, hp₃b⟩
    have hUlin : (4 * ρ / 3) * (W.card : ℝ) ≤ (Uhi.card : ℝ) :=
      heavy_core_linear_size hW1 hU hAA hAhicard hAhimeet hA3_wit
    let Ahi3 := Ahi.filter (fun L => (W.filter (fun p => p ∈ L)).card = 3)
    let A4 := Ahi.filter (fun L => (W.filter (fun p => p ∈ L)).card = 4)
    have hcover : Ahi.card ≤ Ahi3.card + A4.card := by
      have hsub : Ahi ⊆ Ahi3 ∪ A4 := by
        intro L hL
        obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, _⟩ := hA L (hAA hL)
        have h3 : 3 ≤ (W.filter (fun p => p ∈ L)).card :=
          card_ge_three_of_distinct
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp₁).1,
              hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂⟩)
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp₂).1,
              hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂⟩)
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp₃).1, hp₃L⟩) h12 h13 h23
        have h4 : (W.filter (fun p => p ∈ L)).card ≤ 4 := by
          rw [hLeq]; exact line_cap_four hcap p₁ p₂
        by_cases heq3 : (W.filter (fun p => p ∈ L)).card = 3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, heq3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le Ahi3 A4)
    have hsplit : (ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi3.card : ℝ) ∨
        (ρ / 3) * (W.card : ℝ) ^ 2 ≤ (A4.card : ℝ) := by
      have hcr : (Ahi.card : ℝ) ≤ (Ahi3.card : ℝ) + (A4.card : ℝ) := by exact_mod_cast hcover
      by_contra hboth
      push Not at hboth
      linarith
    rcases hsplit with hAhi3card | hA4card
    · let pt1 : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
        if h : L ∈ A then Classical.choose (hA L h).2 else 0
      let pt2 : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
        if h : L ∈ A then Classical.choose (Classical.choose_spec (hA L h).2).2 else 0
      let pt3 : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
        if h : L ∈ A then
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hA L h).2).2).2
        else 0
      have hpt_spec : ∀ L (hL : L ∈ A),
          pt1 L ∈ W \ B ∧ pt2 L ∈ W \ B ∧ pt3 L ∈ W \ B ∧
          pt1 L ≠ pt2 L ∧ pt1 L ≠ pt3 L ∧ pt2 L ≠ pt3 L ∧
          L = line[ℝ, pt1 L, pt2 L] ∧ pt3 L ∈ L ∧
          ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
            line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ pt1 L ∈ line[ℝ, w 0, w 1] ∧ pt1 L ∈ line[ℝ, w 2, w 3] ∧
            line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ pt2 L ∈ line[ℝ, w 4, w 5] ∧ pt2 L ∈ line[ℝ, w 6, w 7] ∧
            line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ pt3 L ∈ line[ℝ, w 8, w 9] ∧ pt3 L ∈ line[ℝ, w 10, w 11] := by
        intro L hL
        have s1 := Classical.choose_spec (hA L hL).2
        have s2 := Classical.choose_spec s1.2
        have s3 := Classical.choose_spec s2.2
        simpa only [pt1, pt2, pt3, dif_pos hL] using ⟨s1.1, s2.1, s3.1, s3.2⟩
      let S1 := Ahi3.filter (fun L => pt1 L ∈ Uhi)
      let S2 := Ahi3.filter (fun L => pt2 L ∈ Uhi)
      let S3 := Ahi3.filter (fun L => pt3 L ∈ Uhi)
      have hcov3 : Ahi3.card ≤ S1.card + S2.card + S3.card := by
        have hsub3 : Ahi3 ⊆ S1 ∪ S2 ∪ S3 := by
          intro L hL
          obtain ⟨hLAhi, hcard3⟩ := Finset.mem_filter.mp hL
          have hLA : L ∈ A := hAA hLAhi
          obtain ⟨hp1, hp2, hp3, h12, h13, h23, hLeq, hp3L, _⟩ := hpt_spec L hLA
          have hmemU := mem_triple_of_card_three (hU.trans Finset.sdiff_subset)
            (Finset.mem_sdiff.mp hp1).1 (Finset.mem_sdiff.mp hp2).1 (Finset.mem_sdiff.mp hp3).1
            h12 h13 h23 hLeq hp3L hcard3 (hAhimeet L hLAhi)
          rcases hmemU with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h3⟩)
        calc Ahi3.card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub3
          _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
          _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hsplit3 : (ρ / 9) * (W.card : ℝ) ^ 2 ≤ (S1.card : ℝ) ∨
          (ρ / 9) * (W.card : ℝ) ^ 2 ≤ (S2.card : ℝ) ∨
          (ρ / 9) * (W.card : ℝ) ^ 2 ≤ (S3.card : ℝ) := by
        have hcr : (Ahi3.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
          exact_mod_cast hcov3
        by_contra hnone
        push Not at hnone
        linarith
      have hmin1 : min c1 c2 * (W.card : ℝ) ≤ c1 * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg W.card)
      rcases hsplit3 with hS1 | hS2 | hS3
      · have hS1sub : S1 ⊆ A := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hAA)
        obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
          hH1 W B Uhi hWN1 hcap hBW hB12 hBC hU hUlin χ A S1 hS1sub
            hAcard hS1 h5184 h6 hcherry hUdeg
            (fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2)
            (fun L hL => by
              obtain ⟨hp1, hp2, hp3, h12, h13, h23, hLeq, hp3L, hw⟩ := hpt_spec L hL
              exact ⟨(hA L hL).1, pt1 L, hp1, fun hLS => (Finset.mem_filter.mp hLS).2,
                pt2 L, hp2, pt3 L, hp3, h12, h13, h23, hLeq, hp3L, hw⟩)
        exact ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), hmin1.trans hFcard⟩
      · let σ : Fin 12 → Fin 12 := ![4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11]
        have hσinv : ∀ i : Fin 12, σ (σ i) = i := by intro i; fin_cases i <;> rfl
        have hS2sub : S2 ⊆ A := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hAA)
        obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
          hH1 W B Uhi hWN1 hcap hBW hB12 hBC hU hUlin (fun x => σ (χ x)) A S2 hS2sub
            hAcard hS2 h5184 h6 hcherry hUdeg
            (fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2)
            (fun L hL => by
              obtain ⟨hp1, hp2, hp3, h12, h13, h23, hLeq, hp3L,
                w, hinj, hw, hl1, hp1a, hp1b, hl2, hp2a, hp2b, hl3, hp3a, hp3b⟩ := hpt_spec L hL
              have hLeq' : L = line[ℝ, pt2 L, pt1 L] := by rw [Set.pair_comm]; exact hLeq
              refine ⟨(hA L hL).1, pt2 L, hp2, fun hLS => (Finset.mem_filter.mp hLS).2,
                pt1 L, hp1, pt3 L, hp3, h12.symm, h23, h13, hLeq', hp3L,
                fun i => w (σ i), ?_, ?_, hl2, hp2a, hp2b, hl1, hp1a, hp1b, hl3, hp3a, hp3b⟩
              · intro i j hij
                have heq : σ i = σ j := hinj hij
                rw [← hσinv i, ← hσinv j, heq]
              · intro i
                exact ⟨(hw (σ i)).1, by rw [(hw (σ i)).2, hσinv i]⟩)
        exact ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), hmin1.trans hFcard⟩
      · let σ : Fin 12 → Fin 12 := ![8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3]
        have hσinv : ∀ i : Fin 12, σ (σ i) = i := by intro i; fin_cases i <;> rfl
        have hS3sub : S3 ⊆ A := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hAA)
        obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
          hH1 W B Uhi hWN1 hcap hBW hB12 hBC hU hUlin (fun x => σ (χ x)) A S3 hS3sub
            hAcard hS3 h5184 h6 hcherry hUdeg
            (fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2)
            (fun L hL => by
              obtain ⟨hp1, hp2, hp3, h12, h13, h23, hLeq, hp3L,
                w, hinj, hw, hl1, hp1a, hp1b, hl2, hp2a, hp2b, hl3, hp3a, hp3b⟩ := hpt_spec L hL
              have hp1sp : pt1 L ∈ line[ℝ, pt1 L, pt2 L] := left_mem_affineSpan_pair ℝ (pt1 L) (pt2 L)
              have hp2sp : pt2 L ∈ line[ℝ, pt1 L, pt2 L] := right_mem_affineSpan_pair ℝ (pt1 L) (pt2 L)
              have hp3sp : pt3 L ∈ line[ℝ, pt1 L, pt2 L] := by rwa [← hLeq]
              have hp1L : pt1 L ∈ L := by rwa [← hLeq] at hp1sp
              have hLeq' : L = line[ℝ, pt3 L, pt2 L] := by
                rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hp3sp hp2sp h23.symm, ← hLeq]
              refine ⟨(hA L hL).1, pt3 L, hp3, fun hLS => (Finset.mem_filter.mp hLS).2,
                pt2 L, hp2, pt1 L, hp1, h23.symm, h13.symm, h12.symm, hLeq', hp1L,
                fun i => w (σ i), ?_, ?_, hl3, hp3a, hp3b, hl2, hp2a, hp2b, hl1, hp1a, hp1b⟩
              · intro i j hij
                have heq : σ i = σ j := hinj hij
                rw [← hσinv i, ← hσinv j, heq]
              · intro i
                exact ⟨(hw (σ i)).1, by rw [(hw (σ i)).2, hσinv i]⟩)
        exact ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), hmin1.trans hFcard⟩
    · have hA4sub : A4 ⊆ A := (Finset.filter_subset _ _).trans hAA
      obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
        hH2 W B Uhi hWN2 hcap hBW hB12 hBC hU hUlin χ A A4 hA4sub
          hAcard hA4card h5184 h6 hcherry hUdeg
          (fun L hL => by
            obtain ⟨hLAhi, hcard4⟩ := Finset.mem_filter.mp hL
            obtain ⟨_, p₁, hp₁, p₂, hp₂, _, _, h12, _, _, hLeq, _⟩ := hA L (hAA hLAhi)
            exact ⟨mem_linesWithPointsFor_four (Finset.mem_sdiff.mp hp₁).1
              (Finset.mem_sdiff.mp hp₂).1 h12 hLeq hcard4, hAhimeet L hLAhi⟩)
          hA
      refine ⟨F, hFne, hFdeg.trans (le_max_right d1 d2), ?_⟩
      have hmin2 : min c1 c2 * (W.card : ℝ) ≤ c2 * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg W.card)
      exact hmin2.trans hFcard
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro W B _Uhi hW hcap hBW hBC _hU χ A _Ahi _hAA hAcard _hAhicard _hcherry _hUdeg _hAhimeet hA _hAsq
    exfalso
    have hB12 : 12 ≤ B.card := anchor_card_ge_12 hρ hW hAcard fun L hL => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, w, hinj, hw, _⟩ := hA L hL
      exact ⟨w, hinj, hw⟩
    have hC1 : 1 ≤ C := by
      by_contra hC0
      have hCz : C = 0 := by omega
      rw [hCz] at hBC
      simp only [Nat.cast_zero, zero_mul] at hBC
      have hBpos : (12 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB12
      nlinarith
    have h6 : 6 * A.card ≤ (W \ B).card * ((W \ B).card - 1) :=
      six_card_le_offDiag fun L hL => by
        obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, _⟩ := hA L hL
        exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩
    have hsdiff : (W \ B).card < W.card := by
      rw [Finset.card_sdiff_of_subset hBW]
      omega
    have hlt_nat : 6 * A.card < W.card ^ 2 := by
      have h1 : (W \ B).card * ((W \ B).card - 1) ≤ (W \ B).card ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2 : (W \ B).card ^ 2 < W.card ^ 2 := Nat.pow_lt_pow_left hsdiff (by decide)
      omega
    have hlt_real : 6 * (A.card : ℝ) < (W.card : ℝ) ^ 2 := by exact_mod_cast hlt_nat
    have hWsq_pos : (0 : ℝ) < (W.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
      positivity
    have hρ6 : ρ < 1 / 6 := by nlinarith
    have h5184 : 5184 * A.card ≤ B.card ^ 4 := quartic_anchor_bound hBW hcap χ fun L hL => by
      obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L,
        w, _, hw, _, hp₁a, hp₁b, _, hp₂a, hp₂b, _, hp₃a, hp₃b⟩ := hA L hL
      exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L,
        w, hw, hp₁a, hp₁b, hp₂a, hp₂b, hp₃a, hp₃b⟩
    have h5184r : 5184 * (A.card : ℝ) ≤ (B.card : ℝ) ^ 4 := by exact_mod_cast h5184
    have hB4 : (B.card : ℝ) ^ 4 ≤ (C : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
      have hB2_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
      have hBsq_nn : (0 : ℝ) ≤ (B.card : ℝ) ^ 2 := sq_nonneg _
      calc (B.card : ℝ) ^ 4 = ((B.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((C : ℝ) * (W.card : ℝ)) ^ 2 := pow_le_pow_left₀ hBsq_nn hBC 2
        _ = (C : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring
    have hρC : 5184 * ρ ≤ (C : ℝ) ^ 2 := by nlinarith
    exact hvalid ⟨hC1, hρ6, hρC⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R2
