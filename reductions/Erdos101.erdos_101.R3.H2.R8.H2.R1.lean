import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8

/-!
# Role-class minimum-degree core and sixteen-class anchor balancing for `Erdos101.erdos_101.R3.H2.R8.H2`

Given the 16-role witness coloring `c : ℝ² → Fin 16` of
`OMA.R_Erdos101_erdos_101_R3_H2_R8.H2`, define the four point role classes
`U i := (T \ B).filter (fun p => ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, _⟩)`
and the sixteen anchor role classes `B_r := B.filter (fun a => c a = r)`.

Unconditionally, we prove:
1. `role_classes_disjoint`: the four point classes `U 0, U 1, U 2, U 3` are
   automatically pairwise disjoint.
2. `role_class_card_le_two_pair_mul`: every point `p ∈ U i` lies on both
   `line[W p 0, W p 1]` (`B_{4i} × B_{4i+1}`) and `line[W p 2, W p 3]`
   (`B_{4i+2} × B_{4i+3}`), and each anchor line carries at most 2 points of
   `T \ B` by five-point noncollinearity, yielding
   `U' i |>.card ≤ 2 * |B_{4i}| * |B_{4i+1}|` and
   `U' i |>.card ≤ 2 * |B_{4i+2}| * |B_{4i+3}|`.
3. `sixteen_role_anchor_balance`: in any nonempty four-partite minimum-degree core
   `(U', L4')` with minimum `L4'`-degree at least `T.card / (2 * s)` on every
   `U' i`, every part satisfies `T.card ≤ (2 * s) * |U' i|`, forcing EVERY ONE of
   the sixteen anchor role classes `B_r` (`r : Fin 16`) to satisfy
   `T.card ≤ 48 * s ^ 2 * |B_r| ^ 2` (all sixteen role blocks have size `Θ(√|T|)`).

The reduction splits `OMA.R_Erdos101_erdos_101_R3_H2_R8.H2` into:
- `H1`: Minimum-degree core peeling of `L4` on the four disjoint role classes
  `U 0, U 1, U 2, U 3` down to `U' i ⊆ U i` and `L4' ⊆ L4` with
  `T.card ^ 2 ≤ (2 * s) * L4'.card` and `T.card ≤ (2 * s) * deg_{L4'}(p)` for
  every `p ∈ U' i`.
- `H2`: Uniform sparsity for 16-role general-position minimum-degree four-point
  line cores under uniform sixteen-class anchor balance
  `∀ r : Fin 16, T.card ≤ 48 * s ^ 2 * |B_r| ^ 2`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Role-class minimum-degree core peeling: from a dense 16-role line family `L4`
with `T.card ^ 2 ≤ s * L4.card`, prune the four role classes `U i` down to subsets
`U' i ⊆ T \ B` (each point `p ∈ U' i` carrying witness colors `4i, 4i+1, 4i+2, 4i+3`)
and a subfamily `L4' ⊆ L4` with `T.card ^ 2 ≤ (2 * s) * L4'.card` in which every
line meets all four `U' i` and every `p ∈ U' i` lies on at least `T.card / (2 * s)`
lines of `L4'`. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ T B : Finset ℝ², B ⊆ T →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    ∀ c : ℝ² → Fin 16, ∀ L4 : Finset (AffineSubspace ℝ ℝ²),
    T.card ^ 2 ≤ s * L4.card →
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
      ∃ p : Fin 4 → ℝ², Function.Injective p ∧
        (∀ i, p i ∈ T \ B ∧ p i ∈ L) ∧
        ∀ i j, c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩) →
    ∃ U' : Fin 4 → Finset ℝ²,
      (∀ i, U' i ⊆ T \ B) ∧
      (∀ i, ∀ p ∈ U' i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩) ∧
      ∃ L4' ⊆ L4, T.card ^ 2 ≤ (2 * s) * L4'.card ∧
        (∀ L ∈ L4', ∀ i : Fin 4, ∃ p ∈ U' i, p ∈ L) ∧
        (∀ i : Fin 4, ∀ p ∈ U' i, T.card ≤ (2 * s) * (L4'.filter (fun L => p ∈ L)).card)

/-- Uniform sparsity for 16-role general-position minimum-degree four-point line
cores with all sixteen role-anchor classes balanced at scale `Θ(√|T|)`. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) →
    ∀ c : ℝ² → Fin 16,
    (∀ r : Fin 16, T.card ≤ 48 * s ^ 2 * (B.filter (fun a => c a = r)).card ^ 2) →
    ∀ U' : Fin 4 → Finset ℝ²,
      (∀ i, U' i ⊆ T \ B) →
      (∀ i, ∀ p ∈ U' i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩) →
      ∀ L4' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ L4', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
          (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
            ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
          ∀ i : Fin 4, ∃ p ∈ U' i, p ∈ L) →
        (∀ i : Fin 4, ∀ p ∈ U' i, T.card ≤ (2 * s) * (L4'.filter (fun L => p ∈ L)).card) →
        (2 * s) * L4'.card < T.card ^ 2

/-- The four role point classes determined by `c (W p 0) = 4 * i` are pairwise disjoint. -/
theorem role_classes_disjoint {W : ℝ² → Fin 4 → ℝ²} {c : ℝ² → Fin 16}
    {U' : Fin 4 → Finset ℝ²}
    (hrole : ∀ i, ∀ p ∈ U' i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩) :
    ∀ i k : Fin 4, i ≠ k → Disjoint (U' i) (U' k) := by
  intro i k hik
  apply Finset.disjoint_left.mpr
  intro p hpi hpk
  have h1 := hrole i p hpi 0
  have h2 := hrole k p hpk 0
  have heq : (⟨4 * i.1 + (0 : Fin 4).1, by omega⟩ : Fin 16) =
      ⟨4 * k.1 + (0 : Fin 4).1, by omega⟩ := h1.symm.trans h2
  have hval := congrArg Fin.val heq
  dsimp only at hval
  exact hik (Fin.ext (by omega))

/-- Every anchor line spanned by two distinct anchors `a, b ∈ B` contains at most
2 points of `T \ B`. -/
theorem anchor_line_sdiff_le_two {T B : Finset ℝ²}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ3⟩ := Finset.exists_subset_card_eq
    (by omega : 3 ≤ ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hZU : Z ⊆ T \ B := hZsub.trans (Finset.filter_subset _ _)
  have haZ : a ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 ha
  have hbZ : b ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 hb
  let Z5 : Finset ℝ² := insert a (insert b Z)
  have hZ5card : Z5.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haZ]),
      Finset.card_insert_of_notMem hbZ, hZ3]
  have hZ5sub : (Z5 : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
    rcases hx' with rfl | rfl | hxZ
    · exact Finset.mem_coe.mpr (hBT ha)
    · exact Finset.mem_coe.mpr (hBT hb)
    · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hZU hxZ)).1
  have hZ5col : Collinear ℝ (Z5 : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, ?_⟩
    intro x hx
    have hxL : x ∈ line[ℝ, a, b] := by
      have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
      rcases hx' with hxa | hxb | hxZ
      · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
      · exact (Finset.mem_filter.mp (hZsub hxZ)).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
  exact hnc (Z5 : Set ℝ²) hZ5sub Z5.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5card) hZ5col

/-- Any subset `V ⊆ T \ B` whose points each lie on an anchor line between two
distinct anchors in `B1 ⊆ B` and `B2 ⊆ B` satisfies `V.card ≤ 2 * B1.card * B2.card`. -/
theorem role_class_card_le_two_pair_mul {T B B1 B2 V : Finset ℝ²}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hB1 : B1 ⊆ B) (hB2 : B2 ⊆ B) (hV : V ⊆ T \ B)
    (hgen : ∀ p ∈ V, ∃ a ∈ B1, ∃ b ∈ B2, a ≠ b ∧ p ∈ line[ℝ, a, b]) :
    V.card ≤ 2 * B1.card * B2.card := by
  let pairs : Finset (ℝ² × ℝ²) := (B1 ×ˢ B2).filter (fun ab => ab.1 ≠ ab.2)
  have hsub : V ⊆ pairs.biUnion (fun ab => (T \ B).filter (fun p => p ∈ line[ℝ, ab.1, ab.2])) := by
    intro p hp
    obtain ⟨a, ha, b, hb, hab, hpL⟩ := hgen p hp
    exact Finset.mem_biUnion.mpr ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
      Finset.mem_filter.mpr ⟨hV hp, hpL⟩⟩
  calc
    V.card ≤ (pairs.biUnion (fun ab => (T \ B).filter (fun p => p ∈ line[ℝ, ab.1, ab.2]))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ ab ∈ pairs, ((T \ B).filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ab ∈ pairs, 2 := Finset.sum_le_sum fun ab hab => by
      obtain ⟨habP, hne⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp habP
      exact anchor_line_sdiff_le_two hnc hBT (hB1 ha) (hB2 hb) hne
    _ = pairs.card * 2 := by simp
    _ ≤ (B1 ×ˢ B2).card * 2 := Nat.mul_le_mul_right 2 (Finset.card_le_card (Finset.filter_subset _ _))
    _ = 2 * B1.card * B2.card := by rw [Finset.card_product]; ring

/-- In a nonempty four-partite minimum-degree core `(U', L4')` at anchor budget
`|B|^2 ≤ 3 * |T|`, every single one of the sixteen anchor role classes
`B_r = B.filter (fun a => c a = r)` satisfies `T.card ≤ 48 * s ^ 2 * |B_r| ^ 2`. -/
theorem sixteen_role_anchor_balance {s : ℕ} {T B : Finset ℝ²}
    (hTpos : 0 < T.card) (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) (hBsq : B.card ^ 2 ≤ 3 * T.card)
    {W : ℝ² → Fin 4 → ℝ²}
    (hW : ∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3])
    {c : ℝ² → Fin 16} {U' : Fin 4 → Finset ℝ²}
    (hU'sub : ∀ i, U' i ⊆ T \ B)
    (hrole : ∀ i, ∀ p ∈ U' i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩)
    {L4' : Finset (AffineSubspace ℝ ℝ²)} (hL4'ne : L4'.Nonempty)
    (hL4'prop : ∀ L ∈ L4', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ i : Fin 4, ∃ p ∈ U' i, p ∈ L)
    (hdeg : ∀ i : Fin 4, ∀ p ∈ U' i, T.card ≤ (2 * s) * (L4'.filter (fun L => p ∈ L)).card) :
    ∀ r : Fin 16, T.card ≤ 48 * s ^ 2 * (B.filter (fun a => c a = r)).card ^ 2 := by
  have hU'disj := role_classes_disjoint hrole
  have hU'ge : ∀ i : Fin 4, T.card ≤ (2 * s) * (U' i).card := by
    intro i
    obtain ⟨L0, hL0⟩ := hL4'ne
    let k : Fin 4 := if i = 0 then 1 else 0
    have hik : i ≠ k := by fin_cases i <;> simp [k]
    obtain ⟨q0, hq0Uk, _⟩ := (hL4'prop L0 hL0).2 k
    let star := L4'.filter (fun L => q0 ∈ L)
    have hstar : T.card ≤ (2 * s) * star.card := hdeg k q0 hq0Uk
    have hpick : ∀ L ∈ star, ∃ p ∈ U' i, p ∈ L := fun L hL =>
      (hL4'prop L (Finset.mem_filter.mp hL).1).2 i
    let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if hL : L ∈ star then Classical.choose (hpick L hL) else 0
    have hf_sub : star.image f ⊆ U' i := by
      intro p hp
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
      simpa [f, dif_pos hL] using (Classical.choose_spec (hpick L hL)).1
    have hf_inj : Set.InjOn f (star : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have h1 := Classical.choose_spec (hpick L1 hL1)
      have h2 := Classical.choose_spec (hpick L2 hL2)
      have hf1 : f L1 = Classical.choose (hpick L1 hL1) := dif_pos hL1
      have hf2 : f L2 = Classical.choose (hpick L2 hL2) := dif_pos hL2
      let p := f L1
      have hpUi : p ∈ U' i := by simpa [p, hf1] using h1.1
      have hpL1 : p ∈ L1 := by simpa [p, hf1] using h1.2
      have hpL2 : p ∈ L2 := by
        have : p = Classical.choose (hpick L2 hL2) := heq.trans hf2
        rw [this]; exact h2.2
      have hq0L1 : q0 ∈ L1 := (Finset.mem_filter.mp hL1).2
      have hq0L2 : q0 ∈ L2 := (Finset.mem_filter.mp hL2).2
      have hq0p : q0 ≠ p := fun h => Finset.disjoint_left.mp (hU'disj i k hik) hpUi (h ▸ hq0Uk)
      have e1 := OMA.R_Erdos101_erdos_101_R3_H2_R8.line_through
        (hL4'prop L1 (Finset.mem_filter.mp hL1).1).1 hq0L1 hpL1 hq0p
      have e2 := OMA.R_Erdos101_erdos_101_R3_H2_R8.line_through
        (hL4'prop L2 (Finset.mem_filter.mp hL2).1).1 hq0L2 hpL2 hq0p
      exact e1.symm.trans e2
    have hle : star.card ≤ (U' i).card := by
      rw [← Finset.card_image_of_injOn hf_inj]
      exact Finset.card_le_card hf_sub
    exact hstar.trans (Nat.mul_le_mul_left (2 * s) hle)
  intro r
  let i : Fin 4 := ⟨r.1 / 4, by omega⟩
  let Br : Finset ℝ² := B.filter (fun a => c a = r)
  have hT_le_BrB : T.card ≤ 4 * s * Br.card * B.card := by
    have hrem : r.1 % 4 = 0 ∨ r.1 % 4 = 1 ∨ r.1 % 4 = 2 ∨ r.1 % 4 = 3 := by omega
    have hUi_le : (U' i).card ≤ 2 * Br.card * B.card := by
      rcases hrem with h0 | h1 | h2 | h3
      · have hr0 : r = ⟨4 * i.1 + (0 : Fin 4).1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        refine role_class_card_le_two_pair_mul hnc hBT (Finset.filter_subset (fun a => c a = r) B)
          Finset.Subset.rfl (hU'sub i) (fun p hp => ?_)
        have hWp := hW p (hU'sub i hp)
        refine ⟨W p 0, Finset.mem_filter.mpr ⟨hWp.1 0, (hrole i p hp 0).trans hr0.symm⟩,
          W p 1, hWp.1 1, hWp.2.1, hWp.2.2.2.2.1⟩
      · have hr1 : r = ⟨4 * i.1 + (1 : Fin 4).1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have h := role_class_card_le_two_pair_mul hnc hBT Finset.Subset.rfl
          (Finset.filter_subset (fun a => c a = r) B) (hU'sub i) (fun p hp => ?_)
        · calc (U' i).card ≤ 2 * B.card * Br.card := h
            _ = 2 * Br.card * B.card := by ring
        · have hWp := hW p (hU'sub i hp)
          refine ⟨W p 0, hWp.1 0, W p 1,
            Finset.mem_filter.mpr ⟨hWp.1 1, (hrole i p hp 1).trans hr1.symm⟩,
            hWp.2.1, hWp.2.2.2.2.1⟩
      · have hr2 : r = ⟨4 * i.1 + (2 : Fin 4).1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        refine role_class_card_le_two_pair_mul hnc hBT (Finset.filter_subset (fun a => c a = r) B)
          Finset.Subset.rfl (hU'sub i) (fun p hp => ?_)
        have hWp := hW p (hU'sub i hp)
        refine ⟨W p 2, Finset.mem_filter.mpr ⟨hWp.1 2, (hrole i p hp 2).trans hr2.symm⟩,
          W p 3, hWp.1 3, hWp.2.2.1, hWp.2.2.2.2.2⟩
      · have hr3 : r = ⟨4 * i.1 + (3 : Fin 4).1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have h := role_class_card_le_two_pair_mul hnc hBT Finset.Subset.rfl
          (Finset.filter_subset (fun a => c a = r) B) (hU'sub i) (fun p hp => ?_)
        · calc (U' i).card ≤ 2 * B.card * Br.card := h
            _ = 2 * Br.card * B.card := by ring
        · have hWp := hW p (hU'sub i hp)
          refine ⟨W p 2, hWp.1 2, W p 3,
            Finset.mem_filter.mpr ⟨hWp.1 3, (hrole i p hp 3).trans hr3.symm⟩,
            hWp.2.2.1, hWp.2.2.2.2.2⟩
    have hge := hU'ge i
    calc
      T.card ≤ (2 * s) * (U' i).card := hge
      _ ≤ (2 * s) * (2 * Br.card * B.card) := Nat.mul_le_mul_left (2 * s) hUi_le
      _ = 4 * s * Br.card * B.card := by ring
  have hsq : T.card * T.card ≤ (48 * s ^ 2 * Br.card ^ 2) * T.card := by
    calc
      T.card * T.card ≤ (4 * s * Br.card * B.card) * (4 * s * Br.card * B.card) :=
        Nat.mul_le_mul hT_le_BrB hT_le_BrB
      _ = 16 * s ^ 2 * Br.card ^ 2 * B.card ^ 2 := by ring
      _ ≤ 16 * s ^ 2 * Br.card ^ 2 * (3 * T.card) := Nat.mul_le_mul_left _ hBsq
      _ = (48 * s ^ 2 * Br.card ^ 2) * T.card := by ring
  exact Nat.le_of_mul_le_mul_right hsq hTpos

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8.H2 := by
  intro h1 h2 s hs
  obtain ⟨N, hsparse⟩ := h2 s hs
  refine ⟨max N 1, ?_⟩
  intro T B hN hnc hBT hBsq W hW c L4 hL4
  by_contra hge
  push Not at hge
  have hN' : N ≤ T.card := (le_max_left N 1).trans hN
  have hTpos : 0 < T.card := (le_max_right N 1).trans hN
  have hL4_h1 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
      ∃ p : Fin 4 → ℝ², Function.Injective p ∧
        (∀ i, p i ∈ T \ B ∧ p i ∈ L) ∧
        ∀ i j, c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩ := fun L hL =>
    ⟨(hL4 L hL).1, (hL4 L hL).2.1, (hL4 L hL).2.2.2⟩
  obtain ⟨U', hU'sub, hrole, L4', hL4'sub, hL4'card, hL4'rain, hdeg⟩ :=
    h1 s hs T B hBT W c L4 hge hL4_h1
  have hL4'ne : L4'.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hL0 : L4'.card = 0 := by omega
    rw [hL0, mul_zero] at hL4'card
    have : 0 < T.card ^ 2 := by positivity
    omega
  have hL4'prop1 : ∀ L ∈ L4', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ i : Fin 4, ∃ p ∈ U' i, p ∈ L := fun L hL =>
    ⟨(hL4 L (hL4'sub hL)).1, hL4'rain L hL⟩
  have hbal := sixteen_role_anchor_balance hTpos hnc hBT hBsq hW hU'sub hrole hL4'ne hL4'prop1 hdeg
  have hL4'prop2 : ∀ L ∈ L4', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
        ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
      ∀ i : Fin 4, ∃ p ∈ U' i, p ∈ L := fun L hL =>
    ⟨(hL4 L (hL4'sub hL)).1, (hL4 L (hL4'sub hL)).2.1, (hL4 L (hL4'sub hL)).2.2.1, hL4'rain L hL⟩
  have hlt := hsparse T B hN' hnc hBT hBsq W hW c hbal U' hU'sub hrole L4' hL4'prop2 hdeg
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1
