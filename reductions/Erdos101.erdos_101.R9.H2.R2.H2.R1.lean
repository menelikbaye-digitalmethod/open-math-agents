import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2

/-!
A pair of centers with many common high-degree neighbors gives two coordinate
directions. Moving the centers to infinity puts those neighbors at intersections
of three-point rows and columns, with a loss of at most four incidences per point.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1

open scoped Classical

/-- Average ordered pairs of distinct neighbors over the bucket to find two
centers with a common neighborhood of positive density. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α : Type) (V B : Finset α) (C : α → α → Prop),
      N ≤ V.card → B ⊆ V → c * V.card ≤ B.card →
      (∀ x ∈ B, c * V.card ≤ (V.filter (C x)).card) →
      ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ ∃ S ⊆ B, δ * V.card ≤ S.card ∧
        ∀ x ∈ S, C x u ∧ C x v

/-- Use the line through the two centers as the line at infinity, and use
their directions for the coordinate axes. At most four points disappear.
Through a surviving point at most four old lines lose a point at infinity. -/
def H2 : Prop :=
  let I := fun (w x : Fin 3 → ℝ) => w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = 0
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ (V W S : Finset (Fin 3 → ℝ)) (u v : Fin 3 → ℝ) (D : ℕ),
    (∀ x ∈ V, x ≠ 0) →
    (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ t : ℝ, x ≠ t • y) →
    (∀ w, w ≠ 0 → (V.filter (I w)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧ (V.filter (I w)).card = 4) →
    (∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    u ∈ V → v ∈ V → u ≠ v → S ⊆ V →
    (∀ x ∈ S, (∃ w ∈ W, I w u ∧ I w x) ∧ (∃ w ∈ W, I w v ∧ I w x)) →
    (∀ x ∈ S, D ≤ (W.filter (fun w => I w x)).card) →
    ∃ P L T : Finset (ℝ × ℝ), P.card ≤ V.card ∧ V.card ≤ P.card + 4 ∧
      S.card ≤ T.card + 4 ∧ T ⊆ P ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l, (P.filter (J l)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (J l)).card = 4) ∧
      ∀ p ∈ T, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3 ∧
        D ≤ (L.filter (fun l => J l p)).card + 4

/-- Affine extremal problem restricted to intersections of three-point rows
and three-point columns. Bound the number of these intersections that lie
on a positive linear number of four-point graphs of affine functions. -/
def H3 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ P L T : Finset (ℝ × ℝ),
    M ≤ P.card → T ⊆ P →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    (∀ p ∈ T, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3 ∧
      a * P.card ≤ (L.filter (fun l => J l p)).card) →
    (T.card : ℝ) ≤ a * P.card

/-- The other three points on each block through x form disjoint triples. -/
lemma card_neighbors {α β : Type} (V : Finset α) (W : Finset β) (I : β → α → Prop)
    (hfour : ∀ w ∈ W, (V.filter (I w)).card = 4)
    (huniq : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ w ∈ W, ∀ z ∈ W,
      I w u → I w v → I z u → I z v → w = z) {x : α} (hx : x ∈ V) :
    (V.filter (fun y => y ≠ x ∧ ∃ w ∈ W, I w x ∧ I w y)).card =
      3 * (W.filter (fun w => I w x)).card := by
  classical
  let A := W.filter (fun w => I w x)
  let others := fun w => (V.filter (I w)).erase x
  have hdisj : (A : Set β).PairwiseDisjoint others := by
    intro w hw z hz hwz
    apply Finset.disjoint_left.mpr
    intro y hyw hyz
    obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hyw
    obtain ⟨hyV, hwy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hwW, hwx⟩ := Finset.mem_filter.mp hw
    obtain ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
    exact hwz (huniq y hyV x hx hyx w hwW z hzW hwy hwx
      (Finset.mem_filter.mp (Finset.mem_erase.mp hyz).2).2 hzx)
  have htriple : ∀ w ∈ A, (others w).card = 3 := by
    intro w hw
    obtain ⟨hwW, hwx⟩ := Finset.mem_filter.mp hw
    dsimp only [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, hwx⟩), hfour w hwW]
  have hunion : V.filter (fun y => y ≠ x ∧ ∃ w ∈ W, I w x ∧ I w y) =
      A.biUnion others := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, A, others]
    constructor
    · rintro ⟨hy, hyx, w, hw, hwx, hwy⟩
      exact ⟨w, ⟨hw, hwx⟩, hyx, hy, hwy⟩
    · rintro ⟨w, ⟨hw, hwx⟩, hyx, hy, hwy⟩
      exact ⟨hy, hyx, w, hw, hwx, hwy⟩
  rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl htriple]
  simp [A, mul_comm]

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9_H2_R2.H2 := by
  intro hpair hchart hgrid ε c _ hc
  obtain ⟨δ, hδ, N, hcenters⟩ := hpair c hc
  let a := min c δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : 2 * a ≤ c := by dsimp [a]; linarith [min_le_left c δ]
  have had : 2 * a ≤ δ := by dsimp [a]; linarith [min_le_right c δ]
  obtain ⟨M, hsparse⟩ := hgrid a ha
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / a)
  refine ⟨max N (max (M + 4) K), ?_⟩
  intro V W B D hsize hzero hind hcap hfour hnorm _ _ hBV hB hD _ _ hdeg
  have hN : N ≤ V.card := (le_max_left ..).trans hsize
  have hMK := (le_max_right N (max (M + 4) K)).trans hsize
  have hM := (le_max_left (M + 4) K).trans hMK
  have hKV := (le_max_right (M + 4) K).trans hMK
  have hlarge : 4 < a * V.card := by
    have hk : (K : ℝ) ≤ V.card := by exact_mod_cast hKV
    have hl := (div_lt_iff₀ ha).mp hK
    linarith [mul_le_mul_of_nonneg_left hk ha.le]
  let I := fun (w x : Fin 3 → ℝ) => w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = 0
  have huniq : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ w ∈ W, ∀ z ∈ W,
      I w u → I w v → I z u → I z v → w = z := by
    intro u hu v hv huv w hw z hz hwu hwv hzu hzv
    by_contra hwz
    obtain ⟨t, ht⟩ := R_Erdos101_erdos_101_R9_H2_R2.central_plane_unique_of_indep_pair
      (hzero v hv) (hind u hu v hv huv) (hfour z hz).1 hwu hwv hzu hzv
    exact hnorm w hw z hz hwz t ht
  let C := fun x y => y ≠ x ∧ ∃ w ∈ W, I w x ∧ I w y
  let neighbors := fun x => @Finset.filter _ (C x) (fun _ => Classical.propDecidable _) V
  have hneighbors : ∀ x ∈ B, c * V.card ≤ (neighbors x).card := by
    intro x hx
    have hcard := card_neighbors V W I (fun w hw => (hfour w hw).2) huniq (hBV hx)
    have heq : neighbors x = V.filter (fun y => y ≠ x ∧ ∃ w ∈ W, I w x ∧ I w y) := by
      ext y
      simp only [neighbors, C, Finset.mem_filter]
    have hcN : (neighbors x).card = 3 * (W.filter (fun w => I w x)).card := by
      rw [heq]
      convert hcard using 3
    have hd : D ≤ (W.filter (fun w => I w x)).card := (hdeg x hx).1
    apply hD.trans
    exact_mod_cast (show D ≤ (neighbors x).card by omega)
  obtain ⟨u, hu, v, hv, huv, S, hSB, hS, hsee⟩ :=
    hcenters _ V B C hN hBV hB hneighbors
  have hsee' : ∀ x ∈ S, (∃ w ∈ W, I w u ∧ I w x) ∧ (∃ w ∈ W, I w v ∧ I w x) := by
    intro x hx
    obtain ⟨⟨_, w, hw, hwx, hwu⟩, ⟨_, z, hz, hzx, hzv⟩⟩ := hsee x hx
    exact ⟨⟨w, hw, hwu, hwx⟩, z, hz, hzv, hzx⟩
  obtain ⟨P, L, T, hPV, hVP, hST, hTP, hcol, hrow, hline, hL, hT⟩ :=
    hchart V W S u v D hzero hind hcap hfour hnorm hu hv huv (hSB.trans hBV)
      hsee' (fun x hx => (hdeg x (hSB hx)).1)
  have hscale : a * (P.card : ℝ) ≤ a * V.card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hPV) ha.le
  have htv := hsparse P L T (by omega) hTP hcol hrow hline hL (by
    intro p hp
    obtain ⟨hx, hy, hd⟩ := hT p hp
    refine ⟨hx, hy, ?_⟩
    have hd' := Nat.cast_le (α := ℝ).mpr hd
    push_cast at hd'
    linarith [mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg V.card)])
  have hst := Nat.cast_le (α := ℝ).mpr hST
  push_cast at hst
  exfalso
  linarith [mul_le_mul_of_nonneg_right had (Nat.cast_nonneg V.card)]

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1
