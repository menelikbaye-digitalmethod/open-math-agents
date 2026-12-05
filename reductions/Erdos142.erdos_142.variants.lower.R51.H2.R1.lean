import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51

/-! A maximum packing of three-term progressions partitions an extremal set
into the points covered by the packing and a set to which Roth bounds apply. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1

open Erdos142 Filter Real

/-- A quantitative Roth bound on the points left outside a maximal packing. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (∀ a d : ℕ, 0 < d → ¬ {a, a + d, a + 2 * d} ⊆ A) →
    (A.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ 3

/-- Bound the number of disjoint triples whose union avoids a long progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ),
      (∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}) →
      (F : Set (Finset ℕ)).PairwiseDisjoint id → F.biUnion id ⊆ Finset.Icc 1 N →
      (F.biUnion id : Set ℕ).IsAPOfLengthFree k →
      (F.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ 3

/-- Every nonempty edge meets the union of a maximum matching. -/
lemma exists_matching (G : Finset (Finset ℕ)) :
    ∃ F ⊆ G, (F : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ T ∈ G, T.Nonempty → ¬ Disjoint T (F.biUnion id) := by
  classical
  let candidates := G.powerset.filter fun F : Finset (Finset ℕ) =>
    (F : Set (Finset ℕ)).PairwiseDisjoint id
  have mem_candidates (F : Finset (Finset ℕ)) :
      F ∈ candidates ↔ F ⊆ G ∧ (F : Set (Finset ℕ)).PairwiseDisjoint id := by
    simp [candidates]
  have hempty : ∅ ∈ candidates := (mem_candidates _).2 ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨F, hF, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨hFG, hpair⟩ := (mem_candidates F).1 hF
  refine ⟨F, hFG, hpair, ?_⟩
  rintro T hTG ⟨x, hx⟩ hd
  have hnew : T ∉ F := fun hT => Finset.disjoint_left.mp hd hx
    (Finset.mem_biUnion.mpr ⟨T, hT, hx⟩)
  have hinsert : insert T F ∈ candidates := by
    apply (mem_candidates _).2
    refine ⟨Finset.insert_subset hTG hFG, ?_⟩
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hpair, fun U hU _ => (Finset.disjoint_biUnion_right _ _ _).mp hd U hU⟩
  have hle := hmax _ hinsert
  rw [Finset.card_insert_of_notMem hnew] at hle
  omega

lemma extremal_bound {k N : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ x) : (r k N : ℝ) ≤ x := by
  have hnat : r k N ≤ ⌊x⌋₊ := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le'
    rintro _ ⟨A, hA, hf, rfl⟩
    exact Nat.le_floor (h A hA hf)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hx)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51.H2 := by
  intro hRoth hTiled
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRoth, hTiled k hk hres, hlog.eventually_ge_atTop 4] with N hR hT hL
  change 4 ≤ log (N : ℝ) at hL
  have hpos : 0 < log (N : ℝ) := by linarith
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  apply extremal_bound (by positivity)
  intro A hA hf
  classical
  let G := A.powerset.filter fun T => ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}
  have mem_edges (T : Finset ℕ) : T ∈ G ↔ T ⊆ A ∧
      ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d} := by simp [G]
  obtain ⟨F, hFG, hpair, hmeet⟩ := exists_matching G
  let B := F.biUnion id
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨T, hT, hxt⟩ := Finset.mem_biUnion.mp hx
    exact ((mem_edges T).1 (hFG hT)).1 hxt
  have htriples := fun T hT => ((mem_edges T).1 (hFG hT)).2
  have hfree : (B : Set ℕ).IsAPOfLengthFree k := fun T hT hAP => hf T (hT.trans hBA) hAP
  have h₂ := hT F htriples hpair (hBA.trans hA) hfree
  have h₁ : ((A \ B).card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ 3 := by
    apply hR _ (Finset.sdiff_subset.trans hA)
    intro a d hd hsub
    let T : Finset ℕ := {a, a + d, a + 2 * d}
    have hTG : T ∈ G := (mem_edges _).2 ⟨hsub.trans Finset.sdiff_subset, a, d, hd, rfl⟩
    apply hmeet T hTG ⟨a, by simp [T]⟩
    exact Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).2
  have hsizeNat : B.card ≤ F.card * 3 := by
    apply Finset.card_biUnion_le_card_mul
    intro T hT
    obtain ⟨a, d, _, rfl⟩ := htriples T hT
    exact Finset.card_le_three
  have hsize : (B.card : ℝ) ≤ (F.card : ℝ) * 3 := by exact_mod_cast hsizeNat
  have hcard : ((A \ B).card : ℝ) + B.card = A.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hBA
  calc
    (A.card : ℝ) ≤ 4 * ((N : ℝ) / log (N : ℝ) ^ 3) := by linarith
    _ ≤ (N : ℝ) / log (N : ℝ) ^ 2 := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) by positivity) (sub_nonneg.mpr hL)]

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1
