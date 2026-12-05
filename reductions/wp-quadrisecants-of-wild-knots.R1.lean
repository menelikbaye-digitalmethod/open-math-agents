import OMAStatements.S_wp_quadrisecants_of_wild_knots

-- Reduction wp-quadrisecants-of-wild-knots.R1 of Quadrisecants of Wild Knots

/-!
Infinite-Collinear-Subset and Straight-Segment Quadrisecant Theorems, and Rectifiability Split

Proves unconditionally:
1. Infinite Collinear Subset Theorem (`infinite_quadrisecants_of_collinear_infinite`): for any
   subset `K ⊆ ℝ³`, if `K` contains an infinite collinear subset `S`, then `quadrisecants K` is
   infinite (fixing three distinct points `T ⊆ S` of `T.card = 3` and mapping each `x ∈ S \ T`
   injectively to the collinear `4`-element subset `insert x T ⊆ K`).
2. Straight-Segment Wild-Knot Theorem (`collinear_segment`, `infinite_segment_of_ne`,
   `infinite_quadrisecants_of_segment_subset`): any knot image `Set.range k` containing a
   non-degenerate straight line segment `segment ℝ a b` (`a ≠ b`) — including Fox-Artin and
   polyhedral-arc wild knot constructions — automatically admits infinitely many quadrisecants.
3. Compactness (`isCompact_knot_range`): `Set.range k` is compact for every topological embedding
   `k : Circle → Space`.

Splits the remaining nowhere-linear wild knots (`IsCompact (Set.range k)`, every collinear subset
of `Set.range k` is finite, and `Set.range k` contains no non-degenerate line segment) by
`1`-dimensional Hausdorff measure `μH[1] (Set.range k)`:
* `H1`: Finite-length (rectifiable) nowhere-linear wild knots (`μH[1] (Set.range k) < ⊤`).
* `H2`: Infinite-length (unrectifiable) nowhere-linear wild knots (`μH[1] (Set.range k) = ⊤`).
-/

namespace OMA.R_wp_quadrisecants_of_wild_knots_R1

open MeasureTheory Set OMA.S_wp_quadrisecants_of_wild_knots
open scoped ENNReal

/-- Any set `K ⊆ Space` containing an infinite collinear subset `S` has infinitely many
quadrisecants. -/
private lemma infinite_quadrisecants_of_collinear_infinite {K S : Set Space}
    (hSK : S ⊆ K) (hcol : Collinear ℝ S) (hSinf : S.Infinite) :
    (quadrisecants K).Infinite := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := hSinf.exists_subset_card_eq 3
  have hinj : InjOn (fun x : Space => insert x T) (S \ (↑T : Set Space)) := by
    intro x hx y _ hxy
    dsimp only at hxy
    have hx_mem : x ∈ insert y T := by
      rw [← hxy]
      exact Finset.mem_insert_self x T
    rcases Finset.mem_insert.mp hx_mem with hxeq | hxT
    · exact hxeq
    · exact absurd (Finset.mem_coe.mpr hxT) hx.2
  have hmaps : MapsTo (fun x : Space => insert x T) (S \ (↑T : Set Space)) (quadrisecants K) := by
    intro x hx
    have hx_not : x ∉ T := fun h => hx.2 (Finset.mem_coe.mpr h)
    have hsubS : (↑(insert x T) : Set Space) ⊆ S := by
      rw [Finset.coe_insert]
      exact Set.insert_subset_iff.mpr ⟨hx.1, hTS⟩
    exact ⟨by rw [Finset.card_insert_of_notMem hx_not, hTcard],
      hsubS.trans hSK, Collinear.subset hsubS hcol⟩
  exact infinite_of_injOn_mapsTo hinj hmaps (hSinf.sdiff T.finite_toSet)

/-- Every closed segment `segment ℝ a b` in `Space` is collinear over `ℝ`. -/
private lemma collinear_segment (a b : Space) : Collinear ℝ (segment ℝ a b) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  rw [segment_eq_image'] at hp
  rcases hp with ⟨t, -, htp⟩
  refine ⟨t, ?_⟩
  change p = t • (b - a) + a
  rw [← htp, add_comm]

/-- Every non-degenerate closed segment `segment ℝ a b` (`a ≠ b`) in `Space` is infinite. -/
private lemma infinite_segment_of_ne {a b : Space} (hab : a ≠ b) :
    (segment ℝ a b).Infinite := by
  let f : ℕ → Space := fun n => (1 - ((n : ℝ) + 1)⁻¹) • a + ((n : ℝ) + 1)⁻¹ • b
  have hf_eq : ∀ n : ℕ, f n = a + ((n : ℝ) + 1)⁻¹ • (b - a) := by
    intro n
    dsimp only [f]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hf_inj : Function.Injective f := by
    intro m n hmn
    rw [hf_eq m, hf_eq n] at hmn
    have hsmul : ((m : ℝ) + 1)⁻¹ • (b - a) = ((n : ℝ) + 1)⁻¹ • (b - a) :=
      add_left_cancel hmn
    have hsub : (((m : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹) • (b - a) = 0 := by
      rw [sub_smul, hsmul, sub_self]
    rcases smul_eq_zero.mp hsub with hdiff | hba
    · have hinv : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := sub_eq_zero.mp hdiff
      have hadd : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_inj.mp hinv
      have hcast : (m : ℝ) = (n : ℝ) := by linarith
      exact Nat.cast_inj.mp hcast
    · exact absurd (sub_eq_zero.mp hba).symm hab
  have hf_mem : ∀ n : ℕ, f n ∈ segment ℝ a b := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht_nn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := inv_nonneg.mpr hpos.le
    have hprod : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ hpos.ne'
    have ht1_nn : (0 : ℝ) ≤ 1 - ((n : ℝ) + 1)⁻¹ := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨1 - ((n : ℝ) + 1)⁻¹, ((n : ℝ) + 1)⁻¹, ht1_nn, ht_nn, sub_add_cancel 1 _, rfl⟩
  exact infinite_of_injective_forall_mem hf_inj hf_mem

/-- Any set `K ⊆ Space` containing a non-degenerate straight segment `segment ℝ a b` (`a ≠ b`)
admits infinitely many quadrisecants. -/
private lemma infinite_quadrisecants_of_segment_subset {K : Set Space} {a b : Space}
    (hab : a ≠ b) (hseg : segment ℝ a b ⊆ K) :
    (quadrisecants K).Infinite :=
  infinite_quadrisecants_of_collinear_infinite hseg (collinear_segment a b)
    (infinite_segment_of_ne hab)

/-- The image of a topological embedding `k : Circle → Space` is compact. -/
private lemma isCompact_knot_range {k : Circle → Space} (hk : Topology.IsEmbedding k) :
    IsCompact (Set.range k) :=
  isCompact_range hk.continuous

/-- Dichotomy for `ℝ≥0∞`: `¬ x < ⊤` implies `x = ⊤`. -/
private lemma ennreal_eq_top_of_not_lt_top {x : ℝ≥0∞} (h : ¬ x < ⊤) : x = ⊤ :=
  top_unique (not_lt.mp h)

/-- Quadrisecants of finite-length (rectifiable) nowhere-linear wild knots in `ℝ³`. -/
def H1 : Prop :=
  ∀ k : Circle → Space, Topology.IsEmbedding k →
    ¬ IsTame (Set.range k) →
    IsCompact (Set.range k) →
    (∀ S : Set Space, S ⊆ Set.range k → Collinear ℝ S → S.Finite) →
    (∀ a b : Space, a ≠ b → ¬ (segment ℝ a b ⊆ Set.range k)) →
    μH[1] (Set.range k) < ⊤ →
    (quadrisecants (Set.range k)).Infinite

/-- Quadrisecants of infinite-length (unrectifiable) nowhere-linear wild knots in `ℝ³`. -/
def H2 : Prop :=
  ∀ k : Circle → Space, Topology.IsEmbedding k →
    ¬ IsTame (Set.range k) →
    IsCompact (Set.range k) →
    (∀ S : Set Space, S ⊆ Set.range k → Collinear ℝ S → S.Finite) →
    (∀ a b : Space, a ≠ b → ¬ (segment ℝ a b ⊆ Set.range k)) →
    μH[1] (Set.range k) = ⊤ →
    (quadrisecants (Set.range k)).Infinite

theorem main : H1 → H2 → type_of% @OMA.S_wp_quadrisecants_of_wild_knots.main := by
  intro h1 h2 k hk hwild
  by_cases hseg_ex : ∃ a b : Space, a ≠ b ∧ segment ℝ a b ⊆ Set.range k
  · rcases hseg_ex with ⟨a, b, hab, hseg⟩
    exact infinite_quadrisecants_of_segment_subset hab hseg
  · by_cases hcol_ex : ∃ S : Set Space, S ⊆ Set.range k ∧ Collinear ℝ S ∧ S.Infinite
    · rcases hcol_ex with ⟨S, hSK, hcol, hSinf⟩
      exact infinite_quadrisecants_of_collinear_infinite hSK hcol hSinf
    · have hno_seg : ∀ a b : Space, a ≠ b → ¬ (segment ℝ a b ⊆ Set.range k) :=
        fun a b hab hsub => hseg_ex ⟨a, b, hab, hsub⟩
      have hcol_fin : ∀ S : Set Space, S ⊆ Set.range k → Collinear ℝ S → S.Finite := by
        intro S hSK hcol
        by_contra hSinf
        exact hcol_ex ⟨S, hSK, hcol, hSinf⟩
      have hcomp : IsCompact (Set.range k) := isCompact_knot_range hk
      by_cases hlen : μH[1] (Set.range k) < ⊤
      · exact h1 k hk hwild hcomp hcol_fin hno_seg hlen
      · exact h2 k hk hwild hcomp hcol_fin hno_seg (ennreal_eq_top_of_not_lt_top hlen)

end OMA.R_wp_quadrisecants_of_wild_knots_R1
