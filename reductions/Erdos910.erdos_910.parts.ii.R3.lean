import FormalConjectures.ErdosProblems.«910»
import Mathlib

/-!
Erdős 910(ii), reduction 3. Every plane subset of small inductive dimension greater than
one has interior (the planar case of Engelking, *Dimension Theory*, Theorem 1.8.10).
We prove this for arbitrary subsets, then transport the connected subsets of a disk
to any Euclidean set containing such a planar subspace. The remaining cases distinguish
spaces containing a connected two-dimensional subset from those containing none.
-/

namespace OMA.R_Erdos910_erdos_910_parts_ii_R3

section

open Set TopologicalSpace
open scoped Pointwise

/-- Rational rectangles still form a basis after excluding finitely many endpoints. -/
theorem rect_basis (F : Finset ℚ) :
    IsTopologicalBasis {U : Set (ℝ × ℝ) | ∃ a b c d : ℚ,
      a ∉ F ∧ b ∉ F ∧ c ∉ F ∧ d ∉ F ∧ U = (Ioo (a : ℝ) (b : ℝ) ×ˢ Ioo (c : ℝ) (d : ℝ))} := by
  let B : Set (Set ℝ) := {I | ∃ a b : ℚ, a ∉ F ∧ b ∉ F ∧ I = Ioo (a : ℝ) b}
  have dense : Dense (range ((↑) : ℚ → ℝ) \ (((↑) : ℚ → ℝ) '' (F : Set ℚ))) :=
    Rat.denseRange_cast.sdiff_finite (F.finite_toSet.image _)
  have choose_between {x y : ℝ} (h : x < y) : ∃ q : ℚ, q ∉ F ∧ x < q ∧ (q : ℝ) < y := by
    obtain ⟨z, ⟨⟨q, rfl⟩, hn⟩, hx, hy⟩ := dense.exists_between h
    exact ⟨q, fun hq => hn ⟨q, hq, rfl⟩, hx, hy⟩
  have hB : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro I ⟨a, b, ha, hb, rfl⟩
      exact isOpen_Ioo
    · intro x V hx hV
      obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hx)
      obtain ⟨a, ha, hla, hax⟩ := choose_between hl
      obtain ⟨b, hb, hxb, hbu⟩ := choose_between hu
      exact ⟨Ioo (a : ℝ) b, ⟨a, b, ha, hb, rfl⟩, ⟨hax, hxb⟩,
        fun _ hz => hsub ⟨hla.trans hz.1, hz.2.trans hbu⟩⟩
  convert hB.prod hB using 1
  ext U
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    exact ⟨_, ⟨a, b, ha, hb, rfl⟩, _, ⟨c, d, hc, hd, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, _, ⟨c, d, hc, hd, rfl⟩, rfl⟩
    exact ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩

open Set TopologicalSpace Topology

private theorem interval_endpoint {u a b : ℝ} (hu : u ∈ frontier (Ioo a b)) :
    u = a ∨ u = b := by
  by_cases hab : a < b
  · simpa [frontier_Ioo hab] using hu
  · simp [Ioo_eq_empty_of_le (le_of_not_gt hab)] at hu

private theorem frontier_coordinate {a b c d : ℚ} {z : ℝ × ℝ}
    (hz : z ∈ frontier ((Ioo (a : ℝ) (b : ℝ) ×ˢ Ioo (c : ℝ) (d : ℝ)))) :
    (∃ x ∈ ({a,b,c,d} : Finset ℚ), z.1 = (x : ℝ)) ∨
    (∃ y ∈ ({a,b,c,d} : Finset ℚ), z.2 = (y : ℝ)) := by
  rw [frontier_prod_eq] at hz
  rcases hz with hy | hx
  · rcases interval_endpoint hy.2 with h | h
    · exact Or.inr ⟨c, by simp, h⟩
    · exact Or.inr ⟨d, by simp, h⟩
  · rcases interval_endpoint hx.1 with h | h
    · exact Or.inl ⟨a, by simp, h⟩
    · exact Or.inl ⟨b, by simp, h⟩

/-- Two rectangle boundaries with disjoint sets of endpoints meet only on the rational grid. -/
theorem rational_of_frontiers {a b c d e f g h : ℚ} {z : ℝ × ℝ}
    (he : e ∉ ({a,b,c,d} : Finset ℚ)) (hf : f ∉ ({a,b,c,d} : Finset ℚ))
    (hg : g ∉ ({a,b,c,d} : Finset ℚ)) (hh : h ∉ ({a,b,c,d} : Finset ℚ))
    (hz : z ∈ frontier ((Ioo (a : ℝ) (b : ℝ) ×ˢ Ioo (c : ℝ) (d : ℝ)))) (hz' : z ∈ frontier ((Ioo (e : ℝ) (f : ℝ) ×ˢ Ioo (g : ℝ) (h : ℝ)))) :
    ∃ x y : ℚ, z = ((x : ℝ), (y : ℝ)) := by
  have different {x y : ℚ} (hx : x ∈ ({a,b,c,d} : Finset ℚ))
      (hy : y ∈ ({e,f,g,h} : Finset ℚ)) : (x : ℝ) ≠ y := by
    intro eq
    obtain rfl : x = y := by exact_mod_cast eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact he hx
    · exact hf hx
    · exact hg hx
    · exact hh hx
  rcases frontier_coordinate hz with ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩ <;>
    rcases frontier_coordinate hz' with ⟨v, hv, hzv⟩ | ⟨v, hv, hzv⟩
  · exact (different hu hv (hzu.symm.trans hzv)).elim
  · exact ⟨u, v, Prod.ext hzu hzv⟩
  · exact ⟨v, u, Prod.ext hzv hzu⟩
  · exact (different hu hv (hzu.symm.trans hzv)).elim

/-- Each basic relative boundary has a clopen basis, giving the dimension bound. -/
theorem dimension_le_one_of_basis_frontiers
    {X : Type*} [TopologicalSpace X] (S : Set X) (B : Set (Set X))
    (hB : IsTopologicalBasis B)
    (refineB : ∀ U ∈ B, ∃ C : Set (Set X), IsTopologicalBasis C ∧
      ∀ V ∈ C, ∀ x ∈ S, x ∈ frontier U → x ∉ frontier V) :
    smallInductiveDimension S ≤ 1 := by
  apply (smallInductiveDimension_le_iff (n := 1)).2
  refine HasSmallInductiveDimensionLT.succ 1 _ (hB.isInducing IsInducing.subtypeVal) ?_
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨C, hC, separate⟩ := refineB U hU
  let T : Set S := frontier ((Subtype.val : S → X) ⁻¹' U)
  let j : T → X := fun x => x.val.val
  have hj : IsInducing j := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  apply hasSmallInductiveDimensionLT_one_iff.mpr
  apply (hC.isInducing hj).of_isOpen_of_subset (fun _ h => h.isOpen)
  rintro _ ⟨V, hV, rfl⟩
  apply isClopen_iff_frontier_eq_empty.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxU : j x ∈ frontier U := continuous_subtype_val.frontier_preimage_subset U x.property
  have hxV : j x ∈ frontier V := hj.continuous.frontier_preimage_subset V hx
  exact separate V hV (j x) x.val.property hxU hxV

/-- Every subspace of the plane missing the rational grid has dimension at most one. -/
theorem dim_grid_complement (S : Set (ℝ × ℝ))
    (hS : ∀ a b : ℚ, ((a : ℝ), (b : ℝ)) ∉ S) :
    smallInductiveDimension S ≤ 1 := by
  apply dimension_le_one_of_basis_frontiers S _ (rect_basis ∅)
  rintro _ ⟨a, b, c, d, _, _, _, _, rfl⟩
  refine ⟨_, rect_basis {a, b, c, d}, ?_⟩
  rintro _ ⟨e, f, g, h, he, hf, hg, hh, rfl⟩ z hz hzU hzV
  obtain ⟨p, q, rfl⟩ := rational_of_frontiers he hf hg hh hzU hzV
  exact hS p q hz

end

section

open Set Metric
open scoped Topology NNReal

/-- A tent function moves the prescribed image into the dense set while fixing earlier points. -/
theorem exists_lipschitz_bump (F : Finset (ℝ × ℝ)) (x y : ℝ × ℝ)
    (hx : x ∉ F) {D : Set (ℝ × ℝ)} (hD : Dense D) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ g : (ℝ × ℝ) → ℝ × ℝ, LipschitzWith ε g ∧ (∀ t, ‖g t‖ ≤ ε) ∧
      (∀ t ∈ F, g t = 0) ∧ y + g x ∈ D := by
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp F.finite_toSet.isClosed.isOpen_compl x hx
  let r := min s 1
  have hr : 0 < r := lt_min hs one_pos
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨z, hz, hzy⟩ := hD.exists_mem_open Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (mul_pos hε' hr) : (ball y ((ε : ℝ) * r)).Nonempty)
  let v := r⁻¹ • (z - y)
  have hv : ‖v‖ ≤ ε := by
    have hdist : ‖z - y‖ < (ε : ℝ) * r := by simpa [Metric.mem_ball, dist_eq_norm] using hzy
    rw [show ‖v‖ = ‖z - y‖ / r by simp [v, norm_smul, abs_of_pos hr, div_eq_inv_mul]]
    exact (div_le_iff₀ hr).2 hdist.le
  let w (t : ℝ × ℝ) := max (r - dist t x) 0
  have hw : LipschitzWith 1 w := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro t u
    have hdiff : r - dist t x - (r - dist u x) = dist u x - dist t x := by ring
    change |r - dist t x - (r - dist u x)| ≤ (1 : ℝ≥0) * dist t u
    rw [hdiff, NNReal.coe_one, one_mul, dist_comm t u]
    exact abs_dist_sub_le u t x
  refine ⟨fun t => w t • v, ?_, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro t u
    have hwtu : ‖w t - w u‖ ≤ dist t u := by simpa [Real.dist_eq] using hw.dist_le_mul t u
    rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm (ε : ℝ)]
    exact mul_le_mul hwtu hv (norm_nonneg _) dist_nonneg
  · intro t
    have hw1 : ‖w t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ dist_nonneg).trans (min_le_right _ _)) zero_le_one
    rw [norm_smul]
    exact (mul_le_mul hw1 hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro t ht
    have hfar : s ≤ dist t x := le_of_not_gt fun h => (hball h) ht
    have hzero : w t = 0 := max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans hfar))
    simp [hzero]
  · have hwx : w x = r := by simp [w, max_eq_left hr.le]
    simpa [hwx, v, smul_smul, hr.ne'] using hz

open Set
open scoped BigOperators NNReal

/-- Interpolate successively with summable Lipschitz constants. Later terms vanish on earlier points. -/
theorem grid_interpolation_sequence {D : Set (ℝ × ℝ)} (x : ℕ → ℝ × ℝ)
    (hx : Function.Injective x)
    (hbump : ∀ (F : Finset (ℝ × ℝ)) (u y : ℝ × ℝ), u ∉ F → ∀ ε : ℝ≥0, 0 < ε →
      ∃ b : (ℝ × ℝ) → (ℝ × ℝ), LipschitzWith ε b ∧ (∀ t, ‖b t‖ ≤ ε) ∧
        (∀ t ∈ F, b t = 0) ∧ y + b u ∈ D) :
    ∃ g : ℕ → (ℝ × ℝ) → (ℝ × ℝ), (∀ n, LipschitzWith ((1 / 2 : ℝ≥0) ^ (n + 2)) (g n)) ∧
      (∀ n t, ‖g n t‖ ≤ ↑((1 / 2 : ℝ≥0) ^ (n + 2))) ∧
      ∀ i, x i + ∑' n, g n (x i) ∈ D := by
  classical
  let F (n : ℕ) := (Finset.range n).image x
  have hF (n : ℕ) : x n ∉ F n := by
    rintro hn
    obtain ⟨m, hm, hmn⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_range.mp hm).ne (hx hmn)
  let δ (n : ℕ) := (1 / 2 : ℝ≥0) ^ (n + 2)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let b (n : ℕ) (s : (ℝ × ℝ) → (ℝ × ℝ)) :=
    (hbump (F n) (x n) (x n + s (x n)) (hF n) (δ n) (hδ n)).choose
  have hb (n : ℕ) (s : (ℝ × ℝ) → (ℝ × ℝ)) :
      LipschitzWith (δ n) (b n s) ∧ (∀ t, ‖b n s t‖ ≤ δ n) ∧
      (∀ t ∈ F n, b n s t = 0) ∧ x n + s (x n) + b n s (x n) ∈ D :=
    (hbump (F n) (x n) (x n + s (x n)) (hF n) (δ n) (hδ n)).choose_spec
  let s : ℕ → (ℝ × ℝ) → (ℝ × ℝ) :=
    Nat.rec 0 (fun n a => a + b n a)
  let g (n : ℕ) := b n (s n)
  refine ⟨g, fun n => (hb n (s n)).1, fun n => (hb n (s n)).2.1, ?_⟩
  have hsum (n : ℕ) (t : ℝ × ℝ) : ∑ k ∈ Finset.range n, g k t = s n t := by
    induction n with
    | zero => simp [s]
    | succ n ih => rw [Finset.sum_range_succ, ih]; rfl
  intro i
  have halt : ∀ n ∉ Finset.range (i + 1), g n (x i) = 0 := by
    intro n hn
    have hi : i < n := by simp at hn; omega
    exact (hb n (s n)).2.2.1 _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  rw [tsum_eq_sum halt, Finset.sum_range_succ, hsum, ← add_assoc]
  exact (hb i (s i)).2.2.2

open Set
open scoped NNReal

/-- The sum differs from the identity by a map with Lipschitz constant at most one half. -/
theorem perturb_homeomorph (g : ℕ → (ℝ × ℝ) → (ℝ × ℝ))
    (hlip : ∀ n, LipschitzWith ((1 / 2 : ℝ≥0) ^ (n + 2)) (g n))
    (hbound : ∀ n x, ‖g n x‖ ≤ (1 / 2 : ℝ) ^ (n + 2)) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x, h x = x + ∑' n, g n x := by
  have geometric : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) (1 / 2) := by
    have h := hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ 2)
    norm_num at h
    simpa [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  have hs (x) : Summable fun n => g n x := geometric.summable.of_norm_bounded (fun n => hbound n x)
  let F (x : ℝ × ℝ) := x + ∑' n, g n x
  let A := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have approximation : ApproximatesLinearOn F (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) univ (1 / 2) := by
    intro x _ y _
    change ‖(x + ∑' n, g n x) - (y + ∑' n, g n y) - (x-y)‖ ≤ _ * ‖x-y‖
    rw [show (x + ∑' n, g n x) - (y + ∑' n, g n y) - (x-y) =
        (∑' n, g n x) - ∑' n, g n y by abel, ← (hs x).tsum_sub (hs y)]
    apply tsum_of_norm_bounded (geometric.mul_right ‖x-y‖)
    intro n
    simpa [dist_eq_norm] using (hlip n).dist_le_mul x y
  have small : Subsingleton (ℝ × ℝ) ∨
      (1 / 2 : ℝ≥0) < ‖(A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖₊⁻¹ := by
    right
    norm_num [A]
  exact ⟨approximation.toHomeomorph F small, fun _ => rfl⟩


/-- An ambient homeomorphism takes every point of the rational grid into the dense set. -/
theorem move_rational_grid {D : Set (ℝ × ℝ)} (hD : Dense D) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ a b : ℚ, h ((a : ℝ), (b : ℝ)) ∈ D := by
  classical
  let e : ℕ ≃ (ℚ × ℚ) := Classical.choice inferInstance
  let x (n : ℕ) : ℝ × ℝ := (((e n).1 : ℝ), ((e n).2 : ℝ))
  have hx : Function.Injective x := by
    intro i j h
    apply e.injective
    apply Prod.ext
    · have h₁ : ((e i).1 : ℝ) = ((e j).1 : ℝ) := congrArg Prod.fst h
      exact_mod_cast h₁
    · have h₂ : ((e i).2 : ℝ) = ((e j).2 : ℝ) := congrArg Prod.snd h
      exact_mod_cast h₂
  obtain ⟨g, hlip, hbound, hinterp⟩ := grid_interpolation_sequence x hx
    (fun F u y hu ε hε => exists_lipschitz_bump F u y hu hD ε hε)
  obtain ⟨h, hformula⟩ := perturb_homeomorph g hlip (by simpa using hbound)
  refine ⟨h, fun a b => ?_⟩
  obtain ⟨n, hn⟩ := e.surjective (a,b)
  have hxn : x n = ((a : ℝ),(b : ℝ)) := by simp [x, hn]
  rw [← hxn, hformula]
  exact hinterp n

end

section

open Set TopologicalSpace

theorem transfer_lt {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : HasSmallInductiveDimensionLT X n) : HasSmallInductiveDimensionLT Y n := by
  induction n generalizing X Y with
  | zero =>
    have hX := hasSmallInductiveDimensionLT_zero_iff.mp h
    exact hasSmallInductiveDimensionLT_zero_iff.mpr ⟨fun y => hX.false (e.symm y)⟩
  | succ n ih =>
    cases h with
    | succ _ B hB hf =>
      refine .succ n (Set.image e '' B) (hB.isQuotientMap e.isQuotientMap e.isOpenMap) ?_
      rintro _ ⟨U, hU, rfl⟩
      exact ih ((e.image (frontier U)).trans (.setCongr (e.image_frontier U))) (hf U hU)

theorem transfer_le_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : smallInductiveDimension X ≤ 1) : smallInductiveDimension Y ≤ 1 :=
  smallInductiveDimension_le_iff.mpr (transfer_lt e (smallInductiveDimension_le_iff.mp h))

end

section

open Set

/-- A planar set with empty interior can be moved off the rational grid. -/
theorem planar_interior_of_dimension_gt_one
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : 1 < smallInductiveDimension S) :
    (interior S).Nonempty := by
  by_contra! hempty
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
  have hd : Dense (e '' S)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← e.image_interior, hempty, image_empty]
  obtain ⟨h, hgrid⟩ := move_rational_grid hd
  let g := e.trans h.symm
  have avoids (a b : ℚ) : ((a : ℝ), (b : ℝ)) ∉ g '' S := by
    rintro ⟨x, hx, heq⟩
    have he : e x = h ((a : ℝ), (b : ℝ)) := by simpa [g] using congrArg h heq
    exact hgrid a b ⟨x, hx, he⟩
  exact hS.not_ge (transfer_le_one (g.image S).symm (dim_grid_complement _ avoids))

end

section

open Set Topology
open scoped Cardinal

/-- A homeomorphism onto a subspace transports distinct nontrivial connected sets injectively. -/
theorem many_connected_of_homeomorph {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {X T : Set α} {S : Set β} (h : S ≃ₜ T) (hTX : T ⊆ X)
    (hmany : 𝔠 < Cardinal.mk {U : Set β | U ⊆ S ∧ IsConnected U ∧ U.Nontrivial}) :
    𝔠 < Cardinal.mk {V : Set α | V ⊆ X ∧ IsConnected V ∧ V.Nontrivial} := by
  let f (z : S) : α := h z
  have fi : Function.Injective f := Subtype.val_injective.comp h.injective
  have fc : Continuous f := continuous_subtype_val.comp h.continuous
  let P (U : Set β) := (Subtype.val : S → β) ⁻¹' U
  have back (U : Set β) (hU : U ⊆ S) : Subtype.val '' P U = U := by
    dsimp only [P]; rw [Subtype.image_preimage_coe, inter_eq_right.mpr hU]
  let F : {U : Set β | U ⊆ S ∧ IsConnected U ∧ U.Nontrivial} →
      {V : Set α | V ⊆ X ∧ IsConnected V ∧ V.Nontrivial} := fun ⟨U, hU, hc, hn⟩ => by
    have hnt : (P U).Nontrivial := by
      obtain ⟨a, ha, b, hb, hab⟩ := hn
      exact ⟨⟨a, hU ha⟩, ha, ⟨b, hU hb⟩, hb, fun he => hab (congrArg Subtype.val he)⟩
    have hpre : IsPreconnected (P U) := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [back U hU]
      exact hc.2
    refine ⟨f '' P U, ?_, (show IsConnected (P U) from ⟨hnt.nonempty, hpre⟩).image f fc.continuousOn,
      hnt.image fi⟩
    rintro _ ⟨s, _, rfl⟩
    exact hTX (h s).property
  apply hmany.trans_le (Cardinal.mk_le_of_injective (f := F) ?_)
  rintro ⟨U, hU, hcU, hnU⟩ ⟨V, hV, hcV, hnV⟩ hUV
  have heq : f '' P U = f '' P V := congrArg Subtype.val hUV
  have hUV' := fi.image_injective heq
  exact Subtype.ext ((back _ hU).symm.trans
    ((congrArg (Set.image Subtype.val) hUV').trans (back _ hV)))

end

/- The comb construction below is adapted from Marcus Buffett's merged proof
`proofs/Erdos910.erdos_910.parts.ii.R1.H1.lean`. A choice of teeth in an interval
gives a connected subset of a disk, and its tooth tips recover that choice. -/
section
open scoped Cardinal
variable {n : ℕ}

lemma coord (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) (s u : ℝ) :
    (x + s • EuclideanSpace.single i (1:ℝ) + u • EuclideanSpace.single j (1:ℝ)) k =
      x k + s * (if k = i then 1 else 0) + u * (if k = j then 1 else 0) := by
  simp

/-- The comb with spine positions in `S`: a union of connected sets through `x`. -/
lemma comb_spec (X : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (hδ : 0 < δ) (i j : Fin n) (hij : i ≠ j)
    (hX : ∀ s ∈ Set.Icc (0:ℝ) δ, ∀ u ∈ Set.Icc (0:ℝ) δ,
      x + s • EuclideanSpace.single i (1:ℝ) + u • EuclideanSpace.single j (1:ℝ) ∈ X)
    (S : Set ℝ) (hS : S ⊆ Set.Icc 0 δ) :
    let f : ℝ → ℝ → EuclideanSpace ℝ (Fin n) := fun s u =>
      x + s • EuclideanSpace.single i (1:ℝ) + u • EuclideanSpace.single j (1:ℝ)
    let spine := (fun t => f t 0) '' Set.Icc 0 δ
    let C := ⋃₀ (insert spine ((fun s => spine ∪ (f s) '' Set.Icc 0 δ) '' S))
    (C ⊆ X ∧ IsConnected C ∧ C.Nontrivial) ∧
      ∀ s ∈ Set.Icc (0:ℝ) δ, (f s δ ∈ C ↔ s ∈ S) := by
  intro f spine C
  have hspine : IsConnected spine :=
    (isConnected_Icc hδ.le).image _ (by fun_prop)
  have hx : x ∈ spine := ⟨0, ⟨le_rfl, hδ.le⟩, by simp [f]⟩
  have htooth : ∀ s, IsConnected ((f s) '' Set.Icc 0 δ) := fun s =>
    (isConnected_Icc hδ.le).image _ (by fun_prop)
  have hmeet : ∀ s ∈ Set.Icc (0:ℝ) δ, (spine ∩ (f s) '' Set.Icc 0 δ).Nonempty := fun s hs =>
    ⟨f s 0, ⟨s, hs, rfl⟩, ⟨0, ⟨le_rfl, hδ.le⟩, rfl⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨T, hT, hpT⟩ := hp
    rcases hT with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hpT
      exact hX t ht 0 ⟨le_rfl, hδ.le⟩
    · rcases hpT with ⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩
      · exact hX t ht 0 ⟨le_rfl, hδ.le⟩
      · exact hX s (hS hs) u hu
  · refine ⟨⟨x, spine, Set.mem_insert _ _, hx⟩, ?_⟩
    refine isPreconnected_sUnion x _ ?_ ?_
    · rintro T (rfl | ⟨s, hs, rfl⟩)
      · exact hx
      · exact Or.inl hx
    · rintro T (rfl | ⟨s, hs, rfl⟩)
      · exact hspine.isPreconnected
      · exact IsPreconnected.union' (hmeet s (hS hs)) hspine.isPreconnected (htooth s).isPreconnected
  · refine ⟨f 0 0, ⟨spine, Set.mem_insert _ _, 0, ⟨le_rfl, hδ.le⟩, rfl⟩,
      f δ 0, ⟨spine, Set.mem_insert _ _, δ, ⟨hδ.le, le_rfl⟩, rfl⟩, ?_⟩
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
    simp only [f, coord] at this
    simp at this
    exact hδ.ne' this
  · intro s hs
    constructor
    · rintro ⟨T, hT, hpT⟩
      have hnot : f s δ ∉ spine := by
        rintro ⟨t, -, ht⟩
        have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) ht
        simp only [f, coord, if_neg hij.symm] at this
        simp at this
        exact hδ.ne' this
      rcases hT with rfl | ⟨s', hs', rfl⟩
      · exact absurd hpT hnot
      · rcases hpT with hp | ⟨u, -, hu⟩
        · exact absurd hp hnot
        · have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hu
          simp only [f, coord, if_neg hij] at this
          simp at this
          exact this ▸ hs'
    · intro hsS
      exact ⟨_, Or.inr ⟨s, hsS, rfl⟩, Or.inr ⟨δ, ⟨hδ.le, le_rfl⟩, rfl⟩⟩

theorem many_combs (X : Set (EuclideanSpace ℝ (Fin n))) (hn : 2 ≤ n)
    (hint : (interior X).Nonempty) :
    2 ^ 𝔠 ≤ Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  set δ : ℝ := r / 3 with hδdef
  have hδ : 0 < δ := by positivity
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hX : ∀ s ∈ Set.Icc (0:ℝ) δ, ∀ u ∈ Set.Icc (0:ℝ) δ,
      x + s • EuclideanSpace.single i (1:ℝ) + u • EuclideanSpace.single j (1:ℝ) ∈ X := by
    intro s hs u hu
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc ‖s • EuclideanSpace.single i (1:ℝ) + u • EuclideanSpace.single j (1:ℝ)‖
        ≤ ‖s • EuclideanSpace.single i (1:ℝ)‖ + ‖u • EuclideanSpace.single j (1:ℝ)‖ :=
          norm_add_le _ _
      _ = |s| + |u| := by simp [norm_smul]
      _ ≤ δ + δ := by
          rw [abs_of_nonneg hs.1, abs_of_nonneg hu.1]; exact add_le_add hs.2 hu.2
      _ < r := by rw [hδdef]; linarith
  have key := fun (T : Set (Set.Icc (0:ℝ) δ)) =>
    comb_spec X x δ hδ i j hij hX (Subtype.val '' T) (by rintro _ ⟨t, -, rfl⟩; exact t.2)
  let Φ : Set (Set.Icc (0:ℝ) δ) → {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} := fun T => ⟨_, (key T).1⟩
  have hΦ : Function.Injective Φ := by
    intro T₁ T₂ h
    have h' := congrArg Subtype.val h
    ext t
    have e₁ := (key T₁).2 t.1 t.2
    have e₂ := (key T₂).2 t.1 t.2
    simp only [Φ] at h'
    rw [h'] at e₁
    have := e₁.symm.trans e₂
    simpa [Subtype.val_injective.mem_set_image] using this
  calc 2 ^ 𝔠 = Cardinal.mk (Set (Set.Icc (0:ℝ) δ)) := by
        rw [Cardinal.mk_set, Cardinal.mk_Icc_real hδ]
    _ ≤ _ := Cardinal.mk_le_of_injective hΦ
end

open scoped Cardinal

/-- In the plane the family has the exact cardinality asked for by Erdős in 1944. -/
theorem planar_cardinality (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : 1 < smallInductiveDimension S) :
    Cardinal.mk {V : Set (EuclideanSpace ℝ (Fin 2)) |
      V ⊆ S ∧ IsConnected V ∧ V.Nontrivial} = 2 ^ 𝔠 := by
  refine le_antisymm ?_ (many_combs S (by decide) (planar_interior_of_dimension_gt_one S hS))
  have e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
  calc
    _ ≤ Cardinal.mk (Set (EuclideanSpace ℝ (Fin 2))) := Cardinal.mk_set_le _
    _ = 2 ^ 𝔠 := by
      rw [Cardinal.mk_set, Cardinal.mk_congr e.toEquiv, Cardinal.mk_prod]
      simp [Cardinal.mk_real, Cardinal.continuum_mul_self]

/-- A planar subspace of dimension greater than one already supplies all the required subsets. -/
theorem many_of_planar_piece {n : ℕ} {X T : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hTX : T ⊆ X) (e : S ≃ₜ T)
    (hT : 1 < smallInductiveDimension T) :
    𝔠 < Cardinal.mk {V : Set (EuclideanSpace ℝ (Fin n)) |
      V ⊆ X ∧ IsConnected V ∧ V.Nontrivial} := by
  have hS : 1 < smallInductiveDimension S :=
    lt_of_not_ge (fun h => hT.not_ge (transfer_le_one e h))
  apply many_connected_of_homeomorph e hTX
  rw [planar_cardinality S hS]
  exact Cardinal.cantor 𝔠

/-- The intrinsic dimension-two case after removing all planar witnesses. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X →
    smallInductiveDimension X = 2 →
    (¬ ∃ (T : Set (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin 2))),
      T ⊆ X ∧ 1 < smallInductiveDimension T ∧ Nonempty (S ≃ₜ T)) →
    𝔠 < Cardinal.mk {V : Set (EuclideanSpace ℝ (Fin n)) |
      V ⊆ X ∧ IsConnected V ∧ V.Nontrivial}

/-- The remaining spaces with no connected subset of dimension exactly two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X →
    1 < smallInductiveDimension X →
    (¬ ∃ (T : Set (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin 2))),
      T ⊆ X ∧ 1 < smallInductiveDimension T ∧ Nonempty (S ≃ₜ T)) →
    (¬ ∃ T : Set (EuclideanSpace ℝ (Fin n)), T ⊆ X ∧ IsConnected T ∧ smallInductiveDimension T = 2) →
    𝔠 < Cardinal.mk {V : Set (EuclideanSpace ℝ (Fin n)) |
      V ⊆ X ∧ IsConnected V ∧ V.Nontrivial}

theorem main : H1 → H2 → type_of% @Erdos910.erdos_910.parts.ii := by
  intro h1 h2 n X hc hd
  by_cases hp : ∃ (T : Set (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin 2))),
      T ⊆ X ∧ 1 < smallInductiveDimension T ∧ Nonempty (S ≃ₜ T)
  · obtain ⟨T, S, hTX, hT, ⟨e⟩⟩ := hp
    exact many_of_planar_piece hTX e hT
  by_cases hcrit : ∃ T : Set (EuclideanSpace ℝ (Fin n)), T ⊆ X ∧ IsConnected T ∧ smallInductiveDimension T = 2
  · obtain ⟨T, hTX, hcT, hdT⟩ := hcrit
    apply many_connected_of_homeomorph (Homeomorph.refl T) hTX (h1 n T hcT hdT ?_)
    rintro ⟨V, S, hVT, hdV, e⟩
    exact hp ⟨V, S, hVT.trans hTX, hdV, e⟩
  · exact h2 n X hc hd hp hcrit

end OMA.R_Erdos910_erdos_910_parts_ii_R3
