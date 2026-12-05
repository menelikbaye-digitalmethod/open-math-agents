import OMAReductions.R_Erdos651_erdos_651_variants_subexponential_R1
import Mathlib

/-!
# Valtr's Projection Inequality for Higher-Dimensional Erdős–Szekeres Numbers

We prove `OMA.R_Erdos651_erdos_651_variants_subexponential_R1.H2`:
`∀ k n : ℕ, 3 ≤ k → Erdos651.f (k + 1) n ≤ Erdos651.f k n`.

Following Valtr (1996) and Erdős–Szekeres (1935):
1. For any `k ≥ 2` and `N ∈ cardSet k n`, every finite general-position set `X ⊆ ℝ^(k+1)`
   of cardinality `≥ N` projects linearly along a generic moment-curve direction
   `v(t) = (1, t, t^2, ..., t^k)` avoiding the finitely many proper difference subspaces
   `vectorSpan ℝ Y` (`Y ⊆ X`, `2 ≤ Y.card ≤ k + 1`) to a general-position set in `ℝ^k` of the
   same cardinality. Lifting a convex-independent `n`-subset yields `N ∈ cardSet (k + 1) n`.
2. To ensure `cardSet k n` is nonempty (so `Nat.sInf` is antitone), we prove the planar
   Erdős–Szekeres cap–cup theorem (`(cardSet 2 n).Nonempty`) and propagate nonemptiness
   to all `k ≥ 2` by induction using the projection step.
-/

namespace Erdos651H2

open Finset Erdos651
open scoped EuclideanGeometry

private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/- ### Part 1: Generic moment-curve direction avoiding finitely many proper subspaces -/

private lemma z0 {k : ℕ} (W : Submodule ℝ (E (k + 1)))
    (hW : W ≠ ⊤) : ∃ φ : E (k + 1) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ W ≤ LinearMap.ker φ := by
  have hlt : W < ⊤ := lt_top_iff_ne_top.mpr hW
  obtain ⟨v, _, hv⟩ : ∃ v ∈ (⊤ : Submodule ℝ (E (k + 1))), v ∉ W :=
    SetLike.exists_of_lt hlt
  obtain ⟨φ, hφv, hφW⟩ := Submodule.exists_le_ker_of_notMem hv
  refine ⟨φ, ?_, hφW⟩
  intro h0
  rw [h0] at hφv
  exact hφv rfl

private noncomputable def q4 (k : ℕ) (t : ℝ) : E (k + 1) :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun i => t ^ (i : ℕ))

private lemma w3 (k : ℕ) (t : ℝ) (i : Fin (k + 1)) :
    q4 k t i = t ^ (i : ℕ) := rfl

private lemma q2 {k : ℕ} (φ : E (k + 1) →ₗ[ℝ] ℝ) :
    ∃ P : Polynomial ℝ, (φ ≠ 0 → P ≠ 0) ∧ ∀ t : ℝ, φ (q4 k t) = P.eval t := by
  let b := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  let P : Polynomial ℝ := ∑ i : Fin (k + 1), Polynomial.C (φ (b i)) * Polynomial.X ^ (i : ℕ)
  refine ⟨P, ?_, ?_⟩
  · intro hφ hP0
    apply hφ
    apply b.toBasis.ext
    intro i
    have q31 : P.coeff (i : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
    dsimp only [P] at q31
    rw [Polynomial.finsetSum_coeff] at q31
    have q62 : (∑ j : Fin (k + 1), (Polynomial.C (φ (b j)) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ)) =
        φ (b i) := by
      rw [sum_eq_single i]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hji
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hi; exact absurd (mem_univ i) hi
    rw [q62] at q31
    simpa using q31
  · intro t
    have hmv : q4 k t = ∑ i : Fin (k + 1), (t ^ (i : ℕ)) • b i := by
      ext j
      change t ^ (j : ℕ) = (∑ i : Fin (k + 1), (t ^ (i : ℕ)) • b i).ofLp j
      rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single j]
      · simp [b, EuclideanSpace.basisFun_apply]
      · intro i _ hij
        simp [b, EuclideanSpace.basisFun_apply, hij.symm]
      · intro hj; exact absurd (mem_univ j) hj
    rw [hmv, map_sum]
    simp only [P, map_smul, smul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_congr rfl fun i _ => mul_comm _ _

private lemma q0 {k : ℕ} {ι : Type*}
    (I : Finset ι) (W : ι → Submodule ℝ (E (k + 1))) (hW : ∀ i ∈ I, W i ≠ ⊤) :
    ∃ t : ℝ, ∀ i ∈ I, q4 k t ∉ W i := by
  classical
  choose φ hφne hφker using fun (i : I) => z0 (W i.1) (hW i.1 i.2)
  choose P hPne hPeval using fun (i : I) => q2 (φ i)
  let Q : Polynomial ℝ := ∏ i : I, P i
  have q63 : Q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hPne i (hφne i)
  have q64 : {t : ℝ | Q.eval t = 0}.Finite := by
    refine (Q.roots.toFinset.finite_toSet).subset ?_
    intro t ht
    rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots q63]
    exact ht
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff q64).nonempty
  refine ⟨t, fun i hi hmem => ?_⟩
  have hQt : Q.eval t ≠ 0 := by simpa using ht.2
  have hPW : (P ⟨i, hi⟩).eval t = 0 := by
    rw [← hPeval ⟨i, hi⟩]
    exact hφker ⟨i, hi⟩ hmem
  apply hQt
  rw [Polynomial.eval_prod]
  exact prod_eq_zero (mem_univ ⟨i, hi⟩) hPW

/- ### Part 2: Explicit linear projection with kernel `ℝ ∙ q4 k t` -/

private noncomputable def z4 (k : ℕ) (t : ℝ) : E (k + 1) →ₗ[ℝ] E k where
  toFun x := (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
    x j.succ - x 0 * t ^ ((j : ℕ) + 1)
  map_add' x y := by ext j; simp; ring
  map_smul' c x := by ext j; simp; ring

private lemma z3 {k : ℕ} {t : ℝ} {x : E (k + 1)} :
    z4 k t x = 0 ↔ x = (x 0) • q4 k t := by
  constructor
  · intro hx
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [w3]
    · intro j
      have hj := congrFun (congrArg WithLp.ofLp hx) j
      simp only [z4, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_zero, Pi.zero_apply] at hj
      change x j.succ - x 0 * t ^ ((j : ℕ) + 1) = 0 at hj
      simp only [PiLp.smul_apply, smul_eq_mul, w3, Fin.val_succ]
      linarith
  · intro hx
    ext j
    simp only [z4, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_zero, Pi.zero_apply]
    change x j.succ - x 0 * t ^ ((j : ℕ) + 1) = 0
    have h1 := congrFun (congrArg WithLp.ofLp hx) j.succ
    have h0 := congrFun (congrArg WithLp.ofLp hx) 0
    simp only [PiLp.smul_apply, smul_eq_mul, w3, Fin.val_succ, Fin.val_zero, pow_zero,
      mul_one] at h1 h0
    linarith

private lemma w2 {k : ℕ} {Y : Finset (E (k + 1))} (hY : Y.card ≤ k + 1) :
    vectorSpan ℝ (Y : Set (E (k + 1))) ≠ ⊤ := by
  classical
  intro htop
  have h2 : Module.finrank ℝ (vectorSpan ℝ (Y : Set (E (k + 1)))) = k + 1 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · rw [coe_empty, vectorSpan_empty, finrank_bot] at h2; omega
  · have h1 : Module.finrank ℝ (vectorSpan ℝ (Y : Set (E (k + 1)))) ≤ Y.card - 1 := by
      have hcard : Y.card = (Y.card - 1) + 1 := by
        have := card_pos.mpr ⟨y₀, hy₀⟩; omega
      have hle := finrank_vectorSpan_image_finset_le ℝ (id : E (k + 1) → E (k + 1)) Y hcard
      rw [image_id] at hle
      exact hle
    omega

private lemma cardSet_subset_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : cardSet k n ⊆ cardSet (k + 1) n := by
  classical
  intro N hN X hX hcard
  let q65 : Finset (Finset (E (k + 1))) := X.powerset.filter (fun Y => Y.card ≤ k + 1)
  have q66 : ∀ Y ∈ q65, vectorSpan ℝ (Y : Set (E (k + 1))) ≠ ⊤ := fun Y hY =>
    w2 (mem_filter.mp hY).2
  obtain ⟨t, ht⟩ := q0 q65 (fun Y => vectorSpan ℝ (Y : Set (E (k + 1)))) q66
  have q19 : ∀ Y ⊆ X, Y.card ≤ k + 1 → q4 k t ∉ vectorSpan ℝ (Y : Set (E (k + 1))) := by
    intro Y hYX hYc
    exact ht Y (mem_filter.mpr ⟨mem_powerset.mpr hYX, hYc⟩)
  let L := z4 k t
  have q67 : Set.InjOn L (X : Set (E (k + 1))) := by
    intro x hx y hy hxy
    by_contra hne
    have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsm := z3.mp h0
    have q10 : (x - y) 0 ≠ 0 := by
      intro h0'
      rw [h0', zero_smul] at hsm
      exact hne (sub_eq_zero.mp hsm)
    have q20 : x - y ∈ vectorSpan ℝ (({x, y} : Finset (E (k + 1))) : Set (E (k + 1))) := by
      have hx' : x ∈ (({x, y} : Finset (E (k + 1))) : Set (E (k + 1))) := by simp
      have hy' : y ∈ (({x, y} : Finset (E (k + 1))) : Set (E (k + 1))) := by simp
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx' hy'
    have q21 : q4 k t ∈ vectorSpan ℝ (({x, y} : Finset (E (k + 1))) : Set (E (k + 1))) := by
      have : q4 k t = ((x - y) 0)⁻¹ • (x - y) := by
        calc q4 k t = (1 : ℝ) • q4 k t := (one_smul _ _).symm
          _ = (((x - y) 0)⁻¹ * (x - y) 0) • q4 k t := by rw [inv_mul_cancel₀ q10]
          _ = ((x - y) 0)⁻¹ • ((x - y) 0 • q4 k t) := mul_smul _ _ _
          _ = ((x - y) 0)⁻¹ • (x - y) := by rw [← hsm]
      rw [this]
      exact Submodule.smul_mem _ _ q20
    have q45 : ({x, y} : Finset (E (k + 1))) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have q32 : ({x, y} : Finset (E (k + 1))).card ≤ k + 1 := by
      have := card_pair hne; omega
    exact q19 {x, y} q45 q32 q21
  have hgp : IsInGeneralPosition (X.image L) := by
    intro Z hZ hZc
    let Y := X.filter (fun p => L p ∈ Z)
    have hYX : Y ⊆ X := filter_subset _ _
    have hYZ : Y.image L = Z := by
      ext q
      simp only [mem_image, mem_filter, Y]
      constructor
      · rintro ⟨p, ⟨_, hpZ⟩, rfl⟩; exact hpZ
      · intro hqZ
        obtain ⟨p, hpX, rfl⟩ := mem_image.mp (hZ hqZ)
        exact ⟨p, ⟨hpX, hqZ⟩, rfl⟩
    have hYcard : Y.card = Z.card := by
      rw [← hYZ, card_image_of_injOn (q67.mono (by exact_mod_cast hYX))]
    rw [affineIndependent_iff]
    intro s w hw q62 i hi
    -- Pull back s ⊆ Z to sY ⊆ Y via inverse of L on Y
    have q46 : ∀ z : ↥(Z : Set (E k)), z.1 ∈ Y.image L := fun z => by
      rw [hYZ]; exact z.2
    let f : ↥(Z : Set (E k)) → E (k + 1) := fun z =>
      (mem_image.mp (q46 z)).choose
    have q33 : ∀ z : ↥(Z : Set (E k)), f z ∈ Y := fun z =>
      (mem_image.mp (q46 z)).choose_spec.1
    have q68 : ∀ z : ↥(Z : Set (E k)), L (f z) = z.1 := fun z =>
      (mem_image.mp (q46 z)).choose_spec.2
    let v : E (k + 1) := ∑ z ∈ s, w z • f z
    have q47 : L v = 0 := by
      dsimp only [v]
      rw [map_sum]
      have q34 : (∑ z ∈ s, L (w z • f z)) = ∑ z ∈ s, w z • z.1 := by
        refine sum_congr rfl fun z _ => ?_
        rw [map_smul, q68 z]
      rw [q34]
      exact q62
    have q69 := z3.mp q47
    have hvs : v ∈ vectorSpan ℝ (Y : Set (E (k + 1))) := by
      rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · simp [v]
      · have q48 : v = ∑ z ∈ s, w z • (f z - f z₀) := by
          dsimp only [v]
          simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hw, zero_smul, sub_zero]
        rw [q48]
        refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (q33 z) (q33 z₀)
    have hc0 : v 0 = 0 := by
      by_contra hne
      have hmv : q4 k t ∈ vectorSpan ℝ (Y : Set (E (k + 1))) := by
        have : q4 k t = (v 0)⁻¹ • v := by
          calc q4 k t = (1 : ℝ) • q4 k t := (one_smul _ _).symm
            _ = ((v 0)⁻¹ * v 0) • q4 k t := by rw [inv_mul_cancel₀ hne]
            _ = (v 0)⁻¹ • (v 0 • q4 k t) := mul_smul _ _ _
            _ = (v 0)⁻¹ • v := by rw [← q69]
        rw [this]
        exact Submodule.smul_mem _ _ hvs
      exact q19 Y hYX (hYcard.trans_le hZc) hmv
    have q49 : ∑ z ∈ s, w z • f z = 0 := by
      change v = 0
      rw [q69, hc0, zero_smul]
    have q70 : AffineIndependent ℝ ((↑) : ↥(Y : Set (E (k + 1))) → E (k + 1)) :=
      hX Y hYX (by omega)
    let e : ↥(Z : Set (E k)) → ↥(Y : Set (E (k + 1))) := fun z => ⟨f z, q33 z⟩
    have q35 : Function.Injective e := by
      intro z1 z2 heq
      apply Subtype.ext
      have h1 : f z1 = f z2 := congrArg Subtype.val heq
      rw [← q68 z1, ← q68 z2, h1]
    have q50 : AffineIndependent ℝ (fun z : ↥(Z : Set (E k)) => f z) :=
      q70.comp_embedding ⟨e, q35⟩
    exact affineIndependent_iff.mp q50 s w hw q49 i hi
  have hcard' : N ≤ (X.image L).card := by
    rw [card_image_of_injOn q67]
    exact hcard
  obtain ⟨Z, hZsub, hZcard, hZconv⟩ := hN (X.image L) hgp hcard'
  let Y := X.filter (fun p => L p ∈ Z)
  have hYX : Y ⊆ X := filter_subset _ _
  have hYZ : Y.image L = Z := by
    ext q
    simp only [mem_image, mem_filter, Y]
    constructor
    · rintro ⟨p, ⟨_, hpZ⟩, rfl⟩; exact hpZ
    · intro hqZ
      obtain ⟨p, hpX, rfl⟩ := mem_image.mp (hZsub hqZ)
      exact ⟨p, ⟨hpX, hqZ⟩, rfl⟩
  have hYcard : Y.card = n := by
    rw [← hZcard, ← hYZ, card_image_of_injOn (q67.mono (by exact_mod_cast hYX))]
  refine ⟨Y, hYX, hYcard, ?_⟩
  intro s y hy
  have hyZ : L y.1 ∈ Z := (mem_filter.mp y.2).2
  let sZ : Set ↥(Z : Set (E k)) :=
    (fun p : ↥(Y : Set (E (k + 1))) => (⟨L p.1, (mem_filter.mp p.2).2⟩ : ↥(Z : Set (E k)))) '' s
  have q51 : L y.1 ∈ convexHull ℝ ((↑) '' sZ) := by
    have h1 := Set.mem_image_of_mem L.toAffineMap hy
    rw [AffineMap.image_convexHull] at h1
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨⟨L p.1, (mem_filter.mp p.2).2⟩, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpEq⟩ := hZconv sZ ⟨L y.1, hyZ⟩ q51
  have hpy : p = y := Subtype.ext (q67 (hYX p.2) (hYX y.2) (congrArg Subtype.val hpEq))
  exact hpy ▸ hp

/- ### Part 3: Planar Erdős–Szekeres theorem (`(cardSet 2 n).Nonempty`) -/

private lemma v2 (X : Finset (E 2)) :
    ∃ u : E 2, u ≠ 0 ∧ Set.InjOn (fun p : E 2 => inner ℝ p u) (X : Set (E 2)) := by
  classical
  have q52 : ∀ pq ∈ X.offDiag, LinearMap.ker (innerSL ℝ (pq.1 - pq.2)).toLinearMap ≠ ⊤ := by
    intro pq hpq htop
    have hne : pq.1 - pq.2 ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp hpq).2.2
    have hmem : pq.1 - pq.2 ∈ LinearMap.ker (innerSL ℝ (pq.1 - pq.2)).toLinearMap := by
      rw [htop]; trivial
    have h0 : inner ℝ (pq.1 - pq.2) (pq.1 - pq.2) = 0 := hmem
    exact hne (inner_self_eq_zero.mp h0)
  obtain ⟨t, ht⟩ := q0 X.offDiag
    (fun pq => LinearMap.ker (innerSL ℝ (pq.1 - pq.2)).toLinearMap) q52
  refine ⟨q4 1 t, ?_, ?_⟩
  · intro h0
    have := congrFun (congrArg WithLp.ofLp h0) 0
    simp [w3] at this
  · intro x hx y hy hxy
    dsimp only at hxy
    by_contra hne
    have hmem : q4 1 t ∈ LinearMap.ker (innerSL ℝ (x - y)).toLinearMap := by
      change inner ℝ (x - y) (q4 1 t) = 0
      rw [inner_sub_left, hxy, sub_self]
    exact ht (x, y) (mem_offDiag.mpr ⟨hx, hy, hne⟩) hmem

private def v4 (pts : List (ℝ × ℝ)) : Prop :=
  pts.Pairwise (fun a b => a.1 < b.1) ∧
  ∀ i : ℕ, (h : i + 2 < pts.length) →
    (pts[i + 1].2 - pts[i].2) / (pts[i + 1].1 - pts[i].1) <
    (pts[i + 2].2 - pts[i + 1].2) / (pts[i + 2].1 - pts[i + 1].1)

private def w4 (pts : List (ℝ × ℝ)) : Prop :=
  pts.Pairwise (fun a b => a.1 < b.1) ∧
  ∀ i : ℕ, (h : i + 2 < pts.length) →
    (pts[i + 2].2 - pts[i + 1].2) / (pts[i + 2].1 - pts[i + 1].1) <
    (pts[i + 1].2 - pts[i].2) / (pts[i + 1].1 - pts[i].1)

private lemma v0 {pts : List (ℝ × ℝ)} (hcup : v4 pts)
    {i j : ℕ} (hi : i < j) (hj : j + 1 < pts.length) :
    (pts[i + 1].2 - pts[i].2) / (pts[i + 1].1 - pts[i].1) <
    (pts[j + 1].2 - pts[j].2) / (pts[j + 1].1 - pts[j].1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : i = j
    · subst hij; exact hcup.2 i hj
    · exact (ih (by omega) (by omega)).trans (hcup.2 j hj)

private lemma q3 {pts : List (ℝ × ℝ)} (hp : pts.Pairwise (fun a b => a.1 < b.1))
    {i j : ℕ} (hij : i < j) (hj : j < pts.length) :
    pts[i].1 < pts[j].1 :=
  List.pairwise_iff_getElem.mp hp i j (by omega) hj hij

private lemma v1 {pts : List (ℝ × ℝ)} (hcup : v4 pts)
    {i : ℕ} (hi : i < pts.length) :
    ∃ m : ℝ, ∀ j : ℕ, (hj : j < pts.length) → j ≠ i →
      pts[i].2 + m * (pts[j].1 - pts[i].1) < pts[j].2 := by
  have q11 : ∀ r : ℕ, (hr : r + 1 < pts.length) → 0 < pts[r + 1].1 - pts[r].1 := fun r hr =>
    sub_pos.mpr (q3 hcup.1 (Nat.lt_succ_self r) hr)
  -- Pick m strictly between left slope (if i > 0) and right slope (if i + 1 < pts.length)
  obtain ⟨m, hmL, hmR⟩ : ∃ m : ℝ,
      (∀ h0 : 0 < i, (pts[i].2 - pts[i - 1].2) / (pts[i].1 - pts[i - 1].1) < m) ∧
      (∀ h1 : i + 1 < pts.length, m < (pts[i + 1].2 - pts[i].2) / (pts[i + 1].1 - pts[i].1)) := by
    by_cases h0 : 0 < i
    · by_cases h1 : i + 1 < pts.length
      · have hlt : (pts[i].2 - pts[i - 1].2) / (pts[i].1 - pts[i - 1].1) <
            (pts[i + 1].2 - pts[i].2) / (pts[i + 1].1 - pts[i].1) := by
          have := hcup.2 (i - 1) (by omega)
          simpa [Nat.sub_add_cancel h0, show i - 1 + 2 = i + 1 by omega] using this
        refine ⟨((pts[i].2 - pts[i - 1].2) / (pts[i].1 - pts[i - 1].1) +
                 (pts[i + 1].2 - pts[i].2) / (pts[i + 1].1 - pts[i].1)) / 2,
          fun _ => by linarith, fun _ => by linarith⟩
      · refine ⟨(pts[i].2 - pts[i - 1].2) / (pts[i].1 - pts[i - 1].1) + 1,
          fun _ => by linarith, fun h => absurd h h1⟩
    · by_cases h1 : i + 1 < pts.length
      · refine ⟨(pts[i + 1].2 - pts[i].2) / (pts[i + 1].1 - pts[i].1) - 1,
          fun h => absurd h h0, fun _ => by linarith⟩
      · exact ⟨0, fun h => absurd h h0, fun h => absurd h h1⟩
  refine ⟨m, fun j hj hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hji | hij
  · -- j < i: telescope from j to i
    suffices ∀ d : ℕ, (hd : j + d ≤ i) → 0 < d →
        pts[j + d].2 + m * (pts[j].1 - pts[j + d].1) < pts[j].2 by
      have := this (i - j) (by omega) (by omega)
      simpa [Nat.add_sub_cancel' hji.le] using this
    intro d hd hdpos
    induction d with
    | zero => omega
    | succ d ih =>
      have hstep : m * (pts[j + d].1 - pts[j + d + 1].1) + pts[j + d + 1].2 < pts[j + d].2 := by
        have hpos := q11 (j + d) (by omega)
        have q12 : (pts[j + d + 1].2 - pts[j + d].2) / (pts[j + d + 1].1 - pts[j + d].1) < m := by
          have hi0 : 0 < i := by omega
          by_cases heq : j + d = i - 1
          · have q71 : i - 1 + 1 = i := by omega
            simp only [heq, q71]
            exact hmL hi0
          · have hlt := v0 hcup (i := j + d) (j := i - 1) (by omega) (by omega)
            have h1 : i - 1 + 1 = i := by omega
            have h2 := hmL hi0
            simp only [h1] at hlt
            exact hlt.trans h2
        have hmul := (div_lt_iff₀ hpos).mp q12
        linarith
      by_cases hd0 : d = 0
      · subst hd0; simp only [add_zero, ← add_assoc] at hstep ⊢; linarith
      · have hprev := ih (by omega) (by omega)
        simp only [← add_assoc] at hstep hprev ⊢; linarith
  · -- i < j: telescope from i to j
    suffices ∀ d : ℕ, (hd : i + d < pts.length) → 0 < d →
        pts[i].2 + m * (pts[i + d].1 - pts[i].1) < pts[i + d].2 by
      have := this (j - i) (by omega) (by omega)
      simpa [Nat.add_sub_cancel' hij.le] using this
    intro d hd hdpos
    induction d with
    | zero => omega
    | succ d ih =>
      have hstep : pts[i + d].2 + m * (pts[i + d + 1].1 - pts[i + d].1) < pts[i + d + 1].2 := by
        have hpos := q11 (i + d) hd
        have q13 : m < (pts[i + d + 1].2 - pts[i + d].2) / (pts[i + d + 1].1 - pts[i + d].1) := by
          have hi1 : i + 1 < pts.length := by omega
          by_cases heq : d = 0
          · subst heq; simpa using hmR hi1
          · exact (hmR hi1).trans (v0 hcup (i := i) (j := i + d) (by omega) hd)
        have hmul := (lt_div_iff₀ hpos).mp q13
        linarith
      by_cases hd0 : d = 0
      · subst hd0; simp only [add_zero, ← add_assoc] at hstep ⊢; linarith
      · have hprev := ih (by omega) (by omega)
        simp only [← add_assoc] at hstep hprev ⊢; linarith

private lemma q1 {pts : List (ℝ × ℝ)} (hcap : w4 pts)
    {i : ℕ} (hi : i < pts.length) :
    ∃ m : ℝ, ∀ j : ℕ, (hj : j < pts.length) → j ≠ i →
      pts[j].2 < pts[i].2 + m * (pts[j].1 - pts[i].1) := by
  let pts' := pts.map (fun p => (p.1, -p.2))
  have hcup : v4 pts' := by
    refine ⟨?_, ?_⟩
    · exact List.pairwise_map.mpr (hcap.1.imp fun h => h)
    · intro r hr
      simp only [pts', List.length_map] at hr ⊢
      have h := hcap.2 r hr
      simp only [List.getElem_map]
      have h1 : (-pts[r + 1].2 - -pts[r].2) / (pts[r + 1].1 - pts[r].1) =
          -((pts[r + 1].2 - pts[r].2) / (pts[r + 1].1 - pts[r].1)) := by ring
      have h2 : (-pts[r + 2].2 - -pts[r + 1].2) / (pts[r + 2].1 - pts[r + 1].1) =
          -((pts[r + 2].2 - pts[r + 1].2) / (pts[r + 2].1 - pts[r + 1].1)) := by ring
      rw [h1, h2]; linarith
  obtain ⟨m, hm⟩ := v1 hcup (i := i) (by simp [pts', hi])
  refine ⟨-m, fun j hj hne => ?_⟩
  have h := hm j (by simp [pts', hj]) hne
  simp only [pts', List.getElem_map] at h
  linarith

private lemma w0 : ∀ (pts a : List (ℝ × ℝ)),
    pts.Pairwise (fun x y => x.1 < y.1) →
    a.Pairwise (fun x y => x.1 < y.1) →
    (∀ x ∈ a, x ∈ pts) → a.Sublist pts := by
  intro pts
  induction pts with
  | nil =>
    intro a _ _ ha_mem
    cases a with
    | nil => exact List.Sublist.slnil
    | cons x xs => exact absurd (ha_mem x (by simp)) (by simp)
  | cons z zs ih =>
    intro a hpair ha_pair ha_mem
    cases a with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have q36 := ha_mem x (by simp)
      rcases List.mem_cons.mp q36 with rfl | hx_zs
      · apply List.Sublist.cons_cons
        apply ih xs (List.pairwise_cons.mp hpair).2 (List.pairwise_cons.mp ha_pair).2
        intro y hy
        have hy_mem := ha_mem y (by simp [hy])
        rcases List.mem_cons.mp hy_mem with rfl | hy_zs
        · exfalso; exact lt_irrefl _ ((List.pairwise_cons.mp ha_pair).1 y hy)
        · exact hy_zs
      · apply List.Sublist.cons
        apply ih (x :: xs) (List.pairwise_cons.mp hpair).2 ha_pair
        intro y hy
        have hy_mem := ha_mem y hy
        rcases List.mem_cons.mp hy_mem with hyz | hy_zs
        · exfalso
          have q22 : z.1 < x.1 := (List.pairwise_cons.mp hpair).1 x hx_zs
          rw [hyz] at hy
          rcases List.mem_cons.mp hy with hzx | hz_xs
          · rw [hzx] at q22; exact lt_irrefl _ q22
          · have hx_lt_z : x.1 < z.1 := (List.pairwise_cons.mp ha_pair).1 z hz_xs
            linarith
        · exact hy_zs

private lemma v3 : ∀ (s : ℕ) (k l : ℕ), 2 ≤ k → 2 ≤ l → k + l = s →
    ∀ (pts : List (ℝ × ℝ)),
      pts.Pairwise (fun a b => a.1 < b.1) →
      (∀ i j r : ℕ, (hi : i < j) → (hj : j < r) → (hr : r < pts.length) →
        (pts[j].2 - pts[i].2) / (pts[j].1 - pts[i].1) ≠
        (pts[r].2 - pts[j].2) / (pts[r].1 - pts[j].1)) →
      Nat.choose (k + l - 4) (k - 2) < pts.length →
      (∃ sub : List (ℝ × ℝ), sub.Sublist pts ∧ sub.length = k ∧ v4 sub) ∨
      (∃ sub : List (ℝ × ℝ), sub.Sublist pts ∧ sub.length = l ∧ w4 sub) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro k l hk hl hkl pts hpair hncol hlen
    by_cases hk2 : k = 2
    · subst hk2
      have h2 : 2 ≤ pts.length := by
        simp only [Nat.sub_self, Nat.choose_zero_right] at hlen; omega
      rcases pts with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at h2
      · simp at h2
      · left
        refine ⟨[a, b], List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)),
          rfl, ?_, ?_⟩
        · simp [List.pairwise_cons, (List.pairwise_cons.mp hpair).1 b (by simp)]
        · intro i hi; simp at hi
    · by_cases hl2 : l = 2
      · subst hl2
        have h2 : 2 ≤ pts.length := by
          have hchoose : Nat.choose (k + 2 - 4) (k - 2) = 1 := by
            rw [show k + 2 - 4 = k - 2 by omega, Nat.choose_self]
          omega
        rcases pts with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · simp at h2
        · simp at h2
        · right
          refine ⟨[a, b], List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)),
            rfl, ?_, ?_⟩
          · simp [List.pairwise_cons, (List.pairwise_cons.mp hpair).1 b (by simp)]
          · intro i hi; simp at hi
      · -- Both k ≥ 3 and l ≥ 3
        have hk3 : 3 ≤ k := by omega
        have hl3 : 3 ≤ l := by omega
        -- Split pts into R (rightmost endpoints of (k-1)-cups) and rest = pts \ R
        classical
        let q6 (p : ℝ × ℝ) : Prop :=
          ∃ sub : List (ℝ × ℝ), sub.Sublist pts ∧ sub.length = k - 1 ∧ v4 sub ∧
            sub.getLast? = some p
        let R := pts.filter (fun p => decide (q6 p))
        let L := pts.filter (fun p => !decide (q6 p))
        have hRL_len : R.length + L.length = pts.length := by
          have q7 : ∀ (p : ℝ × ℝ → Bool) (xs : List (ℝ × ℝ)),
              (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
            intro p xs
            induction xs with
            | nil => simp
            | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
          exact q7 (fun p => decide (q6 p)) pts
        have hpascal : Nat.choose (k + l - 4) (k - 2) =
            Nat.choose (k - 1 + l - 4) (k - 1 - 2) + Nat.choose (k + (l - 1) - 4) (k - 2) := by
          have h1 : k + l - 4 = (k + l - 5) + 1 := by omega
          have h2 : k - 2 = (k - 3) + 1 := by omega
          have h3 : k - 1 + l - 4 = k + l - 5 := by omega
          have h4 : k - 1 - 2 = k - 3 := by omega
          have h5 : k + (l - 1) - 4 = k + l - 5 := by omega
          rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ, add_comm]
        -- Helper: pairwise and non-collinear transfer to any sublist
        have q8 : ∀ sub : List (ℝ × ℝ), sub.Sublist pts →
            sub.Pairwise (fun a b => a.1 < b.1) ∧
            (∀ i j r : ℕ, (hi : i < j) → (hj : j < r) → (hr : r < sub.length) →
              (sub[j].2 - sub[i].2) / (sub[j].1 - sub[i].1) ≠
              (sub[r].2 - sub[j].2) / (sub[r].1 - sub[j].1)) := by
          intro sub q71
          refine ⟨hpair.sublist q71, ?_⟩
          have hnodup : pts.Nodup := hpair.imp fun h => by intro he; rw [he] at h; exact lt_irrefl _ h
          -- Map indices of sub strictly into indices of pts via order embedding
          have hex : ∀ {a b : List (ℝ × ℝ)}, a.Sublist b →
              ∃ f : Fin a.length → Fin b.length, StrictMono f ∧ ∀ i, a[i.1] = b[(f i).1] := by
            intro a b hab
            induction hab with
            | slnil => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
            | @cons x l₁ l₂ _ ih =>
              obtain ⟨f, hf, hfeq⟩ := ih
              exact ⟨fun i => (f i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (hf hij),
                fun i => by simpa using hfeq i⟩
            | @cons_cons x l₁ l₂ _ ih =>
              obtain ⟨f, hf, hfeq⟩ := ih
              refine ⟨fun i => Fin.cases 0 (fun j => (f j).succ) i, ?_, ?_⟩
              · intro i j hij
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
                rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                · exact absurd hij (lt_irrefl _)
                · simp
                · exact absurd hij (by simp)
                · simp only [Fin.cases_succ, Fin.succ_lt_succ_iff] at hij ⊢; exact hf hij
              · intro i
                refine Fin.cases rfl (fun j => by simpa using hfeq j) i
          obtain ⟨f, hf, hfeq⟩ := hex q71
          intro i j r hij hjr hr
          have hi' := hfeq ⟨i, by omega⟩
          have hj' := hfeq ⟨j, by omega⟩
          have hr' := hfeq ⟨r, hr⟩
          rw [hi', hj', hr']
          exact hncol _ _ _ (hf (show (⟨i, by omega⟩ : Fin sub.length) < ⟨j, by omega⟩ from hij))
            (hf (show (⟨j, by omega⟩ : Fin sub.length) < ⟨r, hr⟩ from hjr)) (f ⟨r, hr⟩).2
        -- First check if L has length > choose(k-1+l-4, k-3): impossible if L has no (k-1)-cup!
        by_cases hLbig : Nat.choose (k - 1 + l - 4) (k - 1 - 2) < L.length
        · have q53 : L.Sublist pts := List.filter_sublist
          obtain ⟨hLp, hLnc⟩ := q8 L q53
          rcases ih (k - 1 + l) (by omega) (k - 1) l (by omega) hl rfl L hLp hLnc hLbig with
            ⟨sub, hsubL, hsublen, hsubcup⟩ | ⟨sub, hsubL, hsublen, hsubcap⟩
          · -- Contradiction: last element of sub would be in R, not L!
            exfalso
            have hne : sub ≠ [] := by intro h; rw [h] at hsublen; simp at hsublen; omega
            obtain ⟨p, hp⟩ : ∃ p, sub.getLast? = some p := by
              cases h : sub.getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
              | some p => exact ⟨p, rfl⟩
            have q37 : p ∈ L := hsubL.subset (List.mem_of_getLast? hp)
            have q38 : ¬ q6 p := by
              have := (List.mem_filter.mp q37).2
              simpa using this
            exact q38 ⟨sub, hsubL.trans q53, hsublen, hsubcup, hp⟩
          · exact Or.inr ⟨sub, hsubL.trans q53, hsublen, hsubcap⟩
        · -- Otherwise R.length > choose(k + (l-1) - 4, k - 2)
          have q54 : Nat.choose (k + (l - 1) - 4) (k - 2) < R.length := by omega
          have q55 : R.Sublist pts := List.filter_sublist
          obtain ⟨hRp, hRnc⟩ := q8 R q55
          rcases ih (k + (l - 1)) (by omega) k (l - 1) hk (by omega) rfl R hRp hRnc q54 with
            ⟨sub, hsubR, hsublen, hsubcup⟩ | ⟨sub, hsubR, hsublen, hsubcap⟩
          · exact Or.inl ⟨sub, hsubR.trans q55, hsublen, hsubcup⟩
          · -- sub is an (l-1)-cap in R; its first element p0 is in R, hence last of a (k-1)-cup!
            have hne : sub ≠ [] := by intro h; rw [h] at hsublen; simp at hsublen; omega
            have hsublen2 : 2 ≤ sub.length := by omega
            let p0 := sub[0]'(by omega)
            let p1 := sub[1]'(by omega)
            have q23 : p0 ∈ R := hsubR.subset (List.getElem_mem _)
            have q39 : q6 p0 := by
              have := (List.mem_filter.mp q23).2
              simpa using this
            obtain ⟨cup, hcup_sub, hcup_len, hcup_is, hcup_last⟩ := q39
            have hcup_len2 : 2 ≤ cup.length := by omega
            have q24 : cup[cup.length - 1]'(by omega) = p0 := by
              rw [List.getLast?_eq_getElem?] at hcup_last
              have := List.getElem?_eq_getElem (by omega : cup.length - 1 < cup.length)
              rw [this] at hcup_last
              exact Option.some.inj hcup_last
            let q := cup[cup.length - 2]'(by omega)
            have q72 : q.1 < p0.1 := by
              rw [← q24]
              exact q3 hcup_is.1 (by omega) (by omega)
            have q56 : p0.1 < p1.1 := q3 hsubcap.1 (by omega) (by omega)
            -- Compare slope(q, p0) vs slope(p0, p1): cannot be equal by hncol!
            have q14 : (p0.2 - q.2) / (p0.1 - q.1) ≠ (p1.2 - p0.2) / (p1.1 - p0.1) := by
              have q40 : q ∈ pts := hcup_sub.subset (List.getElem_mem _)
              have q25 : p0 ∈ pts := (hsubR.trans q55).subset (List.getElem_mem _)
              have q26 : p1 ∈ pts := (hsubR.trans q55).subset (List.getElem_mem _)
              obtain ⟨iq, hiq, hqeq⟩ := List.mem_iff_getElem.mp q40
              obtain ⟨i0, hi0, h0eq⟩ := List.mem_iff_getElem.mp q25
              obtain ⟨i1, hi1, h1eq⟩ := List.mem_iff_getElem.mp q26
              have q73 : iq < i0 := by
                by_contra! hle
                rcases eq_or_lt_of_le hle with rfl | hlt
                · rw [← hqeq, ← h0eq] at q72; exact lt_irrefl _ q72
                · have := q3 hpair hlt hiq
                  rw [hqeq, h0eq] at this; linarith
              have q74 : i0 < i1 := by
                by_contra! hle
                rcases eq_or_lt_of_le hle with rfl | hlt
                · rw [← h0eq, ← h1eq] at q56; exact lt_irrefl _ q56
                · have := q3 hpair hlt hi0
                  rw [h0eq, h1eq] at this; linarith
              rw [← hqeq, ← h0eq, ← h1eq]
              exact hncol iq i0 i1 q73 q74 hi1
            have q5 : ∀ (a : List (ℝ × ℝ)),
                a.Pairwise (fun x y => x.1 < y.1) → (∀ x ∈ a, x ∈ pts) → a.Sublist pts :=
              fun a ha_pair ha_mem => w0 pts a hpair ha_pair ha_mem
            rcases lt_or_gt_of_ne q14 with hlt | hgt
            · -- Extend cup by p1 to get a k-cup!
              left
              let cup' := cup ++ [p1]
              have hpair' : cup'.Pairwise (fun a b => a.1 < b.1) := by
                rw [List.pairwise_append]
                refine ⟨hcup_is.1, by simp, ?_⟩
                intro a ha b hb
                simp only [List.mem_singleton] at hb; subst hb
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
                by_cases hlast : i = cup.length - 1
                · have : cup[i] = p0 := by subst hlast; exact q24
                  rw [this]; exact q56
                · have h1 := q3 hcup_is.1 (by omega : i < cup.length - 1) (by omega)
                  rw [q24] at h1; linarith
              refine ⟨cup', q5 cup' hpair' ?_, by simp [cup', hcup_len]; omega, hpair', ?_⟩
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hcup_sub.subset hx
                · simp only [List.mem_singleton] at hx; subst hx
                  exact (hsubR.trans q55).subset (List.getElem_mem _)
              · intro i hi
                simp only [cup', List.length_append, List.length_singleton] at hi
                by_cases hi2 : i + 2 < cup.length
                · have h0 : cup'[i] = cup[i] := List.getElem_append_left (by omega)
                  have h1 : cup'[i + 1] = cup[i + 1] := List.getElem_append_left (by omega)
                  have h2 : cup'[i + 2] = cup[i + 2] := List.getElem_append_left hi2
                  rw [h0, h1, h2]
                  exact hcup_is.2 i hi2
                · have q57 : i = cup.length - 2 := by omega
                  have h0 : cup'[i] = q := by
                    rw [List.getElem_append_left (by omega)]; simp [q, q57]
                  have h1 : cup'[i + 1] = p0 := by
                    rw [List.getElem_append_left (by omega)]
                    simpa [show i + 1 = cup.length - 1 by omega] using q24
                  have h2 : cup'[i + 2] = p1 := by
                    rw [List.getElem_append_right (by omega)]
                    simp [show i + 2 - cup.length = 0 by omega]
                  rw [h0, h1, h2]; exact hlt
            · -- Extend sub by prepending q to get an l-cap!
              right
              let cap' := q :: sub
              have hpair' : cap'.Pairwise (fun a b => a.1 < b.1) := by
                rw [List.pairwise_cons]
                refine ⟨?_, hsubcap.1⟩
                intro b hb
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
                by_cases h0 : i = 0
                · subst h0; exact q72
                · have h1 := q3 hsubcap.1 (by omega : 0 < i) hi
                  linarith
              refine ⟨cap', q5 cap' hpair' ?_, by simp [cap', hsublen]; omega, hpair', ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hcup_sub.subset (List.getElem_mem _)
                · exact (hsubR.trans q55).subset hx
              · intro i hi
                simp only [cap', List.length_cons] at hi
                cases i with
                | zero => simpa [cap', q, p0, p1] using hgt
                | succ i => exact hsubcap.2 i (by omega)

private lemma w1 (n : ℕ) : (cardSet 2 n).Nonempty := by
  by_cases hn2 : n < 2
  · refine ⟨n, fun X _ hcard => ?_⟩
    obtain ⟨Y, hYX, hYc⟩ := exists_subset_card_eq hcard
    refine ⟨Y, hYX, hYc, ?_⟩
    have q41 : Y.card ≤ 1 := by omega
    have : Subsingleton ↥(Y : Set (E 2)) :=
      ⟨fun a b => Subtype.ext (card_le_one.mp q41 a.1 a.2 b.1 b.2)⟩
    exact Subsingleton.convexIndependent _
  · refine ⟨Nat.choose (2 * n - 4) (n - 2) + 1, fun X hX hcard => ?_⟩
    classical
    obtain ⟨u, hu0, hu_inj⟩ := v2 X
    -- Build orthonormal-like basis (u, v) where v = (-u 1, u 0)
    let v : E 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(u 1), u 0]
    let f : E 2 →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (inner ℝ p u, inner ℝ p v)
        map_add' := fun x y => by simp [inner_add_left]
        map_smul' := fun c x => by simp [inner_smul_left] }
    have q42 : Function.Injective f := by
      intro x y hxy
      have h1 : inner ℝ (x - y) u = 0 := by
        have := congrArg Prod.fst hxy; simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [inner_sub_left, this, sub_self]
      have h2 : inner ℝ (x - y) v = 0 := by
        have := congrArg Prod.snd hxy; simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [inner_sub_left, this, sub_self]
      have q58 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
        intro h
        apply hu0; ext i
        fin_cases i
        · simp; nlinarith [sq_nonneg (u 1)]
        · simp; nlinarith [sq_nonneg (u 0)]
      have h1' : (x - y) 0 * u 0 + (x - y) 1 * u 1 = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm] using h1
      have h2' : (x - y) 0 * (-(u 1)) + (x - y) 1 * u 0 = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, v, mul_comm] using h2
      have hdx : (x - y) 0 = 0 := by
        have : (u 0 ^ 2 + u 1 ^ 2) * (x - y) 0 = 0 := by linear_combination u 0 * h1' - u 1 * h2'
        exact (mul_eq_zero.mp this).resolve_left q58
      have hdy : (x - y) 1 = 0 := by
        have : (u 0 ^ 2 + u 1 ^ 2) * (x - y) 1 = 0 := by linear_combination u 1 * h1' + u 0 * h2'
        exact (mul_eq_zero.mp this).resolve_left q58
      ext i; fin_cases i
      · exact sub_eq_zero.mp hdx
      · exact sub_eq_zero.mp hdy
    let S : Finset (ℝ × ℝ) := X.image f
    let leX : (ℝ × ℝ) → (ℝ × ℝ) → Bool := fun a b => decide (a.1 ≤ b.1)
    obtain ⟨pts, hpts_perm, hle_b⟩ : ∃ pts : List (ℝ × ℝ),
        pts.Perm S.toList ∧ pts.Pairwise (fun a b => leX a b = true) :=
      ⟨S.toList.mergeSort leX, List.mergeSort_perm S.toList leX,
        List.pairwise_mergeSort
          (fun a b c hab hbc => by
            simp only [leX, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
          (fun a b => by
            simp only [leX, Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.1 b.1)
          S.toList⟩
    have q27 : pts.Nodup := hpts_perm.nodup_iff.mpr S.nodup_toList
    have q17 : pts.length = X.card := by
      rw [hpts_perm.length_eq, length_toList, card_image_of_injective X q42]
    have q18 : ∀ p ∈ pts, p ∈ S := fun p hp => mem_toList.mp (hpts_perm.mem_iff.mp hp)
    have q15 : pts.Pairwise (fun a b => a.1 < b.1) := by
      have hle : pts.Pairwise (fun a b => a.1 ≤ b.1) :=
        hle_b.imp fun h => by simpa [leX] using h
      refine (hle.and q27).imp_of_mem fun {a b} ha hb ⟨hab, hne⟩ => ?_
      refine lt_of_le_of_ne hab fun heq => hne ?_
      obtain ⟨pa, hpaX, rfl⟩ := mem_image.mp (q18 a ha)
      obtain ⟨pb, hpbX, rfl⟩ := mem_image.mp (q18 b hb)
      have : pa = pb := hu_inj hpaX hpbX heq
      rw [this]
    have q16 : ∀ i j r : ℕ, (hi : i < j) → (hj : j < r) → (hr : r < pts.length) →
        (pts[j].2 - pts[i].2) / (pts[j].1 - pts[i].1) ≠
        (pts[r].2 - pts[j].2) / (pts[r].1 - pts[j].1) := by
      intro i j r hij hjr hr hslope
      obtain ⟨pa, hpaX, hfa⟩ := mem_image.mp (q18 pts[i] (List.getElem_mem _))
      obtain ⟨pb, hpbX, hfb⟩ := mem_image.mp (q18 pts[j] (List.getElem_mem _))
      obtain ⟨pc, hpcX, hfc⟩ := mem_image.mp (q18 pts[r] (List.getElem_mem _))
      have q75 : 0 < pts[j].1 - pts[i].1 := sub_pos.mpr (q3 q15 hij (by omega))
      have q76 : 0 < pts[r].1 - pts[j].1 := sub_pos.mpr (q3 q15 hjr hr)
      have hcross : (pts[j].2 - pts[i].2) * (pts[r].1 - pts[j].1) =
          (pts[r].2 - pts[j].2) * (pts[j].1 - pts[i].1) := by
        rwa [div_eq_div_iff q75.ne' q76.ne'] at hslope
      have hab : pa ≠ pb := fun h => by
        have h1 : pts[i].1 = pts[j].1 := congrArg Prod.fst (hfa.symm.trans (h ▸ hfb))
        linarith
      have hbc : pb ≠ pc := fun h => by
        have h1 : pts[j].1 = pts[r].1 := congrArg Prod.fst (hfb.symm.trans (h ▸ hfc))
        linarith
      have hac : pa ≠ pc := fun h => by
        have h1 : pts[i].1 = pts[r].1 := congrArg Prod.fst (hfa.symm.trans (h ▸ hfc))
        linarith
      let T : Finset (E 2) := {pa, pb, pc}
      have hTX : T ⊆ X := by
        intro z hz; simp only [T, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hTc : T.card ≤ 3 := by
        exact (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (by simp)) 1)
      have q77 := hX T hTX hTc
      let a' : ↥(T : Set (E 2)) := ⟨pa, by simp [T]⟩
      let b' : ↥(T : Set (E 2)) := ⟨pb, by simp [T]⟩
      let c' : ↥(T : Set (E 2)) := ⟨pc, by simp [T]⟩
      let w : ↥(T : Set (E 2)) → ℝ := fun z =>
        if z = a' then pts[r].1 - pts[j].1
        else if z = b' then -(pts[r].1 - pts[i].1)
        else pts[j].1 - pts[i].1
      have q59 : ∑ z ∈ univ, w z = 0 := by
        have huniv : (univ : Finset ↥(T : Set (E 2))) = {a', b', c'} := by
          ext ⟨z, hz⟩
          simp only [mem_univ, mem_insert, mem_singleton, Subtype.mk.injEq,
            true_iff, a', b', c']
          simpa [T] using hz
        have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
        have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
        have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
        rw [huniv, sum_insert (by simp [hab', hac']),
          sum_insert (by simp [hbc']), sum_singleton]
        simp [w, hab'.symm, hac'.symm, hbc'.symm]
      have q60 : ∑ z ∈ univ, w z • (z : E 2) = 0 := by
        apply q42
        rw [map_sum, map_zero]
        have huniv : (univ : Finset ↥(T : Set (E 2))) = {a', b', c'} := by
          ext ⟨z, hz⟩
          simp only [mem_univ, mem_insert, mem_singleton, Subtype.mk.injEq,
            true_iff, a', b', c']
          simpa [T] using hz
        have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
        have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
        have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
        rw [huniv, sum_insert (by simp [hab', hac']),
          sum_insert (by simp [hbc']), sum_singleton]
        simp only [map_smul, w, if_true, if_neg hab'.symm, if_neg hac'.symm, if_neg hbc'.symm]
        change (pts[r].1 - pts[j].1) • f pa + ((-(pts[r].1 - pts[i].1)) • f pb +
          (pts[j].1 - pts[i].1) • f pc) = (0, 0)
        rw [hfa, hfb, hfc]
        apply Prod.ext
        · simp; ring
        · simp; linarith
      have hw0 := affineIndependent_iff.mp q77 univ w q59 q60 a' (mem_univ a')
      simp [w] at hw0
      linarith
    have q9 : Nat.choose (n + n - 4) (n - 2) < pts.length := by
      rw [q17, show n + n = 2 * n by omega]; omega
    -- Extract either an n-cup or an n-cap, and show any separated list is convex independent
    have q28 : ∀ sub : List (ℝ × ℝ), sub.Sublist pts → sub.length = n →
        (∀ i : ℕ, (hi : i < sub.length) →
          ∃ φ : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ j : ℕ, (hj : j < sub.length) → j ≠ i →
            φ sub[i] < φ sub[j]) →
        HasConvexSubset n X := by
      intro sub q71 hsublen hsep
      have q29 : sub.Nodup := q27.sublist q71
      let Y := X.filter (fun p => f p ∈ sub)
      have hYX : Y ⊆ X := filter_subset _ _
      have hYf : Y.image f = sub.toFinset := by
        ext q
        simp only [mem_image, mem_filter, List.mem_toFinset, Y]
        constructor
        · rintro ⟨p, ⟨_, hp⟩, rfl⟩; exact hp
        · intro hq
          obtain ⟨p, hpX, rfl⟩ := mem_image.mp (q18 q (q71.subset hq))
          exact ⟨p, ⟨hpX, hq⟩, rfl⟩
      have hYc : Y.card = n := by
        rw [← card_image_of_injective Y q42, hYf, List.toFinset_card_of_nodup q29, hsublen]
      refine ⟨Y, hYX, hYc, ?_⟩
      intro s y hy
      by_contra hy_not
      have q43 : f y.1 ∈ sub := (mem_filter.mp y.2).2
      obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp q43
      obtain ⟨φ, hφ⟩ := hsep i hi
      let ψ : E 2 →ₗ[ℝ] ℝ := φ.comp f
      have hgt : ∀ z ∈ (↑) '' s, ψ y.1 < ψ z := by
        rintro _ ⟨z, hz, rfl⟩
        have hzy : z ≠ y := fun h => hy_not (h ▸ hz)
        have q44 : f z.1 ∈ sub := (mem_filter.mp z.2).2
        obtain ⟨j, hj, hfj⟩ := List.mem_iff_getElem.mp q44
        have hji : j ≠ i := by
          intro h; subst h
          have : f z.1 = f y.1 := hfj.symm.trans hfi
          exact hzy (Subtype.ext (q42 this))
        change φ (f y.1) < φ (f z.1)
        rw [← hfi, ← hfj]
        exact hφ j hj hji
      have q30 : ψ y.1 < ψ y.1 := by
        have q61 : Convex ℝ {z : E 2 | ψ y.1 < ψ z} := by
          intro a ha b hb s t hs ht hst
          change ψ y.1 < ψ (s • a + t • b)
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have ha' : ψ y.1 < ψ a := ha
          have hb' : ψ y.1 < ψ b := hb
          rcases eq_or_lt_of_le hs with rfl | hs'
          · have ht1 : t = 1 := by linarith
            rw [ht1]; linarith
          · have h1 : s * ψ y.1 < s * ψ a := mul_lt_mul_of_pos_left ha' hs'
            have h2 : t * ψ y.1 ≤ t * ψ b := mul_le_mul_of_nonneg_left hb'.le ht
            have h3 : (s + t) * ψ y.1 = ψ y.1 := by rw [hst, one_mul]
            linarith
        exact (convexHull_min hgt q61) hy
      exact lt_irrefl _ q30
    rcases v3 (n + n) n n (by omega) (by omega) rfl pts q15 q16 q9 with
      ⟨sub, q71, hsublen, hcup⟩ | ⟨sub, q71, hsublen, hcap⟩
    · refine q28 sub q71 hsublen fun i hi => ?_
      obtain ⟨m, hm⟩ := v1 hcup hi
      refine ⟨{ toFun := fun p => p.2 - m * p.1
                map_add' := fun a b => by simp; ring
                map_smul' := fun c a => by simp; ring }, fun j hj hne => ?_⟩
      have := hm j hj hne
      change sub[i].2 - m * sub[i].1 < sub[j].2 - m * sub[j].1
      linarith
    · refine q28 sub q71 hsublen fun i hi => ?_
      obtain ⟨m, hm⟩ := q1 hcap hi
      refine ⟨{ toFun := fun p => m * p.1 - p.2
                map_add' := fun a b => by simp; ring
                map_smul' := fun c a => by simp; ring }, fun j hj hne => ?_⟩
      have := hm j hj hne
      change m * sub[i].1 - sub[i].2 < m * sub[j].1 - sub[j].2
      linarith

private lemma nonempty_cardSet_ge_two {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (cardSet k n).Nonempty := by
  induction k, hk using Nat.le_induction with
  | base => exact w1 n
  | succ k hk ih => exact ih.mono (cardSet_subset_succ (by omega) n)

end Erdos651H2

theorem OMA.solution : OMA.R_Erdos651_erdos_651_variants_subexponential_R1.H2 := by
  intro k n hk
  unfold Erdos651.f
  exact csInf_le_csInf (OrderBot.bddBelow _)
    (Erdos651H2.nonempty_cardSet_ge_two (by omega) n)
    (Erdos651H2.cardSet_subset_succ (by omega) n)
