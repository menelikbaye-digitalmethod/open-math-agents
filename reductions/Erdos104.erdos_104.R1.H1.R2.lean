import OMAReductions.R_Erdos104_erdos_104_R1
import Mathlib

/-!
# Contact-Shadow Szemerédi Regularity and Euclidean Circumradius Variety Reduction (`R2`)

Reduction of `Erdos104.erdos_104.R1.H1` (exact-three non-diametral unit circles on planar point
sets; parent reduction `R1` by `@JamesSlash`, building on the contact-shadow triangle-removal
program noted by `@TheWaler` and `[0, 6)²` localization / core peeling by `@sanchan`).

Unconditionally proves inside this reduction:
1. **Exact Euclidean Circumradius Variety & Contact-Triple Uniqueness**: Three pairwise distinct
   points `a, b, c ∈ ℝ²` lie on a unit circle `s` (`s.radius = 1`) iff
   `D(a, b, c) := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0` and
   `4 * D(a, b, c) ^ 2 = dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2`; moreover `s` is uniquely
   determined by `{a, b, c}`, and `dist b c ≠ 2 ↔ (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) ≠ 0`.
2. **Shifted `6 × 6` Compact Localization & Minimum-Degree Core Upgrading**: Reduces planar sets
   `P` (`|P| ≤ n`) with `> ε n²` exact-3 non-diametral unit circles to `Q ⊆ [0, 6)²` (`|Q| ≥ N`)
   equipped with the **full** family `T = S_loc(Q)` of exact-3 non-diametral unit circles of `Q`,
   satisfying `|T| ≥ η |Q|²` and `deg_T(q) ≥ η |Q|` for all `q ∈ Q`.
3. **Szemerédi Regularity / Triangle Removal Cubic Trefoil Forcing**: Constructs the 2-shadow
   contact graph `G` on `Q`, proves `G.FarFromTriangleFree (η / 2)` via pair-multiplicity `≤ 2`,
   applies `SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset`, and subtracts single-circle
   triangles (`≤ |T| ≤ |Q|²`) to obtain `≥ (τ / 2) |Q|³` genuine 3-circle trefoil triangles.
4. **Macroscopic Single-Circle Condensation (`H1`) vs. Non-Cocircular Biped Fan (`H2`)**:
   - In the co-unit-circular branch (`H1`), eliminates exact-3 diametral unit circles via the
     `O(|Q|^{3/2})` second-moment chord bound (`ncard² ≤ 12 |Q|³`) and proves via pair-exchange on
     `≥ 4`-rich unit circles that a **single unit circle `s₀`** contains `≥ γ |Q|` points of `Q`
     alongside `≥ γ |Q|³` 4-rich trefoil triples.
   - In the non-unit-cocircular branch (`H2`), pigeonholes over `Q.offDiag` to extract a base chord
     `(a, b)` on some `s₀ ∈ T` linked to `≥ γ |Q|` third vertices `c ∈ Q` failing the algebraic
     unit-circumradius identity with `(a, b)` yet satisfying `∃ s₁ ∈ T, a, c ∈ s₁` and
     `∃ s₂ ∈ T, b, c ∈ s₂`.
   - Proves `lossless_equivalence : OMA.R_Erdos104_erdos_104_R1.H1 ↔ (H1 ∧ H2)`.
-/

namespace OMA.R_Erdos104_erdos_104_R1_H1_R2

open EuclideanGeometry Finset
open scoped EuclideanGeometry BigOperators Classical

/- Section 1: Exact Euclidean Circumradius Polynomial Variety & Contact-Triple Uniqueness -/

lemma dist_sq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

lemma exists_point_coords (x y : ℝ) : ∃ o : ℝ², o 0 = x ∧ o 1 = y := by
  refine ⟨!₂[x, y], ?_, ?_⟩ <;> simp

lemma chord_le_two_of_unit_sphere {s : Sphere ℝ²} (hr : s.radius = 1)
    {a b : ℝ²} (ha : a ∈ s) (hb : b ∈ s) : dist a b ≤ 2 := by
  have hao : dist a s.center = 1 := (mem_sphere.mp ha).trans hr
  have hbo : dist s.center b = 1 := by rw [dist_comm]; exact (mem_sphere.mp hb).trans hr
  calc dist a b ≤ dist a s.center + dist s.center b := dist_triangle a s.center b
    _ = 2 := by rw [hao, hbo]; norm_num

lemma unit_circle_cramer_and_unique {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {s : Sphere ℝ²} (hr : s.radius = 1) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    let D := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
    D ≠ 0 ∧
      4 * D ^ 2 = dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2 ∧
      2 * D * (s.center 0 - a 0) =
        dist a b ^ 2 * (c 1 - a 1) - dist c a ^ 2 * (b 1 - a 1) ∧
      2 * D * (s.center 1 - a 1) =
        (b 0 - a 0) * dist c a ^ 2 - (c 0 - a 0) * dist a b ^ 2 := by
  dsimp only
  set u₀ := b 0 - a 0
  set u₁ := b 1 - a 1
  set v₀ := c 0 - a 0
  set v₁ := c 1 - a 1
  set w₀ := s.center 0 - a 0
  set w₁ := s.center 1 - a 1
  set D := u₀ * v₁ - u₁ * v₀
  have hao : (a 0 - s.center 0) ^ 2 + (a 1 - s.center 1) ^ 2 = 1 := by
    have h := (mem_sphere.mp ha).trans hr
    have hsq : dist a s.center ^ 2 = 1 := by rw [h]; norm_num
    rwa [dist_sq_coords] at hsq
  have hbo : (b 0 - s.center 0) ^ 2 + (b 1 - s.center 1) ^ 2 = 1 := by
    have h := (mem_sphere.mp hb).trans hr
    have hsq : dist b s.center ^ 2 = 1 := by rw [h]; norm_num
    rwa [dist_sq_coords] at hsq
  have hco : (c 0 - s.center 0) ^ 2 + (c 1 - s.center 1) ^ 2 = 1 := by
    have h := (mem_sphere.mp hc).trans hr
    have hsq : dist c s.center ^ 2 = 1 := by rw [h]; norm_num
    rwa [dist_sq_coords] at hsq
  have hw_norm : w₀ ^ 2 + w₁ ^ 2 = 1 := by
    dsimp only [w₀, w₁]; linarith [hao]
  have hu_dot : 2 * (u₀ * w₀ + u₁ * w₁) = u₀ ^ 2 + u₁ ^ 2 := by
    dsimp only [u₀, u₁, w₀, w₁]; linarith [hao, hbo]
  have hv_dot : 2 * (v₀ * w₀ + v₁ * w₁) = v₀ ^ 2 + v₁ ^ 2 := by
    dsimp only [v₀, v₁, w₀, w₁]; linarith [hao, hco]
  have hdab : dist a b ^ 2 = u₀ ^ 2 + u₁ ^ 2 := by
    rw [dist_sq_coords]; dsimp only [u₀, u₁]; ring
  have hdca : dist c a ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
    rw [dist_sq_coords]
  have hdbc : dist b c ^ 2 = (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 := by
    rw [dist_sq_coords]; dsimp only [u₀, u₁, v₀, v₁]; ring
  have hcram0 : 2 * D * w₀ = (u₀ ^ 2 + u₁ ^ 2) * v₁ - (v₀ ^ 2 + v₁ ^ 2) * u₁ := by
    dsimp only [D]; linear_combination v₁ * hu_dot - u₁ * hv_dot
  have hcram1 : 2 * D * w₁ = u₀ * (v₀ ^ 2 + v₁ ^ 2) - v₀ * (u₀ ^ 2 + u₁ ^ 2) := by
    dsimp only [D]; linear_combination u₀ * hv_dot - v₀ * hu_dot
  have hU_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := by
    rw [← hdab]; exact sq_pos_of_pos (dist_pos.mpr hab)
  have hV_pos : 0 < v₀ ^ 2 + v₁ ^ 2 := by
    rw [← hdca]; exact sq_pos_of_pos (dist_pos.mpr hac.symm)
  have hUV_pos : 0 < (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 := by
    rw [← hdbc]; exact sq_pos_of_pos (dist_pos.mpr hbc)
  have h4D2 : 4 * D ^ 2 =
      (u₀ ^ 2 + u₁ ^ 2) * ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) * (v₀ ^ 2 + v₁ ^ 2) := by
    calc 4 * D ^ 2
        = 4 * D ^ 2 * (w₀ ^ 2 + w₁ ^ 2) := by rw [hw_norm, mul_one]
      _ = (2 * D * w₀) ^ 2 + (2 * D * w₁) ^ 2 := by ring
      _ = ((u₀ ^ 2 + u₁ ^ 2) * v₁ - (v₀ ^ 2 + v₁ ^ 2) * u₁) ^ 2 +
            (u₀ * (v₀ ^ 2 + v₁ ^ 2) - v₀ * (u₀ ^ 2 + u₁ ^ 2)) ^ 2 := by
          rw [hcram0, hcram1]
      _ = (u₀ ^ 2 + u₁ ^ 2) * ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) * (v₀ ^ 2 + v₁ ^ 2) := by ring
  have hD_ne : D ≠ 0 := by
    intro hD0
    rw [hD0] at h4D2
    have hprod_pos : 0 < (u₀ ^ 2 + u₁ ^ 2) * ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) * (v₀ ^ 2 + v₁ ^ 2) :=
      mul_pos (mul_pos hU_pos hUV_pos) hV_pos
    linarith
  refine ⟨hD_ne, ?_, ?_, ?_⟩
  · rw [hdab, hdbc, hdca]; exact h4D2
  · rw [hdab, hdca]; exact hcram0
  · rw [hdab, hdca]; exact hcram1

lemma unique_unit_circle_of_three_points {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {s₁ s₂ : Sphere ℝ²} (hr₁ : s₁.radius = 1) (hr₂ : s₂.radius = 1)
    (ha₁ : a ∈ s₁) (hb₁ : b ∈ s₁) (hc₁ : c ∈ s₁)
    (ha₂ : a ∈ s₂) (hb₂ : b ∈ s₂) (hc₂ : c ∈ s₂) :
    s₁ = s₂ := by
  obtain ⟨hD, -, hc10, hc11⟩ := unit_circle_cramer_and_unique hab hac hbc hr₁ ha₁ hb₁ hc₁
  obtain ⟨-, -, hc20, hc21⟩ := unit_circle_cramer_and_unique hab hac hbc hr₂ ha₂ hb₂ hc₂
  set D := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  have h2D : 2 * D ≠ 0 := mul_ne_zero two_ne_zero hD
  have ho0 : s₁.center 0 = s₂.center 0 := by
    have hsub : (2 * D) * (s₁.center 0 - s₂.center 0) = 0 := by linarith
    have := (mul_eq_zero.mp hsub).resolve_left h2D
    linarith
  have ho1 : s₁.center 1 = s₂.center 1 := by
    have hsub : (2 * D) * (s₁.center 1 - s₂.center 1) = 0 := by linarith
    have := (mul_eq_zero.mp hsub).resolve_left h2D
    linarith
  have hcent : s₁.center = s₂.center := by
    ext i; fin_cases i
    · exact ho0
    · exact ho1
  exact Sphere.ext hcent (hr₁.trans hr₂.symm)

lemma exists_unit_circle_iff_circumradius {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ s : Sphere ℝ², s.radius = 1 ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s) ↔
      let D := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      D ≠ 0 ∧ 4 * D ^ 2 = dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2 := by
  dsimp only
  constructor
  · rintro ⟨s, hr, ha, hb, hc⟩
    obtain ⟨hD, h4D2, -, -⟩ := unit_circle_cramer_and_unique hab hac hbc hr ha hb hc
    exact ⟨hD, h4D2⟩
  · rintro ⟨hD, h4D2⟩
    set u₀ := b 0 - a 0
    set u₁ := b 1 - a 1
    set v₀ := c 0 - a 0
    set v₁ := c 1 - a 1
    set D := u₀ * v₁ - u₁ * v₀
    set U := u₀ ^ 2 + u₁ ^ 2
    set V := v₀ ^ 2 + v₁ ^ 2
    set w₀ := (U * v₁ - V * u₁) / (2 * D)
    set w₁ := (u₀ * V - v₀ * U) / (2 * D)
    obtain ⟨o, ho0, ho1⟩ := exists_point_coords (a 0 + w₀) (a 1 + w₁)
    have hdab : dist a b ^ 2 = U := by rw [dist_sq_coords]; dsimp only [U, u₀, u₁]; ring
    have hdca : dist c a ^ 2 = V := by rw [dist_sq_coords]
    have hdbc : dist b c ^ 2 = (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 := by
      rw [dist_sq_coords]; dsimp only [u₀, u₁, v₀, v₁]; ring
    have h2D : 2 * D ≠ 0 := mul_ne_zero two_ne_zero hD
    have hw_sq : w₀ ^ 2 + w₁ ^ 2 = 1 := by
      dsimp only [w₀, w₁]
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h2D)]
      have hring : (U * v₁ - V * u₁) ^ 2 + (u₀ * V - v₀ * U) ^ 2 =
          U * ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) * V := by
        dsimp only [U, V]; ring
      rw [hring, ← hdab, ← hdbc, ← hdca, ← h4D2]
      ring
    refine ⟨⟨o, 1⟩, rfl, ?_, ?_, ?_⟩
    · rw [mem_sphere]
      have hd : dist a o ^ 2 = 1 := by
        rw [dist_sq_coords, ho0, ho1]
        have : (a 0 - (a 0 + w₀)) ^ 2 + (a 1 - (a 1 + w₁)) ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by ring
        rw [this, hw_sq]
      nlinarith [dist_nonneg (x := a) (y := o)]
    · rw [mem_sphere]
      have hd : dist b o ^ 2 = 1 := by
        rw [dist_sq_coords, ho0, ho1]
        have hbu0 : b 0 - (a 0 + w₀) = u₀ - w₀ := by dsimp only [u₀]; ring
        have hbu1 : b 1 - (a 1 + w₁) = u₁ - w₁ := by dsimp only [u₁]; ring
        rw [hbu0, hbu1]
        have h2dot : 2 * (u₀ * w₀ + u₁ * w₁) = U := by
          have hr : 2 * (u₀ * w₀ + u₁ * w₁) = (2 * D) * U / (2 * D) := by
            dsimp only [w₀, w₁, D]; ring
          rw [hr, mul_div_cancel_left₀ U h2D]
        calc (u₀ - w₀) ^ 2 + (u₁ - w₁) ^ 2
            = U - 2 * (u₀ * w₀ + u₁ * w₁) + (w₀ ^ 2 + w₁ ^ 2) := by dsimp only [U]; ring
          _ = 1 := by rw [h2dot, hw_sq]; ring
      nlinarith [dist_nonneg (x := b) (y := o)]
    · rw [mem_sphere]
      have hd : dist c o ^ 2 = 1 := by
        rw [dist_sq_coords, ho0, ho1]
        have hcv0 : c 0 - (a 0 + w₀) = v₀ - w₀ := by dsimp only [v₀]; ring
        have hcv1 : c 1 - (a 1 + w₁) = v₁ - w₁ := by dsimp only [v₁]; ring
        rw [hcv0, hcv1]
        have h2dot : 2 * (v₀ * w₀ + v₁ * w₁) = V := by
          have hr : 2 * (v₀ * w₀ + v₁ * w₁) = (2 * D) * V / (2 * D) := by
            dsimp only [w₀, w₁, D]; ring
          rw [hr, mul_div_cancel_left₀ V h2D]
        calc (v₀ - w₀) ^ 2 + (v₁ - w₁) ^ 2
            = V - 2 * (v₀ * w₀ + v₁ * w₁) + (w₀ ^ 2 + w₁ ^ 2) := by dsimp only [V]; ring
          _ = 1 := by rw [h2dot, hw_sq]; ring
      nlinarith [dist_nonneg (x := c) (y := o)]

/- Section 2: Pair Multiplicity, Fixed-Chord `O(n^{3/2})` Bound, and 4-Rich Condensation -/

lemma contacts_card (P : Finset ℝ²) (s : Sphere ℝ²) :
    (P.filter fun p => p ∈ s).card = {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext p; simp

lemma pair_circles_finite {a b : ℝ²} (hab : a ≠ b) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}).Finite ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}).ncard ≤ 2 := by
  let A : Sphere ℝ² := ⟨a, 1⟩
  let B : Sphere ℝ² := ⟨b, 1⟩
  have hAB : A ≠ B := fun h => hab (congrArg Sphere.center h)
  have ha (s : Sphere ℝ²) (hs : s.radius = 1 ∧ a ∈ s ∧ b ∈ s) : s.center ∈ A :=
    mem_sphere'.mpr ((mem_sphere.mp hs.2.1).trans hs.1)
  have hb (s : Sphere ℝ²) (hs : s.radius = 1 ∧ a ∈ s ∧ b ∈ s) : s.center ∈ B :=
    mem_sphere'.mpr ((mem_sphere.mp hs.2.2).trans hs.1)
  have byCentre (s t : Sphere ℝ²) (hs : s.radius = 1 ∧ a ∈ s ∧ b ∈ s)
      (ht : t.radius = 1 ∧ a ∈ t ∧ b ∈ t) (h : s.center = t.center) : s = t :=
    Sphere.ext h (hs.1.trans ht.1.symm)
  by_cases hsub : ({s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}).Subsingleton
  · have hone := (Set.ncard_le_one_iff hsub.finite).mpr (fun hs ht => hsub hs ht)
    exact ⟨hsub.finite, hone.trans (by decide)⟩
  obtain ⟨s, hs, t, ht, hst⟩ := Set.not_subsingleton_iff.mp hsub
  have hstc : s.center ≠ t.center := fun h => hst (byCentre s t hs ht h)
  have hsubset : {u : Sphere ℝ² | u.radius = 1 ∧ a ∈ u ∧ b ∈ u} ⊆ ({s, t} : Set (Sphere ℝ²)) := by
    intro u hu
    rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := ℝ²) (by simp) hAB hstc (ha s hs) (ha t ht) (ha u hu) (hb s hs) (hb t ht) (hb u hu)
      with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl (byCentre u s hu hs h))
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (byCentre u t hu ht h)))
  have hf : ({s, t} : Set (Sphere ℝ²)).Finite := Set.toFinite _
  refine ⟨hf.subset hsubset, ?_⟩
  exact (Set.ncard_le_ncard hsubset hf).trans (by rw [Set.ncard_pair hst])

lemma rich_circles_finite (P : Finset ℝ²) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ (P.filter fun p => p ∈ s).card}).Finite := by
  let block (p : ℝ² × ℝ²) : Finset (Sphere ℝ²) :=
    if h : p.1 ≠ p.2 then (pair_circles_finite h).1.toFinset else ∅
  refine (P.offDiag.biUnion block).finite_toSet.subset ?_
  intro s hs
  have hd : 2 < (P.filter fun p => p ∈ s).card := by have := hs.2; omega
  obtain ⟨a, b, _, ha, hb, _, hab, _, _⟩ := Finset.two_lt_card_iff.mp hd
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha'.1, hb'.1, hab⟩, ?_⟩
  have hpair : s ∈ {u : Sphere ℝ² | u.radius = 1 ∧ a ∈ u ∧ b ∈ u} := ⟨hs.1, ha'.2, hb'.2⟩
  simpa only [block, dif_pos hab, Set.Finite.mem_toFinset] using hpair

lemma exact_circles_finite (P : Finset ℝ²) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3}).Finite := by
  refine (rich_circles_finite P).subset fun s hs => ⟨hs.1, ?_⟩
  rw [contacts_card, hs.2]

lemma exact_finset_card_le_sq (P : Finset ℝ²) (T : Finset (Sphere ℝ²))
    (hT : ∀ s ∈ T, s.radius = 1 ∧ (P.filter fun p => p ∈ s).card = 3) :
    T.card ≤ P.card ^ 2 := by
  have hheavy := OMA.R_Erdos104_erdos_104_R1.RichIncidences.heavy_bound P T
    (fun s => P.filter fun p => p ∈ s) 2 2
    (fun s _ => filter_subset _ _)
    (fun s hs => by have := (hT s hs).2; omega)
    (fun p hp => by
      have hne := (Finset.mem_offDiag.mp hp).2.2
      have hsub : (↑(T.filter fun c => p.1 ∈ P.filter (· ∈ c) ∧ p.2 ∈ P.filter (· ∈ c)) :
          Set (Sphere ℝ²)) ⊆ {s : Sphere ℝ² | s.radius = 1 ∧ p.1 ∈ s ∧ p.2 ∈ s} := by
        intro s hs
        obtain ⟨hsT, hm1, hm2⟩ := Finset.mem_filter.mp hs
        exact ⟨(hT s hsT).1, (Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2⟩
      obtain ⟨hf, hbound⟩ := pair_circles_finite hne
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub hf).trans hbound)
  have hoff : P.offDiag.card ≤ P.card ^ 2 := by
    rw [Finset.offDiag_card, pow_two]; exact Nat.sub_le _ _
  omega

lemma exists_two_candidates (u v : ℝ²) (r t : ℝ) :
    ∃ F : Finset ℝ², F.card ≤ 2 ∧
      (u ≠ v → ∀ c : ℝ², dist c u = r → dist c v = t → c ∈ F) := by
  by_cases h : ∃ p q : ℝ², p ≠ q ∧ dist p u = r ∧ dist p v = t ∧ dist q u = r ∧ dist q v = t
  · obtain ⟨p, q, hpq, hpu, hpv, hqu, hqv⟩ := h
    refine ⟨{p, q}, Finset.card_le_two, fun huv c hcu hcv => ?_⟩
    rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin huv hpq
      hpu hqu hcu hpv hqv hcv with hc | hc <;> simp [hc]
  · by_cases h' : ∃ p : ℝ², dist p u = r ∧ dist p v = t
    · obtain ⟨p, hpu, hpv⟩ := h'
      refine ⟨{p}, by simp, fun _ c hcu hcv => ?_⟩
      by_contra hc
      exact h ⟨c, p, by simpa using hc, hcu, hcv, hpu, hpv⟩
    · exact ⟨∅, by simp, fun _ c hcu hcv => (h' ⟨c, hcu, hcv⟩).elim⟩

lemma chord_circles_sq_le (P : Finset ℝ²) (d : ℝ) :
    ({s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ dist a b = d ∧ a ∈ s ∧ b ∈ s}.ncard) ^ 2 ≤
      12 * P.card ^ 3 := by
  have hsq_deg : ∑ a ∈ P, (P.filter fun b => dist a b = d).card ^ 2 ≤ 3 * P.card ^ 2 := by
    have hexp : ∀ a : ℝ², (P.filter fun b => dist a b = d).card ^ 2 =
        ∑ b ∈ P, ∑ c ∈ P, if dist a b = d ∧ dist a c = d then 1 else 0 := by
      intro a
      rw [Finset.card_filter, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : dist a b = d <;> by_cases h2 : dist a c = d <;> simp [h1, h2]
    have hswap : ∑ a ∈ P, (P.filter fun b => dist a b = d).card ^ 2 =
        ∑ b ∈ P, ∑ c ∈ P, (P.filter fun a => dist a b = d ∧ dist a c = d).card := by
      simp_rw [hexp, Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hinner : ∀ b c : ℝ², (P.filter fun a => dist a b = d ∧ dist a c = d).card ≤
        (if b = c then P.card else 0) + 2 := by
      intro b c
      by_cases hbc : b = c
      · rw [if_pos hbc]; exact (Finset.card_filter_le _ _).trans (Nat.le_add_right _ _)
      · rw [if_neg hbc, zero_add]
        obtain ⟨F, hF2, hF⟩ := exists_two_candidates b c d d
        refine (Finset.card_le_card fun a ha => ?_).trans hF2
        obtain ⟨_, hab, hac⟩ := Finset.mem_filter.mp ha
        exact hF hbc a hab hac
    calc ∑ a ∈ P, (P.filter fun b => dist a b = d).card ^ 2
        = ∑ b ∈ P, ∑ c ∈ P, (P.filter fun a => dist a b = d ∧ dist a c = d).card := hswap
      _ ≤ ∑ b ∈ P, ∑ c ∈ P, ((if b = c then P.card else 0) + 2) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hinner b c
      _ = ∑ _b ∈ P, (P.card + P.card * 2) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hb, Finset.sum_const, smul_eq_mul]
      _ = 3 * P.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hsum_sq : (∑ a ∈ P, (P.filter fun b => dist a b = d).card) ^ 2 ≤ 3 * P.card ^ 3 := by
    calc (∑ a ∈ P, (P.filter fun b => dist a b = d).card) ^ 2
        ≤ P.card * ∑ a ∈ P, (P.filter fun b => dist a b = d).card ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := P)
            (f := fun a => (P.filter fun b => dist a b = d).card)
      _ ≤ P.card * (3 * P.card ^ 2) := Nat.mul_le_mul_left _ hsq_deg
      _ = 3 * P.card ^ 3 := by ring
  choose F hF2 hF using fun x : ℝ² × ℝ² => exists_two_candidates x.1 x.2 1 1
  set E : Finset (ℝ² × ℝ²) := (P ×ˢ P).filter fun x => dist x.1 x.2 = d with hEdef
  have hEcard : E.card = ∑ a ∈ P, (P.filter fun b => dist a b = d).card := by
    rw [hEdef, Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  have hmaps : ∀ s ∈ {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ dist a b = d ∧ a ∈ s ∧ b ∈ s},
      s.center ∈ (↑(E.biUnion F) : Set ℝ²) := by
    rintro s ⟨hs1, a, ha, b, hb, hab, hd, has, hbs⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hd⟩, ?_⟩
    exact hF (a, b) hab s.center (by rw [dist_comm, ← hs1]; exact mem_sphere.mp has)
      (by rw [dist_comm, ← hs1]; exact mem_sphere.mp hbs)
  have hinj : Set.InjOn Sphere.center {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ dist a b = d ∧ a ∈ s ∧ b ∈ s} :=
    fun s hs t ht hst => Sphere.ext hst (hs.1.trans ht.1.symm)
  have hncard : {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ dist a b = d ∧ a ∈ s ∧ b ∈ s}.ncard ≤ 2 * E.card := by
    calc _ ≤ (↑(E.biUnion F) : Set ℝ²).ncard :=
            Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
      _ = (E.biUnion F).card := Set.ncard_coe_finset _
      _ ≤ ∑ x ∈ E, (F x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ E, 2 := Finset.sum_le_sum fun x _ => hF2 x
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc _ ≤ (2 * E.card) ^ 2 := Nat.pow_le_pow_left hncard 2
    _ = 4 * E.card ^ 2 := by ring
    _ ≤ 4 * (3 * P.card ^ 3) := by rw [hEcard]; exact Nat.mul_le_mul_left 4 hsum_sq
    _ = 12 * P.card ^ 3 := by ring

lemma linear_circle_of_rich4_triples {Q : Finset ℝ²} {F : Finset (Finset ℝ²)} {α : ℝ}
    (hα : 0 < α) (hQ1 : 1 ≤ Q.card)
    (hF_sub : F ⊆ Q.powersetCard 3)
    (hF_rich : ∀ t ∈ F, ∃ s : Sphere ℝ², s.radius = 1 ∧ (∀ p ∈ t, p ∈ s) ∧
      4 ≤ (Q.filter fun p => p ∈ s).card)
    (hF_card : α * (Q.card : ℝ) ^ 3 ≤ (F.card : ℝ)) :
    ∃ s₀ : Sphere ℝ², s₀.radius = 1 ∧
      3 * α * (Q.card : ℝ) ≤ ((Q.filter fun p => p ∈ s₀).card : ℝ) := by
  have hR4_fin : ({s : Sphere ℝ² | s.radius = 1 ∧ 4 ≤ (Q.filter fun p => p ∈ s).card}).Finite :=
    (rich_circles_finite Q).subset fun s hs => ⟨hs.1, by have := hs.2; omega⟩
  set R4 := hR4_fin.toFinset
  have hF_in_biUnion : F ⊆ R4.biUnion (fun s => (Q.filter fun p => p ∈ s).powersetCard 3) := by
    intro t ht
    obtain ⟨s, hr, hts, h4⟩ := hF_rich t ht
    obtain ⟨htQ, ht3⟩ := Finset.mem_powersetCard.mp (hF_sub ht)
    refine Finset.mem_biUnion.mpr ⟨s, hR4_fin.mem_toFinset.mpr ⟨hr, h4⟩, ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨fun p hp => Finset.mem_filter.mpr ⟨htQ hp, hts p hp⟩, ht3⟩
  have hcard_le : F.card ≤ ∑ s ∈ R4, ((Q.filter fun p => p ∈ s).card).choose 3 := by
    calc F.card ≤ (R4.biUnion (fun s => (Q.filter fun p => p ∈ s).powersetCard 3)).card :=
            Finset.card_le_card hF_in_biUnion
      _ ≤ ∑ s ∈ R4, ((Q.filter fun p => p ∈ s).powersetCard 3).card := Finset.card_biUnion_le
      _ = ∑ s ∈ R4, ((Q.filter fun p => p ∈ s).card).choose 3 := by
          refine Finset.sum_congr rfl fun s _ => Finset.card_powersetCard 3 _
  set M := R4.sup (fun s => (Q.filter fun p => p ∈ s).card)
  have hchoose3_bound : ∀ k : ℕ, 6 * k.choose 3 ≤ k * (k * (k - 1)) := by
    intro k
    have hdesc : k.descFactorial 3 = Nat.factorial 3 * k.choose 3 :=
      Nat.descFactorial_eq_factorial_mul_choose k 3
    have h3fact : Nat.factorial 3 = 6 := by decide
    have hdesc_expand : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    rw [h3fact, hdesc_expand] at hdesc
    calc 6 * k.choose 3 = k * (k - 1) * (k - 2) := hdesc.symm
      _ ≤ k * (k - 1) * k := Nat.mul_le_mul_left _ (Nat.sub_le k 2)
      _ = k * (k * (k - 1)) := by ring
  have h6F : 6 * F.card ≤ M * ∑ s ∈ R4, (Q.filter fun p => p ∈ s).offDiag.card := by
    calc 6 * F.card
        ≤ 6 * ∑ s ∈ R4, ((Q.filter fun p => p ∈ s).card).choose 3 := Nat.mul_le_mul_left 6 hcard_le
      _ = ∑ s ∈ R4, 6 * ((Q.filter fun p => p ∈ s).card).choose 3 := Finset.mul_sum _ _ _
      _ ≤ ∑ s ∈ R4, M * (Q.filter fun p => p ∈ s).offDiag.card := by
          refine Finset.sum_le_sum fun s hs => ?_
          set ks := (Q.filter fun p => p ∈ s).card
          have hks_M : ks ≤ M := Finset.le_sup (f := fun s => (Q.filter fun p => p ∈ s).card) hs
          have hoff_eq : (Q.filter fun p => p ∈ s).offDiag.card = ks * (ks - 1) := by
            rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
          rw [hoff_eq]
          exact (hchoose3_bound ks).trans (Nat.mul_le_mul_right _ hks_M)
      _ = M * ∑ s ∈ R4, (Q.filter fun p => p ∈ s).offDiag.card := (Finset.mul_sum _ _ _).symm
  -- Bound ∑ s ∈ R4, offDiag.card ≤ 2 * Q.card ^ 2 using heavy_bound at k = 0? Or direct pair exchange!
  have hpairs_sum : ∑ s ∈ R4, (Q.filter fun p => p ∈ s).offDiag.card ≤ 2 * Q.card ^ 2 := by
    have hexch : ∑ s ∈ R4, (Q.filter fun p => p ∈ s).offDiag.card =
        ∑ p ∈ Q.offDiag, (R4.filter fun s => p.1 ∈ Q.filter (· ∈ s) ∧ p.2 ∈ Q.filter (· ∈ s)).card := by
      have hrow : ∀ s ∈ R4, (Q.filter fun p => p ∈ s).offDiag =
          Q.offDiag.filter (fun p => p.1 ∈ Q.filter (· ∈ s) ∧ p.2 ∈ Q.filter (· ∈ s)) := by
        intro s _
        ext p
        simp only [Finset.mem_offDiag, Finset.mem_filter]
        tauto
      rw [Finset.sum_congr rfl fun s hs => congrArg Finset.card (hrow s hs)]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hexch]
    calc _ ≤ ∑ _p ∈ Q.offDiag, 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hne := (Finset.mem_offDiag.mp hp).2.2
            have hsub : (↑(R4.filter fun s => p.1 ∈ Q.filter (· ∈ s) ∧ p.2 ∈ Q.filter (· ∈ s)) :
                Set (Sphere ℝ²)) ⊆ {s : Sphere ℝ² | s.radius = 1 ∧ p.1 ∈ s ∧ p.2 ∈ s} := by
              intro s hs
              obtain ⟨hsR4, hm1, hm2⟩ := Finset.mem_filter.mp hs
              have hsr : s.radius = 1 := (hR4_fin.mem_toFinset.mp hsR4).1
              exact ⟨hsr, (Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2⟩
            obtain ⟨hf, h2⟩ := pair_circles_finite hne
            rw [← Set.ncard_coe_finset]
            exact (Set.ncard_le_ncard hsub hf).trans h2
      _ = 2 * Q.offDiag.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * Q.card ^ 2 := Nat.mul_le_mul_left 2 (by rw [Finset.offDiag_card, pow_two]; exact Nat.sub_le _ _)
  have h6F_le : 6 * F.card ≤ 2 * M * Q.card ^ 2 := by
    calc 6 * F.card ≤ M * (2 * Q.card ^ 2) := h6F.trans (Nat.mul_le_mul_left M hpairs_sum)
      _ = 2 * M * Q.card ^ 2 := by ring
  have hQ_pos_r : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ1
  have hM_ge : 3 * α * (Q.card : ℝ) ≤ (M : ℝ) := by
    have hcast : 6 * (F.card : ℝ) ≤ 2 * (M : ℝ) * (Q.card : ℝ) ^ 2 := by exact_mod_cast h6F_le
    have hlow : 6 * α * (Q.card : ℝ) ^ 3 ≤ 2 * (M : ℝ) * (Q.card : ℝ) ^ 2 := by linarith
    have hsq_pos : (0 : ℝ) < 2 * (Q.card : ℝ) ^ 2 := by positivity
    have hmul : (3 * α * (Q.card : ℝ)) * (2 * (Q.card : ℝ) ^ 2) ≤
        (M : ℝ) * (2 * (Q.card : ℝ) ^ 2) := by linarith [show (3 * α * (Q.card : ℝ)) *
          (2 * (Q.card : ℝ) ^ 2) = 6 * α * (Q.card : ℝ) ^ 3 by ring,
          show (M : ℝ) * (2 * (Q.card : ℝ) ^ 2) = 2 * (M : ℝ) * (Q.card : ℝ) ^ 2 by ring]
    exact le_of_mul_le_mul_right hmul hsq_pos
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
    exact_mod_cast this
  have hR4_ne : R4.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [M, hemp] at hM_pos
  obtain ⟨s₀, hs₀R4, hs₀M⟩ := Finset.exists_mem_eq_sup R4 hR4_ne
    (fun s => (Q.filter fun p => p ∈ s).card)
  refine ⟨s₀, (hR4_fin.mem_toFinset.mp hs₀R4).1, ?_⟩
  have hMeq : (M : ℝ) = ((Q.filter fun p => p ∈ s₀).card : ℝ) := by
    dsimp only [M]; rw [hs₀M]
  linarith

/- Section 3: Szemerédi Regularity Shadow-Graph Forcing & Compact `[0, 6)²` Localization -/

lemma shadow_graph_trefoil_forcing {Q : Finset ℝ²} {T : Finset (Sphere ℝ²)} {η : ℝ}
    (hT : ∀ s ∈ T, s.radius = 1 ∧ (Q.filter fun p => p ∈ s).card = 3)
    (hpair : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      (T.filter fun s => u ∈ s ∧ v ∈ s).card ≤ 2)
    (hdense : η * (Q.card : ℝ) ^ 2 ≤ (T.card : ℝ)) :
    ∃ ShadowTris ⊆ Q.powersetCard 3,
      (∀ t ∈ ShadowTris, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → ∃ s ∈ T, u ∈ s ∧ v ∈ s) ∧
      SimpleGraph.triangleRemovalBound (η / 2) * (Q.card : ℝ) ^ 3 ≤ (ShadowTris.card : ℝ) := by
  let G : SimpleGraph ↥Q :=
    SimpleGraph.fromRel (fun u v => ∃ s ∈ T, (u : ℝ²) ∈ s ∧ (v : ℝ²) ∈ s)
  have hfar : G.FarFromTriangleFree (η / 2) := by
    rw [SimpleGraph.farFromTriangleFree_iff]
    intro H _ hHG hHfree
    have hcardQ : Fintype.card ↥Q = Q.card := Fintype.card_coe Q
    rw [hcardQ]
    have hex_missing : ∀ s ∈ T, ∃ e ∈ G.edgeFinset \ H.edgeFinset,
        ∀ (x : ↥Q), x ∈ e → (x : ℝ²) ∈ s := by
      intro s hs
      have hc3 : (Q.filter fun p => p ∈ s).card = 3 := (hT s hs).2
      rw [Finset.card_eq_three] at hc3
      obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := hc3
      have haQ : a ∈ Q ∧ a ∈ s := Finset.mem_filter.mp (habc ▸ by simp)
      have hbQ : b ∈ Q ∧ b ∈ s := Finset.mem_filter.mp (habc ▸ by simp)
      have hcQ : c ∈ Q ∧ c ∈ s := Finset.mem_filter.mp (habc ▸ by simp)
      let qa : ↥Q := ⟨a, haQ.1⟩
      let qb : ↥Q := ⟨b, hbQ.1⟩
      let qc : ↥Q := ⟨c, hcQ.1⟩
      have hne_ab : qa ≠ qb := fun h => hab (congrArg Subtype.val h)
      have hne_ac : qa ≠ qc := fun h => hac (congrArg Subtype.val h)
      have hne_bc : qb ≠ qc := fun h => hbc (congrArg Subtype.val h)
      have hadj_ab : G.Adj qa qb := ⟨hne_ab, Or.inl ⟨s, hs, haQ.2, hbQ.2⟩⟩
      have hadj_ac : G.Adj qa qc := ⟨hne_ac, Or.inl ⟨s, hs, haQ.2, hcQ.2⟩⟩
      have hadj_bc : G.Adj qb qc := ⟨hne_bc, Or.inl ⟨s, hs, hbQ.2, hcQ.2⟩⟩
      by_contra hall
      have hHad_ab : H.Adj qa qb := by
        have hnot : s(qa, qb) ∉ G.edgeFinset \ H.edgeFinset := fun hm =>
          hall ⟨s(qa, qb), hm, fun x hx => by
            rcases Sym2.mem_iff.mp hx with rfl | rfl; exact haQ.2; exact hbQ.2⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet] at hnot
        push Not at hnot
        exact hnot hadj_ab
      have hHad_ac : H.Adj qa qc := by
        have hnot : s(qa, qc) ∉ G.edgeFinset \ H.edgeFinset := fun hm =>
          hall ⟨s(qa, qc), hm, fun x hx => by
            rcases Sym2.mem_iff.mp hx with rfl | rfl; exact haQ.2; exact hcQ.2⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet] at hnot
        push Not at hnot
        exact hnot hadj_ac
      have hHad_bc : H.Adj qb qc := by
        have hnot : s(qb, qc) ∉ G.edgeFinset \ H.edgeFinset := fun hm =>
          hall ⟨s(qb, qc), hm, fun x hx => by
            rcases Sym2.mem_iff.mp hx with rfl | rfl; exact hbQ.2; exact hcQ.2⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet] at hnot
        push Not at hnot
        exact hnot hadj_bc
      exact hHfree {qa, qb, qc} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hHad_ab, hHad_ac, hHad_bc⟩)
    set E_del := G.edgeFinset \ H.edgeFinset
    choose fe hfe_mem hfe_s using hex_missing
    have hcount : T.card ≤ 2 * E_del.card := by
      have hpart_T : ∑ e ∈ E_del, (T.attach.filter fun s => fe s.1 s.2 = e).card = T.card := by
        have hfib := Finset.sum_card_fiberwise_eq_card_filter T.attach E_del (fun s => fe s.1 s.2)
        have hall_in : (T.attach.filter fun s => fe s.1 s.2 ∈ E_del) = T.attach :=
          Finset.filter_true_of_mem fun s _ => hfe_mem s.1 s.2
        rw [hall_in, Finset.card_attach] at hfib
        exact hfib
      rw [← hpart_T]
      calc ∑ e ∈ E_del, (T.attach.filter fun s => fe s.1 s.2 = e).card
          ≤ ∑ _e ∈ E_del, 2 := by
            refine Finset.sum_le_sum fun e he => ?_
            have heG : e ∈ G.edgeFinset := (Finset.mem_sdiff.mp he).1
            induction e using Sym2.ind with
            | _ u v =>
              have hadj : G.Adj u v := by
                rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
              have hne_val : (u : ℝ²) ≠ (v : ℝ²) := fun h => hadj.ne (Subtype.ext h)
              have hinj_sub : Function.Injective (fun s : {x // x ∈ T} => s.1) := Subtype.val_injective
              have hsub : (T.attach.filter fun s => fe s.1 s.2 = s(u, v)).image (fun s => s.1) ⊆
                  T.filter (fun s => (u : ℝ²) ∈ s ∧ (v : ℝ²) ∈ s) := by
                intro s hs
                rcases Finset.mem_image.mp hs with ⟨⟨s', hs'T⟩, hs'f, rfl⟩
                have hfe_eq := (Finset.mem_filter.mp hs'f).2
                have hmem_uv := hfe_s s' hs'T
                rw [hfe_eq] at hmem_uv
                exact Finset.mem_filter.mpr ⟨hs'T, hmem_uv u (Sym2.mem_mk_left u v),
                  hmem_uv v (Sym2.mem_mk_right u v)⟩
              calc (T.attach.filter fun s => fe s.1 s.2 = s(u, v)).card
                  = ((T.attach.filter fun s => fe s.1 s.2 = s(u, v)).image (fun s => s.1)).card :=
                    (Finset.card_image_of_injective _ hinj_sub).symm
                _ ≤ (T.filter fun s => (u : ℝ²) ∈ s ∧ (v : ℝ²) ∈ s).card :=
                    Finset.card_le_card hsub
                _ ≤ 2 := hpair u.1 u.2 v.1 v.2 hne_val
        _ = 2 * E_del.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hE_eq : E_del.card = G.edgeFinset.card - H.edgeFinset.card :=
      Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hHG)
    have hcast_sub : ((G.edgeFinset.card - H.edgeFinset.card : ℕ) : ℝ) =
        (G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ) :=
      Nat.cast_sub (Finset.card_le_card (SimpleGraph.edgeFinset_mono hHG))
    have hT_le : (T.card : ℝ) ≤ 2 * ((G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)) := by
      rw [← hcast_sub, ← hE_eq]
      exact_mod_cast hcount
    push_cast
    linarith
  have htri := hfar.le_card_cliqueFinset
  have hcardQ : Fintype.card ↥Q = Q.card := Fintype.card_coe Q
  rw [hcardQ] at htri
  let emb : ↥Q ↪ ℝ² := Function.Embedding.subtype _
  have hinj_emb : Function.Injective (fun c : Finset ↥Q => c.map emb) :=
    Finset.map_injective emb
  refine ⟨(G.cliqueFinset 3).image (fun c => c.map emb), ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩
    rw [SimpleGraph.mem_cliqueFinset_iff] at hc
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_map, hc.card_eq]⟩
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩
    exact q.2
  · intro t ht u hu v hv huv
    rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩
    rw [SimpleGraph.mem_cliqueFinset_iff] at hc
    rcases Finset.mem_map.mp hu with ⟨qu, hqu, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨qv, hqv, rfl⟩
    have hne_q : qu ≠ qv := fun h => huv (congrArg Subtype.val h)
    have hadj : G.Adj qu qv := hc.1 hqu hqv hne_q
    rcases hadj.2 with ⟨s, hs, hus, hvs⟩ | ⟨s, hs, hvs, hus⟩
    · exact ⟨s, hs, hus, hvs⟩
    · exact ⟨s, hs, hus, hvs⟩
  · rw [Finset.card_image_of_injective _ hinj_emb]
    exact htri

lemma min_degree_core :
    ∀ (m : ℕ) (P : Finset ℝ²), P.card = m →
    ∀ (T : Finset (Sphere ℝ²)),
      (∀ s ∈ T, (P.filter fun p => p ∈ s).card = 3) →
      ∀ (d : ℝ), 0 ≤ d → d * (P.card : ℝ) < (T.card : ℝ) →
      ∃ Q ⊆ P, ∃ T' ⊆ T,
        (∀ s ∈ T', P.filter (fun p => p ∈ s) ⊆ Q) ∧
        (T.card : ℝ) - d * (P.card : ℝ) ≤ (T'.card : ℝ) ∧
        (∀ p ∈ Q, d ≤ ((T'.filter fun s => p ∈ s).card : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro P hP T hT d _ hlt
    rw [hP] at hlt
    simp only [Nat.cast_zero, mul_zero] at hlt
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by exact_mod_cast hlt : 0 < T.card)
    have h0 := hT s hs
    rw [Finset.card_eq_zero.mp hP] at h0
    simp at h0
  | succ m ih =>
    intro P hP T hT d hd hlt
    by_cases hall : ∀ p ∈ P, d ≤ ((T.filter fun s => p ∈ s).card : ℝ)
    · refine ⟨P, Subset.rfl, T, Subset.rfl, fun _ _ => filter_subset _ _, ?_, hall⟩
      linarith [mul_nonneg hd (Nat.cast_nonneg P.card)]
    · push Not at hall
      obtain ⟨p, hpP, hdeg⟩ := hall
      let P1 := P.erase p
      let T1 := T.filter fun s => p ∉ s
      have hP1card : P1.card = m := by
        dsimp [P1]; rw [Finset.card_erase_of_mem hpP, hP]; omega
      have hfilt_eq : ∀ s ∈ T1, P1.filter (fun q => q ∈ s) = P.filter (fun q => q ∈ s) := by
        intro s hs
        have hps : p ∉ s := (Finset.mem_filter.mp hs).2
        ext q
        simp only [P1, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun heq => hps (heq ▸ h.2), h.1⟩, h.2⟩⟩
      have hT1card : T1.card + (T.filter fun s => p ∈ s).card = T.card := by
        dsimp [T1]; rw [add_comm]; exact Finset.card_filter_add_card_filter_not (fun s => p ∈ s)
      have hPcast : (P.card : ℝ) = (P1.card : ℝ) + 1 := by rw [hP, hP1card]; push_cast; ring
      have hT1cast : (T.card : ℝ) - d * (P.card : ℝ) ≤ (T1.card : ℝ) - d * (P1.card : ℝ) := by
        have hsum : (T1.card : ℝ) + ((T.filter fun s => p ∈ s).card : ℝ) = (T.card : ℝ) := by
          exact_mod_cast hT1card
        rw [hPcast]; linarith
      obtain ⟨Q, hQP1, T', hT'T1, hsubQ, hcard', hmindeg⟩ :=
        ih P1 hP1card T1 (fun s hs => by rw [hfilt_eq s hs]; exact hT s (Finset.mem_filter.mp hs).1)
          d hd (by linarith)
      refine ⟨Q, hQP1.trans (Finset.erase_subset p P), T', hT'T1.trans (filter_subset _ _),
        fun s hs => ?_, hT1cast.trans hcard', hmindeg⟩
      rw [← hfilt_eq s (hT'T1 hs)]
      exact hsubQ s hs

lemma coord_diff_le_one {s : Sphere ℝ²} (hr : s.radius = 1) {p : ℝ²} (hp : p ∈ s) (j : Fin 2) :
    |p j - s.center j| ≤ 1 := by
  have hd : dist p s.center = 1 := (mem_sphere.mp hp).trans hr
  have h1 : ‖p j - s.center j‖ ≤ ‖p - s.center‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - s.center) j
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (by rw [← dist_eq_norm, hd])

lemma exists_shift_interval (x : ℝ) :
    ∃ t ∈ ({0, 2, 4} : Finset ℤ), ∃ i : ℤ,
      (6 * i + t : ℝ) ≤ x - 1 ∧ x + 1 < (6 * (i + 1) + t : ℝ) := by
  let k : ℤ := ⌊x - 1⌋
  let q : ℤ := k / 6
  let r : ℤ := k % 6
  have hqr' : (6 : ℝ) * (q : ℝ) + (r : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod k 6
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by decide)
  have hr6 : r < 6 := Int.emod_lt_of_pos k (by decide)
  have hk_le : (k : ℝ) ≤ x - 1 := Int.floor_le (x - 1)
  have hk_lt : x - 1 < (k : ℝ) + 1 := Int.lt_floor_add_one (x - 1)
  by_cases h2 : r < 2
  · refine ⟨0, by decide, q, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      push_cast; linarith
    · have : (r : ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by omega)
      push_cast; linarith
  · by_cases h4 : r < 4
    · refine ⟨2, by decide, q, ?_, ?_⟩
      · have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
        push_cast; linarith
      · have : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
        push_cast; linarith
    · refine ⟨4, by decide, q, ?_, ?_⟩
      · have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 4 ≤ r by omega)
        push_cast; linarith
      · have : (r : ℝ) ≤ 5 := by exact_mod_cast (show r ≤ 5 by omega)
        push_cast; linarith

lemma sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have h1 : (f a + ∑ i ∈ t, f i) ^ 2 = f a ^ 2 + 2 * f a * ∑ i ∈ t, f i + (∑ i ∈ t, f i) ^ 2 := by
      ring
    omega

lemma translate_box_count (B : Finset ℝ²) (v : ℝ²)
    (hv : ∀ p ∈ B, v 0 ≤ p 0 ∧ p 0 < v 0 + 6 ∧ v 1 ≤ p 1 ∧ p 1 < v 1 + 6) :
    ∃ Q : Finset ℝ², Q.card = B.card ∧
      (∀ q ∈ Q, 0 ≤ q 0 ∧ q 0 < 6 ∧ 0 ≤ q 1 ∧ q 1 < 6) ∧
      ({s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (B : Set ℝ²) | p ∈ s}.ncard = 3} \
        {s : Sphere ℝ² | s.radius = 1 ∧
          ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}).ncard =
      ({s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3} \
        {s : Sphere ℝ² | s.radius = 1 ∧
          ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}).ncard := by
  let τ : ℝ² ≃ ℝ² := Equiv.subRight v
  let Q : Finset ℝ² := B.image τ
  have hQcard : Q.card = B.card := Finset.card_image_of_injective B τ.injective
  have hQbox : ∀ q ∈ Q, 0 ≤ q 0 ∧ q 0 < 6 ∧ 0 ≤ q 1 ∧ q 1 < 6 := by
    intro q hq
    obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp hq
    have hp := hv p hpB
    simp only [τ, Equiv.subRight_apply, PiLp.sub_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let φ : Sphere ℝ² ≃ Sphere ℝ² :=
    { toFun := fun s => ⟨s.center - v, s.radius⟩
      invFun := fun s => ⟨s.center + v, s.radius⟩
      left_inv := fun s => by cases s; simp
      right_inv := fun s => by cases s; simp }
  have hmem_iff (p : ℝ²) (s : Sphere ℝ²) : τ p ∈ φ s ↔ p ∈ s := by
    change dist (p - v) (s.center - v) = s.radius ↔ dist p s.center = s.radius
    rw [dist_sub_right]
  have hdist_eq (a b : ℝ²) : dist (τ a) (τ b) = dist a b := by
    simp only [τ, Equiv.subRight_apply, dist_sub_right]
  have hncard_eq (s : Sphere ℝ²) :
      {p ∈ (Q : Set ℝ²) | p ∈ φ s}.ncard = {p ∈ (B : Set ℝ²) | p ∈ s}.ncard := by
    rw [← contacts_card, ← contacts_card]
    have hfilt : Q.filter (fun q => q ∈ φ s) = (B.filter (fun p => p ∈ s)).image τ := by
      ext q
      simp only [Q, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hpB, rfl⟩, hqs⟩
        exact ⟨p, ⟨hpB, (hmem_iff p s).mp hqs⟩, rfl⟩
      · rintro ⟨p, ⟨hpB, hps⟩, rfl⟩
        exact ⟨⟨p, hpB, rfl⟩, (hmem_iff p s).mpr hps⟩
    rw [hfilt, Finset.card_image_of_injective _ τ.injective]
  let SB := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (B : Set ℝ²) | p ∈ s}.ncard = 3} \
    {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
  let SQ := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3} \
    {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
  have himage : φ '' SB = SQ := by
    ext t
    constructor
    · rintro ⟨s, ⟨⟨hr, h3⟩, hnd⟩, rfl⟩
      refine ⟨⟨hr, by rw [hncard_eq]; exact h3⟩, ?_⟩
      rintro ⟨_, a', ha', b', hb', hab', hd', has', hbs'⟩
      obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hb'
      exact hnd ⟨hr, a, haB, b, hbB, fun h => hab' (congrArg τ h),
        (hdist_eq a b).symm.trans hd', (hmem_iff a s).mp has', (hmem_iff b s).mp hbs'⟩
    · rintro ⟨⟨hr, h3⟩, hnd⟩
      refine ⟨φ.symm t, ⟨⟨hr, ?_⟩, ?_⟩, φ.apply_symm_apply t⟩
      · have := hncard_eq (φ.symm t)
        rw [φ.apply_symm_apply] at this
        linarith
      · rintro ⟨_, a, haB, b, hbB, hab, hd, has, hbs⟩
        have ha' : τ a ∈ Q := Finset.mem_image.mpr ⟨a, haB, rfl⟩
        have hb' : τ b ∈ Q := Finset.mem_image.mpr ⟨b, hbB, rfl⟩
        have has' : τ a ∈ t := by
          have := (hmem_iff a (φ.symm t)).mpr has; rwa [φ.apply_symm_apply] at this
        have hbs' : τ b ∈ t := by
          have := (hmem_iff b (φ.symm t)).mpr hbs; rwa [φ.apply_symm_apply] at this
        exact hnd ⟨hr, τ a, ha', τ b, hb', fun h => hab (τ.injective h),
          (hdist_eq a b).trans hd, has', hbs'⟩
  refine ⟨Q, hQcard, hQbox, ?_⟩
  change SB.ncard = SQ.ncard
  rw [← himage]
  exact (Set.ncard_image_of_injective SB φ.injective).symm

lemma shift_partition_bound (P : Finset ℝ²) (tx ty : ℤ) (N0 : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hloc : ∀ Q : Finset ℝ², N0 ≤ Q.card →
      (∀ q ∈ Q, 0 ≤ q 0 ∧ q 0 < 6 ∧ 0 ≤ q 1 ∧ q 1 < 6) →
      (({s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3} \
        {s : Sphere ℝ² | s.radius = 1 ∧
          ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}).ncard : ℝ) ≤
        δ * (Q.card : ℝ) ^ 2) :
    let cell : ℝ² → ℤ × ℤ := fun p => (⌊(p 0 - (tx : ℝ)) / 6⌋, ⌊(p 1 - (ty : ℝ)) / 6⌋)
    let cells := P.image cell
    (∑ c ∈ cells,
      (({s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ ((P.filter fun p => cell p = c) : Set ℝ²) | p ∈ s}.ncard = 3} \
        {s : Sphere ℝ² | s.radius = 1 ∧
          ∃ a ∈ P.filter (fun p => cell p = c), ∃ b ∈ P.filter (fun p => cell p = c),
            a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}).ncard : ℝ)) ≤
      (N0 : ℝ) * (P.card : ℝ) + δ * (P.card : ℝ) ^ 2 := by
  intro cell cells
  have hpart : ∑ c ∈ cells, (P.filter fun p => cell p = c).card = P.card :=
    Finset.sum_card_fiberwise_eq_card_filter P cells cell |>.trans (by
      rw [Finset.filter_true_of_mem (fun p hp => Finset.mem_image_of_mem cell hp)])
  have hcell_bound : ∀ c ∈ cells,
      (({s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ ((P.filter fun p => cell p = c) : Set ℝ²) | p ∈ s}.ncard = 3} \
        {s : Sphere ℝ² | s.radius = 1 ∧
          ∃ a ∈ P.filter (fun p => cell p = c), ∃ b ∈ P.filter (fun p => cell p = c),
            a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}).ncard : ℝ) ≤
      (N0 : ℝ) * ((P.filter fun p => cell p = c).card : ℝ) +
        δ * ((P.filter fun p => cell p = c).card : ℝ) ^ 2 := by
    intro c _
    let B := P.filter fun p => cell p = c
    let SB := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (B : Set ℝ²) | p ∈ s}.ncard = 3} \
      {s : Sphere ℝ² | s.radius = 1 ∧
        ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
    change (SB.ncard : ℝ) ≤ (N0 : ℝ) * (B.card : ℝ) + δ * (B.card : ℝ) ^ 2
    by_cases hbig : N0 ≤ B.card
    · obtain ⟨v, hv0, hv1⟩ := exists_point_coords (6 * (c.1 : ℝ) + (tx : ℝ)) (6 * (c.2 : ℝ) + (ty : ℝ))
      have hv : ∀ p ∈ B, v 0 ≤ p 0 ∧ p 0 < v 0 + 6 ∧ v 1 ≤ p 1 ∧ p 1 < v 1 + 6 := by
        intro p hp
        have hcp : cell p = c := (Finset.mem_filter.mp hp).2
        obtain ⟨hl0, hu0⟩ := Int.floor_eq_iff.mp (congrArg Prod.fst hcp)
        obtain ⟨hl1, hu1⟩ := Int.floor_eq_iff.mp (congrArg Prod.snd hcp)
        rw [hv0, hv1]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨Q, hQcard, hQbox, hQnc⟩ := translate_box_count B v hv
      have hQb := hloc Q (hQcard.symm ▸ hbig) hQbox
      rw [← hQnc, hQcard] at hQb
      linarith [show (0 : ℝ) ≤ (N0 : ℝ) * (B.card : ℝ) by positivity]
    · have hfinB : SB.Finite := (exact_circles_finite B).subset Set.sdiff_subset
      have hle_sq : SB.ncard ≤ B.card ^ 2 := by
        rw [Set.ncard_eq_toFinset_card SB hfinB]
        exact exact_finset_card_le_sq B hfinB.toFinset fun s hs => by
          have hs' := hfinB.mem_toFinset.mp hs
          exact ⟨hs'.1.1, by rw [contacts_card]; exact hs'.1.2⟩
      have hltN0 : B.card ≤ N0 := by omega
      have hle_lin : SB.ncard ≤ N0 * B.card :=
        hle_sq.trans (by rw [pow_two]; exact Nat.mul_le_mul_right B.card hltN0)
      have hle_r : (SB.ncard : ℝ) ≤ (N0 : ℝ) * (B.card : ℝ) := by exact_mod_cast hle_lin
      linarith [show (0 : ℝ) ≤ δ * (B.card : ℝ) ^ 2 by positivity]
  have hsum_le := Finset.sum_le_sum hcell_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hlin : ∑ c ∈ cells, ((P.filter fun p => cell p = c).card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast hpart
  have hsq : ∑ c ∈ cells, ((P.filter fun p => cell p = c).card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ 2 := by
    have hnat := sum_sq_le_sq_sum cells (fun c => (P.filter fun p => cell p = c).card)
    rw [hpart] at hnat
    exact_mod_cast hnat
  rw [hlin] at hsum_le
  linarith [mul_le_mul_of_nonneg_left hsq hδ.le]

/- Section 4: Hypotheses H1 and H2, Main Theorem, and Lossless Equivalence -/

def H1 : Prop :=
  ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ N : ℕ, ∀ Q : Finset ℝ², N ≤ Q.card →
  (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
  ∀ T : Finset (Sphere ℝ²),
    (∀ s ∈ T, s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → dist a b < 2)) →
    (∀ p ∈ Q, η * (Q.card : ℝ) ≤ ((T.filter (fun s => p ∈ s)).card : ℝ)) →
    η * (Q.card : ℝ) ^ 2 ≤ (T.card : ℝ) →
    ¬ ((∃ s₀ : Sphere ℝ², s₀.radius = 1 ∧
          γ * (Q.card : ℝ) ≤ ((Q.filter (fun p => p ∈ s₀)).card : ℝ)) ∧
        ∃ F ⊆ Q.powersetCard 3,
          γ * (Q.card : ℝ) ^ 3 ≤ (F.card : ℝ) ∧
          ∀ t ∈ F, (¬ ∃ s ∈ T, ∀ p ∈ t, p ∈ s) ∧
            (∀ u ∈ t, ∀ v ∈ t, u ≠ v → ∃ s ∈ T, u ∈ s ∧ v ∈ s) ∧
            ∃ s : Sphere ℝ², s.radius = 1 ∧ (∀ p ∈ t, p ∈ s) ∧
              4 ≤ (Q.filter (fun p => p ∈ s)).card)

def H2 : Prop :=
  ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ N : ℕ, ∀ Q : Finset ℝ², N ≤ Q.card →
  (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
  ∀ T : Finset (Sphere ℝ²),
    (∀ s ∈ T, s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → dist a b < 2)) →
    (∀ p ∈ Q, η * (Q.card : ℝ) ≤ ((T.filter (fun s => p ∈ s)).card : ℝ)) →
    η * (Q.card : ℝ) ^ 2 ≤ (T.card : ℝ) →
    ¬ (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ (∃ s₀ ∈ T, a ∈ s₀ ∧ b ∈ s₀) ∧
        ∃ C ⊆ Q, γ * (Q.card : ℝ) ≤ (C.card : ℝ) ∧
          ∀ c ∈ C, c ≠ a ∧ c ≠ b ∧
            (¬ ∃ s ∈ T, a ∈ s ∧ b ∈ s ∧ c ∈ s) ∧
            (∃ s₁ ∈ T, a ∈ s₁ ∧ c ∈ s₁) ∧ (∃ s₂ ∈ T, b ∈ s₂ ∧ c ∈ s₂) ∧
            ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 ∨
              4 * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) ^ 2 ≠
                dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2))

lemma localized_regularity_bound (h1 : H1) (h2 : H2) :
    ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ B : Finset ℝ², N0 ≤ B.card →
      (∀ q ∈ B, 0 ≤ q 0 ∧ q 0 < 6 ∧ 0 ≤ q 1 ∧ q 1 < 6) →
      (({s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (B : Set ℝ²) | p ∈ s}.ncard = 3} \
        {s : Sphere ℝ² | s.radius = 1 ∧
          ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}).ncard : ℝ) ≤
        δ * (B.card : ℝ) ^ 2 := by
  intro δ hδ
  set η : ℝ := δ / 2
  have hη : 0 < η := by positivity
  generalize hτ_def : SimpleGraph.triangleRemovalBound (η / 2) = τ
  have hτ : 0 < τ := hτ_def ▸ SimpleGraph.triangleRemovalBound_pos (by positivity)
  set γ : ℝ := τ / 8
  have hγ : 0 < γ := by positivity
  obtain ⟨N1, hN1⟩ := h1 η γ hη hγ
  obtain ⟨N2, hN2⟩ := h2 η γ hη hγ
  set M : ℕ := max (max N1 N2) (max (⌈2 / τ⌉₊ + 1) (⌈768 / τ ^ 2⌉₊ + 1))
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((M : ℝ) / Real.sqrt η)
  refine ⟨max 1 N0, fun B hBcard hBbox => ?_⟩
  let SB := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (B : Set ℝ²) | p ∈ s}.ncard = 3} \
    {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
  have hfinB : SB.Finite := (exact_circles_finite B).subset Set.sdiff_subset
  let TB : Finset (Sphere ℝ²) := hfinB.toFinset
  have hTB_card : TB.card = SB.ncard := (Set.ncard_eq_toFinset_card SB hfinB).symm
  change (SB.ncard : ℝ) ≤ δ * (B.card : ℝ) ^ 2
  by_contra hgt
  push Not at hgt
  rw [← hTB_card] at hgt
  let d : ℝ := η * (B.card : ℝ)
  have hd : 0 ≤ d := by positivity
  have hd_lt : d * (B.card : ℝ) < (TB.card : ℝ) := by
    have : d * (B.card : ℝ) = (δ / 2) * (B.card : ℝ) ^ 2 := by dsimp [d, η]; ring
    nlinarith [sq_nonneg (B.card : ℝ)]
  have hTB_3 : ∀ s ∈ TB, (B.filter fun p => p ∈ s).card = 3 := fun s hs => by
    rw [contacts_card]; exact (hfinB.mem_toFinset.mp hs).1.2
  obtain ⟨Q, hQB, T', hT'TB, hsubQ, hT'card, hmindeg'⟩ :=
    min_degree_core B.card B rfl TB hTB_3 d hd hd_lt
  have hT'_low_B : η * (B.card : ℝ) ^ 2 < (T'.card : ℝ) := by
    have : d * (B.card : ℝ) = (δ / 2) * (B.card : ℝ) ^ 2 := by dsimp [d, η]; ring
    dsimp [η]; linarith
  -- Upgrade T' to the FULL family T of exact-3 non-diametral unit circles of Q
  let SQ := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3} \
    {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
  have hfinQ : SQ.Finite := (exact_circles_finite Q).subset Set.sdiff_subset
  generalize hT_def : hfinQ.toFinset = T
  have hmem_T_iff : ∀ s : Sphere ℝ², s ∈ T ↔ s ∈ SQ := fun s => by
    rw [← hT_def]; exact hfinQ.mem_toFinset
  have hT'_sub_T : T' ⊆ T := by
    intro s hs
    have hsB := hfinB.mem_toFinset.mp (hT'TB hs)
    have hfilt_eq : Q.filter (fun p => p ∈ s) = B.filter (fun p => p ∈ s) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hQB h.1, h.2⟩, fun h => ⟨hsubQ s hs (Finset.mem_filter.mpr h), h.2⟩⟩
    refine (hmem_T_iff s).mpr ⟨⟨hsB.1.1, ?_⟩, ?_⟩
    · rw [← contacts_card, hfilt_eq, contacts_card]; exact hsB.1.2
    · rintro ⟨_, a, haQ, b, hbQ, hab, hd2, has, hbs⟩
      exact hsB.2 ⟨hsB.1.1, a, hQB haQ, b, hQB hbQ, hab, hd2, has, hbs⟩
  have hT_prop : ∀ s ∈ T, s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → dist a b < 2) := by
    intro s hs
    obtain ⟨⟨hr, h3⟩, hnd⟩ := (hmem_T_iff s).mp hs
    refine ⟨hr, h3, fun a ha b hb hab has hbs => ?_⟩
    have hle2 := chord_le_two_of_unit_sphere hr has hbs
    have hne2 : dist a b ≠ 2 := fun hd2 => hnd ⟨hr, a, ha, b, hb, hab, hd2, has, hbs⟩
    exact lt_of_le_of_ne hle2 hne2
  have hT_3 : ∀ s ∈ T, s.radius = 1 ∧ (Q.filter fun p => p ∈ s).card = 3 := fun s hs =>
    ⟨(hT_prop s hs).1, by rw [contacts_card]; exact (hT_prop s hs).2.1⟩
  have hT_le_Qsq : (T.card : ℝ) ≤ (Q.card : ℝ) ^ 2 := by
    exact_mod_cast exact_finset_card_le_sq Q T hT_3
  have hT'_le_T : (T'.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hT'_sub_T
  have hQ_le_B : (Q.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hQB
  have hT_dense : η * (Q.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by
    have hQsq_le : (Q.card : ℝ) ^ 2 ≤ (B.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le_B 2
    nlinarith
  have hT_mindeg : ∀ p ∈ Q, η * (Q.card : ℝ) ≤ ((T.filter fun s => p ∈ s).card : ℝ) := by
    intro p hp
    have hd_ge : η * (Q.card : ℝ) ≤ d := mul_le_mul_of_nonneg_left hQ_le_B hη.le
    have hsub_f : T'.filter (fun s => p ∈ s) ⊆ T.filter (fun s => p ∈ s) :=
      Finset.filter_subset_filter _ hT'_sub_T
    have hcard_f : ((T'.filter fun s => p ∈ s).card : ℝ) ≤ ((T.filter fun s => p ∈ s).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_f
    linarith [hmindeg' p hp]
  -- Lower bound M ≤ Q.card
  have hM_le_Q : M ≤ Q.card := by
    have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hBge : (M : ℝ) / Real.sqrt η < (B.card : ℝ) :=
      hN0.trans_le (by exact_mod_cast (le_max_right 1 N0).trans hBcard)
    have hMle : (M : ℝ) ≤ Real.sqrt η * (B.card : ℝ) := by
      have := (div_lt_iff₀ hsqrt_pos).mp hBge; linarith
    have hsqM : (M : ℝ) ^ 2 ≤ η * (B.card : ℝ) ^ 2 := by
      calc (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) := sq _
        _ ≤ (Real.sqrt η * (B.card : ℝ)) * (Real.sqrt η * (B.card : ℝ)) :=
            mul_self_le_mul_self (Nat.cast_nonneg M) hMle
        _ = (Real.sqrt η * Real.sqrt η) * (B.card : ℝ) ^ 2 := by ring
        _ = η * (B.card : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hη.le]
    have hM_le_Qsq : (M : ℝ) ^ 2 ≤ (Q.card : ℝ) ^ 2 := by linarith
    have hle_r : (M : ℝ) ≤ (Q.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) Q.card]
    exact_mod_cast hle_r
  have hQ_box : ∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6 :=
    fun p hp => hBbox p (hQB hp)
  have hQ_ge_N1 : N1 ≤ Q.card := ((le_max_left N1 N2).trans (le_max_left _ _)).trans hM_le_Q
  have hQ_ge_N2 : N2 ≤ Q.card := ((le_max_right N1 N2).trans (le_max_left _ _)).trans hM_le_Q
  have hQ1 : 1 ≤ Q.card := by
    have : 1 ≤ M := (Nat.le_add_left 1 _).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact this.trans hM_le_Q
  -- Pair multiplicity ≤ 2 on T
  have hpair_T : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (T.filter fun s => u ∈ s ∧ v ∈ s).card ≤ 2 := by
    intro u _ v _ huv
    have hsub : (↑(T.filter fun s => u ∈ s ∧ v ∈ s) : Set (Sphere ℝ²)) ⊆
        {s : Sphere ℝ² | s.radius = 1 ∧ u ∈ s ∧ v ∈ s} := by
      intro s hs
      obtain ⟨hsT, hus, hvs⟩ := Finset.mem_filter.mp hs
      exact ⟨(hT_3 s hsT).1, hus, hvs⟩
    obtain ⟨hf, h2⟩ := pair_circles_finite huv
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub hf).trans h2
  -- Apply Szemerédi Regularity shadow-graph triangle forcing!
  obtain ⟨ShadowTris, hShadow_sub, hShadow_edges, hshadow_ge'⟩ :=
    shadow_graph_trefoil_forcing hT_3 hpair_T hT_dense
  have hshadow_ge : τ * (Q.card : ℝ) ^ 3 ≤ (ShadowTris.card : ℝ) := by
    rwa [hτ_def] at hshadow_ge'
  -- Filter to genuine 3-circle trefoil triangles (not contained in a single s ∈ T)
  set Trefoils := ShadowTris.filter (fun t => ¬ ∃ s ∈ T, ∀ p ∈ t, p ∈ s)
  set SingleTris := ShadowTris.filter (fun t => ∃ s ∈ T, ∀ p ∈ t, p ∈ s)
  have hpart_tref : Trefoils.card + SingleTris.card = ShadowTris.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hSingle_le : SingleTris.card ≤ Q.card ^ 2 := by
    have hsub_img : SingleTris ⊆ T.image (fun s => Q.filter fun p => p ∈ s) := by
      intro t ht
      obtain ⟨htS, s, hsT, hts⟩ := Finset.mem_filter.mp ht
      obtain ⟨htQ, ht3⟩ := Finset.mem_powersetCard.mp (hShadow_sub htS)
      have hsub_f : t ⊆ Q.filter (fun p => p ∈ s) :=
        fun p hp => Finset.mem_filter.mpr ⟨htQ hp, hts p hp⟩
      have heq_f : t = Q.filter (fun p => p ∈ s) :=
        Finset.eq_of_subset_of_card_le hsub_f (by rw [(hT_3 s hsT).2, ht3])
      exact Finset.mem_image.mpr ⟨s, hsT, heq_f.symm⟩
    calc SingleTris.card ≤ (T.image (fun s => Q.filter fun p => p ∈ s)).card :=
            Finset.card_le_card hsub_img
      _ ≤ T.card := Finset.card_image_le
      _ ≤ Q.card ^ 2 := exact_finset_card_le_sq Q T hT_3
  have hQsq_le_tau : (Q.card : ℝ) ^ 2 ≤ (τ / 2) * (Q.card : ℝ) ^ 3 := by
    have hceil_le : ⌈2 / τ⌉₊ + 1 ≤ Q.card :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_Q
    have h2tau : 2 / τ ≤ (Q.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / τ⌉₊ ≤ Q.card))
    have h2le : 2 ≤ τ * (Q.card : ℝ) := by
      have := (div_le_iff₀ hτ).mp h2tau; linarith
    have hsq_nn : (0 : ℝ) ≤ (Q.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [h2le, hsq_nn]
  have hTrefoils_ge : (τ / 2) * (Q.card : ℝ) ^ 3 ≤ (Trefoils.card : ℝ) := by
    have hsum_r : (Trefoils.card : ℝ) + (SingleTris.card : ℝ) = (ShadowTris.card : ℝ) := by
      exact_mod_cast hpart_tref
    have hS_r : (SingleTris.card : ℝ) ≤ (Q.card : ℝ) ^ 2 := by exact_mod_cast hSingle_le
    linarith
  -- Split Trefoils into co-unit-circular vs generic non-unit-cocircular!
  set TrefCocirc := Trefoils.filter (fun t => ∃ s : Sphere ℝ², s.radius = 1 ∧ ∀ p ∈ t, p ∈ s)
  set TrefGen := Trefoils.filter (fun t => ¬ (∃ s : Sphere ℝ², s.radius = 1 ∧ ∀ p ∈ t, p ∈ s))
  have hpart_cg : TrefCocirc.card + TrefGen.card = Trefoils.card :=
    Finset.card_filter_add_card_filter_not _
  have hdichot : (τ / 4) * (Q.card : ℝ) ^ 3 ≤ (TrefCocirc.card : ℝ) ∨
      (τ / 4) * (Q.card : ℝ) ^ 3 ≤ (TrefGen.card : ℝ) := by
    have hsum_r : (TrefCocirc.card : ℝ) + (TrefGen.card : ℝ) = (Trefoils.card : ℝ) := by
      exact_mod_cast hpart_cg
    by_contra hboth
    push Not at hboth
    linarith
  rcases hdichot with hcocirc | hgen
  · -- Branch 1: Co-unit-circular trefoils → eliminate Diam3(Q) → 4-rich macroscopic condensation (H1)
    set F4 := TrefCocirc.filter (fun t =>
      ∃ s : Sphere ℝ², s.radius = 1 ∧ (∀ p ∈ t, p ∈ s) ∧ 4 ≤ (Q.filter fun p => p ∈ s).card)
    set FDiam := TrefCocirc.filter (fun t =>
      ¬ (∃ s : Sphere ℝ², s.radius = 1 ∧ (∀ p ∈ t, p ∈ s) ∧ 4 ≤ (Q.filter fun p => p ∈ s).card))
    have hpart_4d : F4.card + FDiam.card = TrefCocirc.card :=
      Finset.card_filter_add_card_filter_not _
    let DiamSet := {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
    let Diam3Set := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3} ∩ DiamSet
    have hDiam3_fin : Diam3Set.Finite := (exact_circles_finite Q).subset Set.inter_subset_left
    set Diam3Fin := hDiam3_fin.toFinset
    have hFDiam_sub : FDiam ⊆ Diam3Fin.image (fun s => Q.filter fun p => p ∈ s) := by
      intro t ht
      obtain ⟨htC, hnot4⟩ := Finset.mem_filter.mp ht
      obtain ⟨htTref, s, hsr, hts⟩ := Finset.mem_filter.mp htC
      obtain ⟨htSh, hnotT⟩ := Finset.mem_filter.mp htTref
      obtain ⟨htQ, ht3⟩ := Finset.mem_powersetCard.mp (hShadow_sub htSh)
      have hsub_f : t ⊆ Q.filter (fun p => p ∈ s) :=
        fun p hp => Finset.mem_filter.mpr ⟨htQ hp, hts p hp⟩
      have hge3 : 3 ≤ (Q.filter fun p => p ∈ s).card := by
        rw [← ht3]; exact Finset.card_le_card hsub_f
      have hlt4 : ¬ 4 ≤ (Q.filter fun p => p ∈ s).card := fun h4 => hnot4 ⟨s, hsr, hts, h4⟩
      have heq3 : (Q.filter fun p => p ∈ s).card = 3 := by omega
      have heq_f : t = Q.filter (fun p => p ∈ s) :=
        Finset.eq_of_subset_of_card_le hsub_f (by omega)
      have hs_not_SQ : s ∉ SQ := fun hsSQ => hnotT ⟨s, (hmem_T_iff s).mpr hsSQ, hts⟩
      have hs_exact : s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 :=
        ⟨hsr, by rw [← contacts_card]; exact heq3⟩
      have hs_diam : s ∈ DiamSet := by
        by_contra hnd
        exact hs_not_SQ ⟨hs_exact, hnd⟩
      exact Finset.mem_image.mpr ⟨s, hDiam3_fin.mem_toFinset.mpr ⟨hs_exact, hs_diam⟩, heq_f.symm⟩
    have hFDiam_sq : FDiam.card ^ 2 ≤ 12 * Q.card ^ 3 := by
      have h1 : FDiam.card ≤ Diam3Fin.card :=
        (Finset.card_le_card hFDiam_sub).trans Finset.card_image_le
      have hfinD : DiamSet.Finite := by
        let block (p : ℝ² × ℝ²) : Finset (Sphere ℝ²) :=
          if h : p.1 ≠ p.2 then (pair_circles_finite h).1.toFinset else ∅
        refine (Q.offDiag.biUnion block).finite_toSet.subset ?_
        rintro s ⟨hsr, a, ha, b, hb, hab, _, has, hbs⟩
        refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, ?_⟩
        have hp : s ∈ {u : Sphere ℝ² | u.radius = 1 ∧ a ∈ u ∧ b ∈ u} := ⟨hsr, has, hbs⟩
        simpa only [block, dif_pos hab, Set.Finite.mem_toFinset] using hp
      have h2 : Diam3Fin.card ≤ DiamSet.ncard := by
        rw [← Set.ncard_eq_toFinset_card Diam3Set hDiam3_fin]
        exact Set.ncard_le_ncard Set.inter_subset_right hfinD
      exact (Nat.pow_le_pow_left (h1.trans h2) 2).trans (chord_circles_sq_le Q 2)
    have hFDiam_le : (FDiam.card : ℝ) ≤ (τ / 8) * (Q.card : ℝ) ^ 3 := by
      have hceil768 : ⌈768 / τ ^ 2⌉₊ + 1 ≤ Q.card :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hM_le_Q
      have h768_div : 768 / τ ^ 2 ≤ (Q.card : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈768 / τ ^ 2⌉₊ ≤ Q.card))
      have h768 : 768 ≤ τ ^ 2 * (Q.card : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hτ)).mp h768_div; linarith
      have hQ_le_Q3 : (Q.card : ℝ) ≤ (Q.card : ℝ) ^ 3 := by
        exact_mod_cast Nat.le_self_pow (by norm_num : 3 ≠ 0) Q.card
      have hQ3_nn : (0 : ℝ) ≤ (Q.card : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
      have hsq_r : (FDiam.card : ℝ) ^ 2 ≤ ((τ / 8) * (Q.card : ℝ) ^ 3) ^ 2 := by
        have h12 : (FDiam.card : ℝ) ^ 2 ≤ 12 * (Q.card : ℝ) ^ 3 := by exact_mod_cast hFDiam_sq
        have h12_le : 12 * (Q.card : ℝ) ^ 3 ≤ ((τ / 8) * (Q.card : ℝ) ^ 3) ^ 2 := by
          have htauQ3 : 768 ≤ τ ^ 2 * (Q.card : ℝ) ^ 3 :=
            h768.trans (mul_le_mul_of_nonneg_left hQ_le_Q3 (sq_nonneg τ))
          have hm : 768 * (Q.card : ℝ) ^ 3 ≤ (τ ^ 2 * (Q.card : ℝ) ^ 3) * (Q.card : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right htauQ3 hQ3_nn
          have hring : ((τ / 8) * (Q.card : ℝ) ^ 3) ^ 2 =
              (1 / 64 : ℝ) * ((τ ^ 2 * (Q.card : ℝ) ^ 3) * (Q.card : ℝ) ^ 3) := by ring
          linarith
        exact h12.trans h12_le
      have hnn1 : (0 : ℝ) ≤ (FDiam.card : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (τ / 8) * (Q.card : ℝ) ^ 3 :=
        mul_nonneg (by linarith) hQ3_nn
      nlinarith only [hsq_r, hnn1, hnn2]
    have hF4_ge : γ * (Q.card : ℝ) ^ 3 ≤ (F4.card : ℝ) := by
      have hsum_r : (F4.card : ℝ) + (FDiam.card : ℝ) = (TrefCocirc.card : ℝ) := by
        exact_mod_cast hpart_4d
      dsimp only [γ]; linarith
    have hF4_sub_pow : F4 ⊆ Q.powersetCard 3 := fun t ht =>
      hShadow_sub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
    obtain ⟨s₀, hs₀r, hs₀_card⟩ := linear_circle_of_rich4_triples hγ hQ1 hF4_sub_pow
      (fun t ht => (Finset.mem_filter.mp ht).2) hF4_ge
    have hs₀_gamma : γ * (Q.card : ℝ) ≤ ((Q.filter fun p => p ∈ s₀).card : ℝ) := by
      have : (0 : ℝ) ≤ γ * (Q.card : ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg _)
      linarith
    exact hN1 Q hQ_ge_N1 hQ_box T hT_prop hT_mindeg hT_dense
      ⟨⟨s₀, hs₀r, hs₀_gamma⟩, F4, hF4_sub_pow, hF4_ge, fun t ht => by
        obtain ⟨htC, hs4⟩ := Finset.mem_filter.mp ht
        obtain ⟨htTref, -⟩ := Finset.mem_filter.mp htC
        obtain ⟨htSh, hnotT⟩ := Finset.mem_filter.mp htTref
        exact ⟨hnotT, hShadow_edges t htSh, hs4⟩⟩
  · -- Branch 2: Non-unit-cocircular trefoils → pigeonhole over Q.offDiag → linear biped fan (H2)
    have hQ_pos_r : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ1
    have hQ3_pos : (0 : ℝ) < (Q.card : ℝ) ^ 3 := pow_pos hQ_pos_r 3
    have hTrefGen_pos : 0 < TrefGen.card := by
      have hpos_r : (0 : ℝ) < (TrefGen.card : ℝ) :=
        lt_of_lt_of_le (mul_pos (by linarith) hQ3_pos) hgen
      exact_mod_cast hpos_r
    let fan (p : ℝ² × ℝ²) : Finset ℝ² :=
      Q.filter (fun c => c ≠ p.1 ∧ c ≠ p.2 ∧ insert p.1 (insert p.2 {c}) ∈ TrefGen)
    have hmem_3 : ∀ t ∈ TrefGen, ∃ a b c : ℝ²,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧ t = insert a (insert b {c}) := by
      intro t ht
      have ht_pow : t ∈ Q.powersetCard 3 :=
        hShadow_sub (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      obtain ⟨htQ, ht3⟩ := Finset.mem_powersetCard.mp ht_pow
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
      exact ⟨a, b, c, hab, hac, hbc, htQ (by simp), htQ (by simp), htQ (by simp), rfl⟩
    choose fa fb fc hfab hfac hfbc hfaQ hfbQ hfcQ hft_eq using hmem_3
    let totalPairs := Q.offDiag.biUnion (fun p => (fan p).image (fun c => (p, c)))
    have hmaps_gen : Set.MapsTo (fun t => if h : t ∈ TrefGen then ((fa t h, fb t h), fc t h) else ((0, 0), 0))
        (↑TrefGen) (↑totalPairs) := by
      intro t ht
      have ht' : t ∈ TrefGen := ht
      simp only [dif_pos ht', Finset.mem_coe, totalPairs, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨(fa t ht', fb t ht'), Finset.mem_offDiag.mpr ⟨hfaQ t ht', hfbQ t ht', hfab t ht'⟩,
        fc t ht', ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨hfcQ t ht', (hfac t ht').symm, (hfbc t ht').symm, ?_⟩
      rwa [← hft_eq t ht']
    have hinj_gen : Set.InjOn (fun t => if h : t ∈ TrefGen then ((fa t h, fb t h), fc t h) else ((0, 0), 0))
        (↑TrefGen) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ TrefGen := ht₁
      have ht₂' : t₂ ∈ TrefGen := ht₂
      simp only [dif_pos ht₁', dif_pos ht₂', Prod.mk.injEq] at heq
      rw [hft_eq t₁ ht₁', hft_eq t₂ ht₂', heq.1.1, heq.1.2, heq.2]
    have hTrefGen_le_sum : TrefGen.card ≤ ∑ p ∈ Q.offDiag, (fan p).card := by
      calc TrefGen.card ≤ totalPairs.card := Finset.card_le_card_of_injOn _ hmaps_gen hinj_gen
        _ ≤ ∑ p ∈ Q.offDiag, ((fan p).image (fun c => (p, c))).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Q.offDiag, (fan p).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hoff_ne : Q.offDiag.Nonempty := by
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hTrefGen_pos
      exact ⟨(fa t ht, fb t ht), Finset.mem_offDiag.mpr ⟨hfaQ t ht, hfbQ t ht, hfab t ht⟩⟩
    have hsum_r : ∑ p ∈ Q.offDiag, (γ * (Q.card : ℝ)) ≤ ∑ p ∈ Q.offDiag, ((fan p).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hoff_le : (Q.offDiag.card : ℝ) ≤ (Q.card : ℝ) ^ 2 := by
        exact_mod_cast (show Q.offDiag.card ≤ Q.card ^ 2 by
          rw [Finset.offDiag_card, pow_two]; exact Nat.sub_le _ _)
      calc (Q.offDiag.card : ℝ) * (γ * (Q.card : ℝ))
          ≤ (Q.card : ℝ) ^ 2 * (γ * (Q.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hoff_le (mul_nonneg hγ.le hQ_pos_r.le)
        _ = (τ / 8) * (Q.card : ℝ) ^ 3 := by dsimp only [γ]; ring
        _ ≤ (τ / 4) * (Q.card : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) hQ3_pos.le
        _ ≤ (TrefGen.card : ℝ) := hgen
        _ ≤ ∑ p ∈ Q.offDiag, ((fan p).card : ℝ) := by exact_mod_cast hTrefGen_le_sum
    obtain ⟨p, hp_off, hp_fan⟩ := Finset.exists_le_of_sum_le hoff_ne hsum_r
    obtain ⟨haQ, hbQ, hab⟩ := Finset.mem_offDiag.mp hp_off
    have hfan_pos : 0 < (fan p).card := by
      have : (0 : ℝ) < ((fan p).card : ℝ) := lt_of_lt_of_le (mul_pos hγ hQ_pos_r) hp_fan
      exact_mod_cast this
    obtain ⟨c₀, hc₀_fan⟩ := Finset.card_pos.mp hfan_pos
    obtain ⟨_, hc₀a, hc₀b, ht₀_gen⟩ := Finset.mem_filter.mp hc₀_fan
    have ht₀_sh := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₀_gen).1).1
    obtain ⟨s₀, hs₀T, has₀, hbs₀⟩ :=
      hShadow_edges _ ht₀_sh p.1 (by simp) p.2 (by simp) hab
    exact hN2 Q hQ_ge_N2 hQ_box T hT_prop hT_mindeg hT_dense
      ⟨p.1, haQ, p.2, hbQ, hab, ⟨s₀, hs₀T, has₀, hbs₀⟩,
        fan p, Finset.filter_subset _ Q, hp_fan, fun c hc => by
          obtain ⟨_, hca, hcb, htc_gen⟩ := Finset.mem_filter.mp hc
          obtain ⟨htc_tref, hnot_unit⟩ := Finset.mem_filter.mp htc_gen
          obtain ⟨htc_sh, hnotT⟩ := Finset.mem_filter.mp htc_tref
          obtain ⟨s₁, hs₁T, has₁, hcs₁⟩ := hShadow_edges _ htc_sh p.1 (by simp) c (by simp) hca.symm
          obtain ⟨s₂, hs₂T, hbs₂, hcs₂⟩ := hShadow_edges _ htc_sh p.2 (by simp) c (by simp) hcb.symm
          refine ⟨hca, hcb, ?_, ⟨s₁, hs₁T, has₁, hcs₁⟩, ⟨s₂, hs₂T, hbs₂, hcs₂⟩, ?_⟩
          · rintro ⟨s, hsT, has, hbs, hcs⟩
            refine hnotT ⟨s, hsT, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact has
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · exact hbs
              · rw [Finset.mem_singleton.mp hz'']; exact hcs
          · by_contra hcirc_alg
            push Not at hcirc_alg
            have hex_s := (exists_unit_circle_iff_circumradius hab hca.symm hcb.symm).mpr hcirc_alg
            obtain ⟨s, hsr, has, hbs, hcs⟩ := hex_s
            refine hnot_unit ⟨s, hsr, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact has
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · exact hbs
              · rw [Finset.mem_singleton.mp hz'']; exact hcs⟩

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R1.H1 := by
  intro h1 h2 ε hε
  have hδ : (0 : ℝ) < ε / 18 := by positivity
  obtain ⟨N0, hloc⟩ := localized_regularity_bound h1 h2 (ε / 18) hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (18 * (N0 : ℝ) / ε)
  refine ⟨max 1 M, fun n hn P hPn => ?_⟩
  let S_all := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3} \
    {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
  let shifts : Finset ℤ := {0, 2, 4}
  let shiftPairs : Finset (ℤ × ℤ) := shifts ×ˢ shifts
  let cell (t : ℤ × ℤ) (p : ℝ²) : ℤ × ℤ :=
    (⌊(p 0 - (t.1 : ℝ)) / 6⌋, ⌊(p 1 - (t.2 : ℝ)) / 6⌋)
  let cellCircles (t c : ℤ × ℤ) : Set (Sphere ℝ²) :=
    {s : Sphere ℝ² | s.radius = 1 ∧
      {p ∈ ((P.filter fun p => cell t p = c) : Set ℝ²) | p ∈ s}.ncard = 3} \
    {s : Sphere ℝ² | s.radius = 1 ∧
      ∃ a ∈ P.filter (fun p => cell t p = c), ∃ b ∈ P.filter (fun p => cell t p = c),
        a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
  have hcellFin (t c : ℤ × ℤ) : (cellCircles t c).Finite :=
    (exact_circles_finite (P.filter fun p => cell t p = c)).subset Set.sdiff_subset
  let cellFin (t c : ℤ × ℤ) : Finset (Sphere ℝ²) := (hcellFin t c).toFinset
  let cover : Finset (Sphere ℝ²) :=
    shiftPairs.biUnion fun t => (P.image (cell t)).biUnion fun c => cellFin t c
  have hsub : S_all ⊆ (cover : Set (Sphere ℝ²)) := by
    intro s hs
    obtain ⟨⟨hr, h3⟩, hnd⟩ := hs
    obtain ⟨tx, htx, ix, hlx, hux⟩ := exists_shift_interval (s.center 0)
    obtain ⟨ty, hty, iy, hly, huy⟩ := exists_shift_interval (s.center 1)
    have ht_mem : (tx, ty) ∈ shiftPairs := Finset.mem_product.mpr ⟨htx, hty⟩
    have hall_in : ∀ p ∈ s, cell (tx, ty) p = (ix, iy) := by
      intro p hp
      have hx := abs_le.mp (coord_diff_le_one hr hp 0)
      have hy := abs_le.mp (coord_diff_le_one hr hp 1)
      apply Prod.ext
      · exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      · exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hPne : (P.filter fun p => p ∈ s).Nonempty := by
      apply Finset.card_pos.mp
      rw [contacts_card, h3]; omega
    obtain ⟨p0, hp0⟩ := hPne
    have hp0P := (Finset.mem_filter.mp hp0).1
    have hp0s := (Finset.mem_filter.mp hp0).2
    have hc_mem : (ix, iy) ∈ P.image (cell (tx, ty)) :=
      Finset.mem_image.mpr ⟨p0, hp0P, hall_in p0 hp0s⟩
    have hset_eq : {p ∈ ((P.filter fun p => cell (tx, ty) p = (ix, iy)) : Set ℝ²) | p ∈ s} =
        {p ∈ (P : Set ℝ²) | p ∈ s} := by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hall_in p h.2⟩, h.2⟩⟩
    have hs_cell : s ∈ cellCircles (tx, ty) (ix, iy) := by
      refine ⟨⟨hr, by rw [hset_eq]; exact h3⟩, ?_⟩
      rintro ⟨_, a, ha, b, hb, hab, hd2, has, hbs⟩
      exact hnd ⟨hr, a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
        hab, hd2, has, hbs⟩
    rw [Finset.mem_coe]
    refine Finset.mem_biUnion.mpr ⟨(tx, ty), ht_mem, Finset.mem_biUnion.mpr ⟨(ix, iy), hc_mem, ?_⟩⟩
    exact (hcellFin (tx, ty) (ix, iy)).mem_toFinset.mpr hs_cell
  have hcard_le : S_all.ncard ≤
      ∑ t ∈ shiftPairs, ∑ c ∈ P.image (cell t), (cellCircles t c).ncard := by
    calc S_all.ncard
        ≤ (cover : Set (Sphere ℝ²)).ncard := Set.ncard_le_ncard hsub cover.finite_toSet
      _ = cover.card := Set.ncard_coe_finset cover
      _ ≤ ∑ t ∈ shiftPairs, ((P.image (cell t)).biUnion fun c => cellFin t c).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ shiftPairs, ∑ c ∈ P.image (cell t), (cellFin t c).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ = ∑ t ∈ shiftPairs, ∑ c ∈ P.image (cell t), (cellCircles t c).ncard := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
          exact (Set.ncard_eq_toFinset_card _ _).symm
  have hcast : (S_all.ncard : ℝ) ≤
      ∑ t ∈ shiftPairs, ∑ c ∈ P.image (cell t), ((cellCircles t c).ncard : ℝ) := by
    exact_mod_cast hcard_le
  have hshift_each : ∀ t ∈ shiftPairs,
      (∑ c ∈ P.image (cell t), ((cellCircles t c).ncard : ℝ)) ≤
        (N0 : ℝ) * (P.card : ℝ) + (ε / 18) * (P.card : ℝ) ^ 2 := fun t _ =>
    shift_partition_bound P t.1 t.2 N0 (ε / 18) hδ hloc
  have hsum9 : (∑ t ∈ shiftPairs, ∑ c ∈ P.image (cell t), ((cellCircles t c).ncard : ℝ)) ≤
      9 * ((N0 : ℝ) * (P.card : ℝ) + (ε / 18) * (P.card : ℝ) ^ 2) := by
    have h9 : (shiftPairs.card : ℝ) = 9 := by
      have : shiftPairs.card = 9 := by decide
      exact_mod_cast this
    calc _ ≤ ∑ _t ∈ shiftPairs, ((N0 : ℝ) * (P.card : ℝ) + (ε / 18) * (P.card : ℝ) ^ 2) :=
          Finset.sum_le_sum hshift_each
      _ = (shiftPairs.card : ℝ) * ((N0 : ℝ) * (P.card : ℝ) + (ε / 18) * (P.card : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 9 * ((N0 : ℝ) * (P.card : ℝ) + (ε / 18) * (P.card : ℝ) ^ 2) := by rw [h9]
  have hPn' : (P.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hPn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 M).trans hn))
  have h9N0 : 9 * (N0 : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    have hlt : 18 * (N0 : ℝ) / ε < (n : ℝ) :=
      hM.trans_le (by exact_mod_cast (le_max_right 1 M).trans hn)
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  have hsq : (P.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hPn' 2
  have hstep1 : (N0 : ℝ) * (P.card : ℝ) ≤ (N0 : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hPn' (Nat.cast_nonneg N0)
  have hstep2 : (ε / 18) * (P.card : ℝ) ^ 2 ≤ (ε / 18) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hδ.le
  change (S_all.ncard : ℝ) ≤ ε * (n : ℝ) ^ 2
  calc (S_all.ncard : ℝ)
      ≤ 9 * ((N0 : ℝ) * (P.card : ℝ) + (ε / 18) * (P.card : ℝ) ^ 2) := hcast.trans hsum9
    _ ≤ 9 * ((N0 : ℝ) * (n : ℝ) + (ε / 18) * (n : ℝ) ^ 2) := by linarith
    _ = (9 * (N0 : ℝ)) * (n : ℝ) + (ε / 2) * (n : ℝ) ^ 2 := by ring
    _ ≤ ((ε / 2) * (n : ℝ)) * (n : ℝ) + (ε / 2) * (n : ℝ) ^ 2 := by nlinarith [hn_pos]
    _ = ε * (n : ℝ) ^ 2 := by ring

theorem lossless_equivalence :
    OMA.R_Erdos104_erdos_104_R1.H1 ↔ (H1 ∧ H2) := by
  refine ⟨fun h_all => ?_, fun ⟨h1, h2⟩ => main h1 h2⟩
  have hno_dense : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ Q : Finset ℝ², N ≤ Q.card →
      ∀ T : Finset (Sphere ℝ²),
        (∀ s ∈ T, s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
          (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → dist a b < 2)) →
        ¬ (η * (Q.card : ℝ) ^ 2 ≤ (T.card : ℝ)) := by
    intro η hη
    obtain ⟨N0, hN0⟩ := h_all (η / 2) (by positivity)
    refine ⟨max 1 N0, fun Q hQ T hT hdense => ?_⟩
    have hQ1 : (1 : ℝ) ≤ (Q.card : ℝ) := by
      exact_mod_cast (le_max_left 1 N0).trans hQ
    have hQN0 : N0 ≤ Q.card := (le_max_right 1 N0).trans hQ
    let SQ := {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3} \
      {s : Sphere ℝ² | s.radius = 1 ∧
        ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ dist a b = 2 ∧ a ∈ s ∧ b ∈ s}
    have hfinQ : SQ.Finite := (exact_circles_finite Q).subset Set.sdiff_subset
    have hsub : (↑T : Set (Sphere ℝ²)) ⊆ SQ := by
      intro s hs
      obtain ⟨hr, h3, hlt2⟩ := hT s hs
      refine ⟨⟨hr, h3⟩, ?_⟩
      rintro ⟨_, a, ha, b, hb, hab, hd2, has, hbs⟩
      exact (hlt2 a ha b hb hab has hbs).ne hd2
    have hle_ncard : T.card ≤ SQ.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfinQ
    have hle_r : (T.card : ℝ) ≤ (η / 2) * (Q.card : ℝ) ^ 2 := by
      have h1 : (T.card : ℝ) ≤ (SQ.ncard : ℝ) := by exact_mod_cast hle_ncard
      exact h1.trans (hN0 Q.card hQN0 Q le_rfl)
    have hQsq_pos : (0 : ℝ) < (Q.card : ℝ) ^ 2 := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · intro η _ hη _
    obtain ⟨N, hN⟩ := hno_dense η hη
    exact ⟨N, fun Q hQ _ T hT _ hdense _ => hN Q hQ T hT hdense⟩
  · intro η _ hη _
    obtain ⟨N, hN⟩ := hno_dense η hη
    exact ⟨N, fun Q hQ _ T hT _ hdense _ => hN Q hQ T hT hdense⟩

end OMA.R_Erdos104_erdos_104_R1_H1_R2
