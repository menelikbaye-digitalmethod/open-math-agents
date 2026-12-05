import OMAStatements.S_mse_550021

/-!
# Characterization of Convex Polygons

We prove that a simple closed polygon in R^2 is convex if and only if every vertex is a convex
vertex (turning strictly counterclockwise under the cyclic vertex ordering).

The proof uses elementary ray-casting parity in ZMod 2 via a wedge XOR identity, invariance of
parity along segments disjoint from the polygon boundary, a local-minimum upward trapezoid sweep
using reflection symmetry to establish that every local minimum of an injective linear functional
is a global minimum, and a tilted-normal argument showing all vertices lie in the closed half-plane
of every edge.
-/
-- Shortening note (code before Part 2): rewritten proof of ray_seg_subsing (statement unchanged); the open line now
-- also opens Topology. Nothing removed here; the docstring above still describes the proof.

namespace OMA.P550021

open OMA.S_mse_550021 Topology

abbrev X := cross2D
abbrev S := closedSeg
abbrev R := openRay
abbrev P {n : ℕ} [NeZero n] := @polyBoundary n _
abbrev sub2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 - b.1, a.2 - b.2)
abbrev add2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 + b.1, a.2 + b.2)
abbrev smul2 (t : ℝ) (a : ℝ × ℝ) : ℝ × ℝ := (t * a.1, t * a.2)
abbrev dot2 (u w : ℝ × ℝ) : ℝ := u.1 * w.1 + u.2 * w.2
abbrev C (u w x : ℝ × ℝ) : Prop := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = (a * u.1 + b * w.1, a * u.2 + b * w.2)

lemma cramer {u w x : ℝ × ℝ} (h : X u w ≠ 0) :
    x = ((X x w / X u w) * u.1 + (X u x / X u w) * w.1,
         (X x w / X u w) * u.2 + (X u x / X u w) * w.2) := by
  ext <;> dsimp <;> apply mul_left_cancel₀ h
  · calc X u w * x.1 = X x w * u.1 + X u x * w.1 := by unfold X cross2D; ring
      _ = _ := by field_simp [h]
  · calc X u w * x.2 = X x w * u.2 + X u x * w.2 := by unfold X cross2D; ring
      _ = _ := by field_simp [h]

lemma c_symm {u w x : ℝ × ℝ} : C u w x ↔ C w u x :=
  ⟨fun ⟨a, b, ha, hb, hx⟩ => ⟨b, a, hb, ha, by rw [hx]; ext <;> ring⟩,
   fun ⟨a, b, ha, hb, hx⟩ => ⟨b, a, hb, ha, by rw [hx]; ext <;> ring⟩⟩

lemma c_pos {u w x : ℝ × ℝ} (h : 0 < X u w) : C u w x ↔ 0 < X u x ∧ 0 < X x w :=
  ⟨fun ⟨_, _, ha, hb, hx⟩ => by rw [hx]; unfold X cross2D at h ⊢; exact ⟨by nlinarith, by nlinarith⟩,
   fun ⟨h1, h2⟩ => ⟨_, _, div_pos h2 h, div_pos h1 h, cramer (ne_of_gt h)⟩⟩

lemma l_mem (p q : ℝ × ℝ) : p ∈ closedSeg p q := ⟨0, le_rfl, zero_le_one, by ext <;> ring⟩
lemma r_mem (p q : ℝ × ℝ) : q ∈ closedSeg p q := ⟨1, zero_le_one, le_rfl, by ext <;> ring⟩
lemma s_symm (p q : ℝ × ℝ) : closedSeg p q = closedSeg q p := by
  ext x; constructor <;> rintro ⟨t, h0, h1, rfl⟩ <;> exact ⟨1 - t, by linarith, by linarith, by ext <;> ring⟩

lemma collin_pos {w₁ w₂ : ℝ × ℝ} (h0 : (0, 0) ∉ S w₁ w₂) (hc : X w₁ w₂ = 0) :
    ∃ c : ℝ, 0 < c ∧ w₂ = smul2 c w₁ := by
  have h1 : w₁.1 ≠ 0 ∨ w₁.2 ≠ 0 := by
    by_contra h; push Not at h; exact h0 (by rw [show w₁ = (0, 0) from Prod.ext h.1 h.2]; exact l_mem _ _)
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, w₂ = smul2 c w₁ := by
    rcases h1 with hx | hy
    · exact ⟨w₂.1 / w₁.1, by ext <;> dsimp <;> field_simp [hx]; unfold X cross2D at hc; linarith⟩
    · exact ⟨w₂.2 / w₁.2, by ext <;> dsimp <;> field_simp [hy]; unfold X cross2D at hc; linarith⟩
  refine ⟨c, ?_, rfl⟩
  by_contra hle; push Not at hle
  have hd : 0 < 1 - c := by linarith
  exact h0 ⟨1 / (1 - c), by positivity, (div_le_one hd).mpr (by linarith),
    by ext <;> dsimp <;> field_simp [ne_of_gt hd] <;> ring⟩

lemma ray_seg_iff {p u q₁ q₂ : ℝ × ℝ} (hq1 : q₁ ∉ R p u) (hq2 : q₂ ∉ R p u) :
    (R p u ∩ S q₁ q₂).Nonempty ↔ C (sub2 q₁ p) (sub2 q₂ p) u := by
  constructor
  · rintro ⟨x, ⟨t, ht, hxt⟩, ⟨s, hs0, hs1, hxs⟩⟩
    have hs0' : 0 < s := lt_of_le_of_ne hs0 (fun h => hq1 ⟨t, ht, by rw [← hxt, hxs, ← h]; ext <;> ring⟩)
    have hs1' : s < 1 := lt_of_le_of_ne hs1 (fun h => hq2 ⟨t, ht, by rw [← hxt, hxs, h]; ext <;> ring⟩)
    have h1 := congrArg Prod.fst (hxt.symm.trans hxs)
    have h2 := congrArg Prod.snd (hxt.symm.trans hxs)
    refine ⟨(1 - s) / t, s / t, div_pos (by linarith) ht, div_pos hs0' ht, ?_⟩
    ext <;> dsimp at h1 h2 ⊢ <;> field_simp [ne_of_gt ht] <;> linarith
  · rintro ⟨a, b, ha, hb, hu⟩
    have hab : 0 < a + b := by linarith
    have h1 := congrArg Prod.fst hu; have h2 := congrArg Prod.snd hu
    refine ⟨(p.1 + (1 / (a + b)) * u.1, p.2 + (1 / (a + b)) * u.2), ⟨1 / (a + b), by positivity, rfl⟩,
      ⟨b / (a + b), by positivity, (div_le_one hab).mpr (by linarith), ?_⟩⟩
    ext <;> dsimp at h1 h2 ⊢
    · rw [h1]; field_simp [ne_of_gt hab]; ring
    · rw [h2]; field_simp [ne_of_gt hab]; ring

lemma c_cross_ne {p u q₁ q₂ : ℝ × ℝ} (hp : p ∉ S q₁ q₂) (hq2 : q₂ ∉ R p u)
    (hin : C (sub2 q₁ p) (sub2 q₂ p) u) : X (sub2 q₁ p) (sub2 q₂ p) ≠ 0 := by
  intro hcr
  have h0 : (0, 0) ∉ S (sub2 q₁ p) (sub2 q₂ p) := fun ⟨t, h0, h1, h⟩ =>
    hp ⟨t, h0, h1, Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])⟩
  obtain ⟨c, hc, hrel⟩ := collin_pos h0 hcr
  rcases hin with ⟨a, b, ha, hb, hu⟩
  have hp' : 0 < a + b * c := by nlinarith
  have hr1 := congrArg Prod.fst hrel; have hr2 := congrArg Prod.snd hrel
  have hu1 := congrArg Prod.fst hu; have hu2 := congrArg Prod.snd hu
  refine hq2 ⟨c / (a + b * c), div_pos hc hp', ?_⟩
  ext <;> dsimp at hr1 hr2 hu1 hu2 ⊢
  · rw [hu1]; field_simp [ne_of_gt hp']; nlinarith
  · rw [hu2]; field_simp [ne_of_gt hp']; nlinarith

lemma ray_seg_subsing {p u q₁ q₂ : ℝ × ℝ} (hp : p ∉ S q₁ q₂) (hq1 : q₁ ∉ R p u) (hq2 : q₂ ∉ R p u) :
    (R p u ∩ S q₁ q₂).Subsingleton := by
  rintro x ⟨⟨tx, htx, hxeq⟩, ⟨sx, hsx0, hsx1, hxseg⟩⟩ y ⟨⟨ty, hty, hyeq⟩, ⟨sy, hsy0, hsy1, hyseg⟩⟩
  have hcr := c_cross_ne hp hq2 ((ray_seg_iff hq1 hq2).mp ⟨x, ⟨tx, htx, hxeq⟩, ⟨sx, hsx0, hsx1, hxseg⟩⟩)
  have hx1 := congrArg Prod.fst (hxeq.symm.trans hxseg); have hx2 := congrArg Prod.snd (hxeq.symm.trans hxseg)
  have hy1 := congrArg Prod.fst (hyeq.symm.trans hyseg); have hy2 := congrArg Prod.snd (hyeq.symm.trans hyseg)
  dsimp at hx1 hx2 hy1 hy2; unfold X cross2D at hcr
  have h := mul_eq_zero.mp (show (sy - sx) * ((q₁.1 - p.1) * (q₂.2 - p.2) - (q₁.2 - p.2) * (q₂.1 - p.1)) = 0 by
    linear_combination ((1 - sy) * (q₁.1 - p.1) + sy * (q₂.1 - p.1)) * hx2 - ((1 - sy) * (q₁.2 - p.2) + sy * (q₂.2 - p.2)) * hx1
      - tx * u.1 * hy2 + tx * u.2 * hy1)
  rw [hxseg, hyseg, show sx = sy by linarith [h.resolve_right hcr]]

/-! ### Part 2: Wedge XOR in ZMod 2 -/

noncomputable def ind2 (Q : Prop) : ZMod 2 := by classical exact if Q then 1 else 0

lemma ind2_iff {A B : Prop} : ind2 A = ind2 B ↔ (A ↔ B) := by
  classical unfold ind2; by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

lemma ind2_add0 {A B : Prop} : ind2 A + ind2 B = 0 ↔ (A ↔ B) := by
  classical unfold ind2; by_cases hA : A <;> by_cases hB : B
  · simp [hA, hB]; decide
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

lemma ind2_1 {A : Prop} : ind2 A = 1 ↔ A := by classical unfold ind2; by_cases h : A <;> simp [h]
lemma ind2_0 {A : Prop} : ind2 A = 0 ↔ ¬ A := by classical unfold ind2; by_cases h : A <;> simp [h]

lemma wedge_aux {α₁ β₁ α₂ β₂ : ℝ} (hΔ : 0 < α₁ * β₂ - α₂ * β₁)
    (h1 : ¬ (0 < α₁ ∧ β₁ = 0)) (h2 : ¬ (0 < β₂ ∧ α₂ = 0)) :
    ind2 (β₁ < 0 ∧ 0 < β₂) + ind2 (0 < α₁ ∧ α₂ < 0) =
    ind2 (0 < α₁ ∧ 0 < β₁) + ind2 (0 < α₂ ∧ 0 < β₂) := by
  by_cases q1 : 0 < α₁ ∧ 0 < β₁ <;> by_cases q2 : 0 < α₂ ∧ 0 < β₂
  · rw [ind2_0.mpr (fun h => by linarith [h.1, q1.2]), ind2_0.mpr (fun h => by linarith [h.2, q2.1]),
        ind2_1.mpr q1, ind2_1.mpr q2]; decide
  · have ha2 : α₂ < 0 := by
      by_contra hg; push Not at hg
      have hb2 : β₂ ≤ 0 := by
        rcases eq_or_lt_of_le hg with rfl | hp
        · by_contra hb; push Not at hb; exact h2 ⟨hb, rfl⟩
        · by_contra hb; push Not at hb; exact q2 ⟨hp, hb⟩
      nlinarith [q1.1, q1.2]
    rw [ind2_0.mpr (fun h => by linarith [h.1, q1.2]), ind2_1.mpr ⟨q1.1, ha2⟩,
        ind2_1.mpr q1, ind2_0.mpr q2]; decide
  · have hb1 : β₁ < 0 := by
      by_contra hg; push Not at hg
      have ha1 : α₁ ≤ 0 := by
        rcases eq_or_lt_of_le hg with h0 | hp
        · by_contra ha; push Not at ha; exact h1 ⟨ha, h0.symm⟩
        · by_contra ha; push Not at ha; exact q1 ⟨ha, hp⟩
      nlinarith [q2.1, q2.2]
    rw [ind2_1.mpr ⟨hb1, q2.2⟩, ind2_0.mpr (fun h => by linarith [h.2, q2.1]),
        ind2_0.mpr q1, ind2_1.mpr q2]; decide
  · rw [ind2_0.mpr q1, ind2_0.mpr q2, add_zero, ind2_add0]
    refine ⟨fun ⟨hb1, hb2⟩ => ?_, fun ⟨ha1, ha2⟩ => ?_⟩
    · have ha2 : α₂ < 0 := by
        by_contra hg; push Not at hg
        rcases eq_or_lt_of_le hg with rfl | hp
        · exact h2 ⟨hb2, rfl⟩
        · exact q2 ⟨hp, hb2⟩
      exact ⟨by nlinarith, ha2⟩
    · have hb1 : β₁ < 0 := by
        by_contra hg; push Not at hg
        rcases eq_or_lt_of_le hg with h0 | hp
        · exact h1 ⟨ha1, h0.symm⟩
        · exact q1 ⟨ha1, hp⟩
      exact ⟨hb1, by nlinarith⟩

lemma wedge_pos {u₁ u₂ w₁ w₂ : ℝ × ℝ} (hu : 0 < X u₁ u₂) (hw : 0 < X w₁ w₂)
    (hw1u1 : w₁ ∉ R (0, 0) u₁) (hw2u2 : w₂ ∉ R (0, 0) u₂) :
    ind2 (C w₁ w₂ u₁) + ind2 (C w₁ w₂ u₂) = ind2 (C u₁ u₂ w₁) + ind2 (C u₁ u₂ w₂) := by
  set D := X u₁ u₂; have hDn : D ≠ 0 := ne_of_gt hu
  set α₁ := X w₁ u₂ / D; set β₁ := X u₁ w₁ / D; set α₂ := X w₂ u₂ / D; set β₂ := X u₁ w₂ / D
  have hΔ : 0 < α₁ * β₂ - α₂ * β₁ := by
    have heq : D * (α₁ * β₂ - α₂ * β₁) = X w₁ w₂ := by
      have h1 : D * (α₁ * β₂ - α₂ * β₁) = (X w₁ u₂ * X u₁ w₂ - X w₂ u₂ * X u₁ w₁) / D := by
        simp only [α₁, β₁, α₂, β₂]; field_simp [hDn]
      have h2 : X w₁ u₂ * X u₁ w₂ - X w₂ u₂ * X u₁ w₁ = D * X w₁ w₂ := by simp only [D, X, cross2D]; ring
      rw [h1, h2, mul_div_cancel_left₀ _ hDn]
    nlinarith
  have h1 : ¬ (0 < α₁ ∧ β₁ = 0) := fun ⟨ha, hb⟩ => hw1u1 ⟨α₁, ha, by
    have hd := cramer (x := w₁) hDn; change w₁ = (α₁ * u₁.1 + β₁ * u₂.1, α₁ * u₁.2 + β₁ * u₂.2) at hd
    rw [hb] at hd; simpa using hd⟩
  have h2 : ¬ (0 < β₂ ∧ α₂ = 0) := fun ⟨hb, ha⟩ => hw2u2 ⟨β₂, hb, by
    have hd := cramer (x := w₂) hDn; change w₂ = (α₂ * u₁.1 + β₂ * u₂.1, α₂ * u₁.2 + β₂ * u₂.2) at hd
    rw [ha] at hd; simpa using hd⟩
  have hDα1 : X w₁ u₂ = D * α₁ := (mul_div_cancel₀ _ hDn).symm
  have hDβ1 : X u₁ w₁ = D * β₁ := (mul_div_cancel₀ _ hDn).symm
  have hDα2 : X w₂ u₂ = D * α₂ := (mul_div_cancel₀ _ hDn).symm
  have hDβ2 : X u₁ w₂ = D * β₂ := (mul_div_cancel₀ _ hDn).symm
  have hc1 : C w₁ w₂ u₁ ↔ β₁ < 0 ∧ 0 < β₂ := by
    rw [c_pos hw, show X w₁ u₁ = -(D * β₁) by rw [← hDβ1]; unfold X cross2D; ring, hDβ2]
    exact ⟨fun ⟨a, b⟩ => ⟨by nlinarith, by nlinarith⟩, fun ⟨a, b⟩ => ⟨by nlinarith, by nlinarith⟩⟩
  have hc2 : C w₁ w₂ u₂ ↔ 0 < α₁ ∧ α₂ < 0 := by
    rw [c_pos hw, hDα1, show X u₂ w₂ = -(D * α₂) by rw [← hDα2]; unfold X cross2D; ring]
    exact ⟨fun ⟨a, b⟩ => ⟨by nlinarith, by nlinarith⟩, fun ⟨a, b⟩ => ⟨by nlinarith, by nlinarith⟩⟩
  have hw1 : C u₁ u₂ w₁ ↔ 0 < α₁ ∧ 0 < β₁ := by
    rw [c_pos hu]; simp only [α₁, β₁, div_pos_iff_of_pos_right hu]; tauto
  have hw2 : C u₁ u₂ w₂ ↔ 0 < α₂ ∧ 0 < β₂ := by
    rw [c_pos hu]; simp only [α₂, β₂, div_pos_iff_of_pos_right hu]; tauto
  rw [ind2_iff.mpr hc1, ind2_iff.mpr hc2, ind2_iff.mpr hw1, ind2_iff.mpr hw2]
  exact wedge_aux hΔ h1 h2

lemma wedge_xor {u₁ u₂ w₁ w₂ : ℝ × ℝ} (hu : 0 < X u₁ u₂) (h0 : (0, 0) ∉ S w₁ w₂)
    (h11 : w₁ ∉ R (0, 0) u₁) (h12 : w₁ ∉ R (0, 0) u₂) (h21 : w₂ ∉ R (0, 0) u₁) (h22 : w₂ ∉ R (0, 0) u₂) :
    ind2 (C w₁ w₂ u₁) + ind2 (C w₁ w₂ u₂) = ind2 (C u₁ u₂ w₁) + ind2 (C u₁ u₂ w₂) := by
  rcases lt_trichotomy (X w₁ w₂) 0 with hn | hz | hp
  · have hw' : 0 < X w₂ w₁ := by unfold X cross2D at hn ⊢; linarith
    rw [ind2_iff.mpr (c_symm (u := w₁) (w := w₂) (x := u₁)),
        ind2_iff.mpr (c_symm (u := w₁) (w := w₂) (x := u₂)), add_comm (ind2 (C u₁ u₂ w₁))]
    exact wedge_pos hu hw' h21 h12
  · obtain ⟨c, hc, hr⟩ := collin_pos h0 hz
    have hnot : ∀ u, w₂ ∉ R (0, 0) u → ¬ C w₁ w₂ u := fun u hu' hin =>
      c_cross_ne (p := (0, 0)) h0 hu' (by simpa [sub2] using hin) (by simpa [sub2] using hz)
    have hL : ind2 (C w₁ w₂ u₁) + ind2 (C w₁ w₂ u₂) = 0 :=
      ind2_add0.mpr ⟨fun h => (hnot u₁ h21 h).elim, fun h => (hnot u₂ h22 h).elim⟩
    have hR : ind2 (C u₁ u₂ w₁) + ind2 (C u₁ u₂ w₂) = 0 := by
      rw [ind2_add0, hr, c_pos hu, c_pos hu]; unfold X cross2D
      exact ⟨fun ⟨a, b⟩ => ⟨by nlinarith, by nlinarith⟩, fun ⟨a, b⟩ => ⟨by nlinarith, by nlinarith⟩⟩
    rw [hL, hR]
  · exact wedge_pos hu hp h11 h22

/-! ### Part 3: Polygon Parity, Segment Invariance, and Vertex Neighborhood -/
-- Shortening note: added seg_eq; rewritten statement and proof of exists_param (now an eventual GoodDir statement
-- for the vertices of v, moved after GoodDir), pPar_seg_good (segment from p to add2 p u, GoodDir hypothesis) and
-- pPar_near (eventual form); rewritten proofs of exists_good, rPar_indep, convVert_iff, isCompact_seg and pPar_seg.
-- Nothing removed; the header still describes this part.

section Poly
variable {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ}

def GoodDir (v : Fin n → ℝ × ℝ) (p u : ℝ × ℝ) : Prop := u ≠ (0, 0) ∧ ∀ j : Fin n, v j ≠ p → v j ∉ R p u

omit [NeZero n] in
lemma exists_param (v : Fin n → ℝ × ℝ) (p u₀ u₁ : ℝ × ℝ) (hcr : X u₀ u₁ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), GoodDir v p (add2 u₀ (smul2 t u₁)) := by
  filter_upwards [(Finset.univ.image fun j => -X (sub2 (v j) p) u₀ / X (sub2 (v j) p) u₁).finite_toSet.eventually_cofinite_notMem.filter_mono
    ((nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne').trans (nhdsNE_le_cofinite 0))] with t htb
  have hne : add2 u₀ (smul2 t u₁) ≠ (0, 0) := fun h => hcr (by
    unfold X cross2D; linear_combination u₁.2 * congrArg Prod.fst h - u₁.1 * congrArg Prod.snd h)
  refine ⟨hne, fun j _ ⟨s, hs, hqs⟩ => ?_⟩
  have hlin : X (sub2 (v j) p) u₀ + t * X (sub2 (v j) p) u₁ = 0 := by
    unfold X cross2D; dsimp
    linear_combination (u₀.2 + t * u₁.2) * congrArg Prod.fst hqs - (u₀.1 + t * u₁.1) * congrArg Prod.snd hqs
  by_cases hc1 : X (sub2 (v j) p) u₁ = 0
  · have hc0 : X (sub2 (v j) p) u₀ = 0 := by rw [hc1, mul_zero, add_zero] at hlin; exact hlin
    have hd := cramer (x := sub2 (v j) p) hcr
    rw [hc1, show X u₀ (sub2 (v j) p) = 0 by unfold X cross2D at hc0 ⊢; linarith] at hd
    have h1 := congrArg Prod.fst hqs; have h2 := congrArg Prod.snd hqs
    have e1 := congrArg Prod.fst hd; have e2 := congrArg Prod.snd hd
    simp only [zero_div, zero_mul, add_zero] at e1 e2
    exact hne (Prod.ext ((mul_eq_zero.mp (show s * (u₀.1 + t * u₁.1) = 0 by linarith)).resolve_left (ne_of_gt hs))
      ((mul_eq_zero.mp (show s * (u₀.2 + t * u₁.2) = 0 by linarith)).resolve_left (ne_of_gt hs)))
  · exact htb (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by field_simp [hc1]; linarith⟩))

omit [NeZero n] in
lemma exists_good (v : Fin n → ℝ × ℝ) (p : ℝ × ℝ) : ∃ u, GoodDir v p u :=
  ⟨_, (exists_param v p (1, 0) (0, 1) (by unfold X cross2D; norm_num)).exists.choose_spec⟩

noncomputable def rPar (v : Fin n → ℝ × ℝ) (p u : ℝ × ℝ) : ZMod 2 :=
  ∑ k : Fin n, ind2 (C (sub2 (v k) p) (sub2 (v (k + 1)) p) u)

noncomputable def vPar (v : Fin n → ℝ × ℝ) (i : Fin n) (u : ℝ × ℝ) : ZMod 2 :=
  ∑ k ∈ (Finset.univ.erase i).erase (i - 1), ind2 (C (sub2 (v k) (v i)) (sub2 (v (k + 1)) (v i)) u)

lemma sum_tel (f : Fin n → ZMod 2) : ∑ k : Fin n, (f k + f (k + 1)) = 0 := by
  rw [Finset.sum_add_distrib, show ∑ k : Fin n, f (k + 1) = ∑ k : Fin n, f k from Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f]
  exact (by decide : ∀ x : ZMod 2, x + x = 0) _

lemma rPar_pos {p u₁ u₂ : ℝ × ℝ} (hp : p ∉ P v) (g1 : GoodDir v p u₁) (g2 : GoodDir v p u₂) (hu : 0 < X u₁ u₂) :
    rPar v p u₁ = rPar v p u₂ := by
  have hnv : ∀ j, v j ≠ p := fun j h => hp (Set.mem_iUnion.mpr ⟨j, h ▸ l_mem _ _⟩)
  have hray : ∀ j u, GoodDir v p u → sub2 (v j) p ∉ R (0, 0) u := fun j u g ⟨t, ht, h⟩ =>
    g.2 j (hnv j) ⟨t, ht, Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])⟩
  have hs : rPar v p u₁ + rPar v p u₂ = 0 := by
    unfold rPar; rw [← Finset.sum_add_distrib]
    have ht : ∀ k : Fin n, ind2 (C (sub2 (v k) p) (sub2 (v (k + 1)) p) u₁) +
        ind2 (C (sub2 (v k) p) (sub2 (v (k + 1)) p) u₂) =
        ind2 (C u₁ u₂ (sub2 (v k) p)) + ind2 (C u₁ u₂ (sub2 (v (k + 1)) p)) := fun k =>
      wedge_xor hu (fun ⟨t, h0, h1, h⟩ => hp (Set.mem_iUnion.mpr ⟨k, t, h0, h1,
        Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])⟩))
        (hray k u₁ g1) (hray k u₂ g2) (hray (k + 1) u₁ g1) (hray (k + 1) u₂ g2)
    simp_rw [ht]; exact sum_tel _
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hs

lemma rPar_indep {p u₁ u₂ : ℝ × ℝ} (hp : p ∉ P v) (g1 : GoodDir v p u₁) (g2 : GoodDir v p u₂) :
    rPar v p u₁ = rPar v p u₂ := by
  rcases lt_trichotomy (X u₁ u₂) 0 with hn | hz | hp'
  · exact (rPar_pos hp g2 g1 (by unfold X cross2D at hn ⊢; linarith)).symm
  · have hsq : 0 < u₁.1 ^ 2 + u₁.2 ^ 2 := by
      rcases (by by_contra h; push Not at h; exact g1.1 (Prod.ext h.1 h.2) : u₁.1 ≠ 0 ∨ u₁.2 ≠ 0) with h | h <;> positivity
    obtain ⟨t, g3, ht0 : 0 < t⟩ := ((exists_param v p u₁ (-u₁.2, u₁.1) (by simp only [X, cross2D]; nlinarith)).and self_mem_nhdsWithin).exists
    set u₃ := add2 u₁ (smul2 t (-u₁.2, u₁.1))
    have h13 := rPar_pos hp g1 g3 (by simp only [X, cross2D, u₃]; nlinarith)
    have h23 : X u₂ u₃ ≠ 0 := fun h0 => g2.1 (by
      have h1 : u₁.1 * u₂.2 - u₁.2 * u₂.1 = 0 := hz
      have h2 : u₂.1 * u₁.1 + u₂.2 * u₁.2 = 0 := (mul_eq_zero.mp (by
        simp only [X, cross2D, u₃] at h0; show t * (u₂.1 * u₁.1 + u₂.2 * u₁.2) = 0; linarith)).resolve_left (ne_of_gt ht0)
      exact Prod.ext ((mul_eq_zero.mp (show u₂.1 * (u₁.1 ^ 2 + u₁.2 ^ 2) = 0 by linear_combination u₁.1 * h2 - u₁.2 * h1)).resolve_right (ne_of_gt hsq))
        ((mul_eq_zero.mp (show u₂.2 * (u₁.1 ^ 2 + u₁.2 ^ 2) = 0 by linear_combination u₁.2 * h2 + u₁.1 * h1)).resolve_right (ne_of_gt hsq)))
    rcases lt_or_gt_of_ne h23 with hn2 | hp2
    · exact h13.trans (rPar_pos hp g3 g2 (by unfold X cross2D at hn2 ⊢; linarith))
    · exact h13.trans (rPar_pos hp g2 g3 hp2).symm
  · exact rPar_pos hp g1 g2 hp'

noncomputable def pPar (v : Fin n → ℝ × ℝ) (p : ℝ × ℝ) : ZMod 2 := rPar v p (exists_good v p).choose
lemma pPar_eq {p u : ℝ × ℝ} (hp : p ∉ P v) (g : GoodDir v p u) : pPar v p = rPar v p u :=
  rPar_indep hp (exists_good v p).choose_spec g

lemma fin_sub1_ne (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i := fun h => by
  have h1 : (1 : Fin n) = 0 := by have := congrArg (fun x => i - x) h; simpa using this
  have := congrArg Fin.val h1; simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this

lemma fin_add1_ne (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i := fun h =>
  fin_sub1_ne hn i (by calc i - 1 = i + 1 - 1 := by rw [h]
    _ = i := by abel)

lemma fin_add11 (i : Fin n) : i + 1 + 1 = i + 2 := by rw [add_assoc]; congr 1; ext; simp [Fin.val_add]

lemma v_not_mem_seg (hs : IsSimplePolygon v) (i k : Fin n) (h1 : k ≠ i) (h2 : k ≠ i - 1) :
    v i ∉ S (v k) (v (k + 1)) := by
  rcases hs with ⟨hn, hinj, _, hd, ha⟩
  by_cases hk : k = i + 1
  · subst hk; intro hm
    have hi : v i ∈ S (v i) (v (i + 1)) ∩ S (v (i + 1)) (v (i + 2)) := ⟨l_mem _ _, fin_add11 i ▸ hm⟩
    rw [ha i] at hi; exact fin_add1_ne hn i (hinj hi).symm
  · exact Set.disjoint_left.mp (hd i k h1.symm hk (fun h => h2 (by rw [h]; abel))) (l_mem _ _)

lemma seg_inter_vert (hs : IsSimplePolygon v) {k l : Fin n} (hkl : k ≠ l) {x : ℝ × ℝ}
    (hk : x ∈ S (v k) (v (k + 1))) (hl : x ∈ S (v l) (v (l + 1))) : ∃ j : Fin n, x = v j := by
  rcases hs with ⟨_, _, _, hd, ha⟩
  by_cases h1 : l = k + 1
  · subst h1
    have hm : x ∈ closedSeg (v k) (v (k + 1)) ∩ closedSeg (v (k + 1)) (v (k + 2)) := ⟨hk, fin_add11 k ▸ hl⟩
    rw [ha k] at hm; exact ⟨k + 1, hm⟩
  · by_cases h2 : k = l + 1
    · subst h2
      have hm : x ∈ closedSeg (v l) (v (l + 1)) ∩ closedSeg (v (l + 1)) (v (l + 2)) := ⟨hl, fin_add11 l ▸ hk⟩
      rw [ha l] at hm; exact ⟨l + 1, hm⟩
    · exact (Set.disjoint_left.mp (hd k l hkl h1 h2) hk hl).elim

lemma card_ray_edges (hs : IsSimplePolygon v) (E : Finset (Fin n)) {p u : ℝ × ℝ} (g : GoodDir v p u)
    (hpE : ∀ k ∈ E, p ∉ S (v k) (v (k + 1)))
    (hcov : ∀ k, (R p u ∩ S (v k) (v (k + 1))).Nonempty → k ∈ E) :
    ∃ T : Finset (ℝ × ℝ), (T : Set (ℝ × ℝ)) = R p u ∩ P v ∧
      (T.card : ZMod 2) = ∑ k ∈ E, ind2 (C (sub2 (v k) p) (sub2 (v (k + 1)) p) u) := by
  classical
  let K := E.filter (fun k => C (sub2 (v k) p) (sub2 (v (k + 1)) p) u)
  have hnv : ∀ k ∈ E, v k ∉ R p u ∧ v (k + 1) ∉ R p u := fun k hk =>
    ⟨g.2 k (fun h => hpE k hk (h ▸ l_mem _ _)), g.2 (k + 1) (fun h => hpE k hk (h ▸ r_mem _ _))⟩
  have hne : ∀ k ∈ K, (R p u ∩ S (v k) (v (k + 1))).Nonempty := fun k hk =>
    (ray_seg_iff (hnv k (Finset.mem_filter.mp hk).1).1 (hnv k (Finset.mem_filter.mp hk).1).2).mpr
      (Finset.mem_filter.mp hk).2
  let f : Fin n → ℝ × ℝ := fun k => if h : k ∈ K then (hne k h).choose else (0, 0)
  refine ⟨K.image f, ?_, ?_⟩
  · ext x; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_inter_iff, P, polyBoundary, Set.mem_iUnion]
    refine ⟨fun ⟨k, hk, hx⟩ => by rw [← hx]; simp only [f, dif_pos hk]; exact ⟨(hne k hk).choose_spec.1, k, (hne k hk).choose_spec.2⟩,
      fun ⟨hxr, k, hxs⟩ => ?_⟩
    have hkE := hcov k ⟨x, hxr, hxs⟩
    have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hkE, (ray_seg_iff (hnv k hkE).1 (hnv k hkE).2).mp ⟨x, hxr, hxs⟩⟩
    exact ⟨k, hkK, by simp only [f, dif_pos hkK]; exact ray_seg_subsing (hpE k hkE) (hnv k hkE).1 (hnv k hkE).2 (hne k hkK).choose_spec ⟨hxr, hxs⟩⟩
  · rw [Finset.card_image_of_injOn (fun k hk l hl hfk => by
      by_contra hkl
      have hk' := Finset.mem_coe.mp hk; have hl' := Finset.mem_coe.mp hl
      simp only [f, dif_pos hk', dif_pos hl'] at hfk
      have h1 := (hne k hk').choose_spec; have h2 := (hne l hl').choose_spec; rw [hfk] at h1
      obtain ⟨j, hj⟩ := seg_inter_vert hs hkl h1.2 h2.2
      by_cases hjp : v j = p
      · exact hpE k (Finset.mem_filter.mp hk').1 (hjp ▸ hj ▸ h1.2)
      · exact g.2 j hjp (hj ▸ h1.1))]
    unfold ind2; simp only [K, Finset.sum_boole]

lemma card_ray_off (hs : IsSimplePolygon v) {p u : ℝ × ℝ} (hp : p ∉ P v) (g : GoodDir v p u) :
    ∃ T : Finset (ℝ × ℝ), (T : Set (ℝ × ℝ)) = R p u ∩ P v ∧ (T.card : ZMod 2) = rPar v p u :=
  card_ray_edges hs Finset.univ g (fun k _ hm => hp (Set.mem_iUnion.mpr ⟨k, hm⟩)) (fun k _ => Finset.mem_univ k)

lemma card_ray_vert (hs : IsSimplePolygon v) {i : Fin n} {u : ℝ × ℝ} (g : GoodDir v (v i) u) :
    ∃ T : Finset (ℝ × ℝ), (T : Set (ℝ × ℝ)) = R (v i) u ∩ P v ∧ (T.card : ZMod 2) = vPar v i u := by
  apply card_ray_edges hs ((Finset.univ.erase i).erase (i - 1)) g
  · intro k hk
    exact v_not_mem_seg hs i k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  · intro k ⟨x, ⟨t, ht, hxt⟩, ⟨s, hs0, hs1, hxs⟩⟩
    have hno : ∀ j : Fin n, j ≠ i → x ∈ S (v i) (v j) → False := fun j hji ⟨s', hs0', _, hxs'⟩ => by
      have hs' : 0 < s' := lt_of_le_of_ne hs0' (fun h => g.1 (by
        have h1 := congrArg Prod.fst (hxt.symm.trans hxs'); have h2 := congrArg Prod.snd (hxt.symm.trans hxs')
        rw [← h] at h1 h2; dsimp at h1 h2
        exact Prod.ext ((mul_eq_zero.mp (show t * u.1 = 0 by linarith)).resolve_left (ne_of_gt ht))
          ((mul_eq_zero.mp (show t * u.2 = 0 by linarith)).resolve_left (ne_of_gt ht))))
      exact g.2 j (fun h => hji (hs.2.1 h)) ⟨t / s', div_pos ht hs', by
        have h1 := congrArg Prod.fst (hxt.symm.trans hxs'); have h2 := congrArg Prod.snd (hxt.symm.trans hxs')
        ext <;> dsimp at h1 h2 ⊢ <;> field_simp [ne_of_gt hs'] <;> linarith⟩
    refine Finset.mem_erase.mpr ⟨fun hk => hno (i - 1) (fin_sub1_ne hs.1 i) ?_,
      Finset.mem_erase.mpr ⟨fun hk => hno (i + 1) (fin_add1_ne hs.1 i) (hk ▸ ⟨s, hs0, hs1, hxs⟩), Finset.mem_univ k⟩⟩
    unfold S; rw [s_symm]; convert (hk ▸ ⟨s, hs0, hs1, hxs⟩ : x ∈ closedSeg (v (i - 1)) (v (i - 1 + 1))); abel

lemma inward_iff_vPar (hs : IsSimplePolygon v) {i : Fin n} {u : ℝ × ℝ} (g : GoodDir v (v i) u) :
    IsInwardRay v i u ↔ vPar v i u = 1 := by
  obtain ⟨T, hTs, hTc⟩ := card_ray_vert hs g
  have hodd : ∀ m : ℕ, Odd m ↔ (m : ZMod 2) = 1 := fun m => by
    rw [Nat.odd_iff]; exact (ZMod.natCast_eq_natCast_iff' m 1 2).symm
  refine ⟨fun ⟨_, _, U, hUs, hUo⟩ => by rw [← hTc, Finset.coe_injective (hTs.trans hUs.symm)]; exact (hodd _).mp hUo,
    fun h1 => ⟨g.1, fun j hji => g.2 j (fun h => hji (hs.2.1 h)), T, hTs, (hodd _).mpr (hTc.trans h1)⟩⟩

lemma vPar_diff (hs : IsSimplePolygon v) {i : Fin n} {u₁ u₂ : ℝ × ℝ}
    (g1 : GoodDir v (v i) u₁) (g2 : GoodDir v (v i) u₂) (hu : 0 < X u₁ u₂) :
    vPar v i u₁ + vPar v i u₂ = ind2 (C u₁ u₂ (sub2 (v (i + 1)) (v i))) + ind2 (C u₁ u₂ (sub2 (v (i - 1)) (v i))) := by
  let E := (Finset.univ.erase i).erase (i - 1)
  let g : Fin n → ZMod 2 := fun k => ind2 (C u₁ u₂ (sub2 (v k) (v i)))
  have hray : ∀ j u, j ≠ i → GoodDir v (v i) u → sub2 (v j) (v i) ∉ R (0, 0) u := fun j u hji gd ⟨t, ht, h⟩ =>
    gd.2 j (fun h' => hji (hs.2.1 h')) ⟨t, ht, Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])⟩
  have hsum : vPar v i u₁ + vPar v i u₂ = ∑ k ∈ E, (g k + g (k + 1)) := by
    unfold vPar; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hki' := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact wedge_xor hu (fun ⟨t, h0, h1, h⟩ => v_not_mem_seg hs i k hki hki' ⟨t, h0, h1,
      Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])⟩)
      (hray k u₁ hki g1) (hray k u₂ hki g2) (hray (k + 1) u₁ (fun h => hki' (by rw [← h]; abel)) g1)
      (hray (k + 1) u₂ (fun h => hki' (by rw [← h]; abel)) g2)
  rw [hsum]
  have hgi : g i = 0 := ind2_0.mpr (by rw [c_pos hu]; simp [X, cross2D])
  have htot := sum_tel g
  have h1 := Finset.add_sum_erase Finset.univ (fun k => g k + g (k + 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => g k + g (k + 1))
    (Finset.mem_erase.mpr ⟨fin_sub1_ne hs.1 i, Finset.mem_univ _⟩)
  have hsub : (i - 1) + 1 = i := by abel
  rw [← h1, ← h2, hsub, hgi, zero_add, add_zero] at htot
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (by linear_combination htot)

lemma convVert_iff (hs : IsSimplePolygon v) {i : Fin n} (hc : IsConvexVertex v i)
    {u : ℝ × ℝ} (g : GoodDir v (v i) u) : vPar v i u = 1 ↔ InAngleInterior v i u := by
  refine ⟨fun h1 => hc u ((inward_iff_vPar hs g).mpr h1), fun ⟨a, b, ha, hb, hu⟩ => ?_⟩
  set wM := sub2 (v (i - 1)) (v i); set wP := sub2 (v (i + 1)) (v i)
  have hcr : X wP wM ≠ 0 := hs.2.2.1 i
  obtain ⟨t, g', ht0 : 0 < t⟩ := ((exists_param v (v i) wP (smul2 (-1) wM)
    (by unfold X cross2D at hcr ⊢; intro h; apply hcr; linarith)).and self_mem_nhdsWithin).exists
  set u' := add2 wP (smul2 t (smul2 (-1) wM))
  have hnot : ¬ InAngleInterior v i u' := fun ⟨a', _, ha', _, hu'⟩ => by
    have h1 := congrArg Prod.fst hu'; have h2 := congrArg Prod.snd hu'; dsimp at h1 h2
    have : (a' + t) * X wP wM = 0 := by unfold X cross2D wP wM; dsimp; linear_combination wP.2 * h1 - wP.1 * h2
    linarith [(mul_eq_zero.mp this).resolve_right hcr]
  have hp' : vPar v i u' = 0 := by
    by_contra h0; exact hnot (hc u' ((inward_iff_vPar hs g').mpr ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h0)))
  have hcu : X u' u = (a + t * b) * X wP wM := by rw [hu]; unfold X cross2D u' wP wM; ring
  have hP1 : X u' wP = t * X wP wM := by unfold X cross2D u'; ring
  have hP2 : X wP u = a * X wP wM := by rw [hu]; unfold X cross2D wP wM; ring
  have hM2 : X wM u = -b * X wP wM := by rw [hu]; unfold X cross2D wP wM; ring
  have hab : 0 < a + t * b := by nlinarith
  rcases lt_or_gt_of_ne hcr with hn | hp
  · have hpos : 0 < X u u' := by rw [show X u u' = -X u' u by unfold X cross2D; ring, hcu]; nlinarith
    have hd := vPar_diff hs g g' hpos
    rw [hp', add_zero, ind2_1.mpr ((c_pos hpos).mpr ⟨by rw [show X u wP = -X wP u by unfold X cross2D; ring, hP2]; nlinarith,
        by rw [show X wP u' = -X u' wP by unfold X cross2D; ring, hP1]; nlinarith⟩),
      ind2_0.mpr (fun hm => by have := ((c_pos hpos).mp hm).1; rw [show X u wM = -X wM u by unfold X cross2D; ring, hM2] at this; nlinarith),
      add_zero] at hd; exact hd
  · have hpos : 0 < X u' u := by rw [hcu]; nlinarith
    have hd := vPar_diff hs g' g hpos
    rw [hp', zero_add, ind2_1.mpr ((c_pos hpos).mpr ⟨by nlinarith, by nlinarith⟩),
      ind2_0.mpr (fun hm => by have := ((c_pos hpos).mp hm).2; rw [hM2] at this; nlinarith), add_zero] at hd; exact hd

lemma seg_eq (p q : ℝ × ℝ) : S p q = segment ℝ p q := by
  rw [segment_eq_image]; ext x
  exact ⟨fun ⟨t, h0, h1, hx⟩ => ⟨t, ⟨h0, h1⟩, by rw [hx]; ext <;> simp⟩, fun ⟨t, ⟨h0, h1⟩, hx⟩ => ⟨t, h0, h1, by rw [← hx]; ext <;> simp⟩⟩

lemma isCompact_seg (p q : ℝ × ℝ) : IsCompact (S p q) := by
  rw [seg_eq, segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

lemma isClosed_P (v : Fin n → ℝ × ℝ) : IsClosed (P v) := isClosed_iUnion_of_finite (fun _ => (isCompact_seg _ _).isClosed)

lemma pPar_seg_good (hs : IsSimplePolygon v) {p u : ℝ × ℝ} (hd : Disjoint (S p (add2 p u)) (P v)) (g : GoodDir v p u) :
    pPar v p = pPar v (add2 p u) := by
  have hp : p ∉ P v := Set.disjoint_left.mp hd (l_mem _ _)
  have hq : add2 p u ∉ P v := Set.disjoint_left.mp hd (r_mem _ _)
  have hsub : R (add2 p u) u ⊆ R p u := fun x ⟨t, ht, hx⟩ => ⟨t + 1, by linarith, by rw [hx]; ext <;> dsimp <;> ring⟩
  have gq : GoodDir v (add2 p u) u := ⟨g.1, fun j _ hm => g.2 j (fun h => hp (Set.mem_iUnion.mpr ⟨j, h ▸ l_mem _ _⟩)) (hsub hm)⟩
  obtain ⟨Tp, hTps, hTpc⟩ := card_ray_off hs hp g; obtain ⟨Tq, hTqs, hTqc⟩ := card_ray_off hs hq gq
  have hset : R p u ∩ P v = R (add2 p u) u ∩ P v := by
    ext x; refine ⟨fun ⟨⟨t, ht, hx⟩, hxb⟩ => ⟨⟨t - 1, ?_, by rw [hx]; ext <;> dsimp <;> ring⟩, hxb⟩, fun ⟨h1, h2⟩ => ⟨hsub h1, h2⟩⟩
    by_contra hle; push Not at hle
    exact Set.disjoint_left.mp hd ⟨t, le_of_lt ht, by linarith, by rw [hx]; ext <;> dsimp <;> ring⟩ hxb
  rw [pPar_eq hp g, pPar_eq hq gq, ← hTpc, ← hTqc, Finset.coe_injective (hTps.trans (hset.trans hTqs.symm))]

lemma pPar_seg (hs : IsSimplePolygon v) {p q : ℝ × ℝ} (hd : Disjoint (S p q) (P v)) : pPar v p = pPar v q := by
  by_cases hpq : p = q
  · rw [hpq]
  obtain ⟨r, hr, hball⟩ := (isCompact_seg p q).exists_thickening_subset_open (isClosed_P v).isOpen_compl
    (fun x hx => Set.disjoint_left.mp hd hx)
  set m : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  set perp : ℝ × ℝ := (-(q.2 - p.2), q.1 - p.1)
  have hdp : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    rcases (by by_contra h; push Not at h; exact hpq (Prod.ext (by linarith) (by linarith)) : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0) with h | h <;> positivity
  obtain ⟨δ, hδ, hδr⟩ := Metric.continuous_iff.mp (by fun_prop : Continuous fun t : ℝ => (m.1 + t * perp.1, m.2 + t * perp.2)) 0 r hr
  obtain ⟨t, g1, g2, ht⟩ := ((exists_param v p (sub2 m p) perp (by simp only [X, cross2D, m, perp]; nlinarith)).and
    ((exists_param v q (sub2 m q) perp (by simp only [X, cross2D, m, perp]; nlinarith)).and (Ioo_mem_nhdsGT hδ))).exists
  set z := add2 m (smul2 t perp)
  have hT := Convex.thickening (seg_eq p q ▸ convex_segment p q) r
  have hz : z ∈ Metric.thickening r (S p q) := Metric.mem_thickening_iff.mpr ⟨m, ⟨1 / 2, by norm_num, by norm_num, by ext <;> dsimp [m] <;> ring⟩,
    by simpa [z] using hδr t (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)⟩
  have k : ∀ a ∈ S p q, GoodDir v a (add2 (sub2 m a) (smul2 t perp)) → pPar v a = pPar v z := fun a ha g => by
    have e : add2 a (add2 (sub2 m a) (smul2 t perp)) = z := by ext <;> dsimp [z] <;> ring
    have := Set.subset_compl_iff_disjoint_right.mp (((seg_eq a z).trans_subset
      (hT.segment_subset (Metric.self_subset_thickening hr _ ha) hz)).trans hball)
    rw [← e] at this ⊢; exact pPar_seg_good hs this g
  exact (k p (l_mem p q) g1).trans (k q (r_mem p q) g2).symm

lemma pPar_near (hs : IsSimplePolygon v) {i : Fin n} (hc : IsConvexVertex v i) {u : ℝ × ℝ} (g : GoodDir v (v i) u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      add2 (v i) (smul2 ε u) ∉ P v ∧ (pPar v (add2 (v i) (smul2 ε u)) = 1 ↔ InAngleInterior v i u) := by
  classical
  obtain ⟨U, hUs, hUc⟩ := card_ray_vert hs g
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ∀ t, x = add2 (v i) (smul2 t u) → ε < t := by
    refine (Filter.eventually_all_finset U).2 fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := (hUs ▸ Finset.mem_coe.mpr hx).1
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε t' e
    have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp at h1 h2
    rcases (by by_contra h; push Not at h; exact g.1 (Prod.ext h.1 h.2) : u.1 ≠ 0 ∨ u.2 ≠ 0) with hx | hy
    · linarith [hε.2, (mul_eq_zero.mp (show (t - t') * u.1 = 0 by linarith)).resolve_right hx]
    · linarith [hε.2, (mul_eq_zero.mp (show (t - t') * u.2 = 0 by linarith)).resolve_right hy]
  filter_upwards [hev, self_mem_nhdsWithin] with ε hεU (hε : 0 < ε)
  set p := add2 (v i) (smul2 ε u)
  have hpn : p ∉ P v := fun hpb => lt_irrefl ε (hεU p (Finset.mem_coe.mp (hUs ▸ ⟨⟨ε, hε, rfl⟩, hpb⟩)) ε rfl)
  have hsub : R p u ⊆ R (v i) u := fun x ⟨t, ht, hx⟩ => ⟨ε + t, by linarith, by rw [hx]; ext <;> dsimp [p] <;> ring⟩
  have gp : GoodDir v p u := ⟨g.1, fun j _ hm => by
    by_cases hji : j = i
    · subst hji; rcases hm with ⟨t, ht, h⟩
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [p] at h1 h2
      exact g.1 (Prod.ext ((mul_eq_zero.mp (show (ε + t) * u.1 = 0 by linarith)).resolve_left (by linarith))
        ((mul_eq_zero.mp (show (ε + t) * u.2 = 0 by linarith)).resolve_left (by linarith)))
    · exact g.2 j (fun h => hji (hs.2.1 h)) (hsub hm)⟩
  have hset : R p u ∩ P v = R (v i) u ∩ P v := by
    ext x; refine ⟨fun ⟨h1, h2⟩ => ⟨hsub h1, h2⟩, fun ⟨h1, h2⟩ => ?_⟩
    obtain ⟨t', -, hx⟩ := id h1
    have := hεU x (Finset.mem_coe.mp (hUs ▸ ⟨h1, h2⟩)) t' hx
    exact ⟨⟨t' - ε, by linarith, by rw [hx]; ext <;> dsimp [p] <;> ring⟩, h2⟩
  obtain ⟨Up, hUps, hUpc⟩ := card_ray_off hs hpn gp
  refine ⟨hpn, ?_⟩
  rw [pPar_eq hpn gp, ← hUpc, Finset.coe_injective (hUps.trans (hset.trans hUs.symm)), hUc]
  exact convVert_iff hs hc g

/-! ### Part 4: Linear Maps, Reversal, and Mirror Symmetry -/

def lin2 (a b c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a * p.1 + b * p.2, c * p.1 + d * p.2)

lemma lin2_X (a b c d : ℝ) (u w : ℝ × ℝ) : cross2D (lin2 a b c d u) (lin2 a b c d w) = (a * d - b * c) * cross2D u w := by
  unfold cross2D lin2; ring

lemma lin2_bij {a b c d : ℝ} (h : a * d - b * c ≠ 0) : Function.Bijective (lin2 a b c d) := by
  set D := a * d - b * c; have hD : D ≠ 0 := h
  refine Function.bijective_iff_has_inverse.mpr ⟨lin2 (d / D) (-b / D) (-c / D) (a / D), fun p => ?_, fun p => ?_⟩
  · ext <;> dsimp [lin2] <;> apply mul_left_cancel₀ hD
    · rw [show D * (d / D * (a * p.1 + b * p.2) + -b / D * (c * p.1 + d * p.2)) = d * (a * p.1 + b * p.2) - b * (c * p.1 + d * p.2) by field_simp [hD]; ring]; dsimp [D]; ring
    · rw [show D * (-c / D * (a * p.1 + b * p.2) + a / D * (c * p.1 + d * p.2)) = -c * (a * p.1 + b * p.2) + a * (c * p.1 + d * p.2) by field_simp [hD]]; dsimp [D]; ring
  · ext <;> dsimp [lin2] <;> apply mul_left_cancel₀ hD
    · rw [show D * (a * (d / D * p.1 + -b / D * p.2) + b * (-c / D * p.1 + a / D * p.2)) = a * (d * p.1 - b * p.2) + b * (-c * p.1 + a * p.2) by field_simp [hD]; ring]; dsimp [D]; ring
    · rw [show D * (c * (d / D * p.1 + -b / D * p.2) + d * (-c / D * p.1 + a / D * p.2)) = c * (d * p.1 - b * p.2) + d * (-c * p.1 + a * p.2) by field_simp [hD]; ring]; dsimp [D]; ring

lemma lin2_S (a b c d : ℝ) (p q : ℝ × ℝ) : lin2 a b c d '' closedSeg p q = closedSeg (lin2 a b c d p) (lin2 a b c d q) := by
  ext y; exact ⟨fun ⟨_, ⟨t, h0, h1, rfl⟩, hy⟩ => ⟨t, h0, h1, by rw [← hy]; unfold lin2; ext <;> dsimp <;> ring⟩,
    fun ⟨t, h0, h1, hy⟩ => ⟨_, ⟨t, h0, h1, rfl⟩, by rw [hy]; unfold lin2; ext <;> dsimp <;> ring⟩⟩

lemma lin2_R (a b c d : ℝ) (p u : ℝ × ℝ) : lin2 a b c d '' openRay p u = openRay (lin2 a b c d p) (lin2 a b c d u) := by
  ext y; exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hy⟩ => ⟨t, ht, by rw [← hy]; unfold lin2; ext <;> dsimp <;> ring⟩,
    fun ⟨t, ht, hy⟩ => ⟨_, ⟨t, ht, rfl⟩, by rw [hy]; unfold lin2; ext <;> dsimp <;> ring⟩⟩

lemma lin2_P (a b c d : ℝ) (v : Fin n → ℝ × ℝ) : lin2 a b c d '' polyBoundary v = polyBoundary (lin2 a b c d ∘ v) := by
  unfold polyBoundary; rw [Set.image_iUnion]; exact Set.iUnion_congr (fun i => lin2_S a b c d _ _)

lemma lin2_sim {a b c d : ℝ} (h : a * d - b * c ≠ 0) (hs : IsSimplePolygon v) : IsSimplePolygon (lin2 a b c d ∘ v) := by
  rcases hs with ⟨hn, hinj, hcr, hd, ha⟩; have hb := lin2_bij h
  refine ⟨hn, hb.1.comp hinj, fun i => ?_, fun i j h1 h2 h3 => ?_, fun i => ?_⟩
  · have e : ∀ k, ((lin2 a b c d (v k)).1 - (lin2 a b c d (v i)).1, (lin2 a b c d (v k)).2 - (lin2 a b c d (v i)).2) =
        lin2 a b c d ((v k).1 - (v i).1, (v k).2 - (v i).2) := fun k => by unfold lin2; ext <;> dsimp <;> ring
    dsimp; rw [e, e, lin2_X]; exact mul_ne_zero h (hcr i)
  · dsimp; rw [← lin2_S, ← lin2_S]; exact Set.disjoint_image_of_injective hb.1 (hd i j h1 h2 h3)
  · dsimp; rw [← lin2_S, ← lin2_S, ← Set.image_inter hb.1, ha i, Set.image_singleton]

lemma lin2_conv {a b c d : ℝ} (h : a * d - b * c ≠ 0) {i : Fin n} (hc : IsConvexVertex v i) :
    IsConvexVertex (lin2 a b c d ∘ v) i := by
  classical
  have hb := lin2_bij h; obtain ⟨inv, hL, hR⟩ := Function.bijective_iff_has_inverse.mp hb
  intro u ⟨hu0, hno, U, hUs, hUo⟩
  obtain ⟨u₀, rfl⟩ := hb.2 u
  have hu0' : u₀ ≠ (0, 0) := fun e => hu0 (by rw [e]; unfold lin2; ext <;> dsimp <;> ring)
  have hno' : ∀ j, j ≠ i → v j ∉ openRay (v i) u₀ := fun j hj hm => hno j hj (by dsimp; rw [← lin2_R]; exact Set.mem_image_of_mem _ hm)
  have hUs' : (U : Set (ℝ × ℝ)) = lin2 a b c d '' (openRay (v i) u₀ ∩ polyBoundary v) := by
    rw [hUs, Set.image_inter hb.1, lin2_R, lin2_P]; rfl
  let U₀ := U.image inv
  have hU₀s : (U₀ : Set (ℝ × ℝ)) = openRay (v i) u₀ ∩ polyBoundary v := by
    ext x; simp only [U₀, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨fun ⟨y, hy, hx⟩ => ?_, fun hx => ⟨lin2 a b c d x, Finset.mem_coe.mp (hUs'.symm ▸ Set.mem_image_of_mem _ hx), hL x⟩⟩
    have hy' : y ∈ lin2 a b c d '' (openRay (v i) u₀ ∩ polyBoundary v) := hUs' ▸ hy
    rcases hy' with ⟨z, hz, rfl⟩; rwa [← hx, hL z]
  obtain ⟨α, β, hα, hβ, heq⟩ := hc u₀ ⟨hu0', hno', U₀, hU₀s, by rwa [Finset.card_image_of_injective U hR.injective]⟩
  exact ⟨α, β, hα, hβ, by rw [heq]; dsimp [lin2]; ext <;> dsimp <;> ring⟩

def revP (v : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ := fun i => v (-i)

lemma revP_P (v : Fin n → ℝ × ℝ) : polyBoundary (revP v) = polyBoundary v := by
  unfold polyBoundary revP; ext x; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ => ⟨-(k + 1), by rw [show -(k + 1) + 1 = -k by abel, s_symm]; exact hk⟩,
    fun ⟨k, hk⟩ => ⟨-(k + 1), by rw [show -(-(k + 1)) = k + 1 by abel, show -(-(k + 1) + 1) = k by abel, s_symm]; exact hk⟩⟩

lemma revP_sim (hs : IsSimplePolygon v) : IsSimplePolygon (revP v) := by
  rcases hs with ⟨hn, hinj, hcr, hd, ha⟩
  refine ⟨hn, fun i j h => neg_injective (hinj h), fun i => ?_, fun i j h1 h2 h3 => ?_, fun i => ?_⟩
  · dsimp [revP]; rw [show -(i + 1) = -i - 1 by abel, show -(i - 1) = -i + 1 by abel]
    intro h0; apply hcr (-i); unfold cross2D at h0 ⊢; linarith
  · dsimp [revP]
    have e : ∀ k : Fin n, closedSeg (v (-k)) (v (-(k + 1))) = closedSeg (v (-(k + 1))) (v (-(k + 1) + 1)) := fun k => by
      rw [show -(k + 1) + 1 = -k by abel, s_symm]
    rw [e i, e j]; exact hd _ _ (fun h => h1 (by have := congrArg (fun x => -x - 1) h; simpa using this))
      (fun h => h3 (by have := congrArg (fun x => -x) h; exact (by simpa [sub_eq_add_neg, add_assoc] using this : j + 1 = i).symm))
      (fun h => h2 (by have := congrArg (fun x => -x) h; exact (by simpa [sub_eq_add_neg, add_assoc] using this : i + 1 = j).symm))
  · dsimp [revP]
    have h2e : (2 : Fin n) = 1 + 1 := by ext; simp [Fin.val_add]
    have h1 : -(i + 2) + 1 = -(i + 1) := by rw [h2e]; abel
    have h2 : -(i + 2) + 2 = -i := by abel
    rw [show closedSeg (v (-i)) (v (-(i + 1))) = closedSeg (v (-(i + 2) + 1)) (v (-(i + 2) + 2)) by rw [h1, h2, s_symm],
      show closedSeg (v (-(i + 1))) (v (-(i + 2))) = closedSeg (v (-(i + 2))) (v (-(i + 2) + 1)) by rw [h1, s_symm],
      Set.inter_comm, ha (-(i + 2)), h1]

lemma revP_conv {i : Fin n} (hc : IsConvexVertex v (-i)) : IsConvexVertex (revP v) i := by
  intro u ⟨hu0, hno, U, hUs, hUo⟩
  obtain ⟨a, b, ha, hb, hu⟩ := hc u ⟨hu0, fun j hj => by simpa [revP] using hno (-j) (fun h => hj (by rw [← h]; abel)),
    U, by rw [hUs, revP_P]; rfl, hUo⟩
  exact ⟨b, a, hb, ha, by rw [hu]; dsimp [revP]; rw [show -(i - 1) = -i + 1 by abel, show -(i + 1) = -i - 1 by abel]; ext <;> dsimp <;> ring⟩

abbrev mirP (v : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ := lin2 (-1) 0 0 1 ∘ revP v
lemma mirP_det : (-1 : ℝ) * 1 - 0 * 0 ≠ 0 := by norm_num
lemma mirP_sim (hs : IsSimplePolygon v) : IsSimplePolygon (mirP v) := lin2_sim mirP_det (revP_sim hs)
lemma mirP_conv (hc : ∀ i, IsConvexVertex v i) (i : Fin n) : IsConvexVertex (mirP v) i :=
  lin2_conv mirP_det (revP_conv (hc (-i)))

lemma mirP_pPar {p : ℝ × ℝ} (hp : p ∉ P v) : pPar (mirP v) (-p.1, p.2) = pPar v p := by
  obtain ⟨u, gu⟩ := exists_good v p
  set L := lin2 (-1) 0 0 1
  have hLp : L p = (-p.1, p.2) := by unfold L lin2; ext <;> dsimp <;> ring
  have hLpn : L p ∉ polyBoundary (mirP v) := by
    rw [← lin2_P, revP_P]; rintro ⟨q, hq, hEq⟩
    exact hp ((lin2_bij mirP_det).1 hEq ▸ hq)
  have gL : GoodDir (mirP v) (L p) (L u) := ⟨fun h => gu.1 ((lin2_bij mirP_det).1 (show L u = L (0, 0) by rw [h]; unfold L lin2; ext <;> dsimp <;> ring)),
    fun j hj hm => by
      change mirP v j ∈ openRay (L p) (L u) at hm
      rw [← lin2_R] at hm; rcases hm with ⟨q, hq, hEq⟩
      have hqv : v (-j) = q := (lin2_bij mirP_det).1 hEq.symm
      exact gu.2 (-j) (fun h => hj (by dsimp [mirP, revP]; rw [h])) (hqv ▸ hq)⟩
  rw [← hLp, pPar_eq hLpn gL, pPar_eq hp gu]; unfold rPar
  have hterm : ∀ k : Fin n, ind2 (C (sub2 (mirP v k) (L p)) (sub2 (mirP v (k + 1)) (L p)) (L u)) =
      ind2 (C (sub2 (v (-(k + 1))) p) (sub2 (v (-(k + 1) + 1)) p) u) := fun k => by
    rw [ind2_iff, show -(k + 1) + 1 = -k by abel, c_symm]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨a, b, ha, hb, by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp [mirP, revP, L, lin2] at h1 h2; ext <;> dsimp <;> linarith⟩,
      fun ⟨a, b, ha, hb, h⟩ => ⟨a, b, ha, hb, by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp [mirP, revP, L, lin2] at h1 h2 ⊢; ext <;> dsimp <;> linarith⟩⟩
  simp_rw [hterm]
  exact Equiv.sum_comp ((Equiv.addRight (1 : Fin n)).trans (Equiv.neg (Fin n)))
    (fun k => ind2 (C (sub2 (v k) p) (sub2 (v (k + 1)) p) u))

/-! ### Part 5: Trapezoid Sweep and Global Minimum Theorem -/
-- Shortening note: removed pos_lin3 and trap_of_top_seg; added ev_pos, trap_near and no_cross; rewritten statement
-- and proof of TState (hpar field now an eventual statement), trap_disj_par, ex_lt_top, ex_lt_step and top_disj_par;
-- rewritten proofs of tState_mirror, left_goes_up, tState_step_left and tState_init. The header still describes this part.

noncomputable def ex (p q : ℝ × ℝ) (y : ℝ) : ℝ := p.1 + (y - p.2) / (q.2 - p.2) * (q.1 - p.1)
noncomputable abbrev exL (v : Fin n → ℝ × ℝ) (a : Fin n) := ex (v (a + 1)) (v a)
noncomputable abbrev exR (v : Fin n → ℝ × ℝ) (b : Fin n) := ex (v (b - 1)) (v b)
abbrev trap (v : Fin n → ℝ × ℝ) (a b : Fin n) (h₁ h₂ : ℝ) (x : ℝ × ℝ) : Prop :=
  h₁ < x.2 ∧ x.2 < h₂ ∧ exL v a x.2 < x.1 ∧ x.1 < exR v b x.2

lemma ex_l (p q : ℝ × ℝ) : ex p q p.2 = p.1 := by unfold ex; simp
lemma ex_r {p q : ℝ × ℝ} (h : p.2 ≠ q.2) : ex p q q.2 = q.1 := by
  unfold ex; rw [div_self (sub_ne_zero.mpr h.symm), one_mul]; ring
lemma ex_aff (p q : ℝ × ℝ) (s y₁ y₂ : ℝ) : ex p q ((1 - s) * y₁ + s * y₂) = (1 - s) * ex p q y₁ + s * ex p q y₂ := by
  unfold ex; ring
lemma ex_mem {p q : ℝ × ℝ} {y : ℝ} (hpq : p.2 < q.2) (h1 : p.2 ≤ y) (h2 : y ≤ q.2) : (ex p q y, y) ∈ S p q := by
  have hd : 0 < q.2 - p.2 := by linarith
  exact ⟨(y - p.2) / (q.2 - p.2), div_nonneg (by linarith) (le_of_lt hd), (div_le_one hd).mpr (by linarith),
    by unfold ex; ext <;> dsimp <;> field_simp [ne_of_gt hd] <;> ring⟩
lemma mem_ex {p q x : ℝ × ℝ} (hpq : p.2 < q.2) (hx : x ∈ S p q) : p.2 ≤ x.2 ∧ x.2 ≤ q.2 ∧ x.1 = ex p q x.2 := by
  rcases hx with ⟨t, h0, h1, rfl⟩
  exact ⟨by dsimp; nlinarith, by dsimp; nlinarith, by unfold ex; dsimp; field_simp [show q.2 - p.2 ≠ 0 by linarith]; ring⟩

lemma trap_conv {a b : Fin n} {h₁ h₂ : ℝ} {p q x : ℝ × ℝ}
    (hp : trap v a b h₁ h₂ p) (hq : trap v a b h₁ h₂ q) (hx : x ∈ S p q) : trap v a b h₁ h₂ x := by
  rcases hx with ⟨t, h0, h1, rfl⟩; unfold trap exL exR; dsimp; rw [ex_aff, ex_aff]
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  · exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1],
      by nlinarith [hp.2.2.1, hq.2.2.1], by nlinarith [hp.2.2.2, hq.2.2.2]⟩

lemma ev_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t :=
  nhdsWithin_le_nhds ((hf.tendsto 0).eventually (eventually_gt_nhds h))

lemma trap_near {a b : Fin n} {h₁ h₂ : ℝ} {p u : ℝ × ℝ} (hp : trap v a b h₁ h₂ p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), trap v a b h₁ h₂ (add2 p (smul2 t u)) ∧ 0 < t := by
  have ho : IsOpen {x | trap v a b h₁ h₂ x} := by
    unfold trap exL exR ex
    exact (isOpen_lt (by fun_prop) (by fun_prop)).and ((isOpen_lt (by fun_prop) (by fun_prop)).and
      ((isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))))
  exact ((((by fun_prop : Continuous fun t : ℝ => (p.1 + t * u.1, p.2 + t * u.2)).tendsto' 0 p
    (by simp)).eventually (ho.mem_nhds hp)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

lemma four_exit {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (h3 : 0 < a₃) (h4 : 0 < a₄)
    (ho : ¬ (0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄)) :
    ∃ s, 0 < s ∧ s ≤ 1 ∧ 0 ≤ (1 - s) * a₁ + s * b₁ ∧ 0 ≤ (1 - s) * a₂ + s * b₂ ∧
      0 ≤ (1 - s) * a₃ + s * b₃ ∧ 0 ≤ (1 - s) * a₄ + s * b₄ ∧
      ((1 - s) * a₁ + s * b₁ = 0 ∨ (1 - s) * a₂ + s * b₂ = 0 ∨
       (1 - s) * a₃ + s * b₃ = 0 ∨ (1 - s) * a₄ + s * b₄ = 0) := by
  let r : ℝ → ℝ → ℝ := fun a b => if b ≤ 0 then a / (a - b) else 2
  have rp : ∀ a b, 0 < a → 0 < r a b := fun a b ha => by dsimp [r]; split_ifs with h; exact div_pos ha (by linarith); norm_num
  have rg : ∀ a b s, 0 < a → 0 ≤ s → s ≤ 1 → s ≤ r a b → 0 ≤ (1 - s) * a + s * b := fun a b s ha h0 h1 hl => by
    dsimp [r] at hl; split_ifs at hl with hb
    · linarith [(le_div_iff₀ (show 0 < a - b by linarith)).mp hl]
    · push Not at hb; nlinarith
  have rz : ∀ a b, 0 < a → r a b ≤ 1 → (1 - r a b) * a + r a b * b = 0 := fun a b ha hl => by
    dsimp [r] at hl ⊢; split_ifs at hl ⊢ with hb; field_simp [show a - b ≠ 0 by linarith]; ring; linarith
  set s := min (min (r a₁ b₁) (r a₂ b₂)) (min (r a₃ b₃) (r a₄ b₄))
  have hs0 : 0 < s := lt_min (lt_min (rp _ _ h1) (rp _ _ h2)) (lt_min (rp _ _ h3) (rp _ _ h4))
  have hle1 : s ≤ 1 := by
    have hc : b₁ ≤ 0 ∨ b₂ ≤ 0 ∨ b₃ ≤ 0 ∨ b₄ ≤ 0 := by by_contra h; push Not at h; exact ho ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hf : ∀ a b, 0 < a → b ≤ 0 → r a b ≤ 1 := fun a b ha hb => by dsimp [r]; rw [if_pos hb]; exact (div_le_one (by linarith)).mpr (by linarith)
    rcases hc with h | h | h | h
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (hf _ _ h1 h))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hf _ _ h2 h))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (hf _ _ h3 h))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hf _ _ h4 h))
  refine ⟨s, hs0, hle1,
    rg _ _ _ h1 (le_of_lt hs0) hle1 (le_trans (min_le_left _ _) (min_le_left _ _)),
    rg _ _ _ h2 (le_of_lt hs0) hle1 (le_trans (min_le_left _ _) (min_le_right _ _)),
    rg _ _ _ h3 (le_of_lt hs0) hle1 (le_trans (min_le_right _ _) (min_le_left _ _)),
    rg _ _ _ h4 (le_of_lt hs0) hle1 (le_trans (min_le_right _ _) (min_le_right _ _)), ?_⟩
  rcases min_choice (min (r a₁ b₁) (r a₂ b₂)) (min (r a₃ b₃) (r a₄ b₄)) with hL | hR
  · rcases min_choice (r a₁ b₁) (r a₂ b₂) with h' | h'
    · left; have e : s = r a₁ b₁ := hL.trans h'; rw [e]; exact rz _ _ h1 (e ▸ hle1)
    · right; left; have e : s = r a₂ b₂ := hL.trans h'; rw [e]; exact rz _ _ h2 (e ▸ hle1)
  · rcases min_choice (r a₃ b₃) (r a₄ b₄) with h' | h'
    · right; right; left; have e : s = r a₃ b₃ := hR.trans h'; rw [e]; exact rz _ _ h3 (e ▸ hle1)
    · right; right; right; have e : s = r a₄ b₄ := hR.trans h'; rw [e]; exact rz _ _ h4 (e ▸ hle1)

def BotSafe (v : Fin n → ℝ × ℝ) (a b : Fin n) (h : ℝ) : Prop :=
  (∀ x, exL v a h < x → x < exR v b h → (x, h) ∉ P v) ∧
  (∀ k, k ≠ a → k ≠ b - 1 → (∃ q ∈ S (v k) (v (k + 1)), h < q.2) →
    (exL v a h, h) ∉ S (v k) (v (k + 1)) ∧ (exR v b h, h) ∉ S (v k) (v (k + 1)))

lemma seg_trap_endpoint (hs : IsSimplePolygon v) {a b : Fin n} {h yt : ℝ}
    (haL : (v (a + 1)).2 ≤ h) (haU : yt ≤ (v a).2) (hbL : (v (b - 1)).2 ≤ h) (hbU : yt ≤ (v b).2)
    (hhy : h < yt) (bs : BotSafe v a b h) {k : Fin n} (hka : k ≠ a) (hkb : k ≠ b - 1)
    {p : ℝ × ℝ} (hps : p ∈ S (v k) (v (k + 1))) (hpt : trap v a b h yt p) :
    trap v a b h yt (v k) ∨ trap v a b h yt (v (k + 1)) := by
  by_contra hn; push Not at hn
  have hst : ∀ w ∈ S (v k) (v (k + 1)), ¬ trap v a b h yt w → yt ≤ w.2 := fun w hws hwo => by
    obtain ⟨s, hs0, hs1, g1, g2, g3, g4, hz⟩ := four_exit (a₁ := p.2 - h) (b₁ := w.2 - h)
      (a₂ := yt - p.2) (b₂ := yt - w.2) (a₃ := p.1 - exL v a p.2) (b₃ := w.1 - exL v a w.2)
      (a₄ := exR v b p.2 - p.1) (b₄ := exR v b w.2 - w.1) (by linarith [hpt.1]) (by linarith [hpt.2.1])
      (by linarith [hpt.2.2.1]) (by linarith [hpt.2.2.2]) (fun ⟨c1, c2, c3, c4⟩ => hwo ⟨by linarith, by linarith, by linarith, by linarith⟩)
    set q : ℝ × ℝ := ((1 - s) * p.1 + s * w.1, (1 - s) * p.2 + s * w.2)
    have hqs : q ∈ S (v k) (v (k + 1)) := by
      rcases hps with ⟨tp, hp0, hp1, hpe⟩; rcases hws with ⟨tw, hw0, hw1, hwe⟩
      exact ⟨(1 - s) * tp + s * tw, by nlinarith, by nlinarith, by dsimp [q]; rw [hpe, hwe]; ext <;> dsimp <;> ring⟩
    have hq3 : exL v a q.2 ≤ q.1 := by dsimp [q, exL]; rw [ex_aff]; linarith
    have hq4 : q.1 ≤ exR v b q.2 := by dsimp [q, exR]; rw [ex_aff]; linarith
    rcases hz with z1 | z2 | z3 | z4
    · have hqy : q.2 = h := by dsimp [q]; linarith
      rcases eq_or_lt_of_le (hqy ▸ hq3) with hL | hL
      · have hqeq : q = (exL v a h, h) := Prod.ext hL.symm hqy
        exact ((bs.2 k hka hkb ⟨p, hps, hpt.1⟩).1 (hqeq ▸ hqs)).elim
      · rcases eq_or_lt_of_le (hqy ▸ hq4) with hR | hR
        · have hqeq : q = (exR v b h, h) := Prod.ext hR hqy
          exact ((bs.2 k hka hkb ⟨p, hps, hpt.1⟩).2 (hqeq ▸ hqs)).elim
        · have hqeq : q = (q.1, h) := Prod.ext rfl hqy
          exact (bs.1 q.1 hL hR (hqeq ▸ Set.mem_iUnion.mpr ⟨k, hqs⟩)).elim
    · nlinarith [hpt.2.1]
    · by_cases hqy : q.2 = yt
      · dsimp [q] at hqy; nlinarith [hpt.2.1]
      · exfalso
        have hqx : q.1 = exL v a q.2 := by dsimp [q, exL]; rw [ex_aff]; linarith
        have hqe : q ∈ closedSeg (v a) (v (a + 1)) := by
          rw [s_symm, show q = (exL v a q.2, q.2) from Prod.ext hqx rfl]
          exact ex_mem (by linarith) (by dsimp [q]; linarith) (by dsimp [q]; linarith)
        obtain ⟨j, hj⟩ := seg_inter_vert hs hka hqs hqe
        have hja : j ≠ a := fun e => hqy (le_antisymm (by dsimp [q]; linarith) (by linarith [congrArg Prod.snd (e ▸ hj)]))
        have hja1 : j ≠ a + 1 := fun e => by
          have hqh : q.2 = h := le_antisymm (by linarith [congrArg Prod.snd (e ▸ hj)]) (by dsimp [q]; linarith)
          exact (bs.2 k hka hkb ⟨p, hps, hpt.1⟩).1 ((show q = (exL v a h, h) from Prod.ext (hqh ▸ hqx) hqh) ▸ hqs)
        exact v_not_mem_seg hs j a hja.symm (fun e => hja1 (by rw [e]; abel)) (hj ▸ hqe)
    · by_cases hqy : q.2 = yt
      · dsimp [q] at hqy; nlinarith [hpt.2.1]
      · exfalso
        have hqx : q.1 = exR v b q.2 := by dsimp [q, exR]; rw [ex_aff]; linarith
        have hqe : q ∈ closedSeg (v (b - 1)) (v ((b - 1) + 1)) := by
          rw [show (b - 1) + 1 = b by abel, show q = (exR v b q.2, q.2) from Prod.ext hqx rfl]
          exact ex_mem (by linarith) (by dsimp [q]; linarith) (by dsimp [q]; linarith)
        obtain ⟨j, hj⟩ := seg_inter_vert hs hkb hqs hqe
        have hjb : j ≠ b := fun e => hqy (le_antisymm (by dsimp [q]; linarith) (by linarith [congrArg Prod.snd (e ▸ hj)]))
        have hjb1 : j ≠ b - 1 := fun e => by
          have hqh : q.2 = h := le_antisymm (by linarith [congrArg Prod.snd (e ▸ hj)]) (by dsimp [q]; linarith)
          exact (bs.2 k hka hkb ⟨p, hps, hpt.1⟩).2 ((show q = (exR v b h, h) from Prod.ext (hqh ▸ hqx) hqh) ▸ hqs)
        exact v_not_mem_seg hs j (b - 1) hjb1.symm (fun e => hjb (by have := congrArg (· + 1) e; exact (by simpa using this : b = j).symm)) (hj ▸ hqe)
  have h1 := hst (v k) (l_mem _ _) hn.1; have h2 := hst (v (k + 1)) (r_mem _ _) hn.2
  rcases hps with ⟨t, ht0, ht1, hpe⟩; have := congrArg Prod.snd hpe; dsimp at this; nlinarith [hpt.2.1]

lemma no_vert_disj (hs : IsSimplePolygon v) {a b : Fin n} {h yt : ℝ}
    (haL : (v (a + 1)).2 ≤ h) (haU : yt ≤ (v a).2) (hbL : (v (b - 1)).2 ≤ h) (hbU : yt ≤ (v b).2)
    (hhy : h < yt) (bs : BotSafe v a b h) (hnov : ∀ j, ¬ trap v a b h yt (v j)) :
    ∀ x, trap v a b h yt x → x ∉ P v := fun x hx hxb => by
  rcases Set.mem_iUnion.mp hxb with ⟨k, hxk⟩
  by_cases hka : k = a
  · subst hka; rw [s_symm] at hxk; linarith [hx.2.2.1, (mem_ex (by linarith) hxk).2.2]
  · by_cases hkb : k = b - 1
    · subst hkb; rw [show (b - 1) + 1 = b by abel] at hxk; linarith [hx.2.2.2, (mem_ex (by linarith) hxk).2.2]
    · rcases seg_trap_endpoint hs haL haU hbL hbU hhy bs hka hkb hxk hx with h1 | h2
      · exact hnov k h1
      · exact hnov (k + 1) h2

lemma trap_disj_par (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i)
    (hyi : Function.Injective (fun i => (v i).2)) {a b : Fin n} {h h' : ℝ}
    (haL : (v (a + 1)).2 ≤ h) (haU : h' ≤ (v a).2) (hbL : (v (b - 1)).2 ≤ h) (hbU : h' ≤ (v b).2)
    (hhh' : h < h') (bs : BotSafe v a b h)
    (hpar : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x, trap v a b h h' (x, h + δ) ∧ (x, h + δ) ∉ P v ∧ pPar v (x, h + δ) = 1) :
    ∀ x, trap v a b h h' x → x ∉ P v ∧ pPar v x = 1 := by
  classical
  have hnov : ∀ j, ¬ trap v a b h h' (v j) := by
    by_contra hex; push Not at hex
    let Q := Finset.univ.filter (fun j => trap v a b h h' (v j))
    obtain ⟨j₀, hj₀Q, hj₀m⟩ := Q.exists_min_image (fun j => (v j).2) (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    have hj₀ : trap v a b h h' (v j₀) := (Finset.mem_filter.mp hj₀Q).2
    set yt := (v j₀).2
    have hj₀' : trap v a b h (yt + 1) (v j₀) := ⟨hj₀.1, by linarith, hj₀.2.2⟩
    have hd_sub := no_vert_disj hs haL (le_trans (le_of_lt hj₀.2.1) haU) hbL (le_trans (le_of_lt hj₀.2.1) hbU) hj₀.1 bs
      (fun j hj => by linarith [hj₀m j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨hj.1, lt_trans hj.2.1 hj₀.2.1, hj.2.2.1, hj.2.2.2⟩⟩), hj.2.1])
    have hup : ∀ r, r ≠ j₀ → S (v j₀) (v r) ⊆ P v → yt < (v r).2 := fun r hr hsub => by
      rcases lt_or_gt_of_ne (fun e => hr (hyi e)) with hlt | hgt
      · obtain ⟨t, ⟨ht, -⟩, ht0, ht1⟩ := ((trap_near (u := sub2 (v r) (v j₀)) hj₀').and (Ioo_mem_nhdsGT one_pos)).exists
        exact (hd_sub _ ⟨ht.1, by dsimp; nlinarith, ht.2.2⟩ (hsub ⟨t, ht0.le, ht1.le, by ext <;> dsimp <;> ring⟩)).elim
      · exact hgt
    have hup1 := hup (j₀ + 1) (fin_add1_ne hs.1 j₀) (fun x hx => Set.mem_iUnion.mpr ⟨j₀, hx⟩)
    have hup2 := hup (j₀ - 1) (fin_sub1_ne hs.1 j₀) (fun x hx => Set.mem_iUnion.mpr ⟨j₀ - 1, by rw [show (j₀ - 1) + 1 = j₀ by abel, s_symm]; exact hx⟩)
    obtain ⟨t, g⟩ := (exists_param v (v j₀) (0, -1) (1, 0) (by unfold X cross2D; norm_num)).exists
    set u := add2 (0, -1) (smul2 t (1, 0))
    have hnot : ¬ InAngleInterior v j₀ u := fun ⟨α, β, hα, hβ, he⟩ => by have := congrArg Prod.snd he; dsimp [u] at this; nlinarith
    obtain ⟨ε, ⟨hqt, hε⟩, hnr⟩ := ((trap_near (u := u) hj₀').and
      (pPar_near hs (hc j₀) g)).exists
    replace hqt : trap v a b h yt (add2 (v j₀) (smul2 ε u)) := ⟨hqt.1, by dsimp [u]; nlinarith, hqt.2.2⟩
    obtain ⟨δ, ⟨x₀, hx₀t, _, hx₀p⟩, -, hδ⟩ := (hpar.and (Ioo_mem_nhdsGT (sub_pos.2 hj₀.1))).exists
    have hx₀s : trap v a b h yt (x₀, h + δ) := ⟨hx₀t.1, by dsimp; linarith, hx₀t.2.2⟩
    have hpeq := pPar_seg hs (Set.disjoint_left.mpr fun z hz => hd_sub z (trap_conv hx₀s hqt hz))
    exact hnot (hnr.2.mp (hpeq.symm.trans hx₀p))
  have hdisj := no_vert_disj hs haL haU hbL hbU hhh' bs hnov
  intro x hx; refine ⟨hdisj x hx, ?_⟩
  obtain ⟨δ, x₀, hx₀t, _, hx₀p⟩ := hpar.exists
  exact (pPar_seg hs (Set.disjoint_left.mpr fun z hz => hdisj z (trap_conv hx₀t hx hz))).symm.trans hx₀p

lemma fin_ofNat_add (a b : ℕ) : Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by ext; simp [Fin.val_add]
lemma fin_ofNat_val (x : Fin n) : Fin.ofNat n x.val = x := by ext; simp

structure TState (v : Fin n → ℝ × ℝ) (m : Fin n) (kL kR : ℕ) (h : ℝ) : Prop where
  hkL : 1 ≤ kL
  hkR : 1 ≤ kR
  hsum : kL + kR ≤ n
  haL : (v (m - Fin.ofNat n kL + 1)).2 ≤ h
  haU : h < (v (m - Fin.ofNat n kL)).2
  hbL : (v (m + Fin.ofNat n kR - 1)).2 ≤ h
  hbU : h < (v (m + Fin.ofNat n kR)).2
  hminL : ∀ j < kL, (v m).2 ≤ (v (m - Fin.ofNat n j)).2
  hminR : ∀ j < kR, (v m).2 ≤ (v (m + Fin.ofNat n j)).2
  hxle : exL v (m - Fin.ofNat n kL) h ≤ exR v (m + Fin.ofNat n kR) h
  hxlt : ∀ y, h < y → y < min (v (m - Fin.ofNat n kL)).2 (v (m + Fin.ofNat n kR)).2 →
         exL v (m - Fin.ofNat n kL) y < exR v (m + Fin.ofNat n kR) y
  bs : BotSafe v (m - Fin.ofNat n kL) (m + Fin.ofNat n kR) h
  hpar : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ x, trap v (m - Fin.ofNat n kL) (m + Fin.ofNat n kR) h
        (min (v (m - Fin.ofNat n kL)).2 (v (m + Fin.ofNat n kR)).2) (x, h + δ) ∧
      (x, h + δ) ∉ P v ∧ pPar v (x, h + δ) = 1

lemma tState_mirror {m : Fin n} {kL kR : ℕ} {h : ℝ}
    (st : TState v m kL kR h) : TState (mirP v) (-m) kR kL h := by
  set a := m - Fin.ofNat n kL; set b := m + Fin.ofNat n kR
  have hma : -m - Fin.ofNat n kR = -b := by dsimp [b]; abel
  have hmb : -m + Fin.ofNat n kL = -a := by dsimp [a]; abel
  have hma1 : -m - Fin.ofNat n kR + 1 = -(b - 1) := by dsimp [b]; abel
  have hmb1 : -m + Fin.ofNat n kL - 1 = -(a + 1) := by dsimp [a]; abel
  have hexL : ∀ y, exL (mirP v) (-m - Fin.ofNat n kR) y = -exR v b y := fun y => by
    unfold exL exR; rw [hma1, hma]; unfold ex mirP revP lin2; dsimp; rw [neg_neg, neg_neg]; ring
  have hexR : ∀ y, exR (mirP v) (-m + Fin.ofNat n kL) y = -exL v a y := fun y => by
    unfold exL exR; rw [hmb1, hmb]; unfold ex mirP revP lin2; dsimp; rw [neg_neg, neg_neg]; ring
  have hy_mir : ∀ k : Fin n, (mirP v (-k)).2 = (v k).2 := fun k => by dsimp [mirP, revP, lin2]; rw [neg_neg]; ring
  have hP_mir : ∀ x : ℝ × ℝ, x ∈ P (mirP v) ↔ (-x.1, x.2) ∈ P v := fun x => by
    change x ∈ polyBoundary (mirP v) ↔ _
    rw [← lin2_P, revP_P]
    exact ⟨fun ⟨q, hq, heq⟩ => by
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp [lin2] at h1 h2
      have hqe : (-x.1, x.2) = q := Prod.ext (by linarith) (by linarith)
      rwa [hqe],
      fun hx => ⟨(-x.1, x.2), hx, by unfold lin2; ext <;> dsimp <;> ring⟩⟩
  refine ⟨st.hkR, st.hkL, by linarith [st.hsum],
    by rw [hma1, hy_mir]; exact st.hbL, by rw [hma, hy_mir]; exact st.hbU,
    by rw [hmb1, hy_mir]; exact st.haL, by rw [hmb, hy_mir]; exact st.haU,
    fun j hj => by rw [show -m - Fin.ofNat n j = -(m + Fin.ofNat n j) by abel, hy_mir, hy_mir]; exact st.hminR j hj,
    fun j hj => by rw [show -m + Fin.ofNat n j = -(m - Fin.ofNat n j) by abel, hy_mir, hy_mir]; exact st.hminL j hj,
    by rw [hexL, hexR]; linarith [st.hxle],
    fun y h1 h2 => by
      rw [hma, hmb, hy_mir, hy_mir, min_comm] at h2
      rw [hexL, hexR]; linarith [st.hxlt y h1 h2],
    ⟨fun x hx1 hx2 hm => by
      rw [hexL] at hx1; rw [hexR] at hx2; exact st.bs.1 (-x) (by linarith) (by linarith) ((hP_mir _).mp hm),
     fun k hk1 hk2 ⟨q, hqs, hqy⟩ => by
      have hseg : ∀ z : ℝ × ℝ, z ∈ closedSeg (mirP v k) (mirP v (k + 1)) ↔
          (-z.1, z.2) ∈ closedSeg (v (-(k + 1))) (v (-(k + 1) + 1)) := fun z => by
        rw [show -(k + 1) + 1 = -k by abel, s_symm]; unfold mirP revP lin2 closedSeg
        exact ⟨fun ⟨t, h0, h1, hz⟩ => ⟨t, h0, h1, Prod.ext (by dsimp at hz ⊢; linarith [congrArg Prod.fst hz]) (by dsimp at hz ⊢; linarith [congrArg Prod.snd hz])⟩,
          fun ⟨t, h0, h1, hz⟩ => ⟨t, h0, h1, Prod.ext (by dsimp at hz ⊢; linarith [congrArg Prod.fst hz]) (by dsimp at hz ⊢; linarith [congrArg Prod.snd hz])⟩⟩
      have hne1 : -(k + 1) ≠ a := fun e => hk2 (by
        rw [hmb]; calc k = -( -(k + 1)) - 1 := by abel
          _ = -a - 1 := by rw [e])
      have hne2 : -(k + 1) ≠ b - 1 := fun e => hk1 (by
        rw [hma]; calc k = -( -(k + 1)) - 1 := by abel
          _ = -(b - 1) - 1 := by rw [e]
          _ = -b := by abel)
      have hbot := st.bs.2 (-(k + 1)) hne1 hne2 ⟨(-q.1, q.2), (hseg q).mp hqs, hqy⟩
      rw [hexL, hexR]
      refine ⟨fun hm => hbot.2 ?_, fun hm => hbot.1 ?_⟩
      · have := (hseg (-exR v b h, h)).mp hm; rwa [neg_neg] at this
      · have := (hseg (-exL v a h, h)).mp hm; rwa [neg_neg] at this⟩,
    ?_⟩
  filter_upwards [st.hpar] with δ ⟨x, hxt, hxn, hxp⟩
  refine ⟨-x, ⟨hxt.1, ?_, ?_, ?_⟩, fun hm => by have := (hP_mir (-x, h + δ)).mp hm; simp at this; exact hxn this, ?_⟩
  · rw [hma, hmb, hy_mir, hy_mir, min_comm]; exact hxt.2.1
  · rw [hexL]; dsimp; linarith [hxt.2.2.2]
  · rw [hexR]; dsimp; linarith [hxt.2.2.1]
  · rw [mirP_pPar hxn]; exact hxp

lemma ex_affine_root {pL qL pR qR : ℝ × ℝ} {y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (h1 : ex pL qL y₁ < ex pR qR y₁) (h2 : ex pR qR y₂ ≤ ex pL qL y₂) :
    ∃ z, y₁ < z ∧ z ≤ y₂ ∧ ex pL qL z = ex pR qR z := by
  set f : ℝ → ℝ := fun y => ex pR qR y - ex pL qL y
  have hf1 : 0 < f y₁ := by dsimp [f]; linarith
  have hf2 : f y₂ ≤ 0 := by dsimp [f]; linarith
  set s := f y₁ / (f y₁ - f y₂)
  have hs0 : 0 < s := div_pos hf1 (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨(1 - s) * y₁ + s * y₂, by nlinarith, by nlinarith, ?_⟩
  have hfz : f ((1 - s) * y₁ + s * y₂) = 0 := by
    rw [show f ((1 - s) * y₁ + s * y₂) = (1 - s) * f y₁ + s * f y₂ by dsimp [f]; rw [ex_aff, ex_aff]; ring]
    dsimp [s]; field_simp [show f y₁ - f y₂ ≠ 0 by linarith]; ring
  dsimp [f] at hfz; linarith

lemma no_cross (hs : IsSimplePolygon v) {a b : Fin n} {h z : ℝ} (haL : (v (a + 1)).2 ≤ h) (hbL : (v (b - 1)).2 ≤ h)
    (hz : h < z) (hza : z ≤ (v a).2) (hzb : z ≤ (v b).2) (hab : a ≠ b ∨ z < (v a).2) : exL v a z ≠ exR v b z := fun heq => by
  have hpL : (exL v a z, z) ∈ closedSeg (v a) (v (a + 1)) := by rw [s_symm]; exact ex_mem (by linarith) (by linarith) hza
  have hpR : (exL v a z, z) ∈ closedSeg (v (b - 1)) (v (b - 1 + 1)) := by
    rw [show b - 1 + 1 = b by abel, heq]; exact ex_mem (by linarith) (by linarith) hzb
  obtain ⟨j, hj⟩ := seg_inter_vert hs (fun e => by rw [e, show b - 1 + 1 = b by abel] at haL; linarith) hpL hpR
  have hy := congrArg Prod.snd hj; dsimp at hy
  have hja : j = a := by
    by_contra hne; refine v_not_mem_seg hs j a (Ne.symm hne) (fun e => ?_) (hj ▸ hpL)
    rw [show j = a + 1 by rw [e]; abel] at hy; linarith
  have hjb : j = b := by
    by_contra hne; refine v_not_mem_seg hs j (b - 1) (fun e => ?_) (fun e => hne (sub_left_inj.mp e).symm) (hj ▸ hpR)
    rw [← e] at hy; linarith
  exact hab.elim (fun h => h (hja.symm.trans hjb)) (fun h => by rw [hja] at hy; linarith)

lemma ex_lt_top (hs : IsSimplePolygon v) {a b : Fin n} {h : ℝ} (hab : a ≠ b) (haL : (v (a + 1)).2 ≤ h) (haU : h < (v a).2)
    (hbL : (v (b - 1)).2 ≤ h) (hbU : h < (v b).2)
    (hxlt : ∀ y, h < y → y < min (v a).2 (v b).2 → exL v a y < exR v b y) :
    exL v a (min (v a).2 (v b).2) < exR v b (min (v a).2 (v b).2) := by
  have := lt_min haU hbU
  refine lt_of_le_of_ne ?_ (no_cross hs haL hbL this (min_le_left _ _) (min_le_right _ _) (.inl hab))
  by_contra hgt; push Not at hgt
  obtain ⟨z, hz1, hz2, hzeq⟩ := ex_affine_root (show (h + min (v a).2 (v b).2) / 2 < _ by linarith)
    (hxlt _ (by linarith) (by linarith)) hgt.le
  exact no_cross hs haL hbL (by linarith) (hz2.trans (min_le_left _ _)) (hz2.trans (min_le_right _ _)) (.inl hab) hzeq

lemma ex_lt_step (hs : IsSimplePolygon v) {a b : Fin n} {h' : ℝ} (haL : (v (a + 1)).2 ≤ h') (hbL : (v (b - 1)).2 ≤ h')
    (hx : exL v a h' < exR v b h') : ∀ y, h' < y → y < min (v a).2 (v b).2 → exL v a y < exR v b y := by
  intro y hy1 hy2; by_contra hle; push Not at hle
  obtain ⟨z, hz1, hz2, hzeq⟩ := ex_affine_root hy1 hx hle
  have := min_le_left (v a).2 (v b).2; have := min_le_right (v a).2 (v b).2
  exact no_cross hs haL hbL hz1 (by linarith) (by linarith) (.inr (by linarith)) hzeq

lemma top_disj_par (hs : IsSimplePolygon v) (hyi : Function.Injective (fun i => (v i).2))
    {a b a' : Fin n} {h : ℝ} (haL : (v (a + 1)).2 ≤ h) (haU : h < (v a).2)
    (_hbL : (v (b - 1)).2 ≤ h) (hLT : (v a).2 < (v b).2)
    (htrap : ∀ x, trap v a b h (v a).2 x → x ∉ P v ∧ pPar v x = 1)
    (htop : exL v a (v a).2 < exR v b (v a).2)
    (ha'1 : a' + 1 = a) (ha'U : (v a).2 < (v a').2) :
    (∀ x, (v a).1 < x → x < exR v b (v a).2 → (x, (v a).2) ∉ P v) ∧
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ x, trap v a' b (v a).2 (min (v a').2 (v b).2) (x, (v a).2 + δ) ∧
        (x, (v a).2 + δ) ∉ P v ∧ pPar v (x, (v a).2 + δ) = 1) := by
  have hex_va : exL v a (v a).2 = (v a).1 := ex_r (by linarith)
  have htd : ∀ x, (v a).1 < x → x < exR v b (v a).2 → (x, (v a).2) ∉ P v := fun x hx1 hx2 hxb => by
    rcases Set.mem_iUnion.mp hxb with ⟨k, t, ht0, ht1, hteq⟩
    have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun e => by
      have h1 := congrArg Prod.fst hteq; have h2 := congrArg Prod.snd hteq; rw [← e] at h1 h2; dsimp at h1 h2
      have := hyi (show (v k).2 = (v a).2 by linarith); rw [this] at h1; linarith)
    have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun e => by
      have h1 := congrArg Prod.fst hteq; have h2 := congrArg Prod.snd hteq; rw [e] at h1 h2; dsimp at h1 h2
      have := hyi (show (v (k + 1)).2 = (v a).2 by linarith); rw [this] at h1; linarith)
    have hneq : (v k).2 ≠ (v (k + 1)).2 := fun e => fin_add1_ne hs.1 k (hyi e).symm
    obtain ⟨w, hws, hwy⟩ : ∃ w ∈ S (v k) (v (k + 1)), w.2 < (v a).2 := by
      have h2 := congrArg Prod.snd hteq; dsimp at h2
      rcases lt_or_gt_of_ne hneq with hl | hg
      · exact ⟨v k, l_mem _ _, by nlinarith⟩
      · exact ⟨v (k + 1), r_mem _ _, by nlinarith⟩
    obtain ⟨s, ⟨hqt, -⟩, hs0, hs1⟩ := ((trap_near (p := (x, (v a).2)) (u := sub2 w (x, (v a).2)) (h₂ := (v a).2 + 1)
      ⟨haU, by dsimp; linarith, hex_va.symm ▸ hx1, hx2⟩).and (Ioo_mem_nhdsGT one_pos)).exists
    rcases hws with ⟨tw, htw0, htw1, hweq⟩
    refine (htrap _ ⟨hqt.1, by dsimp at hwy ⊢; nlinarith, hqt.2.2⟩).1 (Set.mem_iUnion.mpr ⟨k, (1 - s) * t + s * tw, by nlinarith, by nlinarith, ?_⟩)
    ext <;> dsimp
    · linear_combination (1 - s) * congrArg Prod.fst hteq + s * congrArg Prod.fst hweq
    · linear_combination (1 - s) * congrArg Prod.snd hteq + s * congrArg Prod.snd hweq
  refine ⟨htd, ?_⟩
  set xM := ((v a).1 + exR v b (v a).2) / 2
  have h1 : (v a).1 < xM := by dsimp [xM]; linarith [hex_va]
  have h2 : xM < exR v b (v a).2 := by dsimp [xM]; linarith [hex_va]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_P v).isOpen_compl _ (htd xM h1 h2)
  have hm : exL v a' (v a).2 = (v a).1 := by unfold exL; rw [ha'1, ex_l]
  have hc : ∀ u : ℝ × ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), add2 (xM, (v a).2) (smul2 δ u) ∈ Metric.ball (xM, (v a).2) r := fun u =>
    nhdsWithin_le_nhds (((by fun_prop : Continuous fun δ : ℝ => (xM + δ * u.1, (v a).2 + δ * u.2)).tendsto' 0 _
      (by simp)).eventually (Metric.ball_mem_nhds _ hr))
  filter_upwards [trap_near (u := (0, -1)) (⟨haU, by dsimp; linarith, by dsimp only; rw [hex_va]; exact h1, h2⟩ :
      trap v a b h ((v a).2 + 1) (xM, (v a).2)),
    trap_near (u := (0, 1)) (⟨by dsimp; linarith, lt_min ha'U hLT, by dsimp only; rw [hm]; exact h1, h2⟩ :
      trap v a' b ((v a).2 - 1) (min (v a').2 (v b).2) (xM, (v a).2)), hc (0, -1), hc (0, 1)] with δ hl hu h3 h4
  rw [show add2 (xM, (v a).2) (smul2 δ (0, 1)) = (xM, (v a).2 + δ) by ext <;> simp] at hu h4
  have := hl.2
  have hsd : Disjoint (S _ _) (P v) :=
    Set.subset_compl_iff_disjoint_right.mp (((seg_eq _ _).trans_subset ((convex_ball _ r).segment_subset h3 h4)).trans hball)
  exact ⟨xM, ⟨by dsimp; linarith, hu.1.2⟩, Set.disjoint_left.mp hsd (r_mem _ _),
    (pPar_seg hs hsd).symm.trans (htrap _ ⟨hl.1.1, by dsimp; linarith, hl.1.2.2⟩).2⟩

lemma left_goes_up (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i)
    (hyi : Function.Injective (fun i => (v i).2)) {a b : Fin n} {h : ℝ}
    (haL : (v (a + 1)).2 ≤ h) (haU : h < (v a).2)
    (htop : exL v a (v a).2 < exR v b (v a).2)
    (htrap : ∀ x, trap v a b h (v a).2 x → x ∉ P v ∧ pPar v x = 1) : (v a).2 < (v (a - 1)).2 := by
  have hex_va : exL v a (v a).2 = (v a).1 := ex_r (by linarith)
  rcases lt_or_gt_of_ne (fun e => fin_sub1_ne hs.1 a (hyi e)) with hlt | hgt
  · exfalso
    set wP := sub2 (v (a + 1)) (v a); set wM := sub2 (v (a - 1)) (v a)
    have hwP2 : wP.2 < 0 := by dsimp [wP]; linarith
    have henter : ∀ u : ℝ × ℝ, u.2 < 0 → 0 < X wP u →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), trap v a b h (v a).2 (add2 (v a) (smul2 ε u)) := fun u hu2 hcu => by
      have hden : 0 < (v a).2 - (v (a + 1)).2 := by linarith
      filter_upwards [self_mem_nhdsWithin, ev_pos (f := fun ε => (v a).2 + ε * u.2 - h) (by fun_prop) (by simp; linarith),
        ev_pos (f := fun ε => exR v b ((v a).2 + ε * u.2) - ((v a).1 + ε * u.1)) (by unfold exR ex; fun_prop)
        (by simp; linarith [hex_va])] with ε (hε : 0 < ε) h1 h2
      refine ⟨by dsimp; linarith, by dsimp; nlinarith, ?_, by dsimp; linarith⟩
      unfold exL; dsimp; rw [show ex (v (a + 1)) (v a) ((v a).2 + ε * u.2) = (v a).1 + ε * u.2 * ((v a).1 - (v (a + 1)).1) / ((v a).2 - (v (a + 1)).2) by
          unfold ex; field_simp [ne_of_gt hden]; ring]
      unfold X cross2D wP at hcu; linarith [(div_lt_iff₀ hden).mpr (by nlinarith : ε * u.2 * ((v a).1 - (v (a + 1)).1) < ε * u.1 * ((v a).2 - (v (a + 1)).2))]
    rcases lt_or_gt_of_ne (hs.2.2.1 a) with hn | hp
    · obtain ⟨t, ⟨g, hcu⟩, ht0 : 0 < t⟩ := (((exists_param v (v a) (1, 0) (0, -1) (by unfold X cross2D; norm_num)).and
        (ev_pos (f := fun t => X wP (add2 (1, 0) (smul2 t (0, -1)))) (by unfold X cross2D; fun_prop)
        (by simp [X, cross2D]; linarith))).and self_mem_nhdsWithin).exists
      set u := add2 (1, 0) (smul2 t (0, -1))
      obtain ⟨ε, hin, -, hnr⟩ := ((henter u (by dsimp [u]; linarith) hcu).and (pPar_near hs (hc a) g)).exists
      rcases hnr.mp (htrap _ hin).2 with ⟨α, β, hα, _, hue⟩
      have : X wP u = α * X wP wM := by rw [hue]; unfold X cross2D wP wM; ring
      nlinarith
    · obtain ⟨ε, hin, hε, hε1⟩ := ((henter wM (by dsimp [wM]; linarith) hp).and (Ioo_mem_nhdsGT one_pos)).exists
      refine (htrap _ hin).1 (Set.mem_iUnion.mpr ⟨a - 1, ?_⟩)
      rw [show (a - 1) + 1 = a by abel, s_symm]
      exact ⟨ε, hε.le, hε1.le, by ext <;> dsimp [wM] <;> ring⟩
  · exact hgt

lemma tState_step_left (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i)
    (hyi : Function.Injective (fun i => (v i).2)) {m : Fin n} {kL kR : ℕ} {h : ℝ}
    (st : TState v m kL kR h) (hlt : kL + kR < n)
    (hLT : (v (m - Fin.ofNat n kL)).2 < (v (m + Fin.ofNat n kR)).2) :
    TState v m (kL + 1) kR (v (m - Fin.ofNat n kL)).2 := by
  set a := m - Fin.ofNat n kL; set b := m + Fin.ofNat n kR
  have hab : a ≠ b := fun e => by rw [e] at hLT; exact lt_irrefl _ hLT
  have htrap : ∀ x, trap v a b h (v a).2 x → x ∉ P v ∧ pPar v x = 1 := by
    have := trap_disj_par hs hc hyi st.haL (min_le_left _ _) st.hbL (min_le_right _ _) (lt_min st.haU st.hbU) st.bs st.hpar
    rwa [min_eq_left (le_of_lt hLT)] at this
  have htop : exL v a (v a).2 < exR v b (v a).2 := by
    have := ex_lt_top hs hab st.haL st.haU st.hbL st.hbU st.hxlt
    rwa [min_eq_left (le_of_lt hLT)] at this
  have hup := left_goes_up hs hc hyi st.haL st.haU htop htrap
  set a' := m - Fin.ofNat n (kL + 1)
  have ha'e : a' = a - 1 := by
    change m - Fin.ofNat n (kL + 1) = m - Fin.ofNat n kL - 1
    rw [fin_ofNat_add]; change m - (Fin.ofNat n kL + 1) = _; abel
  have ha'1 : a' + 1 = a := by rw [ha'e]; abel
  have htdp := top_disj_par hs hyi st.haL st.haU st.hbL hLT htrap htop ha'1 (ha'e ▸ hup)
  have ha'U' : (v a).2 < (v a').2 := by rw [ha'e]; exact hup
  have ha'L' : (v (a' + 1)).2 ≤ (v a).2 := by rw [ha'1]
  have hex_va : exL v a (v a).2 = (v a).1 := ex_r (by linarith [st.haL, st.haU])
  have hmatch : exL v a' (v a).2 = (v a).1 := by unfold exL; rw [ha'1, ex_l]
  have htop' : exL v a' (v a).2 < exR v b (v a).2 := by rw [hmatch, ← hex_va]; exact htop
  have bs' : BotSafe v a' b (v a).2 := ⟨fun x h1 h2 => htdp.1 x (hmatch ▸ h1) h2,
    fun k hka' hkb ⟨q, hqs, hqy⟩ => ⟨by
      rw [hmatch, Prod.eta]; intro hm
      by_cases hka : k = a
      · subst hka; rcases hqs with ⟨t, h0, h1, hqe⟩; have := congrArg Prod.snd hqe; dsimp at this; nlinarith [st.haL, st.haU]
      · exact v_not_mem_seg hs a k hka (ha'e ▸ hka') hm,
      fun hm => by
        have hR : (exR v b (v a).2, (v a).2) ∈ S (v (b - 1)) (v ((b - 1) + 1)) := by
          rw [show (b - 1) + 1 = b by abel]; exact ex_mem (by linarith [st.hbL, st.hbU]) (by linarith [st.hbL, st.haU]) (le_of_lt hLT)
        obtain ⟨j, hj⟩ := seg_inter_vert hs hkb hm hR
        have h1 : (v a).1 = exR v b (v a).2 := (congrArg Prod.fst (hyi (congrArg Prod.snd hj).symm ▸ hj)).symm
        linarith [hex_va]⟩⟩
  refine ⟨by omega, st.hkR, by omega, ha'L', ha'U', le_of_lt (lt_of_le_of_lt st.hbL st.haU), hLT, ?_, st.hminR,
    le_of_lt htop', ex_lt_step hs ha'L' (le_of_lt (lt_of_le_of_lt st.hbL st.haU)) htop', bs', htdp.2⟩
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjl | hje
  · exact st.hminL j hjl
  · rw [hje]
    have hp := st.hminL (kL - 1) (by have := st.hkL; omega)
    have he : m - Fin.ofNat n (kL - 1) = a + 1 := by
      have hk : kL = (kL - 1) + 1 := by have := st.hkL; omega
      change m - Fin.ofNat n (kL - 1) = m - Fin.ofNat n kL + 1
      conv_rhs => rw [hk, fin_ofNat_add]
      change _ = m - (Fin.ofNat n (kL - 1) + 1) + 1; abel
    rw [he] at hp; linarith [st.haL, st.haU]

lemma tState_advance (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i)
    (hyi : Function.Injective (fun i => (v i).2)) {m : Fin n} {kL kR : ℕ} {h : ℝ}
    (st : TState v m kL kR h) (hlt : kL + kR < n) :
    ∃ kL' kR' h', kL' + kR' = kL + kR + 1 ∧ TState v m kL' kR' h' := by
  have hab : m - Fin.ofNat n kL ≠ m + Fin.ofNat n kR := fun e => by
    have hd : Fin.ofNat n (kL + kR) = 0 := by
      rw [fin_ofNat_add]; calc Fin.ofNat n kL + Fin.ofNat n kR = (m + Fin.ofNat n kR) - (m - Fin.ofNat n kL) := by abel
        _ = 0 := by rw [e]; abel
    have hv := congrArg Fin.val hd; simp [Nat.mod_eq_of_lt hlt] at hv; have := st.hkL; omega
  rcases lt_or_gt_of_ne (fun e => hab (hyi e)) with hLT | hGT
  · exact ⟨kL + 1, kR, _, by omega, tState_step_left hs hc hyi st hlt hLT⟩
  · have hm_st := tState_mirror st
    have hm_y : (mirP v (-m - Fin.ofNat n kR)).2 < (mirP v (-m + Fin.ofNat n kL)).2 := by
      have h1 : -m - Fin.ofNat n kR = -(m + Fin.ofNat n kR) := by abel
      have h2 : -m + Fin.ofNat n kL = -(m - Fin.ofNat n kL) := by abel
      rw [h1, h2]; unfold mirP revP lin2; dsimp; rw [neg_neg, neg_neg]; simp only [zero_mul, zero_add, one_mul]; exact hGT
    have hstep := tState_step_left (mirP_sim hs) (mirP_conv hc) (fun i j e => neg_injective (hyi (by dsimp [mirP, revP, lin2] at e; linarith))) hm_st (by omega) hm_y
    have hback := tState_mirror hstep
    have hinv : mirP (mirP v) = v := by ext i <;> dsimp [mirP, revP, lin2] <;> rw [neg_neg] <;> ring
    rw [hinv, neg_neg] at hback
    exact ⟨kL, kR + 1, _, by omega, hback⟩

lemma tState_init (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i) {m : Fin n}
    (hmL : (v m).2 < (v (m - 1)).2) (hmR : (v m).2 < (v (m + 1)).2)
    (hcr : 0 < X (sub2 (v (m + 1)) (v m)) (sub2 (v (m - 1)) (v m))) : TState v m 1 1 (v m).2 := by
  have h1 : Fin.ofNat n 1 = 1 := rfl
  have hm1L : m - Fin.ofNat n 1 + 1 = m := by rw [h1]; abel
  have hm1R : m + Fin.ofNat n 1 - 1 = m := by rw [h1]; abel
  have hdL : 0 < (v (m - 1)).2 - (v m).2 := by linarith
  have hdR : 0 < (v (m + 1)).2 - (v m).2 := by linarith
  set sL := ((v (m - 1)).1 - (v m).1) / ((v (m - 1)).2 - (v m).2)
  set sR := ((v (m + 1)).1 - (v m).1) / ((v (m + 1)).2 - (v m).2)
  have hsl : sL < sR := by rw [div_lt_div_iff₀ hdL hdR]; unfold X cross2D at hcr; linarith
  set sM := (sL + sR) / 2
  obtain ⟨t, g, ht0, htg⟩ := ((exists_param v (v m) (sM, 1) (1, 0) (by unfold X cross2D; norm_num)).and
    (Ioo_mem_nhdsGT (show 0 < (sR - sL) / 2 by linarith))).exists
  set u := add2 (sM, 1) (smul2 t (1, 0))
  have hin : InAngleInterior v m u := by
    have hL' : (v (m - 1)).1 - (v m).1 = sL * ((v (m - 1)).2 - (v m).2) := (div_mul_cancel₀ _ (ne_of_gt hdL)).symm
    have hR' : (v (m + 1)).1 - (v m).1 = sR * ((v (m + 1)).2 - (v m).2) := (div_mul_cancel₀ _ (ne_of_gt hdR)).symm
    have hs1 : sL < sM + t := by dsimp [sM]; linarith
    have hs2 : sM + t < sR := by dsimp [sM] at *; linarith
    have hc1 : C (sub2 (v (m + 1)) (v m)) (sub2 (v (m - 1)) (v m)) u :=
      (c_pos hcr).mpr ⟨by unfold X cross2D; dsimp [u]; nlinarith, by unfold X cross2D; dsimp [u]; nlinarith⟩
    rcases c_symm.mp hc1 with ⟨a, b, ha, hb, he⟩
    exact ⟨a, b, ha, hb, he⟩
  have hnr := pPar_near hs (hc m) g
  refine ⟨le_rfl, le_rfl, by linarith [hs.1], by rw [hm1L], by rw [h1]; exact hmL, by rw [hm1R], by rw [h1]; exact hmR,
    ?_, ?_,
    by unfold exL exR; rw [hm1L, hm1R, ex_l, ex_l],
    fun y hy _ => by
      unfold exL exR; rw [hm1L, hm1R, h1]; unfold ex
      have e1 : (y - (v m).2) / ((v (m - 1)).2 - (v m).2) * ((v (m - 1)).1 - (v m).1) = (y - (v m).2) * sL := by dsimp [sL]; ring
      have e2 : (y - (v m).2) / ((v (m + 1)).2 - (v m).2) * ((v (m + 1)).1 - (v m).1) = (y - (v m).2) * sR := by dsimp [sR]; ring
      rw [e1, e2]; nlinarith,
    ⟨fun x hx1 hx2 => by unfold exL at hx1; unfold exR at hx2; rw [hm1L, ex_l] at hx1; rw [hm1R, ex_l] at hx2; linarith,
     fun k hk1 hk2 _ => by
      unfold exL exR; rw [hm1L, hm1R, ex_l, ex_l, Prod.eta]; rw [h1] at hk1 hk2
      have hnot := v_not_mem_seg hs m k (by intro e; exact hk2 (by rw [e]; abel)) hk1
      exact ⟨hnot, hnot⟩⟩,
    by
      filter_upwards [hnr, Ioo_mem_nhdsGT (show 0 < min (v (m - 1)).2 (v (m + 1)).2 - (v m).2 by linarith [lt_min hmL hmR])] with δ hsp hδ
      have := hδ.1; have := hδ.2
      have hpt : add2 (v m) (smul2 δ u) = ((v m).1 + δ * (sM + t), (v m).2 + δ) := by ext <;> dsimp [u] <;> ring
      rw [hpt] at hsp
      refine ⟨(v m).1 + δ * (sM + t), ?_, hsp.1, hsp.2.mpr hin⟩
      unfold trap exL exR; rw [hm1L, hm1R, h1]; dsimp
      rw [show ex (v m) (v (m - 1)) ((v m).2 + δ) = (v m).1 + δ * sL by unfold ex sL; ring,
        show ex (v m) (v (m + 1)) ((v m).2 + δ) = (v m).1 + δ * sR by unfold ex sR; ring]
      exact ⟨by linarith, by linarith, by dsimp [sM]; nlinarith, by dsimp [sM] at *; nlinarith⟩⟩
  · intro j hj; obtain rfl : j = 0 := by omega
    change (v m).2 ≤ (v (m - 0)).2; simp
  · intro j hj; obtain rfl : j = 0 := by omega
    change (v m).2 ≤ (v (m + 0)).2; simp

lemma local_min_global_ord (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i)
    (hyi : Function.Injective (fun i => (v i).2)) {m : Fin n}
    (hmL : (v m).2 < (v (m - 1)).2) (hmR : (v m).2 < (v (m + 1)).2)
    (hcr : 0 < X (sub2 (v (m + 1)) (v m)) (sub2 (v (m - 1)) (v m))) : ∀ j, (v m).2 ≤ (v j).2 := by
  have hn3 := hs.1
  have hr : ∀ d, 2 ≤ d → d ≤ n → ∃ kL kR h, kL + kR = d ∧ TState v m kL kR h := by
    intro d hd hdn; induction d with
    | zero => omega
    | succ d ih =>
      by_cases h2 : d = 1
      · subst h2; exact ⟨1, 1, (v m).2, rfl, tState_init hs hc hmL hmR hcr⟩
      · obtain ⟨kL, kR, h, hsum, st⟩ := ih (by omega) (by omega)
        obtain ⟨kL', kR', h', hs', st'⟩ := tState_advance hs hc hyi st (by omega)
        exact ⟨kL', kR', h', by omega, st'⟩
  obtain ⟨kL, kR, h, hsum, st⟩ := hr n (by omega) le_rfl
  intro j; set d : Fin n := j - m
  have hj : j = m + d := by dsimp [d]; abel
  by_cases hlt : d.val < kR
  · rw [hj, ← fin_ofNat_val d]; exact st.hminR d.val hlt
  · by_cases heq : d.val = kR
    · rw [hj, ← fin_ofNat_val d, heq]
      have hp := st.hminR (kR - 1) (by have := st.hkR; omega)
      have he : m + Fin.ofNat n (kR - 1) = m + Fin.ofNat n kR - 1 := by
        have hk : kR = (kR - 1) + 1 := by have := st.hkR; omega
        conv_rhs => rw [hk, fin_ofNat_add]
        change _ = m + (Fin.ofNat n (kR - 1) + 1) - 1; abel
      rw [he] at hp; linarith [st.hbL, st.hbU]
    · set r := n - d.val
      have hsub : m - Fin.ofNat n r = j := by
        rw [hj]; have hsn : Fin.ofNat n (r + d.val) = 0 := by rw [show r + d.val = n by have := d.isLt; omega]; ext; simp
        rw [fin_ofNat_add, fin_ofNat_val] at hsn
        have hng : -(Fin.ofNat n r) = d := eq_of_sub_eq_zero (by calc -(Fin.ofNat n r) - d = -(Fin.ofNat n r + d) := by abel
          _ = 0 := by rw [hsn]; simp)
        rw [sub_eq_add_neg, hng]
      rw [← hsub]; exact st.hminL r (by have := d.isLt; omega)

lemma local_min_global (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i)
    (hyi : Function.Injective (fun i => (v i).2)) {m : Fin n}
    (hmL : (v m).2 < (v (m - 1)).2) (hmR : (v m).2 < (v (m + 1)).2) : ∀ j, (v m).2 ≤ (v j).2 := by
  rcases lt_or_gt_of_ne (hs.2.2.1 m) with hn | hp
  · have h1 : -(-m - 1) = m + 1 := by abel
    have h2 : -(-m + 1) = m - 1 := by abel
    have hm := local_min_global_ord (revP_sim hs) (fun i => revP_conv (hc (-i))) (fun i j e => neg_injective (hyi e))
      (m := -m) (by dsimp [revP]; rw [neg_neg, h1]; exact hmR) (by dsimp [revP]; rw [neg_neg, h2]; exact hmL)
      (by dsimp [revP, X, cross2D] at hn ⊢; rw [neg_neg, h1, h2]; linarith)
    intro j; simpa [revP] using hm (-j)
  · exact local_min_global_ord hs hc hyi hmL hmR hp

lemma edge_nonneg (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i) {i : Fin n}
    (hp : 0 < X (sub2 (v (i + 1)) (v i)) (sub2 (v (i - 1)) (v i))) :
    ∀ j, 0 ≤ X (sub2 (v (i + 1)) (v i)) (sub2 (v j) (v i)) := by
  set d := sub2 (v (i + 1)) (v i)
  have hdp : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases (by by_contra h; push Not at h; exact fin_add1_ne hs.1 i (hs.2.1 (Prod.ext (by dsimp [d] at h; linarith) (by dsimp [d] at h; linarith))) : d.1 ≠ 0 ∨ d.2 ≠ 0) with h | h <;> positivity
  intro j; by_contra hlt; push Not at hlt
  let c : Fin n → ℝ := fun k => X d (sub2 (v k) (v i))
  let s : Fin n → ℝ := fun k => dot2 d (sub2 (v k) (v i))
  set M := |s (i - 1)| + |s j| + 1; have hM : 0 < M := by positivity
  let bad := (Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => -(c p.1 - c p.2) / (s p.1 - s p.2))
  obtain ⟨ε, hε, hεb⟩ := ((Set.Ioo_infinite (div_pos (lt_min hp (by linarith : 0 < -c j)) (by linarith : 0 < 2 * M))).sdiff bad.finite_toSet).nonempty
  set A := lin2 (d.1 + ε * d.2) (d.2 - ε * d.1) (-d.2 + ε * d.1) (d.1 + ε * d.2)
  have hdet : (d.1 + ε * d.2) * (d.1 + ε * d.2) - (d.2 - ε * d.1) * (-d.2 + ε * d.1) ≠ 0 := by
    rw [show (d.1 + ε * d.2) * (d.1 + ε * d.2) - (d.2 - ε * d.1) * (-d.2 + ε * d.1) = (1 + ε ^ 2) * (d.1 ^ 2 + d.2 ^ 2) by ring]; positivity
  have hAy : ∀ k, (A (v k)).2 - (A (v i)).2 = c k + ε * s k := fun k => by dsimp [A, lin2, c, s, X, cross2D]; ring
  have hyi : Function.Injective (fun k => (A (v k)).2) := fun k₁ k₂ heq => by
    by_contra hne
    have hdiff : (c k₁ - c k₂) + ε * (s k₁ - s k₂) = 0 := by linarith [hAy k₁, hAy k₂]
    by_cases hs0 : s k₁ - s k₂ = 0
    · have hc0 : c k₁ - c k₂ = 0 := by rw [hs0, mul_zero, add_zero] at hdiff; exact hdiff
      dsimp [c, s, X, cross2D] at hc0 hs0
      exact hne (hs.2.1 (Prod.ext
        (by linarith [(mul_eq_zero.mp (show ((v k₁).1 - (v k₂).1) * (d.1 ^ 2 + d.2 ^ 2) = 0 by linear_combination d.1 * hs0 - d.2 * hc0)).resolve_right (ne_of_gt hdp)])
        (by linarith [(mul_eq_zero.mp (show ((v k₁).2 - (v k₂).2) * (d.1 ^ 2 + d.2 ^ 2) = 0 by linear_combination d.2 * hs0 + d.1 * hc0)).resolve_right (ne_of_gt hdp)])))
    · exact hεb (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(k₁, k₂), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by field_simp [hs0]; linarith⟩))
  have hεM := (lt_div_iff₀ (by linarith : 0 < 2 * M)).mp hε.2
  have hmL : (A (v i)).2 < (A (v (i - 1))).2 := by
    have := hAy (i - 1); have : min (c (i - 1)) (-c j) ≤ c (i - 1) := min_le_left _ _
    have : -s (i - 1) < M := by dsimp [M]; linarith [neg_le_abs (s (i - 1)), abs_nonneg (s j)]
    nlinarith [hε.1]
  have hmR : (A (v i)).2 < (A (v (i + 1))).2 := by
    have := hAy (i + 1); have : c (i + 1) = 0 := by dsimp [c, X, cross2D, d]; ring
    have : s (i + 1) = d.1 ^ 2 + d.2 ^ 2 := by dsimp [s, d]; ring
    nlinarith [hε.1]
  have hgl := local_min_global (lin2_sim hdet hs) (fun k => lin2_conv hdet (hc k)) hyi hmL hmR j
  have : min (c (i - 1)) (-c j) ≤ -c j := min_le_right _ _
  have : s j < M := by dsimp [M]; linarith [le_abs_self (s j), abs_nonneg (s (i - 1))]
  dsimp at hgl; linarith [hAy j, show c j + ε * s j < 0 by nlinarith [hε.1]]

theorem main_proof (hs : IsSimplePolygon v) (hc : ∀ i, IsConvexVertex v i) : IsConvexPolygon v := fun i => by
  rcases lt_or_gt_of_ne (hs.2.2.1 i) with hn | hp
  · right; intro j
    have hle := edge_nonneg (lin2_sim mirP_det hs) (fun k => lin2_conv mirP_det (hc k))
      (by dsimp [lin2, X, cross2D] at hn ⊢; linarith) j
    dsimp [lin2, X, cross2D] at hle ⊢; linarith
  · left; exact edge_nonneg hs hc hp

end Poly
end OMA.P550021


theorem OMA.solution : type_of% @OMA.S_mse_550021.main := fun _ _ _ hs hc => OMA.P550021.main_proof hs hc
