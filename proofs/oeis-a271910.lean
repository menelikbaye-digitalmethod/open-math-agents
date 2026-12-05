import OMAStatements.S_oeis_a271910

-- Problem: Recurrence for isosceles triangles in a rectangular grid (OEIS A271910).
-- Credit: @RGerhardt-Pressmind
/-!
We formalize the recurrence with the explicit starting index given by Chai Wah Wu,
Counting the number of isosceles triangles in rectangular regular grids (2016),
https://arxiv.org/abs/1605.00180.

The second difference counts triangles touching both boundary rows. A period-two bijection
proves the recurrence for every height at or beyond this index.
-/

namespace Gitter271910

open OMA.S_oeis_a271910

abbrev Point := ℕ × ℕ
abbrev Shape := Finset Point

/-- Change only the vertical coordinate. -/
def liftY (f : ℕ → ℕ) (p : Point) : Point := (p.1, f p.2)

/-- The family whose cardinality is the catalogue entry T(n,k). -/
def triangles (n k : ℕ) : Finset Shape :=
  (((Finset.range n) ×ˢ (Finset.range k)).powersetCard 3).filter IsIsosceles

theorem card_triangles (n k : ℕ) : (triangles n k).card = T n k := rfl

theorem mem_triangles {n k : ℕ} {S : Shape} :
    S ∈ triangles n k ↔
      (∀ p ∈ S, p.1 < n ∧ p.2 < k) ∧ S.card = 3 ∧ IsIsosceles S := by
  simp [triangles, Finset.mem_powersetCard, Finset.subset_iff, and_assoc]

/-- Triangles meeting both boundary rows, with their lowest row at zero. -/
def spans (n h : ℕ) : Finset Shape :=
  (triangles n (h+1)).filter (fun S => (∃ p ∈ S, p.2 = 0) ∧ (∃ p ∈ S, p.2 = h))

theorem mem_spans {n h : ℕ} {S : Shape} :
    S ∈ spans n h ↔ (∀ p ∈ S, p.1 < n ∧ p.2 ≤ h) ∧
      S.card = 3 ∧ IsIsosceles S ∧ (∃ p ∈ S, p.2 = 0) ∧ (∃ p ∈ S, p.2 = h) := by
  rw [spans, Finset.mem_filter, mem_triangles]
  simp only [Nat.lt_succ_iff, and_assoc]

/-- The boundary rows and, when it is integral, the middle row. -/
def Row (h y : ℕ) : Prop := y = 0 ∨ y = h ∨ 2 * y = h

/-- Heights at which both coordinate differences of the equal legs must agree in magnitude. -/
def Tall (n h : ℕ) : Prop :=
  (n - 1) ^ 2 < h ∨ ((n - 1) ^ 2 = h ∧ Even h ∧ 0 < h)

theorem Tall.pos {n h : ℕ} (hh : Tall n h) : 0 < h := by
  rcases hh with hs | ⟨_, _, hp⟩ <;> omega

theorem Tall.add_two {n h : ℕ} (hh : Tall n h) : Tall n (h + 2) := by
  left
  rcases hh with hs | ⟨he, _, _⟩ <;> omega

private theorem square_gap {u v N : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : N ≤ u + v)
    (hedge : N = u + v → Even (u + v) ∧ 0 < N)
    (h₁ : u ^ 2 ≤ v ^ 2 + N) (h₂ : v ^ 2 ≤ u ^ 2 + N) : u = v := by
  have exclude (a b : ℤ) (hs : a + b = u + v) (hlt : a < b) (hb : b ^ 2 ≤ a ^ 2 + N) : False := by
    have hpos : 0 ≤ a + b := by omega
    have hm := mul_nonneg (show 0 ≤ b - a - 1 by omega) hpos
    have he : N = u + v := by nlinarith
    obtain ⟨⟨k, hk⟩, hN⟩ := hedge he
    have hm' := mul_nonneg (show 0 ≤ b - a - 2 by omega) hpos
    nlinarith
  rcases lt_trichotomy u v with h | h | h
  · exact (exclude u v rfl h h₂).elim
  · exact h
  · exact (exclude v u (add_comm _ _) h h₁).elim

private theorem sq_sub_le {u v n : ℕ} (hu : u ≤ n) (hv : v ≤ n) :
    ((u : ℤ) - v) ^ 2 ≤ (n : ℤ) ^ 2 := by
  have hm := mul_nonneg (show 0 ≤ (n : ℤ) - (u - (v : ℤ)) by omega)
    (show 0 ≤ (n : ℤ) + (u - (v : ℤ)) by omega)
  nlinarith

/-- Equality of the two leg lengths forces equality in each coordinate separately
when the height exceeds `(n - 1)²`, and also at the positive even boundary. -/
theorem tall_legs_sharp {n h : ℕ} {a b c : ℕ × ℕ} (hh : Tall n h)
    (hax : a.1 < n) (hbx : b.1 < n) (hcx : c.1 < n)
    (hay : a.2 ≤ h) (hby : b.2 ≤ h) (hcy : c.2 ≤ h)
    (h0 : a.2 = 0 ∨ b.2 = 0 ∨ c.2 = 0) (hH : a.2 = h ∨ b.2 = h ∨ c.2 = h)
    (hd : dist2 a b = dist2 a c) :
    ((a.1 : ℤ) - b.1) ^ 2 = ((a.1 : ℤ) - c.1) ^ 2 ∧
    ((a.2 : ℤ) - b.2) ^ 2 = ((a.2 : ℤ) - c.2) ^ 2 ∧
    Row h a.2 ∧ Row h b.2 ∧ Row h c.2 := by
  let u := (a.2 : ℤ) - b.2
  let v := (a.2 : ℤ) - c.2
  have hspan : (h : ℤ) ≤ |u| + |v| := by
    simp only [u, v, abs_eq_max_neg]
    omega
  have hh' : (n - 1) ^ 2 ≤ h := by rcases hh with hs | ⟨he, _, _⟩ <;> omega
  have hN : ((n - 1 : ℕ) : ℤ) ^ 2 ≤ h := by exact_mod_cast hh'
  have hu := sq_sub_le (show a.1 ≤ n - 1 by omega) (show b.1 ≤ n - 1 by omega)
  have hv := sq_sub_le (show a.1 ≤ n - 1 by omega) (show c.1 ≤ n - 1 by omega)
  change ((a.1 : ℤ) - b.1) ^ 2 + u ^ 2 = ((a.1 : ℤ) - c.1) ^ 2 + v ^ 2 at hd
  have habs : |u| = |v| := by
    apply square_gap (N := ((n - 1 : ℕ) : ℤ) ^ 2) (abs_nonneg _) (abs_nonneg _) (hN.trans hspan)
    · intro he
      have he' : ((n - 1 : ℕ) : ℤ) ^ 2 = h := by omega
      have heN : (n - 1) ^ 2 = h := by exact_mod_cast he'
      obtain ⟨_, ⟨k, hk⟩, hp⟩ := hh.resolve_left (by omega)
      have hk' : (h : ℤ) = (k : ℤ) + k := by exact_mod_cast hk
      exact ⟨⟨k, by omega⟩, by omega⟩
    · rw [sq_abs, sq_abs]
      linarith [sq_nonneg ((a.1 : ℤ) - b.1)]
    · rw [sq_abs, sq_abs]
      linarith [sq_nonneg ((a.1 : ℤ) - c.1)]
  have he : u ^ 2 = v ^ 2 := by rw [← sq_abs u, habs, sq_abs]
  refine ⟨by linarith, he, ?_⟩
  simp only [u, v, abs_eq_max_neg] at habs
  unfold Row
  omega

/-- Move the top and middle rows to their scaled height, keeping the bottom row fixed. -/
def up (h y : ℕ) : ℕ := if y = 0 then 0 else if y = h then h + 2 else y + 1

def down (h z : ℕ) : ℕ := if z = 0 then 0 else if z = h + 2 then h else z - 1

@[simp] theorem up_zero (h : ℕ) : up h 0 = 0 := by simp [up]

@[simp] theorem up_top {h : ℕ} (hh : 0 < h) : up h h = h + 2 := by simp [up, hh.ne']

@[simp] theorem down_zero (h : ℕ) : down h 0 = 0 := by simp [down]

@[simp] theorem down_top (h : ℕ) : down h (h + 2) = h := by simp [down]

theorem row_up {h y : ℕ} (hh : 0 < h) (hy : Row h y) : Row (h + 2) (up h y) := by
  unfold Row at *
  unfold up
  split_ifs <;> omega

theorem row_down {h z : ℕ} (hh : 0 < h) (hz : Row (h + 2) z) : Row h (down h z) := by
  unfold Row at *
  unfold down
  split_ifs <;> omega

theorem down_up {h y : ℕ} (hh : 0 < h) (hy : Row h y) : down h (up h y) = y := by
  rcases hy with rfl | rfl | hm
  · simp
  · simp [up_top hh]
  · have hp : y ≠ 0 := by omega
    have ht : y ≠ h := by omega
    have hz : y ≠ h + 1 := by omega
    simp [up, down, hp, ht, hz]

theorem up_down {h z : ℕ} (hh : 0 < h) (hz : Row (h + 2) z) : up h (down h z) = z := by
  unfold Row at hz
  unfold down up
  split_ifs <;> omega

theorem up_scale {h y : ℕ} (hh : 0 < h) (hy : Row h y) :
    (h : ℤ) * up h y = ((h : ℤ) + 2) * y := by
  rcases hy with rfl | rfl | hm
  · simp
  · simp [up_top hh, mul_comm]
  · have hp : y ≠ 0 := by omega
    have ht : y ≠ h := by omega
    have hcast : 2 * (y : ℤ) = h := by exact_mod_cast hm
    simp only [up, if_neg hp, if_neg ht, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem down_scale {h z : ℕ} (hh : 0 < h) (hz : Row (h + 2) z) :
    ((h : ℤ) + 2) * down h z = (h : ℤ) * z := by
  simpa only [up_down hh hz] using (up_scale hh (row_down hh hz)).symm

theorem cross_pairwise {a b c : ℕ × ℕ} (h : cross a b c ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by simp [cross, mul_comm])

/-- A positive vertical scaling preserves equal horizontal and vertical leg differences
in absolute value and preserves nondegeneracy. The scaling law is needed only at the vertices. -/
theorem liftY_legs {h h' : ℕ} {a b c : ℕ × ℕ} {f : ℕ → ℕ}
    (hh : 0 < h) (hh' : 0 < h')
    (ha : (h : ℤ) * (f a.2 : ℤ) = (h' : ℤ) * a.2)
    (hb : (h : ℤ) * (f b.2 : ℤ) = (h' : ℤ) * b.2)
    (hc : (h : ℤ) * (f c.2 : ℤ) = (h' : ℤ) * c.2)
    (hx : ((a.1 : ℤ) - b.1) ^ 2 = ((a.1 : ℤ) - c.1) ^ 2)
    (hy : ((a.2 : ℤ) - b.2) ^ 2 = ((a.2 : ℤ) - c.2) ^ 2)
    (hn : cross a b c ≠ 0) :
    dist2 (liftY f a) (liftY f b) = dist2 (liftY f a) (liftY f c) ∧
      cross (liftY f a) (liftY f b) (liftY f c) ≠ 0 := by
  have hab : (h : ℤ) * ((f a.2 : ℤ) - f b.2) = (h' : ℤ) * ((a.2 : ℤ) - b.2) := by
    linear_combination ha - hb
  have hac : (h : ℤ) * ((f a.2 : ℤ) - f c.2) = (h' : ℤ) * ((a.2 : ℤ) - c.2) := by
    linear_combination ha - hc
  constructor
  · have hscaled : (h : ℤ) ^ 2 * ((f a.2 : ℤ) - f b.2) ^ 2 =
        (h : ℤ) ^ 2 * ((f a.2 : ℤ) - f c.2) ^ 2 := by
      rw [← mul_pow, ← mul_pow, hab, hac, mul_pow, mul_pow, hy]
    have hvertical := mul_left_cancel₀ (by positivity : (h : ℤ) ^ 2 ≠ 0) hscaled
    simp only [dist2, liftY, hx, hvertical]
  · have harea : (h : ℤ) * cross (liftY f a) (liftY f b) (liftY f c) =
        (h' : ℤ) * cross a b c := by
      simp only [cross, liftY]
      linear_combination ((c.1 : ℤ) - a.1) * hab - ((b.1 : ℤ) - a.1) * hac
    intro hz
    rw [hz, mul_zero] at harea
    exact (mul_ne_zero (by positivity : (h' : ℤ) ≠ 0) hn) harea.symm

def raisedPoint : Point ↪ Point where
  toFun p := (p.1, p.2 + 1)
  inj' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simpa using h

def raised : Shape ↪ Shape :=
  ⟨Finset.map raisedPoint, Finset.map_injective raisedPoint⟩

private theorem raisedPoint_apply (p : Point) : raisedPoint p = (p.1, p.2 + 1) := rfl

private theorem raised_dist2 (a b : Point) :
    dist2 (raisedPoint a) (raisedPoint b) = dist2 a b := by
  simp [raisedPoint_apply, dist2]

private theorem raised_cross (a b c : Point) :
    cross (raisedPoint a) (raisedPoint b) (raisedPoint c) = cross a b c := by
  simp [raisedPoint_apply, cross]

private theorem raised_isosceles (S : Shape) : IsIsosceles (raised S) ↔ IsIsosceles S := by
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', hab, hac, hbc, hd, hn⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hc'
    exact ⟨a, ha, b, hb, c, hc, fun e => hab (congrArg raisedPoint e),
      fun e => hac (congrArg raisedPoint e), fun e => hbc (congrArg raisedPoint e),
      by simpa only [raised_dist2] using hd, by simpa only [raised_cross] using hn⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hd, hn⟩
    exact ⟨raisedPoint a, Finset.mem_map_of_mem _ ha, raisedPoint b, Finset.mem_map_of_mem _ hb,
      raisedPoint c, Finset.mem_map_of_mem _ hc, fun e => hab (raisedPoint.injective e),
      fun e => hac (raisedPoint.injective e), fun e => hbc (raisedPoint.injective e),
      by simpa only [raised_dist2] using hd, by simpa only [raised_cross] using hn⟩

def raisedTriangles (n k : ℕ) : Finset Shape := (triangles n k).map raised

theorem card_raisedTriangles (n k : ℕ) : (raisedTriangles n k).card = T n k := by
  simpa only [raisedTriangles, Finset.card_map] using card_triangles n k

private def lowerPoint (p : Point) : Point := (p.1, p.2 - 1)

private theorem raise_after_lower {p : Point} (hp : 1 ≤ p.2) : raisedPoint (lowerPoint p) = p := by
  exact Prod.ext rfl (Nat.sub_add_cancel hp)

theorem mem_raisedTriangles {n k : ℕ} {S : Shape} :
    S ∈ raisedTriangles n k ↔
      (∀ p ∈ S, p.1 < n ∧ 1 ≤ p.2 ∧ p.2 < k + 1) ∧ S.card = 3 ∧ IsIsosceles S := by
  constructor
  · rintro hS
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hS
    obtain ⟨hb, hc, hi⟩ := mem_triangles.mp hU
    refine ⟨?_, (Finset.card_map _).trans hc, (raised_isosceles U).2 hi⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hx, hy⟩ := hb q hq
    exact ⟨hx, Nat.le_add_left 1 q.2, Nat.succ_lt_succ hy⟩
  · rintro ⟨hb, hc, hi⟩
    let U := S.image lowerPoint
    have he : raised U = S := by
      ext p
      constructor
      · intro hmem
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hmem
        obtain ⟨p', hp', heq⟩ := Finset.mem_image.mp hq
        rw [← heq, raise_after_lower (hb p' hp').2.1]
        exact hp'
      · intro hp
        exact Finset.mem_map.mpr ⟨lowerPoint p, Finset.mem_image_of_mem _ hp,
          raise_after_lower (hb p hp).2.1⟩
    refine Finset.mem_map.mpr ⟨U, mem_triangles.mpr ⟨?_, ?_, ?_⟩, he⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hx, hlo, hhi⟩ := hb p hp
      exact ⟨hx, show p.2 - 1 < k by omega⟩
    · calc U.card = (raised U).card := (Finset.card_map _).symm
           _ = 3 := he ▸ hc
    · exact (raised_isosceles U).1 (he.symm ▸ hi)

private theorem omitted_rows_subset (n m : ℕ) :
    triangles n (m + 1) ∪ raisedTriangles n (m + 1) ⊆ triangles n (m + 2) := by
  intro S h
  rw [mem_triangles]
  rcases Finset.mem_union.mp h with hu | hl
  · obtain ⟨hp, hc, hi⟩ := mem_triangles.mp hu
    exact ⟨fun p ha => ⟨(hp p ha).1, Nat.lt_succ_of_lt (hp p ha).2⟩, hc, hi⟩
  · obtain ⟨hp, hc, hi⟩ := mem_raisedTriangles.mp hl
    exact ⟨fun p ha => ⟨(hp p ha).1, (hp p ha).2.2⟩, hc, hi⟩

private theorem omit_both_rows (n m : ℕ) :
    triangles n (m + 1) ∩ raisedTriangles n (m + 1) = raisedTriangles n m := by
  ext S
  simp only [Finset.mem_inter, mem_triangles, mem_raisedTriangles]
  constructor
  · rintro ⟨⟨hu, hc, hi⟩, hl, _, _⟩
    exact ⟨fun p hp => ⟨(hu p hp).1, (hl p hp).2.1, (hu p hp).2⟩, hc, hi⟩
  · rintro ⟨hp, hc, hi⟩
    exact ⟨⟨fun p ha => ⟨(hp p ha).1, (hp p ha).2.2⟩, hc, hi⟩,
      ⟨fun p ha => ⟨(hp p ha).1, (hp p ha).2.1, Nat.lt_succ_of_lt (hp p ha).2.2⟩, hc, hi⟩⟩

private theorem hit_both_rows (n m : ℕ) :
    spans n (m + 1) = triangles n (m + 2) \ (triangles n (m + 1) ∪ raisedTriangles n (m + 1)) := by
  classical
  ext S
  simp only [Finset.mem_sdiff, Finset.mem_union, mem_triangles, mem_raisedTriangles, mem_spans]
  constructor
  · rintro ⟨hp, hc, hi, ⟨b, hb, hyb⟩, t, ht, hyt⟩
    refine ⟨⟨fun p ha => ⟨(hp p ha).1, Nat.lt_succ_of_le (hp p ha).2⟩, hc, hi⟩, ?_⟩
    rintro (⟨hu, _, _⟩ | ⟨hl, _, _⟩)
    · have h := (hu t ht).2
      omega
    · have h := (hl b hb).2.1
      omega
  · rintro ⟨⟨hp, hc, hi⟩, hn⟩
    refine ⟨fun p ha => ⟨(hp p ha).1, Nat.le_of_lt_succ (hp p ha).2⟩, hc, hi, ?_, ?_⟩
    · by_contra! h
      apply hn
      right
      refine ⟨?_, hc, hi⟩
      intro p ha
      have hne := h p ha
      exact ⟨(hp p ha).1, by omega, (hp p ha).2⟩
    · by_contra! h
      apply hn
      left
      refine ⟨?_, hc, hi⟩
      intro p ha
      have hne := h p ha
      have hy := (hp p ha).2
      exact ⟨(hp p ha).1, by omega⟩

theorem boundary_identity (n m : ℕ) :
    ((spans n (m + 1)).card : ℤ) =
      (T n (m + 2) : ℤ) - 2 * (T n (m + 1) : ℤ) + (T n m : ℤ) := by
  have hUnion := Finset.card_union_add_card_inter (triangles n (m + 1)) (raisedTriangles n (m + 1))
  have hDiff := Finset.card_sdiff_add_card_eq_card (omitted_rows_subset n m)
  rw [omit_both_rows, card_raisedTriangles, card_triangles, card_raisedTriangles] at hUnion
  rw [← hit_both_rows, card_triangles] at hDiff
  omega

private structure TallVertices (S : Shape) (h : ℕ) where
  a : Point
  b : Point
  c : Point
  shape_eq : S = {a, b, c}
  xsq : ((a.1 : ℤ) - b.1) ^ 2 = ((a.1 : ℤ) - c.1) ^ 2
  ysq : ((a.2 : ℤ) - b.2) ^ 2 = ((a.2 : ℤ) - c.2) ^ 2
  area : cross a b c ≠ 0
  row_a : Row h a.2
  row_b : Row h b.2
  row_c : Row h c.2

private theorem tallVertices {n h : ℕ} {S : Shape} (hh : Tall n h) (hs : S ∈ spans n h) :
    Nonempty (TallVertices S h) := by
  obtain ⟨hbox, hcard, hiso, hzero, htop⟩ := mem_spans.mp hs
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hd, harea⟩ := hiso
  have hsub : ({a, b, c} : Shape) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have he : S = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hab, hac, hbc])).symm
  have endpoint (y : ℕ) (hy : ∃ p ∈ S, p.2 = y) : a.2 = y ∨ b.2 = y ∨ c.2 = y := by
    simpa [he] using hy
  obtain ⟨hx, hy, h₁, h₂, h₃⟩ := tall_legs_sharp hh
    (hbox a ha).1 (hbox b hb).1 (hbox c hc).1 (hbox a ha).2 (hbox b hb).2 (hbox c hc).2
    (endpoint 0 hzero) (endpoint h htop) hd
  exact ⟨⟨a, b, c, he, hx, hy, harea, h₁, h₂, h₃⟩⟩

theorem span_rows {n h : ℕ} {S : Shape} (hh : Tall n h) (hs : S ∈ spans n h) :
    ∀ p ∈ S, Row h p.2 := by
  obtain ⟨v⟩ := tallVertices hh hs
  simpa [v.shape_eq] using And.intro v.row_a (And.intro v.row_b v.row_c)

private theorem span_transport {n h k : ℕ} {S : Shape} (hh : Tall n h) (hk : 0 < k)
    (hs : S ∈ spans n h) (f : ℕ → ℕ) (hzero : f 0 = 0) (htop : f h = k)
    (hrows : ∀ y, Row h y → Row k (f y))
    (hscale : ∀ y, Row h y → (h : ℤ) * f y = (k : ℤ) * y) :
    S.image (liftY f) ∈ spans n k := by
  obtain ⟨v⟩ := tallVertices hh hs
  have ⟨hd, hn⟩ := liftY_legs hh.pos hk
    (hscale _ v.row_a) (hscale _ v.row_b) (hscale _ v.row_c) v.xsq v.ysq v.area
  obtain ⟨hab, hac, hbc⟩ := cross_pairwise hn
  obtain ⟨hbox, _, _, ⟨p, hp, hp0⟩, ⟨q, hq, hqtop⟩⟩ := mem_spans.mp hs
  refine mem_spans.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    have hy := hrows t.2 (span_rows hh hs t ht)
    refine ⟨(hbox t ht).1, ?_⟩
    change f t.2 ≤ k
    unfold Row at hy
    omega
  · simp [v.shape_eq, hab, hac, hbc]
  · rw [v.shape_eq]
    exact ⟨liftY f v.a, by simp, liftY f v.b, by simp, liftY f v.c, by simp,
      hab, hac, hbc, hd, hn⟩
  · exact ⟨liftY f p, Finset.mem_image_of_mem _ hp, (congrArg f hp0).trans hzero⟩
  · exact ⟨liftY f q, Finset.mem_image_of_mem _ hq, (congrArg f hqtop).trans htop⟩

theorem span_up {n h : ℕ} {S : Shape} (hh : Tall n h) (hs : S ∈ spans n h) :
    S.image (liftY (up h)) ∈ spans n (h + 2) := by
  apply span_transport hh (by omega) hs (up h) (up_zero h) (up_top hh.pos)
  · exact fun _ => row_up hh.pos
  · intro y hy
    simpa using up_scale hh.pos hy

theorem span_down_from_tall {n h : ℕ} {S : Shape} (hp : 0 < h) (hh : Tall n (h + 2))
    (hs : S ∈ spans n (h + 2)) :
    S.image (liftY (down h)) ∈ spans n h := by
  apply span_transport hh hp hs (down h) (down_zero h) (down_top h)
  · exact fun _ => row_down hp
  · intro y hy
    simpa using down_scale hp hy

theorem span_down {n h : ℕ} {S : Shape} (hh : Tall n h) (hs : S ∈ spans n (h + 2)) :
    S.image (liftY (down h)) ∈ spans n h :=
  span_down_from_tall hh.pos hh.add_two hs

theorem image_lift_inverse (S : Shape) (f g : ℕ → ℕ)
    (hinv : ∀ p ∈ S, g (f p.2) = p.2) :
    (S.image (liftY f)).image (liftY g) = S := by
  rw [Finset.image_image]
  calc
    S.image (liftY g ∘ liftY f) = S.image id := by
      apply Finset.image_congr
      intro p hp
      exact Prod.ext rfl (hinv p hp)
    _ = S := Finset.image_id

/-- The upward and downward row maps give a bijection of the two sets of triangles. -/
theorem span_period (n h : ℕ) (hh : Tall n h) :
    (spans n (h + 2)).card = (spans n h).card := by
  refine Finset.card_bij' (fun S _ => S.image (liftY (down h)))
    (fun S _ => S.image (liftY (up h))) (fun _ hS => span_down hh hS)
    (fun _ hS => span_up hh hS) ?_ ?_
  · intro S hS
    apply image_lift_inverse
    intro p hp
    exact up_down hh.pos (span_rows hh.add_two hS p hp)
  · intro S hS
    apply image_lift_inverse
    intro p hp
    exact down_up hh.pos (span_rows hh hS p hp)

/-- A starting grid height for the recurrence, including the even-span boundary case. -/
def start (n : ℕ) : ℕ := (n-1)^2 + if Even n then 4 else 3

theorem square_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n-1)^2 :=
  pow_pos (by omega) 2

private theorem start_ge_four {n : ℕ} (hn : 2 ≤ n) : 4 ≤ start n := by
  have hs := square_pos hn
  unfold start
  split <;> omega

private theorem tall_at_start {n k : ℕ} (hn : 2 ≤ n) (hk : start n ≤ k) :
    Tall n (k-3) := by
  by_cases he : Even n
  · simp only [start, if_pos he] at hk
    exact Or.inl (by omega)
  · simp only [start, if_neg he] at hk
    by_cases ht : (n-1)^2 < k-3
    · exact Or.inl ht
    · have hEq : (n-1)^2 = k-3 := by omega
      have hw : Even (n-1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      have hs : Even ((n-1)^2) := by
        obtain ⟨d, hd⟩ := hw
        exact ⟨2*d^2, by rw [hd]; ring⟩
      exact Or.inr ⟨hEq, hEq ▸ hs, hEq ▸ square_pos hn⟩

theorem triangle_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk : start n ≤ k) :
    (T n k : ℤ) = 2 * T n (k-1) - 2 * T n (k-3) + T n (k-4) := by
  have hpos := (start_ge_four hn).trans hk
  have ht := tall_at_start hn hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m+4 := ⟨k-4, by omega⟩
  have hper := span_period n (m+1) (by simpa using ht)
  have heq : ((spans n (m+3)).card : ℤ) = (spans n (m+1)).card := by
    exact_mod_cast hper
  have hlo := boundary_identity n m
  have hhi := boundary_identity n (m+2)
  change (T n (m+4) : ℤ) = 2 * T n (m+3) - 2 * T n (m+1) + T n m
  linarith

end Gitter271910

theorem OMA.solution : type_of% @OMA.S_oeis_a271910.main := by
  intro n hn
  exact ⟨Gitter271910.start n, fun _ hk => Gitter271910.triangle_recurrence hn hk⟩
