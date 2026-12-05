import OMAStatements.S_oeis_a301286
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of OEIS A301286 (Chai Wah Wu conjectures for partial sums of the car net coordination sequence)

We prove both the rational generating function and the order-9 linear recurrence for the
partial sums `b(n) = (ball n).card` of `a(n)` at a V2 vertex of the 12-site 2D car net:
1. Every vertex `(x, y, s)` has exact graph distance from `(0, 0, .A)` given with zero
   exceptions by the 5-term absolute-value maximum `dist (x, y, s)`.
   We verify `v ∈ ball n ↔ dist v ≤ n` by induction on `n` using global 1-Lipschitz
   bounds across all 36 edge types and explicit 2-inequality descent witnesses on all 12 sites.
2. For each site `s`, `{v ∈ ball n | v.site = s}` fibers over `y ∈ [yLow s n, yHigh s n]`
   as integer intervals `[-vBound s n y, uBound s n y]`, where both bounds are 4-piece
   concave piecewise-linear functions `min4` with integer slopes `±3, ±1`.
3. A single closed-form summation lemma `twice_sum_min4` expresses `2 * (ball n).card` for
   `n ≥ 7` as a pure quadratic in `q = n / 24` for each residue `r = n % 24`, verified
   against `ballFormula n = 888 q^2 + ballB r * q + ballC r` via 3-point quadratic
   interpolation (`q = 0, 1, 2`) and small-`n` (`n < 7`) evaluation.
4. Since `b(n) = (ball n).card = ballFormula n` directly by telescoping `a(k)`, both the
   order-9 recurrence for `n > 8` and the rational generating function follow immediately.
-/

namespace OeisA301286Proof

open Finset PowerSeries OMA.S_oeis_a301286

private def siteParams : Site → ℤ × ℤ × ℤ × ℤ × ℤ
  | .A => (0, 0, 0, 0, 0)
  | .B => (-1, 0, -1, 1, -1)
  | .C => (-1, 1, -2, 2, -2)
  | .D => (-2, -1, -2, 0, -1)
  | .E => (-2, 0, -3, 2, -3)
  | .F => (-3, -1, -3, 1, -2)
  | .G => (-4, -2, -4, 0, -3)
  | .H => (-5, -3, -4, -1, -2)
  | .I => (-5, -2, -5, 1, -4)
  | .J => (-6, -4, -5, -1, -3)
  | .K => (-6, -3, -6, 0, -4)
  | .L => (-7, -5, -5, -2, -2)

private def absI (z : ℤ) : ℤ := max z (-z)

private def dist (v : Vertex) : ℤ :=
  let (x, y, s) := v
  let (c0, c2, c3, c6, c7) := siteParams s
  max (absI (8 * y + c0))
    (max (absI (2 * x + 6 * y + c2))
      (max (absI (-2 * x + 6 * y + c3))
        (max (absI (3 * x + 3 * y + c6)) (absI (-3 * x + 3 * y + c7)))))

private lemma absI_le_add_one {a b : ℤ} (h1 : a - b ≤ 1) (h2 : b - a ≤ 1) :
    absI a ≤ absI b + 1 := by
  dsimp [absI]; omega

private lemma max5_le_add_one {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℤ}
    (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) (h3 : a3 ≤ b3 + 1)
    (h4 : a4 ≤ b4 + 1) (h5 : a5 ≤ b5 + 1) :
    max a1 (max a2 (max a3 (max a4 a5))) ≤
      max b1 (max b2 (max b3 (max b4 b5))) + 1 := by
  omega

private lemma dist_zero_iff (v : Vertex) : dist v ≤ 0 ↔ v = (0, 0, .A) := by
  rcases v with ⟨x, y, s⟩
  cases s <;> simp only [dist, absI, siteParams, max_le_iff] <;> constructor <;> intro h
  all_goals first
    | (rcases h with ⟨rfl, rfl⟩; omega)
    | (have hx : x = 0 := by omega
       have hy : y = 0 := by omega
       subst hx; subst hy; rfl)
    | omega
    | (simp at h)

private lemma dist_neighbor_le (u w : Vertex) (hw : w ∈ neighbors u) :
    dist w ≤ dist u + 1 := by
  rcases u with ⟨x, y, s⟩
  cases s <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl | rfl <;>
    dsimp only [dist, siteParams] <;>
    exact max5_le_add_one
      (absI_le_add_one (by omega) (by omega))
      (absI_le_add_one (by omega) (by omega))
      (absI_le_add_one (by omega) (by omega))
      (absI_le_add_one (by omega) (by omega))
      (absI_le_add_one (by omega) (by omega))

private lemma neighbors_symm (u w : Vertex) (hw : w ∈ neighbors u) :
    u ∈ neighbors w := by
  rcases u with ⟨x, y, s⟩
  cases s <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hw <;>
    rcases hw with rfl | rfl | rfl <;>
    simp [neighbors]

private lemma dist_ge_forms (x y : ℤ) (s : Site) :
    let (c0, c2, c3, c6, c7) := siteParams s
    let d := dist (x, y, s)
    8 * y + c0 ≤ d ∧ -(8 * y + c0) ≤ d ∧
    2 * x + 6 * y + c2 ≤ d ∧ -(2 * x + 6 * y + c2) ≤ d ∧
    -2 * x + 6 * y + c3 ≤ d ∧ -(-2 * x + 6 * y + c3) ≤ d ∧
    3 * x + 3 * y + c6 ≤ d ∧ -(3 * x + 3 * y + c6) ≤ d ∧
    -3 * x + 3 * y + c7 ≤ d ∧ -(-3 * x + 3 * y + c7) ≤ d := by
  dsimp only [dist, absI]
  exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))⟩

private lemma exists_neighbor_lt (v : Vertex) (hv : 0 < dist v) :
    ∃ w ∈ neighbors v, dist w < dist v := by
  rcases v with ⟨x, y, s⟩
  have hgf := dist_ge_forms x y s
  set d := dist (x, y, s)
  cases s <;> dsimp only [siteParams] at hgf
  · have hnz : x ≠ 0 ∨ y ≠ 0 := by
      by_cases hx0 : x = 0
      · by_cases hy0 : y = 0
        · subst hx0; subst hy0; exfalso; simp [d, dist, absI, siteParams] at hv
        · exact Or.inr hy0
      · exact Or.inl hx0
    by_cases h1 : y < 0
    · refine ⟨(x, y + 1, .L), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x ≤ 0
      · refine ⟨(x, y, .B), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x - 1, y, .C), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x ≥ -y
    · refine ⟨(x, y, .D), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x < y
      · refine ⟨(x, y, .C), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .A), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x ≤ y
    · refine ⟨(x, y, .E), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x ≥ -y
      · refine ⟨(x, y, .B), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x + 1, y, .A), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x < y
    · refine ⟨(x, y, .F), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x > -y
      · refine ⟨(x - 1, y, .E), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .B), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x ≥ -y
    · refine ⟨(x, y, .F), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x < y - 1
      · refine ⟨(x + 1, y, .D), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .C), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1
    · refine ⟨(x, y, .G), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x < 0
      · refine ⟨(x, y, .E), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .D), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≤ 0
    · refine ⟨(x, y, .F), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x < 0
      · refine ⟨(x, y, .I), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .H), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x ≤ y - 1
    · refine ⟨(x, y, .J), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x ≥ -y + 1
      · refine ⟨(x - 1, y, .I), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .G), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x ≥ -y
    · refine ⟨(x, y, .K), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x < y - 1
      · refine ⟨(x + 1, y, .H), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .G), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x ≥ -y + 1
    · refine ⟨(x, y, .L), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x < y - 1
      · refine ⟨(x, y, .K), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .H), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1 ∧ x ≤ y - 2
    · refine ⟨(x + 1, y, .L), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x ≥ -y + 1
      · refine ⟨(x, y, .J), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x, y, .I), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
  · by_cases h1 : y ≥ 1
    · refine ⟨(x, y - 1, .A), by simp [neighbors], ?_⟩
      simp only [dist, absI, siteParams, max_lt_iff]; omega
    · by_cases h2 : x ≤ 0
      · refine ⟨(x, y, .J), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega
      · refine ⟨(x - 1, y, .K), by simp [neighbors], ?_⟩
        simp only [dist, absI, siteParams, max_lt_iff]; omega

private lemma mem_ball_iff (n : ℕ) (v : Vertex) : v ∈ ball n ↔ dist v ≤ (n : ℤ) := by
  induction n generalizing v with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.cast_zero, dist_zero_iff]
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, ih]
    constructor
    · rintro (h | ⟨u, hu, hvu⟩)
      · omega
      · have := dist_neighbor_le u v hvu
        omega
    · intro h
      by_cases hle : dist v ≤ (n : ℤ)
      · exact Or.inl hle
      · right
        have hpos : 0 < dist v := by omega
        obtain ⟨w, hvw, hwlt⟩ := exists_neighbor_lt v hpos
        exact ⟨w, by omega, neighbors_symm v w hvw⟩

/-- 4-piece concave piecewise-linear minimum. -/
private def min4 (u1 u2 u3 u4 y : ℤ) : ℤ :=
  min (u1 - 3 * y) (min (u2 + 3 * y) (min (u3 - y) (u4 + y)))

private def yLow (s : Site) (n : ℕ) : ℤ := (-(n : ℤ) - (siteParams s).1 + 7) / 8
private def yHigh (s : Site) (n : ℕ) : ℤ := ((n : ℤ) - (siteParams s).1) / 8

private def uBound (s : Site) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c2, c3, c6, c7) := siteParams s
  min4 (((n : ℤ) - c2) / 2) (((n : ℤ) + c3) / 2) (((n : ℤ) - c6) / 3) (((n : ℤ) + c7) / 3) y

private def vBound (s : Site) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c2, c3, c6, c7) := siteParams s
  min4 (((n : ℤ) - c3) / 2) (((n : ℤ) + c2) / 2) (((n : ℤ) - c7) / 3) (((n : ℤ) + c6) / 3) y

private lemma dist_le_iff_bounds (s : Site) (n : ℕ) (x y : ℤ) :
    dist (x, y, s) ≤ (n : ℤ) ↔
      (yLow s n ≤ y ∧ y ≤ yHigh s n) ∧ (-vBound s n y ≤ x ∧ x ≤ uBound s n y) := by
  simp only [dist, absI, yLow, yHigh, uBound, vBound, min4, max_le_iff, le_min_iff, neg_le]
  cases s <;> dsimp only [siteParams] <;> omega

private noncomputable def siteSlice (s : Site) (n : ℕ) : Finset Vertex :=
  ((Finset.Icc (yLow s n) (yHigh s n)).sigma (fun y =>
    Finset.Icc (-vBound s n y) (uBound s n y))).image (fun p => (p.2, p.1, s))

private lemma mem_siteSlice (s : Site) (n : ℕ) (v : Vertex) :
    v ∈ siteSlice s n ↔ v.2.2 = s ∧ dist v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s'⟩
  simp only [siteSlice, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨y', x'⟩, ⟨hy, hx⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, (dist_le_iff_bounds s n x' y').mpr ⟨hy, hx⟩⟩
  · rintro ⟨rfl, hd⟩
    exact ⟨⟨y, x⟩, (dist_le_iff_bounds s' n x y).mp hd, rfl, rfl, rfl⟩

private lemma card_siteSlice (s : Site) (n : ℕ) :
    (siteSlice s n).card =
      ∑ y ∈ Finset.Icc (yLow s n) (yHigh s n),
        (uBound s n y + vBound s n y + 1).toNat := by
  rw [siteSlice, Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Int.card_Icc]
    congr 1; omega
  · intro p1 p2 h
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2.1 (heq_of_eq h.1)

private def allSitesList : List Site :=
  [.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L]

private lemma ball_card_eq_sum_sites (n : ℕ) :
    (ball n).card = (allSitesList.map (fun s => (siteSlice s n).card)).sum := by
  have hpart : ball n =
      siteSlice .A n ∪ (siteSlice .B n ∪ (siteSlice .C n ∪ (siteSlice .D n ∪
      (siteSlice .E n ∪ (siteSlice .F n ∪ (siteSlice .G n ∪ (siteSlice .H n ∪
      (siteSlice .I n ∪ (siteSlice .J n ∪ (siteSlice .K n ∪ siteSlice .L n)))))))))) := by
    ext ⟨x, y, s⟩
    simp only [mem_ball_iff, Finset.mem_union, mem_siteSlice]
    cases s <;> simp
  have hdisj : ∀ s1 s2 : Site, s1 ≠ s2 → Disjoint (siteSlice s1 n) (siteSlice s2 n) := by
    intro s1 s2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_siteSlice] at hv1 hv2
    exact hne (hv1.1.symm.trans hv2.1)
  rw [hpart]
  simp only [allSitesList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  repeat' rw [Finset.card_union_of_disjoint]
  all_goals
    try simp only [Finset.disjoint_union_right]
    repeat' constructor
    all_goals exact hdisj _ _ (by decide)

/-- Doubled arithmetic sum `2 * ∑_{y ∈ Icc a b} (m + k * y)` for `a ≤ b + 1`. -/
private def twiceArith (a b m k : ℤ) : ℤ :=
  (b - a + 1) * (2 * m + k * (a + b))

private lemma twice_sum_Icc_linear (a b m k : ℤ) (hab : a ≤ b + 1) :
    2 * ∑ y ∈ Finset.Icc a b, (m + k * y) = twiceArith a b m k := by
  by_cases hle : a ≤ b
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
    subst hd
    induction d with
    | zero =>
      simp [twiceArith]; ring
    | succ d ih =>
      have hsucc : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
      have hstep : Finset.Icc a (a + (d : ℤ) + 1) =
          insert (a + (d : ℤ) + 1) (Finset.Icc a (a + (d : ℤ))) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsucc, hstep, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        mul_add, ih (by omega) (by omega)]
      dsimp [twiceArith]; ring
  · have heq : b + 1 = a := by omega
    rw [Finset.Icc_eq_empty hle, Finset.sum_empty, mul_zero, twiceArith]
    rw [← heq]; ring

private lemma sum_Icc_split (a m b : ℤ) (h1 : a ≤ m + 1) (h2 : m ≤ b) (f : ℤ → ℤ) :
    ∑ y ∈ Finset.Icc a b, f y =
      ∑ y ∈ Finset.Icc a m, f y + ∑ y ∈ Finset.Icc (m + 1) b, f y := by
  have hunion : Finset.Icc a b = Finset.Icc a m ∪ Finset.Icc (m + 1) b := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc a m) (Finset.Icc (m + 1) b) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_Icc] at hy1 hy2
    omega
  rw [hunion, Finset.sum_union hdisj]

private def twiceMin4Closed (A B u1 u2 u3 u4 : ℤ) : ℤ :=
  let y1 := (u4 - u2) / 2
  let y2 := (u3 - u4) / 2
  let y3 := (u1 - u3) / 2
  twiceArith A y1 u2 3 +
  twiceArith (y1 + 1) y2 u4 1 +
  twiceArith (y2 + 1) y3 u3 (-1) +
  twiceArith (y3 + 1) B u1 (-3)

private lemma twice_sum_min4 (A B u1 u2 u3 u4 : ℤ)
    (h1 : A ≤ (u4 - u2) / 2 + 1)
    (h2 : (u4 - u2) / 2 ≤ (u3 - u4) / 2)
    (h3 : (u3 - u4) / 2 ≤ (u1 - u3) / 2)
    (h4 : (u1 - u3) / 2 ≤ B) :
    2 * ∑ y ∈ Finset.Icc A B, min4 u1 u2 u3 u4 y = twiceMin4Closed A B u1 u2 u3 u4 := by
  set y1 := (u4 - u2) / 2
  set y2 := (u3 - u4) / 2
  set y3 := (u1 - u3) / 2
  rw [sum_Icc_split A y1 B h1 (by omega),
    sum_Icc_split (y1 + 1) y2 B (by omega) (by omega),
    sum_Icc_split (y2 + 1) y3 B (by omega) h4]
  have hp1 : ∑ y ∈ Finset.Icc A y1, min4 u1 u2 u3 u4 y =
      ∑ y ∈ Finset.Icc A y1, (u2 + 3 * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    dsimp [min4]; omega
  have hp2 : ∑ y ∈ Finset.Icc (y1 + 1) y2, min4 u1 u2 u3 u4 y =
      ∑ y ∈ Finset.Icc (y1 + 1) y2, (u4 + 1 * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    dsimp [min4]; omega
  have hp3 : ∑ y ∈ Finset.Icc (y2 + 1) y3, min4 u1 u2 u3 u4 y =
      ∑ y ∈ Finset.Icc (y2 + 1) y3, (u3 + (-1) * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    dsimp [min4]; omega
  have hp4 : ∑ y ∈ Finset.Icc (y3 + 1) B, min4 u1 u2 u3 u4 y =
      ∑ y ∈ Finset.Icc (y3 + 1) B, (u1 + (-3) * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    dsimp [min4]; omega
  rw [hp1, hp2, hp3, hp4, mul_add, mul_add, mul_add,
    twice_sum_Icc_linear _ _ _ _ h1,
    twice_sum_Icc_linear _ _ _ _ (by omega),
    twice_sum_Icc_linear _ _ _ _ (by omega),
    twice_sum_Icc_linear _ _ _ _ (by omega)]
  dsimp [twiceMin4Closed]
  ring

private def twiceSiteClosed (s : Site) (n : ℕ) : ℤ :=
  let (_, c2, c3, c6, c7) := siteParams s
  let A := yLow s n
  let B := yHigh s n
  twiceMin4Closed A B (((n : ℤ) - c2) / 2) (((n : ℤ) + c3) / 2) (((n : ℤ) - c6) / 3) (((n : ℤ) + c7) / 3) +
  twiceMin4Closed A B (((n : ℤ) - c3) / 2) (((n : ℤ) + c2) / 2) (((n : ℤ) - c7) / 3) (((n : ℤ) + c6) / 3) +
  2 * (B - A + 1)

private lemma twice_card_siteSlice_eq (s : Site) (n : ℕ) (hn : 7 ≤ n) :
    2 * ((siteSlice s n).card : ℤ) = twiceSiteClosed s n := by
  rw [card_siteSlice, Nat.cast_sum]
  have hnonneg : ∀ y ∈ Finset.Icc (yLow s n) (yHigh s n),
      0 ≤ uBound s n y + vBound s n y + 1 := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    dsimp [yLow, yHigh, uBound, vBound, min4] at hy ⊢
    cases s <;> dsimp [siteParams] at hy ⊢ <;> omega
  have hcast :
      (∑ y ∈ Finset.Icc (yLow s n) (yHigh s n), ((uBound s n y + vBound s n y + 1).toNat : ℤ)) =
      (∑ y ∈ Finset.Icc (yLow s n) (yHigh s n), uBound s n y) +
      (∑ y ∈ Finset.Icc (yLow s n) (yHigh s n), vBound s n y) +
      (yHigh s n - yLow s n + 1) := by
    have h1 : ∀ y ∈ Finset.Icc (yLow s n) (yHigh s n),
        ((uBound s n y + vBound s n y + 1).toNat : ℤ) = uBound s n y + vBound s n y + 1 :=
      fun y hy => Int.toNat_of_nonneg (hnonneg y hy)
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have hAB : yLow s n ≤ yHigh s n := by
      dsimp [yLow, yHigh]; cases s <;> dsimp [siteParams] <;> omega
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  rw [hcast, mul_add, mul_add]
  dsimp [uBound, vBound, twiceSiteClosed]
  rw [twice_sum_min4, twice_sum_min4]
  all_goals
    cases s <;> dsimp [yLow, yHigh, siteParams] <;> omega

private def ballB (r : ℕ) : ℤ :=
  match r with
  | 0 => 34 | 1 => 108 | 2 => 188 | 3 => 262 | 4 => 330 | 5 => 404
  | 6 => 484 | 7 => 558 | 8 => 626 | 9 => 700 | 10 => 780 | 11 => 854
  | 12 => 922 | 13 => 996 | 14 => 1076 | 15 => 1150 | 16 => 1218 | 17 => 1292
  | 18 => 1372 | 19 => 1446 | 20 => 1514 | 21 => 1588 | 22 => 1668 | 23 => 1742
  | _ => 0

private def ballC (r : ℕ) : ℤ :=
  match r with
  | 0 => 1 | 1 => 4 | 2 => 10 | 3 => 20 | 4 => 32 | 5 => 46
  | 6 => 66 | 7 => 89 | 8 => 111 | 9 => 138 | 10 => 172 | 11 => 206
  | 12 => 240 | 13 => 280 | 14 => 326 | 15 => 373 | 16 => 419 | 17 => 470
  | 18 => 530 | 19 => 590 | 20 => 646 | 21 => 710 | 22 => 784 | 23 => 855
  | _ => 0

private def ballFormula (n : ℕ) : ℤ :=
  let q : ℤ := (n / 24 : ℕ)
  let r : ℕ := n % 24
  888 * q * q + ballB r * q + ballC r

/-- Pure-polynomial evaluation of `twiceSiteClosed` at `24 * q + r`. -/
private def twiceSiteShift (s : Site) (q r : ℤ) : ℤ :=
  let (c0, c2, c3, c6, c7) := siteParams s
  let A := -3 * q + (-r - c0 + 7) / 8
  let B := 3 * q + (r - c0) / 8
  let u1 := 12 * q + (r - c2) / 2
  let u2 := 12 * q + (r + c3) / 2
  let u3 := 8 * q + (r - c6) / 3
  let u4 := 8 * q + (r + c7) / 3
  let v1 := 12 * q + (r - c3) / 2
  let v2 := 12 * q + (r + c2) / 2
  let v3 := 8 * q + (r - c7) / 3
  let v4 := 8 * q + (r + c6) / 3
  let uy1 := -2 * q + ((r + c7) / 3 - (r + c3) / 2) / 2
  let uy2 := ((r - c6) / 3 - (r + c7) / 3) / 2
  let uy3 := 2 * q + ((r - c2) / 2 - (r - c6) / 3) / 2
  let vy1 := -2 * q + ((r + c6) / 3 - (r + c2) / 2) / 2
  let vy2 := ((r - c7) / 3 - (r + c6) / 3) / 2
  let vy3 := 2 * q + ((r - c3) / 2 - (r - c7) / 3) / 2
  (twiceArith A uy1 u2 3 + twiceArith (uy1 + 1) uy2 u4 1 +
   twiceArith (uy2 + 1) uy3 u3 (-1) + twiceArith (uy3 + 1) B u1 (-3)) +
  (twiceArith A vy1 v2 3 + twiceArith (vy1 + 1) vy2 v4 1 +
   twiceArith (vy2 + 1) vy3 v3 (-1) + twiceArith (vy3 + 1) B v1 (-3)) +
  2 * (B - A + 1)

private lemma twiceSiteClosed_eq_shift (s : Site) (q r : ℕ) :
    twiceSiteClosed s (24 * q + r) = twiceSiteShift s (q : ℤ) (r : ℤ) := by
  set c0 := (siteParams s).1
  set c2 := (siteParams s).2.1
  set c3 := (siteParams s).2.2.1
  set c6 := (siteParams s).2.2.2.1
  set c7 := (siteParams s).2.2.2.2
  have hA : yLow s (24 * q + r) = -3 * (q : ℤ) + (-(r : ℤ) - c0 + 7) / 8 := by
    dsimp [yLow, c0]; omega
  have hB : yHigh s (24 * q + r) = 3 * (q : ℤ) + ((r : ℤ) - c0) / 8 := by
    dsimp [yHigh, c0]; omega
  have hu1 : (((24 * q + r : ℕ) : ℤ) - c2) / 2 = 12 * (q : ℤ) + ((r : ℤ) - c2) / 2 := by
    push_cast; omega
  have hu2 : (((24 * q + r : ℕ) : ℤ) + c3) / 2 = 12 * (q : ℤ) + ((r : ℤ) + c3) / 2 := by
    push_cast; omega
  have hu3 : (((24 * q + r : ℕ) : ℤ) - c6) / 3 = 8 * (q : ℤ) + ((r : ℤ) - c6) / 3 := by
    push_cast; omega
  have hu4 : (((24 * q + r : ℕ) : ℤ) + c7) / 3 = 8 * (q : ℤ) + ((r : ℤ) + c7) / 3 := by
    push_cast; omega
  have hv1 : (((24 * q + r : ℕ) : ℤ) - c3) / 2 = 12 * (q : ℤ) + ((r : ℤ) - c3) / 2 := by
    push_cast; omega
  have hv2 : (((24 * q + r : ℕ) : ℤ) + c2) / 2 = 12 * (q : ℤ) + ((r : ℤ) + c2) / 2 := by
    push_cast; omega
  have hv3 : (((24 * q + r : ℕ) : ℤ) - c7) / 3 = 8 * (q : ℤ) + ((r : ℤ) - c7) / 3 := by
    push_cast; omega
  have hv4 : (((24 * q + r : ℕ) : ℤ) + c6) / 3 = 8 * (q : ℤ) + ((r : ℤ) + c6) / 3 := by
    push_cast; omega
  have huy1 : (8 * (q : ℤ) + ((r : ℤ) + c7) / 3 - (12 * (q : ℤ) + ((r : ℤ) + c3) / 2)) / 2 =
      -2 * (q : ℤ) + (((r : ℤ) + c7) / 3 - ((r : ℤ) + c3) / 2) / 2 := by omega
  have huy2 : (8 * (q : ℤ) + ((r : ℤ) - c6) / 3 - (8 * (q : ℤ) + ((r : ℤ) + c7) / 3)) / 2 =
      (((r : ℤ) - c6) / 3 - ((r : ℤ) + c7) / 3) / 2 := by omega
  have huy3 : (12 * (q : ℤ) + ((r : ℤ) - c2) / 2 - (8 * (q : ℤ) + ((r : ℤ) - c6) / 3)) / 2 =
      2 * (q : ℤ) + (((r : ℤ) - c2) / 2 - ((r : ℤ) - c6) / 3) / 2 := by omega
  have hvy1 : (8 * (q : ℤ) + ((r : ℤ) + c6) / 3 - (12 * (q : ℤ) + ((r : ℤ) + c2) / 2)) / 2 =
      -2 * (q : ℤ) + (((r : ℤ) + c6) / 3 - ((r : ℤ) + c2) / 2) / 2 := by omega
  have hvy2 : (8 * (q : ℤ) + ((r : ℤ) - c7) / 3 - (8 * (q : ℤ) + ((r : ℤ) + c6) / 3)) / 2 =
      (((r : ℤ) - c7) / 3 - ((r : ℤ) + c6) / 3) / 2 := by omega
  have hvy3 : (12 * (q : ℤ) + ((r : ℤ) - c3) / 2 - (8 * (q : ℤ) + ((r : ℤ) - c7) / 3)) / 2 =
      2 * (q : ℤ) + (((r : ℤ) - c3) / 2 - ((r : ℤ) - c7) / 3) / 2 := by omega
  dsimp only [twiceSiteClosed, twiceSiteShift, twiceMin4Closed]
  rw [hA, hB, hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4, huy1, huy2, huy3, hvy1, hvy2, hvy3]

/-- Any function `f : ℤ → ℤ` with vanishing 3rd finite difference that vanishes at `0, 1, 2` is 0 on `ℕ`. -/
private lemma quad_eq_of_three_vals (f g : ℤ → ℤ)
    (hquad : ∀ q : ℤ,
      (f (q + 3) - g (q + 3)) - 3 * (f (q + 2) - g (q + 2)) +
      3 * (f (q + 1) - g (q + 1)) - (f q - g q) = 0)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    ∀ q : ℕ, f (q : ℤ) = g (q : ℤ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    match q with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hk2 := ih (k + 2) (by omega)
      have hq := hquad (k : ℤ)
      push_cast at hk0 hk1 hk2 ⊢
      linarith

private lemma twiceSiteShift_diff3 (s : Site) (r q : ℤ) :
    twiceSiteShift s (q + 3) r - 3 * twiceSiteShift s (q + 2) r +
    3 * twiceSiteShift s (q + 1) r - twiceSiteShift s q r = 0 := by
  dsimp only [twiceSiteShift, twiceArith]
  ring

private lemma twiceSiteShift_sum_three :
    ∀ r : Fin 24, ∀ q : Fin 3,
      (allSitesList.map (fun s => twiceSiteShift s (q.val : ℤ) (r.val : ℤ))).sum =
        2 * (888 * (q.val : ℤ) * (q.val : ℤ) + ballB r.val * (q.val : ℤ) + ballC r.val) := by
  decide

private lemma twiceSiteClosed_sum_eq (q : ℕ) (r : ℕ) (hr : r < 24) :
    (allSitesList.map (fun s => twiceSiteClosed s (24 * q + r))).sum =
      2 * (888 * (q : ℤ) * (q : ℤ) + ballB r * (q : ℤ) + ballC r) := by
  simp_rw [twiceSiteClosed_eq_shift]
  refine quad_eq_of_three_vals
    (fun t => (allSitesList.map (fun s => twiceSiteShift s t (r : ℤ))).sum)
    (fun t => 2 * (888 * t * t + ballB r * t + ballC r))
    ?_
    (twiceSiteShift_sum_three ⟨r, hr⟩ 0)
    (twiceSiteShift_sum_three ⟨r, hr⟩ 1)
    (twiceSiteShift_sum_three ⟨r, hr⟩ 2)
    q
  intro t
  have hsum :
      (allSitesList.map (fun s => twiceSiteShift s (t + 3) (r : ℤ))).sum -
      3 * (allSitesList.map (fun s => twiceSiteShift s (t + 2) (r : ℤ))).sum +
      3 * (allSitesList.map (fun s => twiceSiteShift s (t + 1) (r : ℤ))).sum -
      (allSitesList.map (fun s => twiceSiteShift s t (r : ℤ))).sum = 0 := by
    simp only [allSitesList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hA := twiceSiteShift_diff3 .A (r : ℤ) t
    have hB := twiceSiteShift_diff3 .B (r : ℤ) t
    have hC := twiceSiteShift_diff3 .C (r : ℤ) t
    have hD := twiceSiteShift_diff3 .D (r : ℤ) t
    have hE := twiceSiteShift_diff3 .E (r : ℤ) t
    have hF := twiceSiteShift_diff3 .F (r : ℤ) t
    have hG := twiceSiteShift_diff3 .G (r : ℤ) t
    have hH := twiceSiteShift_diff3 .H (r : ℤ) t
    have hI := twiceSiteShift_diff3 .I (r : ℤ) t
    have hJ := twiceSiteShift_diff3 .J (r : ℤ) t
    have hK := twiceSiteShift_diff3 .K (r : ℤ) t
    have hL := twiceSiteShift_diff3 .L (r : ℤ) t
    linarith
  linarith

private lemma ball_card_small (n : ℕ) (hn : n < 7) :
    ((ball n).card : ℤ) = ballFormula n := by
  rw [ball_card_eq_sum_sites]
  simp only [allSitesList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    card_siteSlice, add_zero]
  interval_cases n <;> decide

private lemma ball_card_eq (n : ℕ) : ((ball n).card : ℤ) = ballFormula n := by
  by_cases hn : n < 7
  · exact ball_card_small n hn
  · have hge : 7 ≤ n := by omega
    have h2 : 2 * ((ball n).card : ℤ) = 2 * ballFormula n := by
      rw [ball_card_eq_sum_sites]
      have hmap : 2 * ((allSitesList.map (fun s => (siteSlice s n).card)).sum : ℤ) =
          (allSitesList.map (fun s => twiceSiteClosed s n)).sum := by
        simp only [allSitesList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, Nat.cast_add, mul_add]
        simp only [twice_card_siteSlice_eq _ n hge]
      rw [hmap]
      set q := n / 24
      set r := n % 24
      have hr : r < 24 := Nat.mod_lt n (by decide)
      have hnr : n = 24 * q + r := (Nat.div_add_mod n 24).symm
      have hsum := twiceSiteClosed_sum_eq q r hr
      rw [ballFormula]
      simpa only [← hnr] using hsum
    omega


private lemma b_eq_ball_card (n : ℕ) : b n = ((ball n).card : ℤ) := by
  induction n with
  | zero =>
    dsimp [b]
    rw [Finset.sum_singleton, a]
    rfl
  | succ n ih =>
    have hsucc : b (n + 1) = b n + a (n + 1) := by
      dsimp [b]
      exact Finset.sum_range_succ a (n + 1)
    rw [hsucc, ih, a]
    ring

private lemma b_eq_formula (n : ℕ) : b n = ballFormula n := by
  rw [b_eq_ball_card, ball_card_eq]

/-- Polynomial expression for `ballFormula (24 * q + k)` as a function of `q : ℤ`. -/
private def bfShift (k : ℕ) (q : ℤ) : ℤ :=
  let q' := q + (k / 24 : ℕ)
  888 * q' * q' + ballB (k % 24) * q' + ballC (k % 24)

private lemma ballFormula_shift (q k : ℕ) :
    ballFormula (24 * q + k) = bfShift k (q : ℤ) := by
  dsimp only [ballFormula, bfShift]
  have h1 : (24 * q + k) / 24 = q + k / 24 := by omega
  have h2 : (24 * q + k) % 24 = k % 24 := by omega
  rw [h1, h2]
  push_cast
  rfl

private def recShift (r : ℕ) (q : ℤ) : ℤ :=
  bfShift (r + 9) q -
  2 * bfShift (r + 8) q +
  3 * bfShift (r + 7) q -
  5 * bfShift (r + 6) q +
  5 * bfShift (r + 5) q -
  5 * bfShift (r + 4) q +
  5 * bfShift (r + 3) q -
  3 * bfShift (r + 2) q +
  2 * bfShift (r + 1) q -
  bfShift r q

private lemma recShift_three : ∀ r : Fin 24, ∀ q : Fin 3, recShift r.val (q.val : ℤ) = 0 := by
  decide

private lemma recShift_zero (r : ℕ) (hr : r < 24) (q : ℕ) : recShift r (q : ℤ) = 0 := by
  refine quad_eq_of_three_vals (recShift r) (fun _ => 0) ?_
    (recShift_three ⟨r, hr⟩ 0) (recShift_three ⟨r, hr⟩ 1) (recShift_three ⟨r, hr⟩ 2) q
  intro t
  dsimp only [recShift, bfShift]
  ring

private lemma b_rec (n : ℕ) (hn : 8 < n) :
    b n = 2 * b (n - 1) - 3 * b (n - 2) + 5 * b (n - 3) - 5 * b (n - 4) +
      5 * b (n - 5) - 5 * b (n - 6) + 3 * b (n - 7) - 2 * b (n - 8) + b (n - 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  simp only [b_eq_formula,
    show m + 9 - 1 = m + 8 by omega,
    show m + 9 - 2 = m + 7 by omega,
    show m + 9 - 3 = m + 6 by omega,
    show m + 9 - 4 = m + 5 by omega,
    show m + 9 - 5 = m + 4 by omega,
    show m + 9 - 6 = m + 3 by omega,
    show m + 9 - 7 = m + 2 by omega,
    show m + 9 - 8 = m + 1 by omega,
    show m + 9 - 9 = m by omega]
  set q := m / 24
  set r := m % 24
  have hr : r < 24 := Nat.mod_lt m (by decide)
  have hm : m = 24 * q + r := (Nat.div_add_mod m 24).symm
  rw [hm]
  simp only [Nat.add_assoc, ballFormula_shift]
  have hz := recShift_zero r hr q
  dsimp only [recShift] at hz
  linarith

private lemma b_vals :
    b 0 = 1 ∧ b 1 = 4 ∧ b 2 = 10 ∧ b 3 = 20 ∧ b 4 = 32 ∧
    b 5 = 46 ∧ b 6 = 66 ∧ b 7 = 89 ∧ b 8 = 111 := by
  simp only [b_eq_formula, ballFormula, ballB, ballC]
  decide

private lemma gf_proof :
    let T := PowerSeries.mk b
    let X : PowerSeries ℤ := PowerSeries.X
    T * ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 2 * (X ^ 2 + X + 1)) =
      -X ^ 8 - 2 * X ^ 7 - 5 * X ^ 6 - 7 * X ^ 5 - 7 * X ^ 4 - 7 * X ^ 3 -
        5 * X ^ 2 - 2 * X - 1 := by
  intro T X
  dsimp only [X]
  have hC : ∀ c : ℤ, (PowerSeries.C c : PowerSeries ℤ) = (c : PowerSeries ℤ) := fun c => by
    simp
  have hlhs : T * ((PowerSeries.X - 1) ^ 3 * (PowerSeries.X ^ 2 + 1) ^ 2 *
      (PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      -T + PowerSeries.C (2 : ℤ) * (PowerSeries.X * T) -
      PowerSeries.C (3 : ℤ) * (PowerSeries.X ^ 2 * T) +
      PowerSeries.C (5 : ℤ) * (PowerSeries.X ^ 3 * T) -
      PowerSeries.C (5 : ℤ) * (PowerSeries.X ^ 4 * T) +
      PowerSeries.C (5 : ℤ) * (PowerSeries.X ^ 5 * T) -
      PowerSeries.C (5 : ℤ) * (PowerSeries.X ^ 6 * T) +
      PowerSeries.C (3 : ℤ) * (PowerSeries.X ^ 7 * T) -
      PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 8 * T) +
      PowerSeries.X ^ 9 * T := by
    simp only [hC]; ring
  have hrhs : (-PowerSeries.X ^ 8 - 2 * PowerSeries.X ^ 7 - 5 * PowerSeries.X ^ 6 -
      7 * PowerSeries.X ^ 5 - 7 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 3 -
      5 * PowerSeries.X ^ 2 - 2 * PowerSeries.X - 1 : PowerSeries ℤ) =
      -1 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 1 -
      PowerSeries.C (5 : ℤ) * PowerSeries.X ^ 2 -
      PowerSeries.C (7 : ℤ) * PowerSeries.X ^ 3 -
      PowerSeries.C (7 : ℤ) * PowerSeries.X ^ 4 -
      PowerSeries.C (7 : ℤ) * PowerSeries.X ^ 5 -
      PowerSeries.C (5 : ℤ) * PowerSeries.X ^ 6 -
      PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 7 - PowerSeries.X ^ 8 := by
    simp only [hC]; ring
  rw [hlhs, hrhs]
  ext n
  have hT : ∀ k, coeff k T = b k := fun k => by simp [T]
  have hpow : ∀ d k, coeff k (PowerSeries.X ^ d * T) = if d ≤ k then b (k - d) else 0 :=
    fun d k => by
      rw [coeff_X_pow_mul']
      by_cases h : d ≤ k
      · rw [if_pos h, if_pos h, hT]
      · rw [if_neg h, if_neg h]
  have hX1 : ∀ k, coeff k (PowerSeries.X * T) = if 1 ≤ k then b (k - 1) else 0 := fun k => by
    simpa only [pow_one] using hpow 1 k
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_one, coeff_X_pow, hT, hX1, hpow]
  rcases b_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  by_cases hn : n ≤ 8
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  · have hgt : 8 < n := by omega
    have hrec := b_rec n hgt
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    have hn3 : n ≠ 3 := by omega
    have hn4 : n ≠ 4 := by omega
    have hn5 : n ≠ 5 := by omega
    have hn6 : n ≠ 6 := by omega
    have hn7 : n ≠ 7 := by omega
    have hn8 : n ≠ 8 := by omega
    have hl1 : 1 ≤ n := by omega
    have hl2 : 2 ≤ n := by omega
    have hl3 : 3 ≤ n := by omega
    have hl4 : 4 ≤ n := by omega
    have hl5 : 5 ≤ n := by omega
    have hl6 : 6 ≤ n := by omega
    have hl7 : 7 ≤ n := by omega
    have hl8 : 8 ≤ n := by omega
    have hl9 : 9 ≤ n := by omega
    simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8,
      hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, ↓reduceIte]
    linarith

theorem main_proof : OMA.S_oeis_a301286.conjecture :=
  ⟨gf_proof, b_rec⟩

end OeisA301286Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a301286.main :=
  OeisA301286Proof.main_proof
