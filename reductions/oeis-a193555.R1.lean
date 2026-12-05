import OMAStatements.S_oeis_a193555
import Mathlib.Analysis.Convex.Radon

/-!
# Finite exclusions for the two lattice-circle packing records

Credit to @romius

Each hypothesis is a finite statement about lattice points, unordered pair distances, and
integer tests on triples. H1 uses the square from 0 to 25 in each coordinate with 17 points.
H2 uses the square from 0 to 28 with 18 points. Strict inequalities test whether a disk can
improve the record. Equality on a circle boundary is allowed in the upper-bound certificates.

The coordinates are from Al Zimmermann's October 2009 Point Packing final report.
https://azspcs.com/Contest/PointPacking/FinalReport . The proposed record values appear in
https://oeis.org/A193555 . Both published configurations below have their exact smallest
enclosing radius certified by a positive weighted combination of three boundary points.
The lower bounds use planar Helly for the open disks of possible centers. For any acute
triple, the last inequality compares its squared circumradius to the conjectured value.
For a nonacute or degenerate triple, the three side inequalities suffice.
-/

namespace OMA.R_oeis_a193555_R1
open OMA.S_oeis_a193555 Set

/-- Elementary facts about the set of feasible squared radii of a finite lattice set. -/
private theorem enclosure_facts (S : Finset (ℤ × ℤ)) :
    let F : Set ℝ := {r | ∃ c : ℝ × ℝ, ∀ p ∈ S,
      ((p.1 : ℝ) - c.1)^2 + ((p.2 : ℝ) - c.2)^2 ≤ r}
    F.Nonempty ∧ (S.Nonempty → 0 ≤ encR2 S) ∧
      (∀ r ∈ F, S.Nonempty → encR2 S ≤ r) ∧
      (∀ r : ℝ, (∀ t ∈ F, r ≤ t) → r ≤ encR2 S) := by
  let score (p : (ℤ × ℤ)) (c : ℝ × ℝ) : ℝ := (p.1 - c.1)^2 + (p.2 - c.2)^2
  let feasible (S : Finset (ℤ × ℤ)) : Set ℝ := {r | ∃ c, ∀ p ∈ S, score p c ≤ r}
  have score_nonneg (p : (ℤ × ℤ)) (c : ℝ × ℝ) : 0 ≤ score p c := by unfold score; positivity
  have feasible_some (S : Finset (ℤ × ℤ)) : (feasible S).Nonempty :=
    ⟨∑ p ∈ S, score p (0, 0), (0, 0), fun _p hp =>
      Finset.single_le_sum (fun q _ => score_nonneg q (0, 0)) hp⟩
  have feasible_nonneg {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      0 ≤ r := by
    obtain ⟨p, hp⟩ := hS
    obtain ⟨c, hc⟩ := h
    exact (score_nonneg p c).trans (hc p hp)

  have enc_nonneg {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : 0 ≤ encR2 S :=
    le_csInf (feasible_some S) fun _ h => feasible_nonneg hS h

  have enc_le {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      encR2 S ≤ r := csInf_le ⟨0, fun _ h => feasible_nonneg hS h⟩ h

  have enc_ge {S : Finset (ℤ × ℤ)} {r : ℝ} (h : ∀ t ∈ feasible S, r ≤ t) :
      r ≤ encR2 S := le_csInf (feasible_some S) h
  exact ⟨feasible_some S, fun h => enc_nonneg h, fun _ hr h => enc_le h hr,
    fun _ h => enc_ge h⟩

/-- The contest sets have all distances distinct and attain the indicated radii. -/
private theorem published_disks :
    (∃ S : Finset (ℤ × ℤ), S.card = 17 ∧ DistinctDists S ∧ encR2 S = 19720 / 121) ∧
    (∃ S : Finset (ℤ × ℤ), S.card = 18 ∧ DistinctDists S ∧ encR2 S = 5002 / 25) := by
  let before (p q : (ℤ × ℤ)) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  let beforeDecision (p q : (ℤ × ℤ)) : Decidable (before p q) := by unfold before; infer_instance
  let ordered (p q : (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := if before p q then (p, q) else (q, p)
  let edges (S : Finset (ℤ × ℤ)) := (S ×ˢ S).filter (fun t => before t.1 t.2)
  let labels (S : Finset (ℤ × ℤ)) := (edges S).image (fun t => sqDist t.1 t.2)

  -- Each edge is oriented lexicographically, so equal label counts certify distinct distances.
  have reverse_before {p q : (ℤ × ℤ)} (ne : p ≠ q) (h : ¬before p q) : before q p := by
    unfold before at *
    by_contra hh
    exact ne (Prod.ext (by omega) (by omega))

  have ordered_mem {S : Finset (ℤ × ℤ)} {p q : (ℤ × ℤ)} (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) :
      ordered p q ∈ edges S := by
    by_cases h : before p q
    · simp only [ordered, if_pos h]
      exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hp hq, h⟩
    · simp only [ordered, if_neg h]
      exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hq hp, reverse_before ne h⟩

  have ordered_dist (p q : (ℤ × ℤ)) : sqDist (ordered p q).1 (ordered p q).2 = sqDist p q := by
    unfold ordered
    split
    · rfl
    · dsimp [sqDist]; ring

  have distinct_of_count (S : Finset (ℤ × ℤ)) (h : (labels S).card = (edges S).card) :
      DistinctDists S := by
    have inj : Set.InjOn (fun t : (ℤ × ℤ) × (ℤ × ℤ) => sqDist t.1 t.2) (edges S) :=
      Finset.card_image_iff.mp h
    intro p hp q hq a ha b hb pq ab he
    have eqv : ordered p q = ordered a b :=
      inj (ordered_mem hp hq pq) (ordered_mem ha hb ab)
        ((ordered_dist p q).trans (he.trans (ordered_dist a b).symm))
    unfold ordered at eqv
    split at eqv <;> split at eqv <;> simp only [Prod.mk.injEq] at eqv <;> tauto

  let score (p : (ℤ × ℤ)) (c : ℝ × ℝ) : ℝ := (p.1 - c.1)^2 + (p.2 - c.2)^2
  let feasible (S : Finset (ℤ × ℤ)) : Set ℝ := {r | ∃ c, ∀ p ∈ S, score p c ≤ r}
  have enc_le {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      encR2 S ≤ r := (enclosure_facts S).2.2.1 r h hS
  have enc_ge {S : Finset (ℤ × ℤ)} {r : ℝ} (h : ∀ t ∈ feasible S, r ≤ t) :
      r ≤ encR2 S := (enclosure_facts S).2.2.2 r h

  let points17 : Finset (ℤ × ℤ) := {(0, 6), (0, 14), (1, 14), (2, 4), (5, 24), (8, 9), (9, 24), (10, 0), (10, 25), (13, 0), (14, 21), (16, 3), (16, 24), (17, 22), (21, 20), (22, 9), (23, 13)}

  have card17 : points17.card = 17 := by decide +kernel

  have distinct17 : DistinctDists points17 := distinct_of_count _ (by decide +kernel)

  have cover17 : (19720 / 121:ℝ) ∈ feasible points17 := by
    have certificate : ∀ p ∈ points17, (11 * p.1 - 117)^2 + (11 * p.2 - 138)^2 ≤ 19720 := by decide +kernel
    refine ⟨(117 / 11, 138 / 11), ?_⟩
    intro p hp
    have bound : (11 * (p.1:ℝ) - 117)^2 + (11 * (p.2:ℝ) - 138)^2 ≤ 19720 := by
      exact_mod_cast certificate p hp
    change ((p.1:ℝ) - 117 / 11)^2 + ((p.2:ℝ) - 138 / 11)^2 ≤ 19720 / 121
    nlinarith only [bound]

  have exact17 : encR2 points17 = 19720 / 121 := by
    apply le_antisymm (enc_le (Finset.card_pos.mp (by rw [card17]; decide)) cover17)
    apply enc_ge
    rintro r ⟨c, hc⟩
    have A := hc (5, 24) (by decide +kernel)
    have B := hc (13, 0) (by decide +kernel)
    have C := hc (21, 20) (by decide +kernel)
    have bound : 203 * score (5, 24) c + 221 * score (13, 0) c + 60 * score (21, 20) c ≤ 484 * r := by
      linarith only [A, B, C]
    -- The boundary points have positive weights with the displayed center as their mean.
    have moment : 203 * score (5, 24) c + 221 * score (13, 0) c + 60 * score (21, 20) c =
        484 * (19720 / 121 + (c.1 - 117 / 11)^2 + (c.2 - 138 / 11)^2) := by
      norm_num [score]
      ring
    rw [moment] at bound
    nlinarith only [bound, sq_nonneg (c.1 - 117 / 11), sq_nonneg (c.2 - 138 / 11)]

  let points18 : Finset (ℤ × ℤ) := {(0, 9), (0, 15), (1, 6), (1, 7), (3, 24), (5, 22), (6, 26), (8, 6), (11, 0), (15, 0), (15, 21), (17, 27), (18, 3), (23, 4), (23, 6), (25, 11), (25, 16), (26, 17)}

  have card18 : points18.card = 18 := by decide +kernel

  have distinct18 : DistinctDists points18 := distinct_of_count _ (by decide +kernel)

  have cover18 : (5002 / 25:ℝ) ∈ feasible points18 := by
    have certificate : ∀ p ∈ points18, (5 * p.1 - 64)^2 + (5 * p.2 - 69)^2 ≤ 5002 := by decide +kernel
    refine ⟨(64 / 5, 69 / 5), ?_⟩
    intro p hp
    have bound : (5 * (p.1:ℝ) - 64)^2 + (5 * (p.2:ℝ) - 69)^2 ≤ 5002 := by
      exact_mod_cast certificate p hp
    change ((p.1:ℝ) - 64 / 5)^2 + ((p.2:ℝ) - 69 / 5)^2 ≤ 5002 / 25
    nlinarith only [bound]

  have exact18 : encR2 points18 = 5002 / 25 := by
    apply le_antisymm (enc_le (Finset.card_pos.mp (by rw [card18]; decide)) cover18)
    apply enc_ge
    rintro r ⟨c, hc⟩
    have A := hc (1, 6) (by decide +kernel)
    have B := hc (3, 24) (by decide +kernel)
    have C := hc (23, 4) (by decide +kernel)
    have bound : 5 * score (1, 6) c + 122 * score (3, 24) c + 123 * score (23, 4) c ≤ 250 * r := by
      linarith only [A, B, C]
    -- The boundary points have positive weights with the displayed center as their mean.
    have moment : 5 * score (1, 6) c + 122 * score (3, 24) c + 123 * score (23, 4) c =
        250 * (5002 / 25 + (c.1 - 64 / 5)^2 + (c.2 - 69 / 5)^2) := by
      norm_num [score]
      ring
    rw [moment] at bound
    nlinarith only [bound, sq_nonneg (c.1 - 64 / 5), sq_nonneg (c.2 - 69 / 5)]
  exact ⟨⟨points17, card17, distinct17, exact17⟩, ⟨points18, card18, distinct18, exact18⟩⟩

/-- Open-disk containment is equivalent to integer-comparable side and circumradius tests. -/
private theorem triangle_criterion (a b c d R : ℝ) : (∃ x y : ℝ, x^2 + y^2 < R ∧ (x - a)^2 + (y - b)^2 < R ∧ (x - c)^2 + (y - d)^2 < R) ↔
    (let A := a^2 + b^2
  let B := c^2 + d^2
  let C := (a - c)^2 + (b - d)^2
  let D := a * c + b * d
  let K := a * d - b * c
  A < 4 * R ∧ B < 4 * R ∧ C < 4 * R ∧ (D ≤ 0 ∨ A ≤ D ∨ B ≤ D ∨ A * B * C < 4 * R * K^2)) := by
  let A := a^2 + b^2
  let B := c^2 + d^2
  let C := (a - c)^2 + (b - d)^2
  let D := a * c + b * d
  let K := a * d - b * c
  let U := d * A - b * B
  let V := a * B - c * A
  have An : 0 ≤ A := by dsimp [A]; positivity
  have Bn : 0 ≤ B := by dsimp [B]; positivity
  have Cn : 0 ≤ C := by dsimp [C]; positivity
  have delta : K^2 = A * B - D^2 := by unfold K A B D; ring
  have side : C = A + B - 2 * D := by unfold C A B D; ring
  have detPos (hp : 0 < D) (hq : D < A) (hr : D < B) : 0 < K^2 := by
    have : 0 < (A - D) * B + D * (B - D) :=
      add_pos (mul_pos (sub_pos.mpr hq) (hp.trans hr)) (mul_pos hp (sub_pos.mpr hr))
    nlinarith only [this, delta]
  change (∃ x y : ℝ, x^2 + y^2 < R ∧ (x - a)^2 + (y - b)^2 < R ∧ (x - c)^2 + (y - d)^2 < R) ↔ A < 4 * R ∧ B < 4 * R ∧ C < 4 * R ∧
    (D ≤ 0 ∨ A ≤ D ∨ B ≤ D ∨ A * B * C < 4 * R * K^2)
  constructor
  · rintro ⟨x, y, p, q, r⟩
    have hA : A < 4 * R := by
      dsimp [A]; nlinarith only [p, q, sq_nonneg (2 * x - a), sq_nonneg (2 * y - b)]
    have hB : B < 4 * R := by
      dsimp [B]; nlinarith only [p, r, sq_nonneg (2 * x - c), sq_nonneg (2 * y - d)]
    have hC : C < 4 * R := by
      dsimp [C]; nlinarith only [q, r, sq_nonneg (2 * x - a - c), sq_nonneg (2 * y - b - d)]
    refine ⟨hA, hB, hC, ?_⟩
    by_cases hp : D ≤ 0
    · exact Or.inl hp
    by_cases hq : A ≤ D
    · exact Or.inr (Or.inl hq)
    by_cases hr : B ≤ D
    · exact Or.inr (Or.inr (Or.inl hr))
    right; right; right
    have dp := lt_of_not_ge hp
    have dq := lt_of_not_ge hq
    have dr := lt_of_not_ge hr
    -- Twice the squared determinant is the common barycentric denominator.
    let P := D * C
    let Q := B * (A - D)
    let W := A * (B - D)
    have pn : 0 ≤ P := mul_nonneg dp.le Cn
    have qn : 0 < Q := mul_pos (dp.trans dr) (sub_pos.mpr dq)
    have wn : 0 ≤ W := mul_nonneg An (sub_nonneg.mpr dr.le)
    have sum : P + Q + W = 2 * K^2 := by
      unfold P Q W
      rw [side, delta]
      ring
    have moment : 2 * (P * (x^2 + y^2) + Q * ((x - a)^2 + (y - b)^2) + W * ((x - c)^2 + (y - d)^2)) =
        A * B * C + (2 * K * x - U)^2 + (2 * K * y - V)^2 := by
      dsimp [P, Q, W, U, V, K, A, B, C, D]
      ring
    have bound := add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left p.le pn) (mul_lt_mul_of_pos_left q qn))
      (mul_le_mul_of_nonneg_left r.le wn)
    have rhs : P * R + Q * R + W * R = 2 * K^2 * R := by rw [←sum]; ring
    nlinarith only [bound, rhs, moment, sq_nonneg (2 * K * x - U), sq_nonneg (2 * K * y - V)]
  · rintro ⟨hA, hB, hC, alt⟩
    by_cases hp : D ≤ 0
    · refine ⟨(a + c) / 2, (b + d) / 2, ?_⟩
      dsimp [C] at hC
      dsimp [D] at hp
      constructor
      · nlinarith only [hC, hp]
      · constructor <;> nlinarith only [hC]
    by_cases hq : A ≤ D
    · refine ⟨c / 2, d / 2, ?_⟩
      dsimp [B] at hB
      dsimp [A, D] at hq
      constructor
      · nlinarith only [hB]
      · constructor <;> nlinarith only [hB, hq]
    by_cases hr : B ≤ D
    · refine ⟨a / 2, b / 2, ?_⟩
      dsimp [A] at hA
      dsimp [B, D] at hr
      constructor
      · nlinarith only [hA]
      · constructor <;> nlinarith only [hA, hr]
    -- In the remaining case the circumcenter has coordinates U/(2K), V/(2K).
    have acute := alt.resolve_left hp |>.resolve_left hq |>.resolve_left hr
    have dk := detPos (lt_of_not_ge hp) (lt_of_not_ge hq) (lt_of_not_ge hr)
    have kn : K ≠ 0 := fun h => by rw [h] at dk; norm_num at dk
    let x := U / (2 * K)
    let y := V / (2 * K)
    have eqn (s t : ℝ) (eqpoly : (U - 2 * K * s)^2 + (V - 2 * K * t)^2 = A * B * C) :
        (x - s)^2 + (y - t)^2 < R := by
      have E : 4 * K^2 * ((x - s)^2 + (y - t)^2) = A * B * C := by
        rw [←eqpoly]
        dsimp [x, y]
        field_simp [kn]
        ring
      apply (lt_of_mul_lt_mul_left (a:=4 * K^2) (by
        simpa only [E, mul_assoc, mul_comm R, mul_left_comm] using acute) (by positivity))
    refine ⟨x, y, ?_, ?_, ?_⟩
    · simpa using eqn 0 0 (by dsimp [U, V, K, A, B, C]; ring)
    · exact eqn a b (by dsimp [U, V, K, A, B, C]; ring)
    · exact eqn c d (by dsimp [U, V, K, A, B, C]; ring)

private theorem coordinate_cap (k : ℤ) (k0 : 0 ≤ k) (c x y : ℝ) (X Y : ℤ)
    (R : ℝ) (cap : 4 * R ≤ ((k:ℝ) + 1)^2)
    (hX : ((X:ℝ) - c)^2 + x^2 < R) (hY : ((Y:ℝ) - c)^2 + y^2 < R) : X - Y ≤ k := by
  by_contra! h
  have diff : (k:ℝ) + 1 ≤ X - Y := by exact_mod_cast (show k + 1 ≤ X - Y by omega)
  have kp : (0:ℝ) ≤ (k:ℝ) + 1 := by exact_mod_cast (show 0 ≤ k + 1 by omega)
  have ds := sq_le_sq' (by linarith : -((X:ℝ) - Y) ≤ (k:ℝ) + 1) diff
  nlinarith only [ds, hX, hY, cap, sq_nonneg ((X:ℝ) + Y - 2 * c), sq_nonneg x, sq_nonneg y]

/-- All configurations fitting more tightly translate into one of the finite subsets. -/
private theorem minimum_criterion (k L N : ℤ) (n : ℕ) (n3 : 3 ≤ n)
    (hn : 0 < N) (k0 : 0 ≤ k) (cap : 4 * ((L:ℝ) / N) ≤ ((k:ℝ) + 1)^2)
    (known : ∃ S : Finset (ℤ × ℤ), S.card = n ∧ DistinctDists S ∧ encR2 S = (L:ℝ) / N)
    (ex : ∀ S ∈ ((Finset.Icc (0 : ℤ) k) ×ˢ (Finset.Icc (0 : ℤ) k)).powersetCard n,
    DistinctDists S → ¬ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    let a := q.1 - p.1
    let b := q.2 - p.2
    let c := r.1 - p.1
    let d := r.2 - p.2
    let A := a^2 + b^2
    let B := c^2 + d^2
    let C := (a - c)^2 + (b - d)^2
    let D := a * c + b * d
    let K := a * d - b * c
    A * N < 4 * L ∧ B * N < 4 * L ∧ C * N < 4 * L ∧
      (D ≤ 0 ∨ A ≤ D ∨ B ≤ D ∨ A * B * C * N < 4 * L * K^2)) : minR2 n = (L:ℝ) / N := by
  let score (p : (ℤ × ℤ)) (c : ℝ × ℝ) : ℝ := (p.1 - c.1)^2 + (p.2 - c.2)^2
  let feasible (S : Finset (ℤ × ℤ)) : Set ℝ := {r | ∃ c, ∀ p ∈ S, score p c ≤ r}
  have feasible_some (S : Finset (ℤ × ℤ)) : (feasible S).Nonempty := (enclosure_facts S).1
  have enc_nonneg {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : 0 ≤ encR2 S :=
    (enclosure_facts S).2.1 hS
  have enc_le {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      encR2 S ≤ r := (enclosure_facts S).2.2.1 r h hS

  have minimum_le {n : ℕ} (pos : 0 < n) {S : Finset (ℤ × ℤ)} (card : S.card = n)
      (dist : DistinctDists S) : minR2 n ≤ encR2 S := by
    apply csInf_le (s := {r : ℝ | ∃ T : Finset (ℤ × ℤ), T.card = n ∧ DistinctDists T ∧ encR2 T = r})
    · refine ⟨0, ?_⟩
      rintro x ⟨T, ht, _, rfl⟩
      exact enc_nonneg (Finset.card_pos.mp (ht ▸ pos))
    · exact ⟨S, card, dist, rfl⟩

  let Fits (S : Finset (ℤ × ℤ)) (R : ℝ) : Prop := ∃ c, ∀ p ∈ S, score p c < R

  let box (k : ℤ) : Finset (ℤ × ℤ) := Finset.Icc 0 k ×ˢ Finset.Icc 0 k

  have enc_lt_iff {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (R : ℝ) :
      encR2 S < R ↔ Fits S R := by
    constructor
    · intro h
      obtain ⟨r, ⟨c, hc⟩, lt⟩ := exists_lt_of_csInf_lt (feasible_some S) h
      exact ⟨c, fun p hp => (hc p hp).trans_lt lt⟩
    · rintro ⟨c, hc⟩
      let D := S.image (fun p => score p c)
      have dn : D.Nonempty := hS.image _
      obtain ⟨p, hp, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem D dn)
      apply lt_of_le_of_lt (enc_le hS (r:=D.max' dn) ⟨c, fun q hq =>
        Finset.le_max' D _ (Finset.mem_image_of_mem _ hq)⟩)
      rw [←hmax]
      exact hc p hp

  let shift (u : (ℤ × ℤ)) : (ℤ × ℤ) ↪ (ℤ × ℤ) := ⟨fun p => (p.1 - u.1, p.2 - u.2), by
      intro p q h
      have h1 : p.1 - u.1 = q.1 - u.1 := congrArg Prod.fst h
      have h2 : p.2 - u.2 = q.2 - u.2 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)⟩

  have shift_apply (u p : (ℤ × ℤ)) : shift u p = (p.1 - u.1, p.2 - u.2) := rfl

  have shift_dist (u p q : (ℤ × ℤ)) : sqDist (shift u p) (shift u q) = sqDist p q := by
    simp only [shift_apply, sqDist]
    ring

  have shift_distinct {S : Finset (ℤ × ℤ)} (dist : DistinctDists S) (u : (ℤ × ℤ)) :
      DistinctDists (S.map (shift u)) := by
    rintro _ hp _ hq _ ha _ hb
    obtain ⟨p, origp, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q, origq, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨a, origa, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b, origb, rfl⟩ := Finset.mem_map.mp hb
    rw [shift_dist, shift_dist]
    intro ne1 ne2 eqn
    rcases dist p origp q origq a origa b origb (fun h => ne1 (congrArg _ h)) (fun h => ne2 (congrArg _ h)) eqn with h | h
    · exact Or.inl ⟨congrArg _ h.1, congrArg _ h.2⟩
    · exact Or.inr ⟨congrArg _ h.1, congrArg _ h.2⟩

  have shift_fits {S : Finset (ℤ × ℤ)} {R : ℝ} (fit : Fits S R) (u : (ℤ × ℤ)) :
      Fits (S.map (shift u)) R := by
    obtain ⟨c, hc⟩ := fit
    refine ⟨(c.1 - u.1, c.2 - u.2), ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    have e : score (shift u p) (c.1 - u.1, c.2 - u.2) = score p c := by
      simp only [shift_apply, score, Int.cast_sub]
      ring
    rw [e]
    exact hc p hp

  -- Translate each coordinate minimum to zero without changing any pairwise distance.
  have reduce_box {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (dist : DistinctDists S)
      {R : ℝ} (fit : Fits S R) (k : ℤ) (k0 : 0 ≤ k) (cap : 4 * R ≤ ((k:ℝ) + 1)^2) :
      ∃ T ⊆ box k, T.card = S.card ∧ DistinctDists T ∧ Fits T R := by
    let X := S.image Prod.fst
    let Y := S.image Prod.snd
    have hx : X.Nonempty := hS.image _
    have hy : Y.Nonempty := hS.image _
    let u : (ℤ × ℤ) := (X.min' hx, Y.min' hy)
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (Finset.min'_mem X hx)
    obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp (Finset.min'_mem Y hy)
    refine ⟨S.map (shift u), ?_, Finset.card_map _, shift_distinct dist _, shift_fits fit _⟩
    obtain ⟨c, hc⟩ := fit
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hv
    have xmin : u.1 ≤ p.1 := Finset.min'_le X _ (Finset.mem_image_of_mem _ hp)
    have ymin : u.2 ≤ p.2 := Finset.min'_le Y _ (Finset.mem_image_of_mem _ hp)
    have dx : p.1 - a.1 ≤ k := coordinate_cap k k0 c.1 (p.2 - c.2) (a.2 - c.2) p.1 a.1 R cap
      (hc p hp) (hc a ha)
    have dy : p.2 - b.2 ≤ k := coordinate_cap k k0 c.2 (p.1 - c.1) (b.1 - c.1) p.2 b.2 R cap
      (by simpa only [score, add_comm] using hc p hp) (by simpa only [score, add_comm] using hc b hb)
    apply Finset.mem_product.mpr
    change p.1 - u.1 ∈ Finset.Icc 0 k ∧ p.2 - u.2 ∈ Finset.Icc 0 k
    have ex : a.1 = u.1 := hax
    have ey : b.2 = u.2 := hby
    simp only [Finset.mem_Icc]
    omega

  let ThreeFits (a b c d R : ℝ) : Prop :=
    ∃ x y : ℝ, x^2 + y^2 < R ∧ (x - a)^2 + (y - b)^2 < R ∧ (x - c)^2 + (y - d)^2 < R

  let ThreeTest (a b c d R : ℝ) : Prop :=
    let A := a^2 + b^2
    let B := c^2 + d^2
    let C := (a - c)^2 + (b - d)^2
    let D := a * c + b * d
    let K := a * d - b * c
    A < 4 * R ∧ B < 4 * R ∧ C < 4 * R ∧ (D ≤ 0 ∨ A ≤ D ∨ B ≤ D ∨ A * B * C < 4 * R * K^2)
  have three_test_iff (a b c d R : ℝ) : ThreeFits a b c d R ↔ ThreeTest a b c d R :=
    triangle_criterion a b c d R

  let IntegerTest (a b c d L N : ℤ) : Prop :=
    let A := a^2 + b^2
    let B := c^2 + d^2
    let C := (a - c)^2 + (b - d)^2
    let D := a * c + b * d
    let K := a * d - b * c
    A * N < 4 * L ∧ B * N < 4 * L ∧ C * N < 4 * L ∧
      (D ≤ 0 ∨ A ≤ D ∨ B ≤ D ∨ (A * B * C) * N < 4 * L * K^2)

  let tripleOK (p q r : (ℤ × ℤ)) (L N : ℤ) : Prop :=
    IntegerTest (q.1 - p.1) (q.2 - p.2) (r.1 - p.1) (r.2 - p.2) L N

  have scale_test (a b c d L N : ℤ) (hn : 0 < N) :
      ThreeTest a b c d ((L:ℝ) / N) ↔ IntegerTest a b c d L N := by
    have npos : (0:ℝ) < N := by exact_mod_cast hn
    have scale (z v : ℤ) : (z:ℝ) < 4 * ((L:ℝ) / N) * v ↔ z * N < 4 * L * v := by
      rw [show 4 * ((L:ℝ) / N) * v = (4 * L * v) / N by ring, lt_div_iff₀ npos]
      exact_mod_cast Iff.rfl
    have small (z : ℤ) : (z:ℝ) < 4 * ((L:ℝ) / N) ↔ z * N < 4 * L := by simpa using scale z 1
    unfold ThreeTest IntegerTest
    simp only [←Int.cast_pow, ←Int.cast_add, ←Int.cast_sub, ←Int.cast_mul, Int.cast_le,
      Int.cast_nonpos, small, scale]

  have triple_fits_iff (p q r : (ℤ × ℤ)) (L N : ℤ) (hn : 0 < N) :
      Fits {p, q, r} ((L:ℝ) / N) ↔ tripleOK p q r L N := by
    unfold tripleOK
    rw [←scale_test _ _ _ _ _ _ hn, ←three_test_iff]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s.1 - p.1, s.2 - p.2, ?_, ?_, ?_⟩
      · have h := hs p (by simp)
        unfold score at h
        nlinarith only [h]
      · have h := hs q (by simp)
        unfold score at h
        push_cast
        nlinarith only [h]
      · have h := hs r (by simp)
        unfold score at h
        push_cast
        nlinarith only [h]
    · rintro ⟨x, y, hp, hq, hr⟩
      push_cast at hq hr
      refine ⟨(x + p.1, y + p.2), ?_⟩
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> dsimp [score] <;> nlinarith only [hp, hq, hr]

  have disk_convex (p : (ℤ × ℤ)) (R : ℝ) :
      Convex ℝ {c : ℝ × ℝ | score p c < R} := by
    intro c hc d hd a b ha hb hab
    change score p c < R at hc
    change score p d < R at hd
    change score p (a • c + b • d) < R
    have sq : score p (a • c + b • d) = a * score p c + b * score p d -
        a * b * ((c.1 - d.1)^2 + (c.2 - d.2)^2) := by
      have beq : b = 1 - a := by linarith
      subst b
      dsimp [score]
      ring
    rw [sq]
    have nn : 0 ≤ a * b * ((c.1 - d.1)^2 + (c.2 - d.2)^2) := by positivity
    have hR : a * R + b * R = R := by rw [←add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with h | h
    · have one : b = 1 := by linarith
      rw [←h, one]
      simpa using hd
    · linarith only [nn, hR, mul_lt_mul_of_pos_left hc h, mul_le_mul_of_nonneg_left hd.le hb]

  -- Apply Helly to the family of open disks of possible centers.
  have all_triples_iff {S : Finset (ℤ × ℤ)} (n : 3 ≤ S.card) (L N : ℤ) (hn : 0 < N) :
      Fits S ((L:ℝ) / N) ↔ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, tripleOK p q r L N := by
    let R := (L:ℝ) / N
    let F (p : (ℤ × ℤ)) := {c : ℝ × ℝ | score p c < R}
    constructor
    · rintro ⟨c, hc⟩ p hp q hq r hr
      apply (triple_fits_iff p q r L N hn).mp
      refine ⟨c, ?_⟩
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      exacts [hc _ hp, hc _ hq, hc _ hr]
    · intro h
      have dim : Module.finrank ℝ (ℝ×ℝ) + 1 = 3 := by simp [Module.finrank_prod]
      have part (I : Finset (ℤ × ℤ)) (sub : I ⊆ S) (card : I.card = Module.finrank ℝ (ℝ×ℝ) + 1) :
          (⋂ p ∈ I, F p).Nonempty := by
        obtain ⟨p, q, r, _, _, _, rfl⟩ := Finset.card_eq_three.mp (card.trans dim)
        have fits := (triple_fits_iff p q r L N hn).mpr
          (h p (sub (by simp)) q (sub (by simp)) r (sub (by simp)))
        obtain ⟨c, hc⟩ := fits
        exact ⟨c, mem_iInter₂.mpr hc⟩
      obtain ⟨c, hc⟩ := Convex.helly_theorem (s:=S) (F:=F) (dim.symm ▸ n) (fun p _ => disk_convex p R) part
      have each : ∀ p ∈ S, c ∈ F p := mem_iInter₂.mp hc
      exact ⟨c, each⟩

  obtain ⟨S0, h0, d0, e0⟩ := known
  have pos : 0 < n := by omega
  apply le_antisymm ((minimum_le pos h0 d0).trans e0.le)
  apply le_csInf (s:={r : ℝ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧ DistinctDists S ∧ encR2 S = r})
    ⟨encR2 S0, S0, h0, d0, rfl⟩
  rintro t ⟨S, card, dist, rfl⟩
  by_contra! lt
  have nonempty : S.Nonempty := Finset.card_pos.mp (card ▸ pos)
  obtain ⟨T, sub, hT, dT, fT⟩ := reduce_box nonempty dist ((enc_lt_iff nonempty _).mp lt) k k0 cap
  have ct := hT.trans card
  exact ex T (Finset.mem_powersetCard.mpr ⟨sub, ct⟩) dT
    ((all_triples_iff (ct ▸ n3) L N hn).mp fT)

/-- No strict improvement for 17 points in the normalized square. -/
def H1 : Prop :=
  ∀ S ∈ ((Finset.Icc (0 : ℤ) 25) ×ˢ (Finset.Icc (0 : ℤ) 25)).powersetCard 17,
    DistinctDists S → ¬ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    let a := q.1 - p.1
    let b := q.2 - p.2
    let c := r.1 - p.1
    let d := r.2 - p.2
    let A := a^2 + b^2
    let B := c^2 + d^2
    let C := (a - c)^2 + (b - d)^2
    let D := a * c + b * d
    let K := a * d - b * c
    A * 121 < 4 * 19720 ∧ B * 121 < 4 * 19720 ∧ C * 121 < 4 * 19720 ∧
      (D ≤ 0 ∨ A ≤ D ∨ B ≤ D ∨ A * B * C * 121 < 4 * 19720 * K^2)

/-- No strict improvement for 18 points in the normalized square. -/
def H2 : Prop :=
  ∀ S ∈ ((Finset.Icc (0 : ℤ) 28) ×ˢ (Finset.Icc (0 : ℤ) 28)).powersetCard 18,
    DistinctDists S → ¬ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    let a := q.1 - p.1
    let b := q.2 - p.2
    let c := r.1 - p.1
    let d := r.2 - p.2
    let A := a^2 + b^2
    let B := c^2 + d^2
    let C := (a - c)^2 + (b - d)^2
    let D := a * c + b * d
    let K := a * d - b * c
    A * 25 < 4 * 5002 ∧ B * 25 < 4 * 5002 ∧ C * 25 < 4 * 5002 ∧
      (D ≤ 0 ∨ A ≤ D ∨ B ≤ D ∨ A * B * C * 25 < 4 * 5002 * K^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a193555.main := by
  intro h17 h18
  exact ⟨minimum_criterion 25 19720 121 17 (by decide) (by decide) (by decide) (by norm_num)
    published_disks.1 h17,
    minimum_criterion 28 5002 25 18 (by decide) (by decide) (by decide) (by norm_num)
    published_disks.2 h18⟩

end OMA.R_oeis_a193555_R1
