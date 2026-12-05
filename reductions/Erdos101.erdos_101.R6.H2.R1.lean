import OMAReductions.R_Erdos101_erdos_101_R6

/-!
# Four-partite dual arrangement partitioning and concurrent line-quadruple geometry

Reduces `Erdos101.erdos_101.R6.H2` within the dual line-arrangement framework by
passing to a 4-partite rainbow concurrency family `A0, A1, A2, A3 ⊆ A` and extracting
an explicit finite set `R ⊆ A0 × A1 × A2 × A3` of concurrent dual line-quadruples.

Unconditionally proved below:
1. Unique dual intersection and slope separation (`dual_two_lines_unique_inter`):
   any two distinct dual lines `q 1 = a 0 * q 0 - a 1` and `q 1 = b 0 * q 0 - b 1`
   meeting at a point `q` have distinct slopes `a 0 ≠ b 0` and uniquely determine `q`
   via `q 0 = (a 1 - b 1) / (a 0 - b 0)` and `q 1 = (a 0 * b 1 - b 0 * a 1) / (a 0 - b 0)`.
2. Dual 3-line concurrency determinant (`dual_three_lines_det_zero`):
   three dual lines `a, b, c` meeting at a common point satisfy
   `(b 0 - a 0) * (c 1 - a 1) = (c 0 - a 0) * (b 1 - a 1)`.
3. Exact 4-partite dual quadruple bijection and full six-pair injectivity
   (`dual_quadruples_pair_inj`): every 4-partite rainbow vertex `q ∈ Q'` yields a unique
   quadruple `(a0, a1, a2, a3) ∈ A0 × A1 × A2 × A3` with pairwise-distinct slopes, and
   any two coordinates `(a_i, a_j)` uniquely determine both `q` and the full quadruple.

This splits `OMA.R_Erdos101_erdos_101_R6.H2` into:
- `H1`: 4-partite rainbow partitioning of dense 4-fold dual concurrency vertices;
- `H2`: sparsity of 4-partite concurrent dual line-quadruple systems with six-pair injectivity.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Four-partite rainbow partitioning of dual 4-fold concurrency vertices: given a finite
dual line arrangement `A` with no 5 concurrent and `≥ η |A|^2` four-fold concurrency
vertices `Q`, extract four pairwise-disjoint sub-arrangements `A0, A1, A2, A3 ⊆ A` and
`Q' ⊆ Q` with `|Q'| ≥ c |A|^2` such that every `q ∈ Q'` lies on exactly one dual line
from each `Ai`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A Q : Finset ℝ²), N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      η * (A.card : ℝ) ^ 2 ≤ Q.card →
      ∃ A0 A1 A2 A3 Q' : Finset ℝ²,
        A0 ⊆ A ∧ A1 ⊆ A ∧ A2 ⊆ A ∧ A3 ⊆ A ∧ Q' ⊆ Q ∧
        Disjoint A0 A1 ∧ Disjoint A0 A2 ∧ Disjoint A0 A3 ∧
        Disjoint A1 A2 ∧ Disjoint A1 A3 ∧ Disjoint A2 A3 ∧
        c * (A.card : ℝ) ^ 2 ≤ Q'.card ∧
        ∀ q ∈ Q',
          (A0.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
          (A1.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
          (A2.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
          (A3.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1

/-- Sparsity of 4-partite concurrent dual line-quadruple systems: no sufficiently large
arrangement `A` with no 5 dual lines concurrent admits four pairwise-disjoint parts
`A0, A1, A2, A3 ⊆ A` supporting `≥ c |A|^2` concurrent line-quadruples with distinct
slopes and all six pair projections injective. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ (A A0 A1 A2 A3 : Finset ℝ²), N ≤ A.card →
      A0 ⊆ A → A1 ⊆ A → A2 ⊆ A → A3 ⊆ A →
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      ∀ R : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ r ∈ R, r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
          r.1 0 ≠ r.2.1 0 ∧ r.1 0 ≠ r.2.2.1 0 ∧ r.1 0 ≠ r.2.2.2 0 ∧
          r.2.1 0 ≠ r.2.2.1 0 ∧ r.2.1 0 ≠ r.2.2.2 0 ∧ r.2.2.1 0 ≠ r.2.2.2 0 ∧
          ∃ q : ℝ², q 1 = r.1 0 * q 0 - r.1 1 ∧ q 1 = r.2.1 0 * q 0 - r.2.1 1 ∧
            q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1 ∧ q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1) →
        (∀ r ∈ R, ∀ s ∈ R, (r.1 = s.1 ∧ r.2.1 = s.2.1) ∨ (r.1 = s.1 ∧ r.2.2.1 = s.2.2.1) ∨
          (r.1 = s.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1) ∨
          (r.2.1 = s.2.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) →
          r = s) →
        (R.card : ℝ) < c * (A.card : ℝ) ^ 2

/-- Two distinct dual lines meeting at a point `q` have distinct slopes and uniquely
determine both coordinates of `q`. -/
theorem dual_two_lines_unique_inter {a b q : ℝ²} (hab : a ≠ b)
    (ha : q 1 = a 0 * q 0 - a 1) (hb : q 1 = b 0 * q 0 - b 1) :
    a 0 ≠ b 0 ∧
    q 0 = (a 1 - b 1) / (a 0 - b 0) ∧
    q 1 = (b 0 * a 1 - a 0 * b 1) / (a 0 - b 0) := by
  have hslope : a 0 ≠ b 0 := by
    intro h0
    rw [h0] at ha
    have h1 : a 1 = b 1 := by linarith
    apply hab
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hden : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr hslope
  have hq0 : q 0 = (a 1 - b 1) / (a 0 - b 0) := by
    rw [eq_div_iff hden]
    linarith
  have hq1 : q 1 = (b 0 * a 1 - a 0 * b 1) / (a 0 - b 0) := by
    rw [ha, hq0]
    field_simp [hden]
    ring
  exact ⟨hslope, hq0, hq1⟩

lemma ne_of_disjoint {U V : Finset ℝ²} (h : Disjoint U V) {x y : ℝ²}
    (hx : x ∈ U) (hy : y ∈ V) : x ≠ y :=
  fun heq => Finset.disjoint_left.mp h hx (heq ▸ hy)

/-- Any two distinct dual lines intersect in at most one point. -/
theorem dual_two_lines_inter_eq {a b q1 q2 : ℝ²} (hab : a ≠ b)
    (ha1 : q1 1 = a 0 * q1 0 - a 1) (hb1 : q1 1 = b 0 * q1 0 - b 1)
    (ha2 : q2 1 = a 0 * q2 0 - a 1) (hb2 : q2 1 = b 0 * q2 0 - b 1) :
    q1 = q2 := by
  have h1 := dual_two_lines_unique_inter hab ha1 hb1
  have h2 := dual_two_lines_unique_inter hab ha2 hb2
  ext i
  fin_cases i
  · exact h1.2.1.trans h2.2.1.symm
  · exact h1.2.2.trans h2.2.2.symm

/-- Three dual lines meeting at a common point satisfy the exact dual concurrency
determinant identity `(b 0 - a 0) * (c 1 - a 1) = (c 0 - a 0) * (b 1 - a 1)`. -/
theorem dual_three_lines_det_zero {a b c q : ℝ²}
    (ha : q 1 = a 0 * q 0 - a 1) (hb : q 1 = b 0 * q 0 - b 1) (hc : q 1 = c 0 * q 0 - c 1) :
    (b 0 - a 0) * (c 1 - a 1) = (c 0 - a 0) * (b 1 - a 1) := by
  have hba : b 1 - a 1 = (b 0 - a 0) * q 0 := by linarith
  have hca : c 1 - a 1 = (c 0 - a 0) * q 0 := by linarith
  rw [hba, hca]
  ring

lemma exists_unique_of_card_eq_one {U : Finset ℝ²} {P : ℝ² → Prop}
    (h : (U.filter P).card = 1) : ∃! a, a ∈ U ∧ P a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  refine ⟨a, ?_, ?_⟩
  · exact Finset.mem_filter.mp (ha.symm ▸ Finset.mem_singleton_self a)
  · intro b hb
    have hm : b ∈ U.filter P := Finset.mem_filter.mpr hb
    rw [ha, Finset.mem_singleton] at hm
    exact hm

/-- Every 4-partite rainbow dual concurrency vertex `q` determines a unique quadruple
`(a0, a1, a2, a3) ∈ A0 × A1 × A2 × A3` of dual lines through `q`. -/
theorem dual_quadruple_unique {A0 A1 A2 A3 : Finset ℝ²} {q : ℝ²}
    (h0 : (A0.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1)
    (h1 : (A1.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1)
    (h2 : (A2.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1)
    (h3 : (A3.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1) :
    ∃! r : ℝ² × ℝ² × ℝ² × ℝ²,
      r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
      q 1 = r.1 0 * q 0 - r.1 1 ∧ q 1 = r.2.1 0 * q 0 - r.2.1 1 ∧
      q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1 ∧ q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1 := by
  obtain ⟨a0, ⟨ha0, hq0⟩, hu0⟩ := exists_unique_of_card_eq_one h0
  obtain ⟨a1, ⟨ha1, hq1⟩, hu1⟩ := exists_unique_of_card_eq_one h1
  obtain ⟨a2, ⟨ha2, hq2⟩, hu2⟩ := exists_unique_of_card_eq_one h2
  obtain ⟨a3, ⟨ha3, hq3⟩, hu3⟩ := exists_unique_of_card_eq_one h3
  refine ⟨(a0, a1, a2, a3), ⟨ha0, ha1, ha2, ha3, hq0, hq1, hq2, hq3⟩, ?_⟩
  rintro ⟨b0, b1, b2, b3⟩ ⟨hb0, hb1, hb2, hb3, hbq0, hbq1, hbq2, hbq3⟩
  have e0 : b0 = a0 := hu0 b0 ⟨hb0, hbq0⟩
  have e1 : b1 = a1 := hu1 b1 ⟨hb1, hbq1⟩
  have e2 : b2 = a2 := hu2 b2 ⟨hb2, hbq2⟩
  have e3 : b3 = a3 := hu3 b3 ⟨hb3, hbq3⟩
  simp [e0, e1, e2, e3]

/-- Full six-pair injectivity for 4-partite concurrent dual line-quadruples. -/
theorem dual_quadruples_pair_inj {A0 A1 A2 A3 : Finset ℝ²}
    (d01 : Disjoint A0 A1) (d02 : Disjoint A0 A2) (d03 : Disjoint A0 A3)
    (d12 : Disjoint A1 A2) (d13 : Disjoint A1 A3) (d23 : Disjoint A2 A3)
    {q1 q2 : ℝ²}
    (h01 : (A0.filter (fun a => q1 1 = a 0 * q1 0 - a 1)).card = 1)
    (h11 : (A1.filter (fun a => q1 1 = a 0 * q1 0 - a 1)).card = 1)
    (h21 : (A2.filter (fun a => q1 1 = a 0 * q1 0 - a 1)).card = 1)
    (h31 : (A3.filter (fun a => q1 1 = a 0 * q1 0 - a 1)).card = 1)
    {r s : ℝ² × ℝ² × ℝ² × ℝ²}
    (hr : r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
      q1 1 = r.1 0 * q1 0 - r.1 1 ∧ q1 1 = r.2.1 0 * q1 0 - r.2.1 1 ∧
      q1 1 = r.2.2.1 0 * q1 0 - r.2.2.1 1 ∧ q1 1 = r.2.2.2 0 * q1 0 - r.2.2.2 1)
    (hs : s.1 ∈ A0 ∧ s.2.1 ∈ A1 ∧ s.2.2.1 ∈ A2 ∧ s.2.2.2 ∈ A3 ∧
      q2 1 = s.1 0 * q2 0 - s.1 1 ∧ q2 1 = s.2.1 0 * q2 0 - s.2.1 1 ∧
      q2 1 = s.2.2.1 0 * q2 0 - s.2.2.1 1 ∧ q2 1 = s.2.2.2 0 * q2 0 - s.2.2.2 1)
    (hpair : (r.1 = s.1 ∧ r.2.1 = s.2.1) ∨ (r.1 = s.1 ∧ r.2.2.1 = s.2.2.1) ∨
      (r.1 = s.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1) ∨
      (r.2.1 = s.2.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2)) :
    r = s := by
  have hqeq : q1 = q2 := by
    rcases hpair with ⟨e0, e1⟩ | ⟨e0, e2⟩ | ⟨e0, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e3⟩ | ⟨e2, e3⟩
    · exact dual_two_lines_inter_eq (ne_of_disjoint d01 hr.1 hr.2.1)
        hr.2.2.2.2.1 hr.2.2.2.2.2.1 (e0 ▸ hs.2.2.2.2.1) (e1 ▸ hs.2.2.2.2.2.1)
    · exact dual_two_lines_inter_eq (ne_of_disjoint d02 hr.1 hr.2.2.1)
        hr.2.2.2.2.1 hr.2.2.2.2.2.2.1 (e0 ▸ hs.2.2.2.2.1) (e2 ▸ hs.2.2.2.2.2.2.1)
    · exact dual_two_lines_inter_eq (ne_of_disjoint d03 hr.1 hr.2.2.2.1)
        hr.2.2.2.2.1 hr.2.2.2.2.2.2.2 (e0 ▸ hs.2.2.2.2.1) (e3 ▸ hs.2.2.2.2.2.2.2)
    · exact dual_two_lines_inter_eq (ne_of_disjoint d12 hr.2.1 hr.2.2.1)
        hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 (e1 ▸ hs.2.2.2.2.2.1) (e2 ▸ hs.2.2.2.2.2.2.1)
    · exact dual_two_lines_inter_eq (ne_of_disjoint d13 hr.2.1 hr.2.2.2.1)
        hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2 (e1 ▸ hs.2.2.2.2.2.1) (e3 ▸ hs.2.2.2.2.2.2.2)
    · exact dual_two_lines_inter_eq (ne_of_disjoint d23 hr.2.2.1 hr.2.2.2.1)
        hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2 (e2 ▸ hs.2.2.2.2.2.2.1) (e3 ▸ hs.2.2.2.2.2.2.2)
  subst hqeq
  obtain ⟨u, _, hu⟩ := dual_quadruple_unique h01 h11 h21 h31
  exact (hu r hr).trans (hu s hs).symm

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6.H2 := by
  intro h1 h2 η hη
  obtain ⟨c, hc, N1, hpart⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 c hc
  refine ⟨max N1 N2, ?_⟩
  intro A Q hAN hle4 heq4 _hdeg
  by_contra hge
  push Not at hge
  obtain ⟨A0, A1, A2, A3, Q', hA0, hA1, hA2, hA3, _hQ', d01, d02, d03, d12, d13, d23, hQ'ge, hQ'prop⟩ :=
    hpart A Q ((le_max_left N1 N2).trans hAN) hle4 heq4 hge
  let quadOf (q : ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if hq : q ∈ Q' then
      (dual_quadruple_unique (hQ'prop q hq).1 (hQ'prop q hq).2.1
        (hQ'prop q hq).2.2.1 (hQ'prop q hq).2.2.2).choose
    else (0, 0, 0, 0)
  have hquad_spec : ∀ q (hq : q ∈ Q'),
      let r := quadOf q
      r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
      q 1 = r.1 0 * q 0 - r.1 1 ∧ q 1 = r.2.1 0 * q 0 - r.2.1 1 ∧
      q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1 ∧ q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1 := by
    intro q hq
    dsimp only [quadOf]
    rw [dif_pos hq]
    exact (dual_quadruple_unique (hQ'prop q hq).1 (hQ'prop q hq).2.1
      (hQ'prop q hq).2.2.1 (hQ'prop q hq).2.2.2).choose_spec.1
  have hquad_inj : Set.InjOn quadOf (Q' : Set ℝ²) := by
    intro q1 hq1 q2 hq2 heq
    have hs1 := hquad_spec q1 hq1
    have hs2 := hquad_spec q2 hq2
    have hne : (quadOf q1).1 ≠ (quadOf q1).2.1 :=
      fun h => Finset.disjoint_left.mp d01 hs1.1 (h ▸ hs1.2.1)
    exact dual_two_lines_inter_eq hne hs1.2.2.2.2.1 hs1.2.2.2.2.2.1
      (heq ▸ hs2.2.2.2.2.1) (heq ▸ hs2.2.2.2.2.2.1)
  let R : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := Q'.image quadOf
  have hRcard : R.card = Q'.card := Finset.card_image_of_injOn hquad_inj
  have hRmem : ∀ r ∈ R, r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
      r.1 0 ≠ r.2.1 0 ∧ r.1 0 ≠ r.2.2.1 0 ∧ r.1 0 ≠ r.2.2.2 0 ∧
      r.2.1 0 ≠ r.2.2.1 0 ∧ r.2.1 0 ≠ r.2.2.2 0 ∧ r.2.2.1 0 ≠ r.2.2.2 0 ∧
      ∃ q : ℝ², q 1 = r.1 0 * q 0 - r.1 1 ∧ q 1 = r.2.1 0 * q 0 - r.2.1 1 ∧
        q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1 ∧ q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1 := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    have hs := hquad_spec q hq
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      (dual_two_lines_unique_inter (ne_of_disjoint d01 hs.1 hs.2.1)
        hs.2.2.2.2.1 hs.2.2.2.2.2.1).1,
      (dual_two_lines_unique_inter (ne_of_disjoint d02 hs.1 hs.2.2.1)
        hs.2.2.2.2.1 hs.2.2.2.2.2.2.1).1,
      (dual_two_lines_unique_inter (ne_of_disjoint d03 hs.1 hs.2.2.2.1)
        hs.2.2.2.2.1 hs.2.2.2.2.2.2.2).1,
      (dual_two_lines_unique_inter (ne_of_disjoint d12 hs.2.1 hs.2.2.1)
        hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1).1,
      (dual_two_lines_unique_inter (ne_of_disjoint d13 hs.2.1 hs.2.2.2.1)
        hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2).1,
      (dual_two_lines_unique_inter (ne_of_disjoint d23 hs.2.2.1 hs.2.2.2.1)
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2).1,
      ⟨q, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩⟩
  have hRinj : ∀ r ∈ R, ∀ s ∈ R, (r.1 = s.1 ∧ r.2.1 = s.2.1) ∨ (r.1 = s.1 ∧ r.2.2.1 = s.2.2.1) ∨
      (r.1 = s.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1) ∨
      (r.2.1 = s.2.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) →
      r = s := by
    intro r hr s hs hpair
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.mp hs
    exact dual_quadruples_pair_inj d01 d02 d03 d12 d13 d23
      (hQ'prop q1 hq1).1 (hQ'prop q1 hq1).2.1 (hQ'prop q1 hq1).2.2.1 (hQ'prop q1 hq1).2.2.2
      (hquad_spec q1 hq1) (hquad_spec q2 hq2) hpair
  have hlt := hsparse A A0 A1 A2 A3 ((le_max_right N1 N2).trans hAN)
    hA0 hA1 hA2 hA3 d01 d02 d03 d12 d13 d23 hle4 R hRmem hRinj
  rw [hRcard] at hlt
  exact hlt.not_ge hQ'ge

end OMA.R_Erdos101_erdos_101_R6_H2_R1
