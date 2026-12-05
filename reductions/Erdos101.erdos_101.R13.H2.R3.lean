import OMAReductions.R_Erdos101_erdos_101_R13

/-!
# Reduction of `Erdos101.erdos_101.R13.H2`: pair-packing threshold, `O(2)` generic position,
and rainbow 4-partite (4-web) extraction

Target `OMA.R_Erdos101_erdos_101_R13.H2` asks for subquadratic sparsity `(Q.card : ℝ) < η * P.card^2`
of five-free, minimum-degree `4`-regular unit dot-product (`⟨p, q⟩ = 1`) configurations `(P, Q)` in `ℝ²`.

We prove unconditionally:
1. Point-degree pair-packing upper bound (`three_mul_deg_le_pred`):
   for every `p ∈ P`, the polar points `q ∈ Q` incident to `p` determine pairwise disjoint
   `3`-element subsets of `P.erase p` (via `polar_unique_of_two_pts`), so `3 * deg_Q(p) + 1 ≤ P.card`.
2. Global pair-packing threshold (`twelve_mul_Q_le`):
   double counting incidences yields `12 * Q.card ≤ P.card * (P.card - 1)`. In particular,
   `R13.H2` holds unconditionally whenever `1 / 12 ≤ η`.
3. Generic `O(2)` rotational position (`exists_generic_rotation`):
   using rational unit-circle rotations `(c, s) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))` and
   `orthogonal_preserves_dot_one`, any finite configuration `(P, Q)` with `0 ∉ P` can be rotated
   preserving `⟨p, q⟩ = 1` so that every `p ∈ P` has `p 0 ≠ 0 ∧ p 1 ≠ 0` and all `p 0` and all
   `p 1` coordinates in `P` are pairwise distinct.

This splits `R13.H2` into:
- `H1`: rainbow `4`-partite extraction (`4! / 4^4 = 3 / 32` averaging over `4`-colorings of `P`),
  partitioning `P` into `4` disjoint parts `P0, P1, P2, P3` with `Q' ⊆ Q`, `3 * Q.card ≤ 32 * Q'.card`,
  such that every `q ∈ Q'` meets each part in exactly one point (a partial `4`-web).
- `H2`: subquadratic sparsity `Q.card < (3 / 32) * η * |P|^2` for `0 < η < 1 / 12` on five-free,
  generic-position rainbow `4`-partite unit dot-product configurations `(P0, P1, P2, P3, Q)`.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R3

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R13
open scoped Classical Finset

/-- Rainbow 4-partite extraction: every 4-regular unit dot-product configuration `(P, Q)` admits a
4-partition `P = P0 ⊔ P1 ⊔ P2 ⊔ P3` and a subset `Q' ⊆ Q` of size `≥ (3 / 32) |Q|` whose elements
each meet every part in exactly one point. -/
def H1 : Prop :=
  ∀ P Q : Finset ℝ²,
    (∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) →
    ∃ (P0 P1 P2 P3 Q' : Finset ℝ²),
      P0 ⊆ P ∧ P1 ⊆ P ∧ P2 ⊆ P ∧ P3 ⊆ P ∧ Q' ⊆ Q ∧
      P0 ∪ P1 ∪ P2 ∪ P3 = P ∧
      Disjoint P0 P1 ∧ Disjoint P0 P2 ∧ Disjoint P0 P3 ∧
      Disjoint P1 P2 ∧ Disjoint P1 P3 ∧ Disjoint P2 P3 ∧
      3 * Q.card ≤ 32 * Q'.card ∧
      ∀ q ∈ Q',
        (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1

/-- Core: subquadratic sparsity of five-free, generic-position rainbow 4-partite unit dot-product
configurations for `0 < η < 1 / 12`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (P0 P1 P2 P3 Q : Finset ℝ²),
      N ≤ P0.card + P1.card + P2.card + P3.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ p ∈ P0 ∪ P1 ∪ P2 ∪ P3, p 0 ≠ 0 ∧ p 1 ≠ 0) →
      (∀ p1 ∈ P0 ∪ P1 ∪ P2 ∪ P3, ∀ p2 ∈ P0 ∪ P1 ∪ P2 ∪ P3,
        p1 ≠ p2 → p1 0 ≠ p2 0 ∧ p1 1 ≠ p2 1) →
      (∀ q : ℝ²,
        ((P0 ∪ P1 ∪ P2 ∪ P3).filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      (∀ q ∈ Q,
        (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) →
      (Q.card : ℝ) < (3 / 32 : ℝ) * η * ((P0.card + P1.card + P2.card + P3.card : ℕ) : ℝ) ^ 2

/-- Every point `p ∈ P` satisfies `3 * deg_Q(p) ≤ |P| - 1` by disjointness of 3-point complements. -/
theorem three_mul_deg_le_pred {P Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {p : ℝ²} (hp : p ∈ P) :
    3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ P.card - 1 := by
  let Qp := Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)
  let fib (q : ℝ²) : Finset ℝ² := (P.filter (fun r => r 0 * q 0 + r 1 * q 1 = 1)).erase p
  have hsub : Qp.biUnion fib ⊆ P.erase p := by
    intro r hr
    obtain ⟨q, _, hrq⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hrne, hrP⟩ := Finset.mem_erase.mp hrq
    exact Finset.mem_erase.mpr ⟨hrne, (Finset.mem_filter.mp hrP).1⟩
  have hdisj : Set.PairwiseDisjoint (Qp : Set ℝ²) fib := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
    obtain ⟨hrne, hr1'⟩ := Finset.mem_erase.mp hr1
    obtain ⟨_, hr2'⟩ := Finset.mem_erase.mp hr2
    have hp1 : p 0 * q1 0 + p 1 * q1 1 = 1 := (Finset.mem_filter.mp hq1).2
    have hp2 : p 0 * q2 0 + p 1 * q2 1 = 1 := (Finset.mem_filter.mp hq2).2
    have hr1dot : r 0 * q1 0 + r 1 * q1 1 = 1 := (Finset.mem_filter.mp hr1').2
    have hr2dot : r 0 * q2 0 + r 1 * q2 1 = 1 := (Finset.mem_filter.mp hr2').2
    exact hne (polar_unique_of_two_pts hrne hr1dot hp1 hr2dot hp2)
  have hcard_fib : ∀ q ∈ Qp, (fib q).card = 3 := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have hpq : p 0 * q 0 + p 1 * q 1 = 1 := (Finset.mem_filter.mp hq).2
    have hpmem : p ∈ P.filter (fun r => r 0 * q 0 + r 1 * q 1 = 1) :=
      Finset.mem_filter.mpr ⟨hp, hpq⟩
    rw [Finset.card_erase_of_mem hpmem, hQ4 q hqQ]
  have hbi : (Qp.biUnion fib).card = 3 * Qp.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fib, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : (Qp.biUnion fib).card ≤ (P.erase p).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hp] at hle
  exact hle

/-- Global pair-packing bound: `12 * |Q| ≤ |P| * (|P| - 1)`. -/
theorem twelve_mul_Q_le {P Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) :
    12 * Q.card ≤ P.card * (P.card - 1) := by
  have hdouble :
      ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 * Q.card := by
    have h1 : ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card =
        ∑ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, Finset.sum_congr rfl hQ4, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 12 * Q.card
      = 3 * (4 * Q.card) := by ring
    _ = 3 * ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card := by rw [hdouble]
    _ = ∑ p ∈ P, 3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ P, (P.card - 1) :=
        Finset.sum_le_sum fun p hp => three_mul_deg_le_pred hQ4 hp
    _ = P.card * (P.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- A non-trivial quadratic equation over `ℝ` has finitely many solutions. -/
lemma finite_quadratic_roots {A B C : ℝ} (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    {t : ℝ | A * t ^ 2 + B * t + C = 0}.Finite := by
  by_cases hA : A = 0
  · subst hA
    by_cases hB : B = 0
    · subst hB
      have hC : C ≠ 0 := by tauto
      refine Set.finite_empty.subset ?_
      intro t ht
      simp only [Set.mem_setOf_eq, zero_mul, zero_add] at ht
      exact absurd ht hC
    · refine (Set.finite_singleton (-C / B)).subset ?_
      intro t ht
      simp only [Set.mem_setOf_eq, zero_mul, zero_add] at ht
      simp only [Set.mem_singleton_iff]
      field_simp [hB]
      linarith
  · let D : ℝ := B ^ 2 - 4 * A * C
    refine ({(-B + Real.sqrt D) / (2 * A), (-B - Real.sqrt D) / (2 * A)} : Set ℝ).toFinite.subset ?_
    intro t ht
    simp only [Set.mem_setOf_eq] at ht
    have hsq : (2 * A * t + B) ^ 2 = D := by
      dsimp only [D]
      linear_combination 4 * A * ht
    have hD0 : 0 ≤ D := by rw [← hsq]; exact sq_nonneg _
    have hsq2 : (2 * A * t + B) ^ 2 = (Real.sqrt D) ^ 2 := by
      rw [hsq, Real.sq_sqrt hD0]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have h2A : (2 : ℝ) * A ≠ 0 := mul_ne_zero two_ne_zero hA
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
    · left
      rw [eq_div_iff h2A]
      linarith
    · right
      rw [eq_div_iff h2A]
      linarith

/-- Generic `O(2)` rotational position: any finite set `P ⊆ ℝ² \ {0}` admits a rotation `(c, s)`
with `c ^ 2 + s ^ 2 = 1` sending all coordinates of `P` away from `0` and separating all
`x`-coordinates and `y`-coordinates of distinct points of `P`. -/
theorem exists_generic_rotation (P : Finset ℝ²) (h0 : ∀ p ∈ P, p ≠ 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      (∀ p ∈ P, c * p 0 - s * p 1 ≠ 0 ∧ s * p 0 + c * p 1 ≠ 0) ∧
      (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
        c * p1 0 - s * p1 1 ≠ c * p2 0 - s * p2 1 ∧
        s * p1 0 + c * p1 1 ≠ s * p2 0 + c * p2 1) := by
  let badVec (a b : ℝ) : Set ℝ :=
    {t : ℝ | (-a) * t ^ 2 + (-2 * b) * t + a = 0} ∪
    {t : ℝ | (-b) * t ^ 2 + (2 * a) * t + b = 0}
  have hbadFin : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → (badVec a b).Finite := by
    intro a b hab
    refine Set.Finite.union ?_ ?_
    · refine finite_quadratic_roots ?_
      rcases hab with ha | hb
      · left; exact neg_ne_zero.mpr ha
      · right; left; exact mul_ne_zero (by norm_num) hb
    · refine finite_quadratic_roots ?_
      rcases hab with ha | hb
      · right; left; exact mul_ne_zero (by norm_num) ha
      · left; exact neg_ne_zero.mpr hb
  let bad1 : Set ℝ := ⋃ p ∈ P, badVec (p 0) (p 1)
  let bad2 : Set ℝ :=
    ⋃ p1 ∈ P, ⋃ p2 ∈ P, if p1 = p2 then (∅ : Set ℝ) else badVec (p1 0 - p2 0) (p1 1 - p2 1)
  have hfin1 : bad1.Finite := P.finite_toSet.biUnion fun p hp => by
    apply hbadFin
    by_contra h
    push_neg at h
    apply h0 p hp
    ext i; fin_cases i
    · exact h.1
    · exact h.2
  have hfin2 : bad2.Finite :=
    P.finite_toSet.biUnion fun p1 _ => P.finite_toSet.biUnion fun p2 _ => by
      split_ifs with heq
      · exact Set.finite_empty
      · apply hbadFin
        by_contra h
        push_neg at h
        apply heq
        ext i; fin_cases i
        · exact sub_eq_zero.mp h.1
        · exact sub_eq_zero.mp h.2
  have hfin : (bad1 ∪ bad2).Finite := hfin1.union hfin2
  obtain ⟨t, ht⟩ := (Set.infinite_univ.diff hfin).nonempty
  have ht1 : t ∉ bad1 := fun h => ht.2 (Or.inl h)
  have ht2 : t ∉ bad2 := fun h => ht.2 (Or.inr h)
  let denom : ℝ := 1 + t ^ 2
  have hdpos : 0 < denom := by dsimp only [denom]; positivity
  have hdne : denom ≠ 0 := ne_of_gt hdpos
  let c : ℝ := (1 - t ^ 2) / denom
  let s : ℝ := (2 * t) / denom
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s, denom]
    field_simp [hdne]
    ring
  have hrot_ne : ∀ a b : ℝ, t ∉ badVec a b → c * a - s * b ≠ 0 ∧ s * a + c * b ≠ 0 := by
    intro a b hnot
    have hnot1 : (-a) * t ^ 2 + (-2 * b) * t + a ≠ 0 := fun h => hnot (Or.inl h)
    have hnot2 : (-b) * t ^ 2 + (2 * a) * t + b ≠ 0 := fun h => hnot (Or.inr h)
    constructor
    · intro hzero
      apply hnot1
      have hmul : denom * (c * a - s * b) = (-a) * t ^ 2 + (-2 * b) * t + a := by
        dsimp only [c, s, denom]
        field_simp [hdne]
        ring
      rw [← hmul, hzero, mul_zero]
    · intro hzero
      apply hnot2
      have hmul : denom * (s * a + c * b) = (-b) * t ^ 2 + (2 * a) * t + b := by
        dsimp only [c, s, denom]
        field_simp [hdne]
        ring
      rw [← hmul, hzero, mul_zero]
  refine ⟨c, s, hcs, ?_, ?_⟩
  · intro p hp
    exact hrot_ne (p 0) (p 1) (fun h => ht1 (Set.mem_biUnion hp h))
  · intro p1 hp1 p2 hp2 hne
    have hnot : t ∉ badVec (p1 0 - p2 0) (p1 1 - p2 1) := by
      intro h
      apply ht2
      refine Set.mem_biUnion hp1 (Set.mem_biUnion hp2 ?_)
      rw [if_neg hne]
      exact h
    obtain ⟨hx, hy⟩ := hrot_ne (p1 0 - p2 0) (p1 1 - p2 1) hnot
    constructor
    · intro heq; apply hx; linear_combination heq
    · intro heq; apply hy; linear_combination heq

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13.H2 := by
  intro h1 h2 η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun P Q hP _ hQ4 _ => ?_⟩
    have hpack : (12 : ℝ) * (Q.card : ℝ) ≤ (P.card : ℝ) * ((P.card : ℝ) - 1) := by
      have hnat := twelve_mul_Q_le hQ4
      have hcast : ((12 * Q.card : ℕ) : ℝ) ≤ ((P.card * (P.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hP] at hcast
      exact hcast
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
    have hlt : (Q.card : ℝ) < (1 / 12 : ℝ) * (P.card : ℝ) ^ 2 := by nlinarith
    have hle : (1 / 12 : ℝ) * (P.card : ℝ) ^ 2 ≤ η * (P.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbig (sq_nonneg _)
    linarith
  · have hηlt : η < 1 / 12 := not_le.mp hbig
    obtain ⟨N, hN⟩ := h2 η hη hηlt
    refine ⟨max N 1, fun P Q hP hP5 hQ4 hPdeg => ?_⟩
    have hPpos : 1 ≤ P.card := (le_max_right N 1).trans hP
    have h0P : ∀ p ∈ P, p ≠ 0 := by
      intro p hp hp0
      have hdeg := hPdeg p hp
      have hpos : (0 : ℝ) < η * (P.card : ℝ) :=
        mul_pos hη (by exact_mod_cast (by omega : 0 < P.card))
      have hne : (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).Nonempty :=
        Finset.card_pos.mp (by
          have : (0 : ℝ) < ((Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card : ℝ) :=
            lt_of_lt_of_le hpos hdeg
          exact_mod_cast this)
      obtain ⟨q, hq⟩ := hne
      have hdot := (Finset.mem_filter.mp hq).2
      rw [hp0] at hdot
      simp at hdot
    obtain ⟨c, s, hcs, hgen0, hgendist⟩ := exists_generic_rotation P h0P
    let rot (v : ℝ²) : ℝ² :=
      (c * v 0 - s * v 1) • EuclideanSpace.single 0 (1 : ℝ) +
      (s * v 0 + c * v 1) • EuclideanSpace.single 1 (1 : ℝ)
    let rotInv (v : ℝ²) : ℝ² :=
      (c * v 0 + s * v 1) • EuclideanSpace.single 0 (1 : ℝ) +
      (-s * v 0 + c * v 1) • EuclideanSpace.single 1 (1 : ℝ)
    have hrot0 : ∀ v : ℝ², rot v 0 = c * v 0 - s * v 1 := fun v => by
      simp [rot, EuclideanSpace.single_apply]
    have hrot1 : ∀ v : ℝ², rot v 1 = s * v 0 + c * v 1 := fun v => by
      simp [rot, EuclideanSpace.single_apply]
    have hrotInv0 : ∀ v : ℝ², rotInv v 0 = c * v 0 + s * v 1 := fun v => by
      simp [rotInv, EuclideanSpace.single_apply]
    have hrotInv1 : ∀ v : ℝ², rotInv v 1 = -s * v 0 + c * v 1 := fun v => by
      simp [rotInv, EuclideanSpace.single_apply]
    have hrot_left_inv : ∀ v : ℝ², rotInv (rot v) = v := by
      intro v
      ext i; fin_cases i
      · change rotInv (rot v) 0 = v 0
        rw [hrotInv0, hrot0, hrot1]
        linear_combination v 0 * hcs
      · change rotInv (rot v) 1 = v 1
        rw [hrotInv1, hrot0, hrot1]
        linear_combination v 1 * hcs
    have hrot_right_inv : ∀ v : ℝ², rot (rotInv v) = v := by
      intro v
      ext i; fin_cases i
      · change rot (rotInv v) 0 = v 0
        rw [hrot0, hrotInv0, hrotInv1]
        linear_combination v 0 * hcs
      · change rot (rotInv v) 1 = v 1
        rw [hrot1, hrotInv0, hrotInv1]
        linear_combination v 1 * hcs
    have hrot_inj : Function.Injective rot := Function.LeftInverse.injective hrot_left_inv
    have hdot_rot : ∀ p q : ℝ²,
        rot p 0 * rot q 0 + rot p 1 * rot q 1 = p 0 * q 0 + p 1 * q 1 := fun p q => by
      rw [hrot0, hrot1, hrot0, hrot1]
      exact orthogonal_preserves_dot_one hcs p q
    let Pr : Finset ℝ² := P.image rot
    let Qr : Finset ℝ² := Q.image rot
    have hPr_card : Pr.card = P.card := Finset.card_image_of_injective P hrot_inj
    have hQr_card : Qr.card = Q.card := Finset.card_image_of_injective Q hrot_inj
    have hPr_filter : ∀ q : ℝ²,
        (Pr.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card =
        (P.filter (fun p => p 0 * (rotInv q) 0 + p 1 * (rotInv q) 1 = 1)).card := by
      intro q
      have hset : Pr.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) =
          (P.filter (fun p => p 0 * (rotInv q) 0 + p 1 * (rotInv q) 1 = 1)).image rot := by
        ext x
        simp only [Pr, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hdot⟩
          refine ⟨p, ⟨hp, ?_⟩, rfl⟩
          have h := hdot_rot p (rotInv q)
          rw [hrot_right_inv q] at h
          linarith
        · rintro ⟨p, ⟨hp, hdot⟩, rfl⟩
          refine ⟨⟨p, hp, rfl⟩, ?_⟩
          have h := hdot_rot p (rotInv q)
          rw [hrot_right_inv q] at h
          linarith
      rw [hset, Finset.card_image_of_injective _ hrot_inj]
    have hPr5 : ∀ q : ℝ², (Pr.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4 := by
      intro q
      rw [hPr_filter q]
      exact hP5 (rotInv q)
    have hQr4 : ∀ q ∈ Qr, (Pr.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 := by
      intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      rw [hPr_filter (rot q0), hrot_left_inv q0]
      exact hQ4 q0 hq0
    obtain ⟨P0, P1, P2, P3, Q', _, _, _, _, _, hUnion, h01, h02, h03, h12, h13, h23,
      hQ'card, hQ'rain⟩ := h1 Pr Qr hQr4
    have hcard_sum : P0.card + P1.card + P2.card + P3.card = Pr.card := by
      rw [← hUnion]
      have h012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
      have h0123 : Disjoint (P0 ∪ P1 ∪ P2) P3 :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩
      rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
        Finset.card_union_of_disjoint h01]
    have hNsum : N ≤ P0.card + P1.card + P2.card + P3.card := by
      rw [hcard_sum, hPr_card]
      exact (le_max_left N 1).trans hP
    have hPr_gen0 : ∀ p ∈ P0 ∪ P1 ∪ P2 ∪ P3, p 0 ≠ 0 ∧ p 1 ≠ 0 := by
      intro p hp
      rw [hUnion] at hp
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
      rw [hrot0, hrot1]
      exact hgen0 p0 hp0
    have hPr_gendist : ∀ p1 ∈ P0 ∪ P1 ∪ P2 ∪ P3, ∀ p2 ∈ P0 ∪ P1 ∪ P2 ∪ P3,
        p1 ≠ p2 → p1 0 ≠ p2 0 ∧ p1 1 ≠ p2 1 := by
      intro p1 hp1 p2 hp2 hne
      rw [hUnion] at hp1 hp2
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hp2
      have hane : a1 ≠ a2 := fun h => hne (congrArg rot h)
      rw [hrot0, hrot1, hrot0, hrot1]
      exact hgendist a1 ha1 a2 ha2 hane
    have hU5 : ∀ q : ℝ²,
        ((P0 ∪ P1 ∪ P2 ∪ P3).filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4 := by
      rw [hUnion]
      exact hPr5
    have hQ'lt := hN P0 P1 P2 P3 Q' hNsum h01 h02 h03 h12 h13 h23
      hPr_gen0 hPr_gendist hU5 hQ'rain
    rw [hcard_sum, hPr_card] at hQ'lt
    have hQ'ge : (3 : ℝ) * (Q.card : ℝ) ≤ (32 : ℝ) * (Q'.card : ℝ) := by
      rw [← hQr_card]
      exact_mod_cast hQ'card
    linarith

end OMA.R_Erdos101_erdos_101_R13_H2_R3
