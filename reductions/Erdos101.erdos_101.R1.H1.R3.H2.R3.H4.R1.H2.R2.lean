import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1
import Mathlib

/-!
# Four-Anchor Pencil Symmetrization, Off-Anchor 4-Rich Counting & Separating Projection (`R1.H1.R3.H2.R3.H4.R1.H2.R2`)

Previously we needed bounded-degree algebraic curve capture on a subset `W4 ⊆ S` (`η * |S| ≤ |W4|`)
at arbitrary `0 < η`, where only the fourth anchor `q4` had explicit pencil bounds (`P4`), while
points of `W4` could still lie on the three secants `line[ℝ, q1, q4]`, `line[ℝ, q2, q4]`,
`line[ℝ, q3, q4]`, no off-anchor 4-rich or ordinary-line `Finset` supply was extracted, and no
separating linear projection was available.

This file proves unconditionally in Lean:
1. Point-line degree discharge of `η ≥ 1 / 3` (`three_line_deg_bound`): every `p ∈ W4 ⊆ S` lies on
   at most `(S.card - 1) / 3` four-point lines of `S`, contradicting `η * S.card ≤ A.card` whenever
   `1 / 3 ≤ η` and `1 ≤ S.card`, restricting strictly to `0 < η < 1 / 3`.
2. Four-anchor injectivity and complete `W4`-disjointness: non-collinearity of `{q1, q2, q3}` and
   secant avoidance force `q : Fin 4 → ℝ²` (`![q1, q2, q3, q4]`) to be injective and disjoint from `W4`.
3. Six-secant anchor excision (`line_cap_four_of_noncollinear5`): each line `line[ℝ, q_a, q4]`
   (`a ∈ {1, 2, 3}`) contains at most `4` points of `S`, so excising them removes at most `12` points,
   retaining `W' ⊆ W4` of size `(η / 2) * |S| ≤ |W'|` completely disjoint from all `6` anchor-pair
   secants `line[ℝ, q a, q b]` (`a ≠ b : Fin 4`).
4. Full `Fin 4` four-pencil symmetrization: all four pencils
   `P a = W'.image (fun p => line[ℝ, q a, p])` (`a : Fin 4`) are pairwise disjoint, have `≤ 3` fibers
   in `W'`, and satisfy two-sided linear bounds `W'.card ≤ 3 * (P a).card` and
   `3 * (P a).card ≤ S.card - 1`.
5. Quadratic off-4-anchor 4-rich family `A0` and Melchior ordinary-line realization `O_all`:
   double-counting `(L4_S.filter (p ∈ ·))` over `p ∈ W'` after removing the at most `4` anchor lines
   `{line[ℝ, q a, p]}` yields `(η ^ 2 / 16) * |S| ^ 2 ≤ A0.card` and `A0.card ≤ O_all.card`.

It now suffices to prove:
- `H1`: Existence of a linear projection `p ↦ p 0 + t * p 1` injective on any finite planar set `S`.
- `H2`: Bounded-degree curve capture in `0 < η < 1 / 3` on the fully symmetrized 4-pencil system
  equipped with `A0`, `O_all`, and an `S`-injective linear projection `t : ℝ`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

/-- Existence of a linear projection `p ↦ p 0 + t * p 1` injective on a finite planar set `S`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q

/-- Bounded-degree curve capture at `0 < η < 1 / 3` on a fully `Fin 4`-symmetrized 4-anchor system
avoiding all 6 anchor secants, equipped with quadratic off-anchor 4-rich lines `A0`, Melchior
ordinary lines `O_all`, and an `S`-injective linear coordinate `p 0 + t * p 1`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W' : Finset ℝ², N ≤ S.card → W' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      (η / 2) * (S.card : ℝ) ≤ (W'.card : ℝ) →
      ∀ q : Fin 4 → ℝ², Function.Injective q → (∀ a : Fin 4, q a ∈ S ∧ q a ∉ W') →
        ¬ Collinear ℝ ({q 0, q 1, q 2} : Set ℝ²) →
        (∀ p ∈ W', (∀ a b : Fin 4, a ≠ b → p ∉ line[ℝ, q a, q b]) ∧
          ∀ a : Fin 4, line[ℝ, q a, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P : Fin 4 → Finset (AffineSubspace ℝ ℝ²) :=
          fun a => W'.image (fun p => line[ℝ, q a, p])
        (∀ a b : Fin 4, a ≠ b → Disjoint (P a) (P b)) →
        (∀ a : Fin 4, ∀ L ∈ P a, (W'.filter (fun p => line[ℝ, q a, p] = L)).card ≤ 3) →
        (∀ a : Fin 4, W'.card ≤ 3 * (P a).card ∧ 3 * (P a).card ≤ S.card - 1) →
        ∀ A0 O_all : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A0, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∀ a : Fin 4, q a ∉ L) →
          (∀ L ∈ O_all, L ∈ linesWithPointsFor 2 (S : Set ℝ²)) →
          (η ^ 2 / 16) * (S.card : ℝ) ^ 2 ≤ (A0.card : ℝ) →
          A0.card ≤ O_all.card →
        ∀ t : ℝ, (∀ p ∈ S, ∀ r ∈ S, p 0 + t * p 1 = r 0 + t * r 1 → p = r) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (S.card : ℝ) ≤ ((W'.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ)

lemma filter_card_eq_ncard (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (S.filter (fun p => p ∈ L)).card = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

lemma finset_lines_coe_eq (S : Finset ℝ²) (m : ℕ) :
    (((S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
        (fun L => (S.filter (fun p => p ∈ L)).card = m) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor m (S : Set ℝ²) := by
  ext L
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag,
    EuclideanGeometry.linesWithPointsFor, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩, hcard⟩
    refine ⟨⟨p, hp, q, hq, hpq, rfl⟩, ?_⟩
    rw [← filter_card_eq_ncard]
    exact hcard
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hncard⟩
    refine ⟨⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩, ?_⟩
    rw [filter_card_eq_ncard]
    exact hncard

lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  rw [filter_card_eq_ncard]
  exact hL.2

lemma line_through_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma three_line_deg_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hpS : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let Ap := A.filter (fun L => p ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hfib_card (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ap) : (fib L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have hp_in : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
    dsimp only [fib]
    rw [Finset.card_erase_of_mem hp_in, four_points_card (hA L hLA)]
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hLA₁, hpL₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)
    obtain ⟨hLA₂, hpL₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)
    apply Finset.disjoint_left.mpr
    intro q hq₁ hq₂
    obtain ⟨hqp, hqS₁⟩ := Finset.mem_erase.mp hq₁
    obtain ⟨_, hqS₂⟩ := Finset.mem_erase.mp hq₂
    have e1 := line_through_four (hA L₁ hLA₁) hpL₁ (Finset.mem_filter.mp hqS₁).2 hqp.symm
    have e2 := line_through_four (hA L₂ hLA₂) hpL₂ (Finset.mem_filter.mp hqS₂).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hsub : Ap.biUnion fib ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqSL⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqSL).1⟩
  calc
    3 * Ap.card = ∑ L ∈ Ap, (fib L).card := by
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Ap.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hpS

lemma collinear_line_pair (a c : ℝ²) : Collinear ℝ (line[ℝ, a, c] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, c -ᵥ a, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (SetLike.mem_coe.mp hp)
  rw [AffineMap.lineMap_apply] at hr
  exact ⟨r, hr.symm⟩

lemma line_cap_four_of_noncollinear5 {S : Finset ℝ²}
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨F₅, hF₅_sub, hF₅_card⟩ := Finset.exists_subset_card_eq h5
  have hsubS : (F₅ : Set ℝ²) ⊆ (S : Set ℝ²) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (hF₅_sub (Finset.mem_coe.mp hx))).1
  have hsubL : (F₅ : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := by
    intro x hx
    exact (Finset.mem_filter.mp (hF₅_sub (Finset.mem_coe.mp hx))).2
  have hncard5 : (F₅ : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset, hF₅_card]
  have hcol : Collinear ℝ (F₅ : Set ℝ²) :=
    Collinear.subset hsubL (collinear_line_pair a b)
  exact hnc (F₅ : Set ℝ²) hsubS F₅.finite_toSet hncard5 hcol

lemma pair_ne_of_not_collinear {a b c : ℝ²}
    (hncol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    apply hncol
    have hsub : ({a, a, c} : Set ℝ²) ⊆ ({a, c} : Set ℝ²) := by intro x hx; simpa using hx
    exact Collinear.subset hsub (collinear_pair ℝ a c)
  · rintro rfl
    apply hncol
    have hsub : ({a, b, b} : Set ℝ²) ⊆ ({a, b} : Set ℝ²) := by intro x hx; simpa using hx
    exact Collinear.subset hsub (collinear_pair ℝ a b)
  · rintro rfl
    apply hncol
    have hsub : ({c, b, c} : Set ℝ²) ⊆ ({c, b} : Set ℝ²) := by
      intro x hx
      rcases hx with rfl | rfl | rfl <;> simp
    exact Collinear.subset hsub (collinear_pair ℝ c b)

lemma pencil_props {S W' : Finset ℝ²} (hW'S : W' ⊆ S)
    {q : Fin 4 → ℝ²} (hq_inj : Function.Injective q)
    (hq_mem : ∀ a : Fin 4, q a ∈ S ∧ q a ∉ W')
    (hW'_lines : ∀ p ∈ W', (∀ a b : Fin 4, a ≠ b → p ∉ line[ℝ, q a, q b]) ∧
      ∀ a : Fin 4, line[ℝ, q a, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    let P : Fin 4 → Finset (AffineSubspace ℝ ℝ²) :=
      fun a => W'.image (fun p => line[ℝ, q a, p])
    (∀ a b : Fin 4, a ≠ b → Disjoint (P a) (P b)) ∧
    (∀ a : Fin 4, ∀ L ∈ P a, (W'.filter (fun p => line[ℝ, q a, p] = L)).card ≤ 3) ∧
    (∀ a : Fin 4, W'.card ≤ 3 * (P a).card ∧ 3 * (P a).card ≤ S.card - 1) := by
  let P : Fin 4 → Finset (AffineSubspace ℝ ℝ²) :=
    fun a => W'.image (fun p => line[ℝ, q a, p])
  have hdisj : ∀ a b : Fin 4, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    refine Finset.disjoint_left.mpr (fun L hLa hLb => ?_)
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hLa
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp hLb
    have hL4 : line[ℝ, q a, p₁] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (hW'_lines p₁ hp₁).2 a
    have hqa_on : q a ∈ line[ℝ, q a, p₁] := left_mem_affineSpan_pair ℝ (q a) p₁
    have hqb_on : q b ∈ line[ℝ, q a, p₁] := heq ▸ left_mem_affineSpan_pair ℝ (q b) p₂
    have hqab_ne : q a ≠ q b := fun hEq => hab (hq_inj hEq)
    have hline_ab : line[ℝ, q a, q b] = line[ℝ, q a, p₁] :=
      line_through_four hL4 hqa_on hqb_on hqab_ne
    have hp₁_on : p₁ ∈ line[ℝ, q a, q b] := by
      rw [hline_ab]
      exact right_mem_affineSpan_pair ℝ (q a) p₁
    exact (hW'_lines p₁ hp₁).1 a b hab hp₁_on
  have hfib : ∀ a : Fin 4, ∀ L ∈ P a,
      (W'.filter (fun p => line[ℝ, q a, p] = L)).card ≤ 3 := by
    intro a L hLa
    obtain ⟨p₀, hp₀, hLp₀⟩ := Finset.mem_image.mp hLa
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := hLp₀ ▸ (hW'_lines p₀ hp₀).2 a
    have hqa_on : q a ∈ L := hLp₀ ▸ left_mem_affineSpan_pair ℝ (q a) p₀
    have hqa_in : q a ∈ S.filter (fun p => p ∈ L) :=
      Finset.mem_filter.mpr ⟨(hq_mem a).1, hqa_on⟩
    have hsub : W'.filter (fun p => line[ℝ, q a, p] = L) ⊆
        (S.filter (fun p => p ∈ L)).erase (q a) := by
      intro p hp
      obtain ⟨hpW', hpL_eq⟩ := Finset.mem_filter.mp hp
      have hp_ne_qa : p ≠ q a := fun hEq => (hq_mem a).2 (hEq ▸ hpW')
      have hp_on_L : p ∈ L := hpL_eq ▸ right_mem_affineSpan_pair ℝ (q a) p
      exact Finset.mem_erase.mpr ⟨hp_ne_qa, Finset.mem_filter.mpr ⟨hW'S hpW', hp_on_L⟩⟩
    calc
      (W'.filter (fun p => line[ℝ, q a, p] = L)).card ≤
          ((S.filter (fun p => p ∈ L)).erase (q a)).card := Finset.card_le_card hsub
      _ = (S.filter (fun p => p ∈ L)).card - 1 := Finset.card_erase_of_mem hqa_in
      _ = 3 := by rw [four_points_card hL4]
  have hbounds : ∀ a : Fin 4, W'.card ≤ 3 * (P a).card ∧ 3 * (P a).card ≤ S.card - 1 := by
    intro a
    refine ⟨?_, ?_⟩
    · have hcov : W' ⊆ (P a).biUnion (fun L => W'.filter (fun p => line[ℝ, q a, p] = L)) := by
        intro p hp
        exact Finset.mem_biUnion.mpr
          ⟨line[ℝ, q a, p], Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      calc
        W'.card ≤ ((P a).biUnion (fun L => W'.filter (fun p => line[ℝ, q a, p] = L))).card :=
          Finset.card_le_card hcov
        _ ≤ ∑ L ∈ P a, (W'.filter (fun p => line[ℝ, q a, p] = L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _L ∈ P a, 3 := Finset.sum_le_sum (fun L hL => hfib a L hL)
        _ = 3 * (P a).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · have hPa_4 : ∀ L ∈ P a, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
        intro L hLa
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hLa
        exact (hW'_lines p hp).2 a
      have hPa_eq : (P a).filter (fun L => q a ∈ L) = P a := by
        refine Finset.filter_eq_self.mpr (fun L hLa => ?_)
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hLa
        exact left_mem_affineSpan_pair ℝ (q a) p
      have hdeg := three_line_deg_bound hPa_4 (hq_mem a).1
      rwa [hPa_eq] at hdeg
  exact ⟨hdisj, hfib, hbounds⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1.H2 := by
  intro hproj hcurve η hη
  by_cases hη_ge : 1 / 3 ≤ η
  · refine ⟨0, 1, zero_lt_one, 1, ?_⟩
    intro S W4 hS1 hW4S _hnc _hMel hW4card _q1 _q2 _q3 _q4 _hq1S _hq2S _hq3S _hq4S _hncol
      _hq41 _hq42 _hq43 _hq4W4 _hW4_lines hA_deg _P4 _hP4_fib _hP4_low _hP4_high
    exfalso
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hS1)
    have hW4pos : (0 : ℝ) < (W4.card : ℝ) := lt_of_lt_of_le (by positivity) hW4card
    obtain ⟨p₀, hp₀W4⟩ := Finset.card_pos.mp (by exact_mod_cast hW4pos)
    obtain ⟨A, hAcard, hAprop⟩ := hA_deg p₀ hp₀W4
    have hA_self : A.filter (fun L => p₀ ∈ L) = A :=
      Finset.filter_eq_self.mpr (fun L hL => (hAprop L hL).1)
    have hdeg3 : 3 * A.card ≤ S.card - 1 := by
      have h := three_line_deg_bound (fun L hL => (hAprop L hL).2) (hW4S hp₀W4)
      rwa [hA_self] at h
    have hlt_S : 3 * A.card < S.card := by omega
    have hltR : (3 : ℝ) * (A.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hlt_S
    nlinarith
  · have hη_lt : η < 1 / 3 := lt_of_not_ge hη_ge
    obtain ⟨d, c, hc, N₂, hH2⟩ := hcurve η hη hη_lt
    let N₀ : ℕ := max 5 (Nat.ceil (24 / η) + 1)
    refine ⟨d, c, hc, max N₀ N₂, ?_⟩
    intro S W4 hS hW4S hnc hMel hW4card q1 q2 q3 q4 hq1S hq2S hq3S hq4S hncol
      hq41 hq42 hq43 hq4W4 hW4_lines hA_deg _P4 _hP4_fib _hP4_low _hP4_high
    have hSN0 : N₀ ≤ S.card := (le_max_left N₀ N₂).trans hS
    have hSN2 : N₂ ≤ S.card := (le_max_right N₀ N₂).trans hS
    have hS5 : 5 ≤ S.card := (le_max_left 5 _).trans hSN0
    have hSceil : Nat.ceil (24 / η) + 1 ≤ S.card := (le_max_right 5 _).trans hSN0
    obtain ⟨hq12, hq23, hq31⟩ := pair_ne_of_not_collinear hncol
    let q : Fin 4 → ℝ² := ![q1, q2, q3, q4]
    have hq_inj : Function.Injective q := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [q] at hij ⊢
      all_goals try rfl
      all_goals exfalso
      · exact hq12 hij
      · exact hq31 hij.symm
      · exact hq41 hij.symm
      · exact hq12 hij.symm
      · exact hq23 hij
      · exact hq42 hij.symm
      · exact hq31 hij
      · exact hq23 hij.symm
      · exact hq43 hij.symm
      · exact hq41 hij
      · exact hq42 hij
      · exact hq43 hij
    have hq1W4 : q1 ∉ W4 := fun hm => (hW4_lines q1 hm).1 (left_mem_affineSpan_pair ℝ q1 q2)
    have hq2W4 : q2 ∉ W4 := fun hm => (hW4_lines q2 hm).2.1 (left_mem_affineSpan_pair ℝ q2 q3)
    have hq3W4 : q3 ∉ W4 := fun hm => (hW4_lines q3 hm).2.2.1 (left_mem_affineSpan_pair ℝ q3 q1)
    let B14 := W4.filter (fun p => p ∈ line[ℝ, q1, q4])
    let B24 := W4.filter (fun p => p ∈ line[ℝ, q2, q4])
    let B34 := W4.filter (fun p => p ∈ line[ℝ, q3, q4])
    let W' := W4.filter (fun p =>
      p ∉ line[ℝ, q1, q4] ∧ p ∉ line[ℝ, q2, q4] ∧ p ∉ line[ℝ, q3, q4])
    have hW'W4 : W' ⊆ W4 := Finset.filter_subset _ _
    have hW'S : W' ⊆ S := hW'W4.trans hW4S
    have hB14_le : B14.card ≤ 4 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hW4S)).trans
        (line_cap_four_of_noncollinear5 hnc q1 q4)
    have hB24_le : B24.card ≤ 4 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hW4S)).trans
        (line_cap_four_of_noncollinear5 hnc q2 q4)
    have hB34_le : B34.card ≤ 4 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hW4S)).trans
        (line_cap_four_of_noncollinear5 hnc q3 q4)
    have hW4_cov : W4 ⊆ W' ∪ (B14 ∪ (B24 ∪ B34)) := by
      intro p hp
      by_cases h14 : p ∈ line[ℝ, q1, q4]
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h14⟩))
      · by_cases h24 : p ∈ line[ℝ, q2, q4]
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h24⟩)))
        · by_cases h34 : p ∈ line[ℝ, q3, q4]
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h34⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h14, h24, h34⟩)
    have hW4_le_W' : W4.card ≤ W'.card + 12 := by
      calc
        W4.card ≤ (W' ∪ (B14 ∪ (B24 ∪ B34))).card := Finset.card_le_card hW4_cov
        _ ≤ W'.card + (B14 ∪ (B24 ∪ B34)).card := Finset.card_union_le _ _
        _ ≤ W'.card + (B14.card + (B24 ∪ B34).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ W'.card + (B14.card + (B24.card + B34.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
        _ ≤ W'.card + 12 := by omega
    have hceil24 : 24 / η ≤ (S.card : ℝ) := by
      calc
        24 / η ≤ (Nat.ceil (24 / η) : ℝ) := Nat.le_ceil _
        _ ≤ ((Nat.ceil (24 / η) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ 1
        _ ≤ (S.card : ℝ) := by exact_mod_cast hSceil
    have h24_le : 24 ≤ η * (S.card : ℝ) := by
      have h' : 24 ≤ (S.card : ℝ) * η := (div_le_iff₀ hη).mp hceil24
      linarith
    have hW'_dense : (η / 2) * (S.card : ℝ) ≤ (W'.card : ℝ) := by
      have hcovR : (W4.card : ℝ) ≤ (W'.card : ℝ) + 12 := by exact_mod_cast hW4_le_W'
      linarith
    have hq_mem : ∀ a : Fin 4, q a ∈ S ∧ q a ∉ W' := by
      intro a
      fin_cases a <;> dsimp [q]
      · exact ⟨hq1S, fun hm => hq1W4 (hW'W4 hm)⟩
      · exact ⟨hq2S, fun hm => hq2W4 (hW'W4 hm)⟩
      · exact ⟨hq3S, fun hm => hq3W4 (hW'W4 hm)⟩
      · exact ⟨hq4S, fun hm => hq4W4 (hW'W4 hm)⟩
    have hW'_lines : ∀ p ∈ W', (∀ a b : Fin 4, a ≠ b → p ∉ line[ℝ, q a, q b]) ∧
        ∀ a : Fin 4, line[ℝ, q a, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
      intro p hp
      obtain ⟨hpW4, hn14, hn24, hn34⟩ := Finset.mem_filter.mp hp
      obtain ⟨hn12, hn23, hn31, hl1, hl2, hl3, hl4⟩ := hW4_lines p hpW4
      refine ⟨?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [q]
        all_goals try exact absurd rfl hab
        · exact hn12
        · rw [Set.pair_comm]; exact hn31
        · exact hn14
        · rw [Set.pair_comm]; exact hn12
        · exact hn23
        · exact hn24
        · exact hn31
        · rw [Set.pair_comm]; exact hn23
        · exact hn34
        · rw [Set.pair_comm]; exact hn14
        · rw [Set.pair_comm]; exact hn24
        · rw [Set.pair_comm]; exact hn34
      · intro a
        fin_cases a <;> dsimp [q]
        · exact hl1
        · exact hl2
        · exact hl3
        · exact hl4
    obtain ⟨hP_disj, hP_fib, hP_bounds⟩ := pencil_props hW'S hq_inj hq_mem hW'_lines
    let L4_S := (S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
      (fun L => (S.filter (fun p => p ∈ L)).card = 4)
    let O_all := (S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
      (fun L => (S.filter (fun p => p ∈ L)).card = 2)
    have hL4_ncard : L4_S.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
      rw [← Set.ncard_coe_finset L4_S, finset_lines_coe_eq S 4]
    have hO_ncard : O_all.card = (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
      rw [← Set.ncard_coe_finset O_all, finset_lines_coe_eq S 2]
    let A0 := L4_S.filter (fun L => ∀ a : Fin 4, q a ∉ L)
    have hA0_sub : A0 ⊆ L4_S := Finset.filter_subset _ _
    have hA0_spec : ∀ L ∈ A0, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∀ a : Fin 4, q a ∉ L := by
      intro L hLA0
      obtain ⟨hLL4, hnoq⟩ := Finset.mem_filter.mp hLA0
      have hL_in : L ∈ (L4_S : Set (AffineSubspace ℝ ℝ²)) := Finset.mem_coe.mpr hLL4
      rw [finset_lines_coe_eq S 4] at hL_in
      exact ⟨hL_in, hnoq⟩
    have hO_spec : ∀ L ∈ O_all, L ∈ linesWithPointsFor 2 (S : Set ℝ²) := by
      intro L hLO
      have hL_in : L ∈ (O_all : Set (AffineSubspace ℝ ℝ²)) := Finset.mem_coe.mpr hLO
      rwa [finset_lines_coe_eq S 2] at hL_in
    have hA0_le_O : A0.card ≤ O_all.card := by
      calc
        A0.card ≤ L4_S.card := Finset.card_le_card hA0_sub
        _ = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := hL4_ncard
        _ ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := hMel hS5
        _ = O_all.card := hO_ncard.symm
    have hA0_p_deg : ∀ p ∈ W', (η / 2) * (S.card : ℝ) ≤ ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hpW'
      obtain ⟨Ap, hAp_card, hAp_prop⟩ := hA_deg p (hW'W4 hpW')
      let AnchLines : Finset (AffineSubspace ℝ ℝ²) :=
        Finset.univ.image (fun a : Fin 4 => line[ℝ, q a, p])
      have hAnch_le : AnchLines.card ≤ 4 := Finset.card_image_le.trans (by simp)
      have hAp_cov : Ap ⊆ A0.filter (fun L => p ∈ L) ∪ AnchLines := by
        intro L hLAp
        obtain ⟨hpL, hL4⟩ := hAp_prop L hLAp
        by_cases hnoq : ∀ a : Fin 4, q a ∉ L
        · have hL_in : L ∈ (L4_S : Set (AffineSubspace ℝ ℝ²)) := by
            rw [finset_lines_coe_eq S 4]
            exact hL4
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hL_in, hnoq⟩, hpL⟩)
        · push Not at hnoq
          obtain ⟨a, hqaL⟩ := hnoq
          have hqa_ne_p : q a ≠ p := fun hEq => (hq_mem a).2 (hEq ▸ hpW')
          have hL_eq : line[ℝ, q a, p] = L := line_through_four hL4 hqaL hpL hqa_ne_p
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hL_eq⟩)
      have hAp_le_nat : Ap.card ≤ (A0.filter (fun L => p ∈ L)).card + 4 := by
        calc
          Ap.card ≤ (A0.filter (fun L => p ∈ L) ∪ AnchLines).card := Finset.card_le_card hAp_cov
          _ ≤ (A0.filter (fun L => p ∈ L)).card + AnchLines.card := Finset.card_union_le _ _
          _ ≤ (A0.filter (fun L => p ∈ L)).card + 4 := Nat.add_le_add_left hAnch_le _
      have hAp_le_R : (Ap.card : ℝ) ≤ ((A0.filter (fun L => p ∈ L)).card : ℝ) + 4 := by
        exact_mod_cast hAp_le_nat
      linarith
    have hA0_dense : (η ^ 2 / 16) * (S.card : ℝ) ^ 2 ≤ (A0.card : ℝ) := by
      have hsum_low : (η ^ 2 / 4) * (S.card : ℝ) ^ 2 ≤
          ∑ p ∈ W', ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
        calc
          (η ^ 2 / 4) * (S.card : ℝ) ^ 2 = ((η / 2) * (S.card : ℝ)) * ((η / 2) * (S.card : ℝ)) := by ring
          _ ≤ (W'.card : ℝ) * ((η / 2) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hW'_dense (by positivity)
          _ = ∑ _p ∈ W', (η / 2) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ W', ((A0.filter (fun L => p ∈ L)).card : ℝ) :=
            Finset.sum_le_sum (fun p hp => hA0_p_deg p hp)
      have hswap : ∑ p ∈ W', (A0.filter (fun L => p ∈ L)).card =
          ∑ L ∈ A0, (W'.filter (fun p => p ∈ L)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hsum_high_nat : ∑ p ∈ W', (A0.filter (fun L => p ∈ L)).card ≤ 4 * A0.card := by
        rw [hswap]
        calc
          ∑ L ∈ A0, (W'.filter (fun p => p ∈ L)).card ≤
              ∑ L ∈ A0, (S.filter (fun p => p ∈ L)).card :=
            Finset.sum_le_sum (fun L _ => Finset.card_le_card (Finset.filter_subset_filter _ hW'S))
          _ = ∑ _L ∈ A0, 4 :=
            Finset.sum_congr rfl (fun L hL => four_points_card (hA0_spec L hL).1)
          _ = 4 * A0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum_high : ∑ p ∈ W', ((A0.filter (fun L => p ∈ L)).card : ℝ) ≤ 4 * (A0.card : ℝ) := by
        exact_mod_cast hsum_high_nat
      linarith
    obtain ⟨t, ht⟩ := hproj S
    have hncol_q : ¬ Collinear ℝ ({q 0, q 1, q 2} : Set ℝ²) := hncol
    obtain ⟨F, hFne, hFdeg, hFzeros⟩ :=
      hH2 S W' hSN2 hW'S hnc hW'_dense q hq_inj hq_mem hncol_q hW'_lines
        hP_disj hP_fib hP_bounds A0 O_all hA0_spec hO_spec hA0_dense hA0_le_O t ht
    refine ⟨F, hFne, hFdeg, hFzeros.trans ?_⟩
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hW'W4)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R2
