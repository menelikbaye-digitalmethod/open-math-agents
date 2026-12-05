import OMAReductions.R_Erdos101_erdos_101_R6

/-!
# Dual pair-packing conservation, Cauchy-Schwarz hinge energy, and dyadic degree bucketing

Reduces `OMA.R_Erdos101_erdos_101_R6.H2` (dual minimum-degree four-fold concurrency sparsity)
by establishing the exact extremal pair-packing and second-moment incidence inequalities and
decomposing the dual line arrangement into a dyadic near-regular degree bucket `B ⊆ A`.

Unconditionally proved below:
1. `dual_pair_unique_concurrency`: any two distinct dual lines `a ≠ b` intersect in at most
   one dual concurrency vertex `q ∈ ℝ²`.
2. `dual_melchior_pair_packing`: every four-fold concurrency vertex consumes `12` ordered
   distinct dual-line pairs disjointly, yielding the exact packing cap
   `12 * Q.card ≤ A.card * (A.card - 1)`.
3. `dual_star_degree_bound`: every dual line `a ∈ A` lies on at most `(A.card - 1) / 3`
   four-fold concurrency vertices of `Q` (`3 * deg_Q(a) ≤ A.card - 1`).
4. `dual_incidence_double_count` and `dual_cauchy_schwarz_hinge_energy`:
   `∑ a ∈ A, deg_Q(a) = 4 * Q.card` and `16 * |Q|² ≤ |A| * ∑ a ∈ A, deg_Q(a)²`.

This splits `OMA.R_Erdos101_erdos_101_R6.H2` into:
- `H1`: dyadic degree bucketing (`∃ B ⊆ A, ∃ D : ℕ` with `η |A| ≤ D`, `3 * D ≤ |A|`,
  `|B| ≥ c |A|`, `|B| * D ≥ c |A|²`, and `D ≤ deg_Q(a) < 2 * D` for all `a ∈ B`);
- `H2`: subquadratic sparsity of dyadic `D`-near-regular dual four-fold concurrency
  arrangements satisfying the exact `12 * |Q| ≤ |A| * (|A| - 1)` packing cap and
  Cauchy-Schwarz hinge energy inequality `16 * |Q|² ≤ |A| * ∑ a ∈ A, deg_Q(a)²`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R4

open EuclideanGeometry
open scoped Classical Finset

/-- Dyadic dual-degree bucketing: from any five-free dual arrangement `(A, Q)` with minimum
dual-line degree `≥ η |A|` and `≥ η |A|²` four-fold concurrency vertices, extract a positive-density
bucket `B ⊆ A` and dyadic degree scale `D ∈ [η |A|, |A| / 3]` such that every dual line `a ∈ B`
has four-fold concurrency degree in `[D, 2 * D)`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ A Q : Finset ℝ², N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      (∀ a ∈ A, η * (A.card : ℝ) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
      η * (A.card : ℝ) ^ 2 ≤ Q.card →
      ∃ (B : Finset ℝ²) (D : ℕ), B ⊆ A ∧
        c * (A.card : ℝ) ≤ B.card ∧
        η * (A.card : ℝ) ≤ D ∧
        3 * D ≤ A.card ∧
        c * (A.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (D : ℝ) ∧
        ∀ a ∈ B,
          D ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ∧
          (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card < 2 * D

/-- Subquadratic sparsity of dyadic `D`-near-regular dual four-fold concurrency arrangements
equipped with the exact pair-packing cap `12 * |Q| ≤ |A| * (|A| - 1)` and Cauchy-Schwarz
hinge second-moment inequality `16 * |Q|² ≤ |A| * ∑ a ∈ A, deg_Q(a)²`. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ (A Q B : Finset ℝ²) (D : ℕ), N ≤ A.card → B ⊆ A →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      (∀ a ∈ A, η * (A.card : ℝ) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
      12 * Q.card ≤ A.card * (A.card - 1) →
      16 * (Q.card : ℝ) ^ 2 ≤ (A.card : ℝ) *
        ∑ a ∈ A, ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) ^ 2 →
      c * (A.card : ℝ) ≤ B.card →
      η * (A.card : ℝ) ≤ D →
      3 * D ≤ A.card →
      c * (A.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (D : ℝ) →
      (∀ a ∈ B,
        D ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ∧
        (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card < 2 * D) →
      (Q.card : ℝ) < η * (A.card : ℝ) ^ 2

/-- Any two distinct dual lines `a ≠ b` intersect in at most one concurrency vertex `q ∈ ℝ²`. -/
theorem dual_pair_unique_concurrency {a b q1 q2 : ℝ²} (hab : a ≠ b)
    (ha1 : q1 1 = a 0 * q1 0 - a 1) (hb1 : q1 1 = b 0 * q1 0 - b 1)
    (ha2 : q2 1 = a 0 * q2 0 - a 1) (hb2 : q2 1 = b 0 * q2 0 - b 1) :
    q1 = q2 := by
  have hslope : a 0 ≠ b 0 := by
    intro h0
    apply hab
    ext i; fin_cases i
    · exact h0
    · have : a 1 = b 1 := by rw [h0] at ha1; linarith
      exact this
  have hq0 : q1 0 = q2 0 := by
    have hmul : (a 0 - b 0) * (q1 0 - q2 0) = 0 := by
      linear_combination (hb1 - ha1) - (hb2 - ha2)
    have hdiff := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hslope)
    linarith
  have hq1 : q1 1 = q2 1 := by rw [ha1, ha2, hq0]
  ext i; fin_cases i
  · exact hq0
  · exact hq1

/-- Exact dual star-degree upper bound: in a dual four-fold concurrency family `Q`, every dual
line `a ∈ A` meets at most `(A.card - 1) / 3` concurrency vertices of `Q`. -/
theorem dual_star_degree_bound {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = 4)
    {a : ℝ²} (ha : a ∈ A) :
    3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card - 1 := by
  let P := Q.filter (fun q => q 1 = a 0 * q 0 - a 1)
  let fiber : ℝ² → Finset ℝ² := fun q => (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a
  have hdisj : (P : Set ℝ²).PairwiseDisjoint fiber := by
    intro q1 hq1 q2 hq2 hne
    apply Finset.disjoint_left.mpr
    intro b hb1 hb2
    obtain ⟨hba, hb1'⟩ := Finset.mem_erase.mp hb1
    have hb2' := (Finset.mem_erase.mp hb2).2
    exact hne (dual_pair_unique_concurrency hba.symm
      (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hb1').2
      (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hb2').2)
  have hcard : ∀ q ∈ P, (fiber q).card = 3 := by
    intro q hq
    obtain ⟨hqQ, hqa⟩ := Finset.mem_filter.mp hq
    dsimp only [fiber]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hqa⟩), hQ4 q hqQ]
  have hsub : P.biUnion fiber ⊆ A.erase a := by
    intro b hb
    obtain ⟨q, _, hbq⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hbq
    exact Finset.mem_erase.mpr ⟨hba, (Finset.mem_filter.mp hbA).1⟩
  calc
    3 * P.card = ∑ q ∈ P, (fiber q).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (P.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (A.erase a).card := Finset.card_le_card hsub
    _ = A.card - 1 := Finset.card_erase_of_mem ha

/-- Exact dual pair-packing conservation law: every four-fold concurrency vertex consumes `12`
ordered distinct pairs of `A` disjointly, giving `12 * Q.card ≤ A.card * (A.card - 1)`. -/
theorem dual_melchior_pair_packing {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    12 * Q.card ≤ A.card * (A.card - 1) := by
  let pairs : ℝ² → Finset (ℝ² × ℝ²) :=
    fun q => (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).offDiag
  have hdisj : (Q : Set ℝ²).PairwiseDisjoint pairs := by
    intro q1 hq1 q2 hq2 hne
    apply Finset.disjoint_left.mpr
    intro ab hab1 hab2
    obtain ⟨ha1, hb1, hab⟩ := Finset.mem_offDiag.mp hab1
    obtain ⟨ha2, hb2, _⟩ := Finset.mem_offDiag.mp hab2
    exact hne (dual_pair_unique_concurrency hab
      (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp hb1).2
      (Finset.mem_filter.mp ha2).2 (Finset.mem_filter.mp hb2).2)
  have hcard : ∀ q ∈ Q, (pairs q).card = 12 := by
    intro q hq
    dsimp only [pairs]
    rw [Finset.offDiag_card, hQ4 q hq]
  have hsub : Q.biUnion pairs ⊆ A.offDiag := by
    intro ab hab
    obtain ⟨q, _, habq⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp habq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hne⟩
  calc
    12 * Q.card = ∑ q ∈ Q, (pairs q).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Q.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ A.offDiag.card := Finset.card_le_card hsub
    _ = A.card * A.card - A.card := Finset.offDiag_card (s := A)
    _ = A.card * (A.card - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Exact dual incidence double-counting identity `∑ a ∈ A, deg_Q(a) = 4 * Q.card`. -/
theorem dual_incidence_double_count {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    ∑ a ∈ A, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card = 4 * Q.card := by
  calc
    ∑ a ∈ A, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
      = ∑ a ∈ A, ∑ q ∈ Q, if q 1 = a 0 * q 0 - a 1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.card_filter]
    _ = ∑ q ∈ Q, ∑ a ∈ A, if q 1 = a 0 * q 0 - a 1 then 1 else 0 := Finset.sum_comm
    _ = ∑ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.card_filter]
    _ = ∑ q ∈ Q, 4 := Finset.sum_congr rfl hQ4
    _ = 4 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact Cauchy-Schwarz hinge second-moment inequality
`16 * |Q|² ≤ |A| * ∑ a ∈ A, deg_Q(a)²`. -/
theorem dual_cauchy_schwarz_hinge_energy {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    16 * (Q.card : ℝ) ^ 2 ≤ (A.card : ℝ) *
      ∑ a ∈ A, ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) ^ 2 := by
  have hsum : (∑ a ∈ A, ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)) =
      4 * (Q.card : ℝ) := by
    exact_mod_cast dual_incidence_double_count hQ4
  have hcs := sq_sum_le_card_mul_sum_sq (s := A)
    (f := fun a => ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ))
  rw [hsum] at hcs
  linarith

/-- Main reduction: dyadic dual-degree bucketing (`H1`) and dyadic near-regular packing/energy
sparsity (`H2`) imply `OMA.R_Erdos101_erdos_101_R6.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6.H2 := by
  intro h1 h2 η hη
  obtain ⟨c, hc, N1, hbucket⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 η c hη hc
  refine ⟨max N1 N2, fun A Q hAN hA5 hQ4 hAdeg => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨B, D, hBA, hBcard, hDge, hDle, hBD, hBdeg⟩ :=
    hbucket A Q ((le_max_left _ _).trans hAN) hA5 hQ4 hAdeg hge
  have hpack := dual_melchior_pair_packing hQ4
  have hcs := dual_cauchy_schwarz_hinge_energy hQ4
  have hlt := hsparse A Q B D ((le_max_right _ _).trans hAN) hBA hA5 hQ4 hAdeg
    hpack hcs hBcard hDge hDle hBD hBdeg
  exact hlt.not_ge hge

end OMA.R_Erdos101_erdos_101_R6_H2_R4
