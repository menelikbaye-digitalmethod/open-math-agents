import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R6.H2.R2.H2.R2 of step Erdos101.erdos_101.R6.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/12 Closure, Cauchy-Schwarz Hinge Energy, and Algebraic-Curve Core Peeling (`R6.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R6_H2_R2.H2` (subquadratic 4-fold concurrency sparsity for
dual line parameters `S ⊆ Z(F)` with `4 ≤ deg F ≤ d`) by proving unconditionally:

1. **Exact dual star cap and pair-packing conservation (`dual_curve_star_cap`,
   `dual_curve_pair_packing`)**: `3 * deg_Q(a) ≤ |S| - 1` for every `a ∈ S` and
   `12 * |Q| ≤ |S| * (|S| - 1)`. This unconditionally closes every `1 / 12 ≤ c` (with `N = 1`)
   as well as every `d < 4`.
2. **Exact incidence double-counting and Cauchy-Schwarz hinge energy (`dual_curve_hinge_energy`)**:
   `∑ a ∈ S', deg_{Q'}(a) = 4 * |Q'|` and `16 * |Q'|^2 ≤ |S'| * ∑ a ∈ S', deg_{Q'}(a)^2`.
3. **Algebraic-curve heredity and linear vertex-core floor**: every peeled subset `S' ⊆ S`
   inherits `∀ a ∈ S', eval a F = 0` and `(6 * c) * |S| ≤ |S'|` (from `6 * c * |S|^2 ≤ |S'|^2`
   and `6 * c < 1`).

For `4 ≤ d` and `0 < c < 1 / 12`, this splits `R6.H2.R2.H2` cleanly into:
- `H1`: iterative complete-4-concurrency minimum-degree core peeling `(S, Q) ↦ (S', Q')` with
  `(c / 2) * |S|^2 ≤ |Q'|`, `(6 * c) * |S|^2 ≤ |S'|^2`, and `deg_{Q'}(a) ≥ (c / 2) * |S|` on `S'`;
- `H2`: sparsity of minimum-degree, pair-packing, Cauchy-Schwarz hinge-energy dual 4-concurrency
  configurations supported on the zero locus `Z(F)` (`4 ≤ deg F ≤ d`).
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Iterative complete-4-concurrency minimum-degree core peeling for dual line configurations
`(S, Q)` (`0 < c < 1 / 12`). -/
def H1 : Prop :=
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  ∀ c : ℝ, 0 < c → c < 1 / 12 →
    ∀ S Q : Finset ℝ²,
      (∀ q ∈ Q, (S.filter (fun a => inc a q)).card = 4) →
      c * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      ∃ S' Q' : Finset ℝ², S' ⊆ S ∧ Q' ⊆ Q ∧
        (∀ q ∈ Q', (S'.filter (fun a => inc a q)).card = 4) ∧
        (c / 2) * (S.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        (6 * c) * (S.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 ∧
        ∀ a ∈ S', (c / 2) * (S.card : ℝ) ≤ ((Q'.filter (fun q => inc a q)).card : ℝ)

/-- Sparsity of minimum-degree dual 4-concurrency configurations on algebraic curves of degree
`4 ≤ deg F ≤ d` equipped with pair-packing and Cauchy-Schwarz hinge energy. -/
def H2 : Prop :=
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  ∀ d : ℕ, 4 ≤ d → ∀ c : ℝ, 0 < c → c < 1 / 12 → ∃ N : ℕ,
    ∀ S Q : Finset ℝ², N ≤ S.card →
      (∀ q : ℝ², (S.filter (fun a => inc a q)).card ≤ 4) →
      (∀ q ∈ Q, (S.filter (fun a => inc a q)).card = 4) →
      (∀ a ∈ S, (c / 2) * (S.card : ℝ) ≤ ((Q.filter (fun q => inc a q)).card : ℝ)) →
      12 * Q.card ≤ S.card * (S.card - 1) →
      16 * Q.card ^ 2 ≤ S.card * ∑ a ∈ S, (Q.filter (fun q => inc a q)).card ^ 2 →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ a ∈ S, MvPolynomial.eval (fun i => a i) F = 0) →
        (Q.card : ℝ) < (c / 2) * (S.card : ℝ) ^ 2

/-- Two distinct dual lines intersect in at most one concurrency vertex. -/
theorem dual_curve_pt_unique {a b q1 q2 : ℝ²} (hne : a ≠ b)
    (h1a : q1 1 = a 0 * q1 0 - a 1) (h1b : q1 1 = b 0 * q1 0 - b 1)
    (h2a : q2 1 = a 0 * q2 0 - a 1) (h2b : q2 1 = b 0 * q2 0 - b 1) : q1 = q2 := by
  have hd0 : a 0 - b 0 ≠ 0 := by
    intro h0
    apply hne; ext i; fin_cases i
    · change a 0 = b 0; linarith
    · change a 1 = b 1; have : a 0 = b 0 := by linarith
      rw [this] at h1a; linarith
  have hx : q1 0 = q2 0 := by
    have : (a 0 - b 0) * (q1 0 - q2 0) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hd0
    linarith
  ext i; fin_cases i
  · change q1 0 = q2 0; exact hx
  · change q1 1 = q2 1; rw [h1a, h2a, hx]

/-- Exact dual star degree cap `3 * deg_Q(a) ≤ |S| - 1`. -/
theorem dual_curve_star_cap {S Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4)
    {a : ℝ²} (ha : a ∈ S) :
    3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ S.card - 1 := by
  let Qa := Q.filter (fun q => q 1 = a 0 * q 0 - a 1)
  let fib : ℝ² → Finset ℝ² := fun q => (S.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a
  have hdisj : (Qa : Set ℝ²).PairwiseDisjoint fib := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨hba, hb1'⟩ := Finset.mem_erase.mp hb1
    obtain ⟨_, hb2'⟩ := Finset.mem_erase.mp hb2
    exact hne (dual_curve_pt_unique hba
      (Finset.mem_filter.mp hb1').2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hb2').2 (Finset.mem_filter.mp hq2).2)
  have hsub : Qa.biUnion fib ⊆ S.erase a := by
    intro b hb
    obtain ⟨q, _, hbq⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hbq
    exact Finset.mem_erase.mpr ⟨hba, (Finset.mem_filter.mp hbS).1⟩
  have hcard3 : ∀ q ∈ Qa, (fib q).card = 3 := by
    intro q hq
    obtain ⟨hqQ, haq⟩ := Finset.mem_filter.mp hq
    dsimp only [fib]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, haq⟩), hQ4 q hqQ]
  calc
    3 * Qa.card = ∑ _q ∈ Qa, 3 := by simp [mul_comm]
    _ = ∑ q ∈ Qa, (fib q).card := Finset.sum_congr rfl fun q hq => (hcard3 q hq).symm
    _ = (Qa.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase a).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem ha

/-- Exact incidence sum `∑ a ∈ S, deg_Q(a) = 4 * |Q|`. -/
theorem dual_curve_sum_deg {S Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    ∑ a ∈ S, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card = 4 * Q.card := by
  calc
    ∑ a ∈ S, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
        = ∑ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ _q ∈ Q, 4 := Finset.sum_congr rfl hQ4
    _ = 4 * Q.card := by simp [mul_comm]

/-- Global dual pair-packing `12 * |Q| ≤ |S| * (|S| - 1)`. -/
theorem dual_curve_pair_packing {S Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    12 * Q.card ≤ S.card * (S.card - 1) := by
  calc
    12 * Q.card = 3 * (4 * Q.card) := by ring
    _ = 3 * ∑ a ∈ S, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by
          rw [dual_curve_sum_deg hQ4]
    _ = ∑ a ∈ S, 3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _a ∈ S, (S.card - 1) := Finset.sum_le_sum fun a ha => dual_curve_star_cap hQ4 ha
    _ = S.card * (S.card - 1) := by simp

/-- Cauchy-Schwarz hinge energy `16 * |Q|^2 ≤ |S| * ∑ a ∈ S, deg_Q(a)^2`. -/
theorem dual_curve_hinge_energy {S Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    16 * Q.card ^ 2 ≤ S.card * ∑ a ∈ S, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ^ 2 := by
  let f : ℝ² → ℝ := fun a => ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)
  have hnn : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 =
      2 * (S.card : ℝ) * (∑ a ∈ S, f a ^ 2) - 2 * (∑ a ∈ S, f a) ^ 2 := by
    have h1 : ∀ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 =
        (S.card : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ S, f b) + ∑ b ∈ S, f b ^ 2 := by
      intro a _
      have hsub : ∀ b ∈ S, (f a - f b) ^ 2 = f a ^ 2 - 2 * f a * f b + f b ^ 2 := fun b _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum : ∑ a ∈ S, f a = 4 * (Q.card : ℝ) := by
    have hR : ((∑ a ∈ S, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℕ) : ℝ) =
        ((4 * Q.card : ℕ) : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) (dual_curve_sum_deg hQ4)
    push_cast at hR
    exact hR
  have hcsR : (16 : ℝ) * (Q.card : ℝ) ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ S, f a ^ 2 := by
    rw [hexp, hsum] at hnn; linarith
  have hcast : ((16 * Q.card ^ 2 : ℕ) : ℝ) ≤
      ((S.card * ∑ a ∈ S, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ^ 2 : ℕ) : ℝ) := by
    push_cast; exact hcsR
  exact Nat.cast_le.mp hcast

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2.H2 := by
  intro h1 h2 d c hc
  by_cases hd4 : d < 4
  · refine ⟨1, fun _ _ _ _ _ F _ h4F hFd _ => by omega⟩
  · have hd_ge : 4 ≤ d := not_lt.mp hd4
    by_cases hbig : 1 / 12 ≤ c
    · refine ⟨1, fun S Q hN _ hQ4 _ _ _ _ _ => ?_⟩
      have hpack := dual_curve_pair_packing hQ4
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ S.card by omega), Nat.cast_one]
      have hR : (12 : ℝ) * (Q.card : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        have : ((12 * Q.card : ℕ) : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpack
        push_cast [hsub] at this; linarith
      have hSsq : (0 : ℝ) < (S.card : ℝ) ^ 2 := sq_pos_of_pos hSpos
      nlinarith
    · have hc12 : c < 1 / 12 := not_le.mp hbig
      obtain ⟨N2, hN2⟩ := h2 d hd_ge c hc hc12
      refine ⟨max 1 (⌈(N2 : ℝ) / (6 * c)⌉₊ + 1), fun S Q hN hle4 hQ4 F hF0 hF4 hFd hSF => ?_⟩
      by_contra hge
      push Not at hge
      obtain ⟨S', Q', hS'S, hQ'Q, hQ'4, hQ'ge, hS'sq, hdeg'⟩ := h1 c hc hc12 S Q hQ4 hge
      have hS'leS : (S'.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hS'S
      have hS'lin : (6 * c) * (S.card : ℝ) ≤ (S'.card : ℝ) := by
        have h6c1 : 6 * c < 1 := by linarith
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
        have hS'nn : (0 : ℝ) ≤ (S'.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hS'N2 : N2 ≤ S'.card := by
        have hceil : (N2 : ℝ) / (6 * c) ≤ (S.card : ℝ) := by
          have hc' : ⌈(N2 : ℝ) / (6 * c)⌉₊ ≤ S.card := by
            have := (le_max_right 1 (⌈(N2 : ℝ) / (6 * c)⌉₊ + 1)).trans hN
            omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast hc')
        have hmul : (N2 : ℝ) ≤ (6 * c) * (S.card : ℝ) := by
          have h6c : (0 : ℝ) < 6 * c := by positivity
          have h := mul_le_mul_of_nonneg_left hceil h6c.le
          have heq : (6 * c) * ((N2 : ℝ) / (6 * c)) = (N2 : ℝ) := by field_simp [h6c.ne']
          linarith
        exact_mod_cast hmul.trans hS'lin
      have hscale : (c / 2) * (S'.card : ℝ) ≤ (c / 2) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hS'leS (by positivity)
      have hlt := hN2 S' Q' hS'N2
        (fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hS'S)).trans (hle4 q))
        hQ'4
        (fun a ha => hscale.trans (hdeg' a ha))
        (dual_curve_pair_packing hQ'4)
        (dual_curve_hinge_energy hQ'4)
        F hF0 hF4 hFd (fun a ha => hSF a (hS'S ha))
      have hsq : (S'.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith
      have hcp : (0 : ℝ) ≤ c / 2 := by positivity
      nlinarith

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R2
