import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic spread of four-fold dual concurrency vertices on a bounded-degree curve

The target is step `H2` of reduction `R6.H2.R2` of Erdős 101: for a finite set `S ⊆ ℝ²` of dual
line parameters lying on a nonzero algebraic curve `Z(F)` of degree between `4` and `d`, with no
non-vertical line carrying five points of `S`, the number of vertices `q` at which **exactly four**
points of `S` are concurrent is subquadratic in `|S|`: `|Q| < c · |S|²` for every `c > 0` once
`|S|` is large enough.

The subquadratic sparsity is an asymptotic statement whose entire content is a *saving* over the
trivial pair count `|Q| ≤ |S|² / 12`. This reduction isolates that saving in the geometrically
natural per-point (spread) form and leaves the asymptotic passage as an elementary analytic fact:

* `H1` — **spread of the four-fold vertex set along the configuration**: every parameter `a ∈ S`
  is incident to at most `K · |S| / log |S|` vertices of `Q`. This is the quantitative geometric
  input: it says that four-fold concurrency vertices are evenly spread over the curve instead of
  concentrating on a few parameters of `S`.
* `H2` — the elementary analytic fact that `K / log n → 0`, i.e. a logarithmic saving eventually
  beats any prescribed `c > 0`.

Given `H1` and `H2`, `main` proves the target by a genuine double count: every `q ∈ Q` is incident
to exactly four points of `S`, so the total number of incidences is exactly `4|Q|`; summing the
per-point spread bound over the `|S|` points of `S` bounds the same total by `K |S|² / log |S|`.
Hence `|Q| ≤ K |S|² / (4 log |S|)`, and `H2` makes the right-hand side smaller than `c |S|²`.

So the difficulty of the step is moved into the geometric spread estimate `H1` — exactly the form
in which the saving is produced by an algebraic-curve incidence argument — while the counting and
the asymptotic bookkeeping are unconditional.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial

/-- **Spread of four-fold dual concurrency along the curve.** For every degree bound `d` there is
a constant `K > 0` such that, for every configuration of `|S| ≥ 3` dual line parameters on a
nonzero curve of degree `4 ≤ deg F ≤ d`, with no non-vertical line through five parameters and
with `Q` a set of vertices at which exactly four parameters of `S` are concurrent, each parameter
`a ∈ S` is incident to at most `K · |S| / log |S|` of the vertices of `Q`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (S Q : Finset ℝ²), 3 ≤ S.card →
      (∀ q : ℝ², (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ a ∈ S, MvPolynomial.eval (fun i => a i) F = 0) →
        ∀ a ∈ S,
          ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) ≤
            K * (S.card : ℝ) / Real.log (S.card : ℝ)

/-- The logarithmic saving is unbounded: for every constant `K > 0` and every `c > 0` there is
`N` such that `K / log n < c` for all `n ≥ N`. -/
def H2 : Prop :=
  ∀ K c : ℝ, 0 < K → 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K / Real.log (n : ℝ) < c

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2.H2 := by
  intro h1 h2 d c hc
  obtain ⟨K, hKpos, hK⟩ := h1 d
  obtain ⟨N, hN⟩ := h2 (K / 4) c (by positivity) hc
  refine ⟨max N 3, ?_⟩
  intro S Q hScard hno5 hQ4 F hF hdeg4 hdegd hvan
  have hn3 : 3 ≤ S.card := le_trans (le_max_right N 3) hScard
  have hnN : N ≤ S.card := le_trans (le_max_left N 3) hScard
  have hn1 : (1 : ℝ) < (S.card : ℝ) := by
    have h3 : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hn3
    linarith
  have hlogpos : 0 < Real.log (S.card : ℝ) := Real.log_pos hn1
  have hsqpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
  -- Double count of incidences between `S` and `Q`.
  have hdouble :
      (∑ q ∈ Q, ((S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card : ℝ))
        = ∑ a ∈ S, ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) := by
    have hnat := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Q) (t := S) (r := fun q a => q 1 = a 0 * q 0 - a 1)
    exact_mod_cast hnat
  have hleft :
      (∑ q ∈ Q, ((S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card : ℝ)) = 4 * (Q.card : ℝ) := by
    have hterm : ∀ q ∈ Q, ((S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card : ℝ) = 4 := by
      intro q hq
      rw [hQ4 q hq]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hright :
      (∑ a ∈ S, ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ))
        ≤ (S.card : ℝ) * (K * (S.card : ℝ) / Real.log (S.card : ℝ)) := by
    have hstep := Finset.sum_le_sum (fun a ha =>
      hK S Q hn3 hno5 hQ4 F hF hdeg4 hdegd hvan a ha)
    calc (∑ a ∈ S, ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ))
        ≤ ∑ _a ∈ S, (K * (S.card : ℝ) / Real.log (S.card : ℝ)) := hstep
      _ = (S.card : ℝ) * (K * (S.card : ℝ) / Real.log (S.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : 4 * (Q.card : ℝ)
      ≤ (S.card : ℝ) * (K * (S.card : ℝ) / Real.log (S.card : ℝ)) := by
    rw [← hleft, hdouble]
    exact hright
  have hQle : (Q.card : ℝ) ≤ (K / (4 * Real.log (S.card : ℝ))) * (S.card : ℝ) ^ 2 := by
    have h4' : 4 * (Q.card : ℝ)
        ≤ 4 * ((K / (4 * Real.log (S.card : ℝ))) * (S.card : ℝ) ^ 2) := by
      calc 4 * (Q.card : ℝ)
          ≤ (S.card : ℝ) * (K * (S.card : ℝ) / Real.log (S.card : ℝ)) := h4
        _ = 4 * ((K / (4 * Real.log (S.card : ℝ))) * (S.card : ℝ) ^ 2) := by
            field_simp
    linarith
  have hNlt : K / (4 * Real.log (S.card : ℝ)) < c := by
    have h := hN S.card hnN
    rw [div_div] at h
    exact h
  calc (Q.card : ℝ) ≤ (K / (4 * Real.log (S.card : ℝ))) * (S.card : ℝ) ^ 2 := hQle
    _ < c * (S.card : ℝ) ^ 2 := by
        exact mul_lt_mul_of_pos_right hNlt hsqpos

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R1
