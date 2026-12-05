import OMAStatements.S_oeis_a199307
import Mathlib.Tactic

-- Reduction oeis-a199307.R1 of A199307: Primes of the form 4*k^3 + 1.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A199307: primes of the form `4 * k ^ 3 + 1`

The target is Bunyakovsky's conjecture for the irreducible cubic `4 X ^ 3 + 1`: no polynomial of
degree at least two is known to take infinitely many prime values.  The natural reduction, and the
one taken here, is the Bateman–Horn conjecture specialised to this cubic.

* `H1` is the Euler-product half of Bateman–Horn for `4 X ^ 3 + 1`: the partial products
  `∏_{p < N} (1 - 1/p)⁻¹ (1 - ω_f(p)/p)`, where `ω_f(p)` is the number of roots of
  `4 X ^ 3 + 1` modulo `p`, converge to a positive limit `C`.  This is a Mertens-type theorem for
  the cubic field `ℚ[x]/(4 x ^ 3 + 1)`; it is not in Mathlib at this version.
* `H2` is the asymptotic half: given that the limit is the positive number `C`, the count of
  `k ≤ x` with `4 k ^ 3 + 1` prime is asymptotic to `(C / 3) * x / log x` (the degree of the cubic
  is `3`).  This is the open part of Bateman–Horn, and no instance for a polynomial of degree at
  least two is known.

The file then proves that this positive-density asymptotic forces the set of primes to be
infinite: an asymptotic count tending to infinity cannot be bounded, and `k ↦ 4 k ^ 3 + 1` is
injective.
-/

namespace OMA.R_oeis_a199307_R1

open Filter Asymptotics
open scoped Topology Asymptotics

/-- Euler-product half of Bateman–Horn for the cubic `4 X ^ 3 + 1`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N,
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} : ℝ) / p))
      atTop (𝓝 C)

/-- Asymptotic half of Bateman–Horn for the cubic `4 X ^ 3 + 1`. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C →
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N,
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} : ℝ) / p))
      atTop (𝓝 C) →
      (fun x : ℝ => (((Finset.range (⌊x⌋₊ + 1)).filter
          (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card : ℝ)) ~[atTop]
        (fun x : ℝ => C / 3 * x / Real.log x)

/-- For a positive constant `c`, `c * x / log x` tends to infinity. -/
lemma tendsto_const_mul_div_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => c * x / Real.log x) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hpos : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hlog, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (by positivity)
  have hinv : Tendsto (fun x : ℝ => (Real.log x / x)⁻¹) atTop atTop :=
    hpos.inv_tendsto_nhdsGT_zero
  have heq : (fun x : ℝ => (Real.log x / x)⁻¹) =ᶠ[atTop] (fun x : ℝ => x / Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by positivity
    have hlx : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    field_simp
  have hxlog : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop :=
    (tendsto_congr' heq).1 hinv
  have hmul : Tendsto (fun x : ℝ => c * (x / Real.log x)) atTop atTop :=
    hxlog.const_mul_atTop hc
  refine (tendsto_congr' ?_).1 hmul
  filter_upwards with x
  ring

-- The set of `k` with `4 * k ^ 3 + 1` prime is infinite, given a positive-density
-- asymptotic count.
set_option maxHeartbeats 1000000 in
lemma infinite_of_asymptotic
    (hcnt : Tendsto (fun x : ℝ => (((Finset.range (⌊x⌋₊ + 1)).filter
        (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card : ℝ)) atTop atTop) :
    Set.Infinite {k : ℕ | (4 * k ^ 3 + 1).Prime} := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hbound : ∀ x : ℝ,
      ((Finset.range (⌊x⌋₊ + 1)).filter (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card ≤ B + 1 := by
    intro x
    have hsub : (Finset.range (⌊x⌋₊ + 1)).filter (fun k : ℕ => (4 * k ^ 3 + 1).Prime)
        ⊆ Finset.range (B + 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have := hB hk.2
      omega
    calc ((Finset.range (⌊x⌋₊ + 1)).filter (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card
        ≤ (Finset.range (B + 1)).card := Finset.card_le_card hsub
      _ = B + 1 := Finset.card_range _
  have hge := hcnt.eventually_ge_atTop ((B : ℝ) + 2)
  rw [Filter.eventually_atTop] at hge
  obtain ⟨x0, hx0⟩ := hge
  have h1 : (B : ℝ) + 2 ≤ (((Finset.range (⌊x0⌋₊ + 1)).filter
      (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card : ℝ) := hx0 x0 le_rfl
  have h2 : (((Finset.range (⌊x0⌋₊ + 1)).filter
      (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card : ℝ) ≤ (B : ℝ) + 1 := by
    exact_mod_cast hbound x0
  linarith

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199307.main := by
  intro h1 h2
  obtain ⟨C, hCpos, hconv⟩ := h1
  have hasy := h2 C hCpos hconv
  have hbase : Tendsto (fun x : ℝ => C / 3 * x / Real.log x) atTop atTop :=
    tendsto_const_mul_div_log_atTop (by positivity)
  have hcnt : Tendsto (fun x : ℝ => (((Finset.range (⌊x⌋₊ + 1)).filter
      (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card : ℝ)) atTop atTop :=
    hasy.tendsto_atTop_iff.mpr hbase
  have hT : Set.Infinite {k : ℕ | (4 * k ^ 3 + 1).Prime} :=
    infinite_of_asymptotic hcnt
  refine Set.infinite_of_injOn_mapsTo (f := fun k : ℕ => 4 * k ^ 3 + 1) ?_ ?_ hT
  · intro a _ b _ hab
    have h1 : 4 * a ^ 3 = 4 * b ^ 3 := Nat.add_right_cancel hab
    have h2 : a ^ 3 = b ^ 3 := Nat.mul_left_cancel (by norm_num) h1
    exact Nat.pow_left_injective (by norm_num) h2
  · intro k hk
    exact ⟨hk, k, rfl⟩

end OMA.R_oeis_a199307_R1
