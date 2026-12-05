import OMAStatements.S_oeis_a074208

/-!
# A074208: summatory bound, second reduction

The target is `∑_{k≤n} a(k) = O(n^(2+ε))` for every `ε > 0`, where `a n` is the least
`k > 1` with `n ∣ σ(k) - k`.

This file splits the target into two weaker statements:

* `H1`: the contribution of the terms above the quadratic threshold `X²` is `O(X^(2+ε))`.
  This is weaker than the pointwise bound used in the first reduction: a single term may
  be arbitrarily large, only the sum of all large terms is controlled.
* `H2`: the number of moduli `n ≤ X` not covered by the proper-divisor sums of the
  integers `m < t` is at most `X^(2+ε)/t` (the same coverage count as in the first
  reduction).

The layer-cake identity `a(n) = #{t : t ≤ a(n)}` turns the sum of the small terms into
`∑_{t≤X²} #{n : a(n) ≥ t}`; each of those sets is contained in the set of moduli not
covered below `t`, which is what `H2` counts.  The harmonic sum over `t ≤ X²` costs only
`X^δ`, and the tail is exactly `H1`.
-/

namespace OMA.R_oeis_a074208_R2

open OMA.S_oeis_a074208 (a)
open Asymptotics Filter
open scoped Classical BigOperators

private theorem a_le_witness {n m : ℕ} (hm : 1 < m)
    (hd : n ∣ (∑ d ∈ m.divisors, d) - m) : a n ≤ m := by
  unfold a
  exact Nat.sInf_le ⟨hm, hd⟩

private theorem harmonic_square_bound {X : ℕ} {δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) :
    (∑ t ∈ Finset.Icc 1 (X ^ 2), (t : ℝ)⁻¹) ≤ (1 + 2 / δ) * (X : ℝ) ^ δ := by
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hsum : (∑ t ∈ Finset.Icc 1 (X ^ 2), (t : ℝ)⁻¹) ≤ 1 + 2 * Real.log (X : ℝ) := by
    calc
      _ ≤ 1 + Real.log ((X ^ 2 : ℕ) : ℝ) := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log (X ^ 2)
      _ = 1 + 2 * Real.log (X : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow] <;> norm_num
  calc
    _ ≤ 1 + 2 * Real.log (X : ℝ) := hsum
    _ ≤ (X : ℝ) ^ δ + 2 * ((X : ℝ) ^ δ / δ) := by
      linarith only [Real.one_le_rpow hXR hδ.le, Real.log_le_rpow_div (Nat.cast_nonneg X) hδ]
    _ = _ := by ring

/-- The large terms (`a n > X²`) have small total contribution. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
    (∑ n ∈ Finset.Icc 1 X, if X ^ 2 < a n then (a n : ℝ) else 0) ≤
      C * (X : ℝ) ^ (2 + ε)

/-- At thresholds up to `X²`, few moduli escape the proper-divisor sums of smaller integers. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X t : ℕ, 1 ≤ X → 1 ≤ t → t ≤ X ^ 2 →
    (t : ℝ) * (((Finset.Icc 1 X).filter (fun n =>
      ∀ m ∈ Finset.Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m))).card : ℝ) ≤
      C * (X : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074208.main := by
  intro hLarge hCoverage ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A, hA, hLargeA⟩ := hLarge δ hδ
  obtain ⟨C, hC, hCovered⟩ := hCoverage δ hδ
  refine Asymptotics.IsBigO.of_bound (C * (1 + 2 / δ) + A) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : 0 < (X : ℝ) := zero_lt_one.trans_le hXR
  let T := X ^ 2
  let s := Finset.Icc 1 X
  let D : ℝ := C * (X : ℝ) ^ (2 + δ)
  have hD : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg hXp.le _)
  -- termwise layer-cake split
  have hterm : ∀ n ∈ s, (a n : ℝ) ≤
      (((Finset.Icc 1 T).filter (fun t => t ≤ a n)).card : ℝ) +
        (if T < a n then (a n : ℝ) else 0) := by
    intro n _
    have hA' : (Finset.Icc 1 T).filter (fun t => t ≤ a n) =
        Finset.Icc 1 (min T (a n)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      tauto
    have hcard : ((Finset.Icc 1 T).filter (fun t => t ≤ a n)).card = min T (a n) := by
      rw [hA']
      simp
    rw [hcard]
    by_cases h : T < a n
    · rw [if_pos h]
      have hmin : min T (a n) = T := min_eq_left h.le
      rw [hmin]
      have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      linarith
    · rw [if_neg h]
      have hmin : min T (a n) = a n := min_eq_right (by omega)
      rw [hmin]
      simp
  have hsplit : (∑ n ∈ s, (a n : ℝ)) ≤
      (∑ n ∈ s, (((Finset.Icc 1 T).filter (fun t => t ≤ a n)).card : ℝ)) +
      (∑ n ∈ s, (if T < a n then (a n : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  -- the small terms, counted through the level sets
  have hcard_eq : ∀ n : ℕ, (((Finset.Icc 1 T).filter (fun t => t ≤ a n)).card : ℝ)
      = ∑ t ∈ Finset.Icc 1 T, (if t ≤ a n then (1 : ℝ) else 0) := by
    intro n
    rw [Finset.sum_boole]
  have hpart1 : (∑ n ∈ s, (((Finset.Icc 1 T).filter (fun t => t ≤ a n)).card : ℝ))
      ≤ D * ((1 + 2 / δ) * (X : ℝ) ^ δ) := by
    calc
      _ = ∑ n ∈ s, ∑ t ∈ Finset.Icc 1 T, (if t ≤ a n then (1 : ℝ) else 0) := by
        exact Finset.sum_congr rfl fun n _ => hcard_eq n
      _ = ∑ t ∈ Finset.Icc 1 T, ∑ n ∈ s, (if t ≤ a n then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ t ∈ Finset.Icc 1 T, (((s.filter (fun n => t ≤ a n)).card : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro t _
        rw [Finset.sum_boole]
      _ ≤ ∑ t ∈ Finset.Icc 1 T, D * (t : ℝ)⁻¹ := by
        refine Finset.sum_le_sum ?_
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have hSub : s.filter (fun n => t ≤ a n) ⊆ s.filter (fun n =>
            ∀ m ∈ Finset.Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m)) := by
          intro n hn
          obtain ⟨hns, hna⟩ := Finset.mem_filter.mp hn
          refine Finset.mem_filter.mpr ⟨hns, ?_⟩
          intro m hm hd
          obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
          exact (not_lt_of_ge hna) ((a_le_witness (by omega) hd).trans_lt hm2)
        have hCard : ((s.filter (fun n => t ≤ a n)).card : ℝ) ≤
            ((s.filter (fun n => ∀ m ∈ Finset.Ico 2 t,
              ¬ (n ∣ (∑ d ∈ m.divisors, d) - m))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hSub
        have htp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ htp).mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left hCard htp.le).trans
          (hCovered X t hX ht1 (by simpa [T] using ht2))
      _ = D * ∑ t ∈ Finset.Icc 1 T, (t : ℝ)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ D * ((1 + 2 / δ) * (X : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (harmonic_square_bound hX hδ) hD
  -- the tail is exactly H1
  have hpart2 : (∑ n ∈ s, (if T < a n then (a n : ℝ) else 0))
      ≤ A * (X : ℝ) ^ (2 + δ) := by
    simpa [s, T] using hLargeA X hX
  have hExp : 2 + ε = (2 + δ) + δ := by dsimp [δ]; ring
  have hXpow : (X : ℝ) ^ (2 + ε) = (X : ℝ) ^ (2 + δ) * (X : ℝ) ^ δ := by
    rw [hExp, Real.rpow_add hXp]
  have hXδ : 1 ≤ (X : ℝ) ^ δ := Real.one_le_rpow hXR hδ.le
  have hCombined : (∑ n ∈ s, (a n : ℝ)) ≤
      (C * (1 + 2 / δ) + A) * (X : ℝ) ^ (2 + ε) := by
    calc
      _ ≤ (∑ n ∈ s, (((Finset.Icc 1 T).filter (fun t => t ≤ a n)).card : ℝ)) +
          (∑ n ∈ s, (if T < a n then (a n : ℝ) else 0)) := hsplit
      _ ≤ D * ((1 + 2 / δ) * (X : ℝ) ^ δ) + A * (X : ℝ) ^ (2 + δ) :=
        add_le_add hpart1 hpart2
      _ ≤ (C * (1 + 2 / δ) + A) * (X : ℝ) ^ (2 + ε) := by
        rw [hXpow]
        have hu : 0 ≤ (X : ℝ) ^ (2 + δ) := Real.rpow_nonneg hXp.le _
        have h1 : A * (X : ℝ) ^ (2 + δ) ≤
            A * ((X : ℝ) ^ (2 + δ) * (X : ℝ) ^ δ) := by
          apply mul_le_mul_of_nonneg_left _ hA
          calc (X : ℝ) ^ (2 + δ) = (X : ℝ) ^ (2 + δ) * 1 := by ring
            _ ≤ (X : ℝ) ^ (2 + δ) * (X : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left hXδ hu
        have h2 : D * ((1 + 2 / δ) * (X : ℝ) ^ δ) =
            C * (1 + 2 / δ) * ((X : ℝ) ^ (2 + δ) * (X : ℝ) ^ δ) := by
          dsimp [D]
          ring
        rw [h2]
        linarith [h1]
  change ‖∑ n ∈ s, (a n : ℝ)‖ ≤ (C * (1 + 2 / δ) + A) * ‖(X : ℝ) ^ (2 + ε)‖
  have hSumNonneg : 0 ≤ ∑ n ∈ s, (a n : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hSumNonneg, Real.norm_of_nonneg (Real.rpow_nonneg hXp.le _)]
  exact hCombined

end OMA.R_oeis_a074208_R2
