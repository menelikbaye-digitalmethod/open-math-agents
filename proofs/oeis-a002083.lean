import OMAStatements.S_oeis_a002083
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-!
From index two onwards, the Narayana–Zidek–Capell numbers are first
differences of the auxiliary sequence. Its normalized terms decrease to
their infimum. The normalization of the first difference is then a linear
combination of two consecutive normalized terms.
-/

namespace OMA.S_oeis_a002083

open Filter Set
open scoped Topology

private theorem un (n : ℕ) : u (n+2) = 2 * u (n+1) - u (n/2) := by
  rw [u]

private theorem an (n : ℕ) :
    a (n+3) = 2 * a (n+2) - (if (n+2)%2 = 0 then a ((n+2)/2) else 0) := by
  rw [a]

private theorem ad (n : ℕ) : a (n+2) = u (n+1) - u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [a, u]
    | succ n =>
      cases n with
      | zero => norm_num [a, u]
      | succ n =>
        change a (n+4) = u (n+3) - u (n+2)
        rw [show n+4 = (n+1)+3 by omega, an (n+1),
          show n+3 = (n+1)+2 by omega, un (n+1)]
        have hprev : a (n+3) = u (n+2) - u (n+1) := ih (n+1) (by omega)
        rw [hprev]
        rw [show n+1+1 = n+2 by omega]
        have hd : u (n+2) = 2 * u (n+1) - u (n/2) := un n
        by_cases he : ((n+1)+2)%2 = 0
        · have ha : ((n+1)+2)/2 = n/2+2 := by omega
          have hb : (n+1)/2 = n/2+1 := by omega
          rw [if_pos he, ha, hb, ih (n/2) (by omega)]
          omega
        · have hb : (n+1)/2 = n/2 := by omega
          rw [if_neg he, hb]
          omega

private theorem um : Monotone u := by
  intro m n hm
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact le_rfl
  | succ n ih =>
    obtain rfl | hm := Nat.eq_or_lt_of_le hm
    · exact le_rfl
    have lower : u m ≤ u n := by apply ih; omega
    apply lower.trans
    cases n with
    | zero => norm_num [u]
    | succ n =>
      rw [un n]
      have smaller : u (n/2) ≤ u (n+1) := by apply ih; omega
      omega

private theorem up (n : ℕ) : 0 ≤ u n := by
  simpa [u] using um (Nat.zero_le n)

private theorem na : Antitone normalizedU := by
  apply antitone_nat_of_succ_le
  intro n
  have hnonneg : (0 : ℝ) ≤ (u (n/2) : ℝ) := by exact_mod_cast up (n/2)
  have hpow : (0 : ℝ) < 2^ (n+1) := by positivity
  unfold normalizedU
  rw [un n, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, pow_succ]
  apply (div_le_div_iff₀ (by positivity) hpow).2
  nlinarith

private theorem nl :
    Tendsto normalizedU atTop (𝓝 atkinsonNegroSantoro) := by
  apply tendsto_atTop_ciInf na
  refine ⟨0, ?_⟩
  rintro r ⟨n, rfl⟩
  exact div_nonneg (by exact_mod_cast up (n+1)) (by positivity)

private theorem sd (n : ℕ) :
    (a (n+3) : ℝ) / (2 : ℝ) ^ ((n+3)-3) = 4 * normalizedU (n+1) - 2 * normalizedU n := by
  rw [show n+3 = (n+1)+2 by omega, ad (n+1), Int.cast_sub]
  unfold normalizedU
  rw [show n+1+2-3 = n by omega, pow_succ (2 : ℝ) (n+1), pow_succ (2 : ℝ) n]
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp
  ring

end OMA.S_oeis_a002083

open OMA.S_oeis_a002083 Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a002083.main := by
  apply (tendsto_add_atTop_iff_nat 3).1
  have hs := (tendsto_add_atTop_iff_nat 1).2 nl
  have h := (hs.const_mul (4 : ℝ)).sub (nl.const_mul (2 : ℝ))
  rw [show 4 * atkinsonNegroSantoro - 2 * atkinsonNegroSantoro =
    2 * atkinsonNegroSantoro by ring] at h
  simpa only [sd] using h
