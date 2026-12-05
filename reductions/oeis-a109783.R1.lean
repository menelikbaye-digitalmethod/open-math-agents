import OMAStatements.S_oeis_a109783
import Mathlib

/-!
Reduction of A109783 to testing the levels just below and just above the
proposed threshold. Grouping digits shows that an eventual upper bound
already forces finiteness in every base.
-/

namespace OMA.R_oeis_a109783_R1

open OMA.S_oeis_a109783 Filter
open scoped Topology

private theorem prefix_mem {b k j : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hk : k ∈ lens b) : j ∈ lens b := by
  obtain ⟨_, m, hlo, hhi, hdvd⟩ := hk
  have hp : 0 < b ^ (k - j) := pow_pos (by omega) _
  refine ⟨hj, m / b ^ (k - j), ?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le hp).2
    rwa [← pow_add, show j - 1 + (k - j) = k - 1 by omega]
  · apply (Nat.div_lt_iff_lt_mul hp).2
    rwa [← pow_add, show j + (k - j) = k by omega]
  · intro i hi hij
    rw [Nat.div_div_eq_div_mul, ← pow_add, show k - j + (j - i) = k - i by omega]
    exact hdvd i hi (hij.trans hjk)

private theorem group_digits {b r k : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hm : r * k ∈ lens b) : k ∈ lens (b ^ r) := by
  obtain ⟨_, m, hlo, hhi, hdvd⟩ := hm
  refine ⟨hk, m, ?_, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_sub_left_distrib, mul_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hlo
  · simpa only [← pow_mul] using hhi
  · intro i hi hik
    rw [← pow_mul, Nat.mul_sub_left_distrib]
    exact (dvd_mul_left i r).trans
      (hdvd (r * i) (Nat.mul_pos (by omega) (by omega)) (Nat.mul_le_mul_left r hik))

private theorem bounded_of_power {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (h : BddAbove (lens (b ^ r))) : BddAbove (lens b) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨r * (m + 1), ?_⟩
  intro k hk
  by_contra! hlarge
  have hp := prefix_mem hb (Nat.mul_pos (by omega) (Nat.succ_pos m)) hlarge.le hk
  have hmk : m + 1 ≤ m := hm (group_digits hb hr (Nat.succ_pos m) hp)
  omega

private theorem below_cutoff {b k j : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (h : k ∉ lens b) (hj : j ∈ lens b) : j < k := by
  exact lt_of_not_ge fun hkj => h (prefix_mem hb hk hkj hj)

private theorem lens_nonempty {b : ℕ} (hb : 2 ≤ b) : (lens b).Nonempty := by
  refine ⟨1, le_rfl, 1, by simp, by simpa only [pow_one] using (show 1 < b by omega), ?_⟩
  intro i hi hij
  have : i = 1 := by omega
  simp [this]

private theorem supremum_below_cutoff {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (h : k ∉ lens b) : a b < k := by
  have hs : a b ≤ k - 1 := by
    apply csSup_le (lens_nonempty hb)
    intro j hj
    have := below_cutoff hb hk h hj
    omega
  omega

/-- Above the proposed threshold the indicated level eventually has no witnesses. -/
def H1 : Prop :=
  ∀ c : ℝ, Real.exp 1 < c → ∀ᶠ b : ℕ in atTop, ⌈c * (b : ℝ)⌉₊ ∉ lens b

/-- Below the proposed threshold the indicated level eventually has a witness. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < Real.exp 1 → ∀ᶠ b : ℕ in atTop, ⌈c * (b : ℝ)⌉₊ ∈ lens b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109783.main := by
  intro hupper hlower
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hboundedSoon : ∀ᶠ b : ℕ in atTop, BddAbove (lens b) := by
    filter_upwards [hupper (Real.exp 1 + 1) (by linarith), eventually_ge_atTop (2 : ℕ)]
      with b hb hb2
    have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hk : 1 ≤ ⌈(Real.exp 1 + 1) * (b : ℝ)⌉₊ :=
      Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using mul_pos (by positivity) hbpos)
    exact ⟨_, fun j hj => (below_cutoff hb2 hk hb hj).le⟩
  have hbounded (b : ℕ) (hb : 2 ≤ b) : BddAbove (lens b) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hboundedSoon
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max N 1) (show 1 < b by omega)
    have hr1 : 1 ≤ r := by
      by_contra! hr0
      have : r = 0 := by omega
      simp [this] at hr
    exact bounded_of_power hb hr1 (hN _ ((le_max_left _ _).trans hr.le))
  refine ⟨hbounded, ?_⟩
  have ht : Tendsto (fun b : ℕ => (a b : ℝ) / (b : ℝ)) atTop (𝓝 (Real.exp 1)) := by
    apply tendsto_order.2
    constructor
    · intro w hw
      obtain ⟨c, hwc, hce⟩ := exists_between (max_lt hw he)
      have hc : 0 < c := (le_max_right w 0).trans_lt hwc
      filter_upwards [hlower c hc hce, eventually_ge_atTop (2 : ℕ)] with b hb hb2
      have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hle : ⌈c * (b : ℝ)⌉₊ ≤ a b := le_csSup (hbounded b hb2) hb
      have hreal : c * (b : ℝ) ≤ (a b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
      exact (lt_div_iff₀ hbpos).2
        ((mul_lt_mul_of_pos_right ((le_max_left w 0).trans_lt hwc) hbpos).trans_le hreal)
    · intro w hw
      filter_upwards [hupper w hw, eventually_ge_atTop (2 : ℕ)] with b hb hb2
      have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hk : 1 ≤ ⌈w * (b : ℝ)⌉₊ :=
        Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using mul_pos (he.trans hw) hbpos)
      exact (div_lt_iff₀ hbpos).2 (Nat.lt_ceil.mp (supremum_below_cutoff hb2 hk hb))
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun b : ℕ => (a b : ℝ) / ((b : ℝ) * Real.exp 1)) atTop (𝓝 1)
  simpa [div_div, he.ne'] using ht.div_const (Real.exp 1)

end OMA.R_oeis_a109783_R1
