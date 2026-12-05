import OMAStatements.S_oeis_a206912
import Mathlib

/-!
OEIS A206912: a(n + 1) - a(n) is 1 or 2.

Let A(n) be the set of j ≥ 1 with H(j) < log(n + 1), so a(n) = n + |A(n)|. Then A(n) ⊆ A(n + 1),
and A(n + 1) is finite because log(j + 1) ≤ H(j) forces j ≤ n there. The difference
A(n + 1) \ A(n) has at most one element: if x < y both lie in it, then y ≤ n, so
  H(y) ≥ H(x + 1) = H(x) + 1 / (x + 1) ≥ log(n + 1) + 1 / (n + 1) > log(n + 2),
contradicting H(y) < log(n + 2). Hence |A(n + 1)| is |A(n)| or |A(n)| + 1.
-/

namespace OMA.A206912

open OMA.S_oeis_a206912

def A (n : ℕ) : Set ℕ := {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log ((n : ℝ) + 1)}

lemma harmonic_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  have h : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ)⁻¹ := by positivity
  linarith

lemma log_gap (n : ℕ) :
    Real.log ((n : ℝ) + 1 + 1) < Real.log ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by positivity
  have hne : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hpos.ne']
    linarith
  have h := Real.log_lt_sub_one_of_pos hx hne
  rw [Real.log_div (by positivity) hpos.ne'] at h
  have e : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
    field_simp
    ring
  rw [e] at h
  linarith

lemma mem_lt (n j : ℕ) (hj : j ∈ A n) : j < n := by
  obtain ⟨-, h⟩ := hj
  have h1 := log_add_one_le_harmonic j
  have h1' : Real.log ((j : ℝ) + 1) ≤ (harmonic j : ℝ) := by
    push_cast at h1
    exact h1
  have h2 : Real.log ((j : ℝ) + 1) < Real.log ((n : ℝ) + 1) := lt_of_le_of_lt h1' h
  have h3 := (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2
  have h4 : (j : ℝ) < (n : ℝ) := by linarith
  exact_mod_cast h4

lemma no_two (n : ℕ) (x y : ℕ) (hx : x ∈ A (n + 1) \ A n) (hy : y ∈ A (n + 1) \ A n)
    (hxy : x < y) : False := by
  obtain ⟨⟨hx1, -⟩, hxn⟩ := hx
  obtain ⟨⟨hy1, hylt⟩, -⟩ := hy
  have hxge : Real.log ((n : ℝ) + 1) ≤ (harmonic x : ℝ) := by
    by_contra hc
    push_neg at hc
    exact hxn ⟨hx1, hc⟩
  have hyn : y < n + 1 := mem_lt (n + 1) y ⟨hy1, hylt⟩
  have hmono : harmonic (x + 1) ≤ harmonic y := harmonic_mono (by omega)
  have hsucc : harmonic (x + 1) = harmonic x + ((x + 1 : ℕ) : ℚ)⁻¹ := harmonic_succ x
  have hmonoR : (harmonic x : ℝ) + ((x : ℝ) + 1)⁻¹ ≤ (harmonic y : ℝ) := by
    have h : ((harmonic (x + 1) : ℚ) : ℝ) ≤ ((harmonic y : ℚ) : ℝ) := by exact_mod_cast hmono
    rw [hsucc] at h
    push_cast at h
    exact h
  have hxn' : (x : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ n)
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((x : ℝ) + 1)⁻¹ := by
    apply inv_anti₀ (by positivity)
    linarith
  have hgap := log_gap n
  rw [one_div] at hgap
  have hylt' : (harmonic y : ℝ) < Real.log ((n : ℝ) + 1 + 1) := by
    push_cast at hylt
    exact hylt
  linarith

end OMA.A206912

open OMA.S_oeis_a206912 OMA.A206912 in
theorem OMA.solution : type_of% @OMA.S_oeis_a206912.main := by
  intro n hn
  have hsub : A n ⊆ A (n + 1) := by
    rintro j ⟨h1, h2⟩
    refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hfin : (A (n + 1)).Finite := by
    apply Set.Finite.subset (Finset.range (n + 1)).finite_toSet
    intro j hj
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (mem_lt (n + 1) j hj))
  have hunion : A n ∪ (A (n + 1) \ A n) = A (n + 1) := Set.union_diff_cancel hsub
  have hdisj : Disjoint (A n) (A (n + 1) \ A n) := Set.disjoint_sdiff_right
  have hcard := Set.ncard_union_eq hdisj (hfin.subset hsub) (hfin.subset Set.diff_subset)
  rw [hunion] at hcard
  have hle : (A (n + 1) \ A n).ncard ≤ 1 := by
    rw [Set.ncard_le_one (hfin.subset Set.diff_subset)]
    intro x hx y hy
    rcases Nat.lt_trichotomy x y with h | h | h
    · exact (no_two n x y hx hy h).elim
    · exact h
    · exact (no_two n y x hy hx h).elim
  have e1 : a (n + 1) = (n + 1) + (A (n + 1)).ncard := rfl
  have e2 : a n = n + (A n).ncard := rfl
  omega
