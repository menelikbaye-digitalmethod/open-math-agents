import OMAReductions.R_oeis_a323831_R1

/-!
# Cycle reduction by minimum element for the first-deletion map

Any cycle of the first-deletion map `J` contains a minimal element `m`.
If `m ≤ 100`, the cycle already visits the verified small basin.
Otherwise `100 < m`, and either the cycle has period `1` (a fixed point `> 100`)
or period `r ≥ 2` with `m` minimal along the cycle.
-/

namespace OMA.R_oeis_a323831_R1_H1_R1

open OMA.S_oeis_a323831

private theorem iterate_mul_eq (J : ℕ → ℕ) {n r : ℕ} (hn : J^[r] n = n) (q : ℕ) :
    J^[r * q] n = n := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hn, ih]

private theorem iterate_mod_eq (J : ℕ → ℕ) {n r : ℕ} (hn : J^[r] n = n) (k : ℕ) :
    J^[k] n = J^[k % r] n := by
  conv_lhs => rw [← Nat.div_add_mod k r]
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_mul_eq J hn]

private theorem cycle_min_reduction (J : ℕ → ℕ)
    (h1 : ∀ m : ℕ, 100 < m → J m ≠ m)
    (h2 : ∀ m r : ℕ, 100 < m → 2 ≤ r → (∀ k : ℕ, m ≤ J^[k] m) → J^[r] m ≠ m) :
    ∀ n r : ℕ, 0 < r → J^[r] n = n → ∃ i : ℕ, J^[i] n ≤ 100 := by
  intro n r hr hcyc
  obtain ⟨k₀, _, hk₀_min⟩ :=
    Finset.exists_min_image (Finset.range r) (fun k => J^[k] n) ⟨0, Finset.mem_range.mpr hr⟩
  set m := J^[k₀] n
  by_cases hm : m ≤ 100
  · exact ⟨k₀, hm⟩
  have hm_gt : 100 < m := Nat.lt_of_not_le hm
  have hm_cyc : J^[r] m = m := by
    dsimp [m]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
  have hm_min : ∀ k : ℕ, m ≤ J^[k] m := by
    intro k
    dsimp [m]
    rw [← Function.iterate_add_apply, iterate_mod_eq J hcyc (k + k₀)]
    exact hk₀_min _ (Finset.mem_range.mpr (Nat.mod_lt (k + k₀) hr))
  rcases Nat.eq_or_lt_of_le hr with h_one | hr2
  · rw [← h_one] at hm_cyc
    exact absurd (by simpa using hm_cyc) (h1 m hm_gt)
  · exact absurd hm_cyc (h2 m r hm_gt hr2 hm_min)

open Classical

/-- The first-deletion map has no fixed point greater than 100. -/
def H1 : Prop :=
  let J (n : ℕ) := if h : ∃ i : ℕ, i < 21 ∧ T (2^i*n) ≠ 2^(i+1)*n then
    T (2^(Nat.find h)*n) else 0
  ∀ m : ℕ, 100 < m → J m ≠ m

/-- The first-deletion map has no nontrivial cycle with minimum element greater than 100. -/
def H2 : Prop :=
  let J (n : ℕ) := if h : ∃ i : ℕ, i < 21 ∧ T (2^i*n) ≠ 2^(i+1)*n then
    T (2^(Nat.find h)*n) else 0
  ∀ m r : ℕ, 100 < m → 2 ≤ r → (∀ k : ℕ, m ≤ J^[k] m) → J^[r] m ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a323831_R1.H1 := by
  intro h1 h2
  exact cycle_min_reduction _ h1 h2

end OMA.R_oeis_a323831_R1_H1_R1
