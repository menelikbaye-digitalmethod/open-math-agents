import OMAStatements.S_mo_385731
import Mathlib

-- Problem: mo-385731, minimal growth condition for a rearrangement
-- Upstream: formal-conjectures statements/mo-385731.lean:0 (declaration OMA.S_mo_385731.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the statement asserts that unbounded displacement of a bijection of
-- the naturals along some sequence is sufficient for changing the sum of some convergent series.
-- That is false, and this is known: a comment by fedja under the MathOverflow question 385731
-- says so and recalls the classical criterion (a permutation preserves all sums iff the images of
-- initial segments are unions of a bounded number of intervals). The statement file itself says
-- that the proof file proves the negation. Nothing new is claimed here; this is a formalization
-- of an elementary counterexample.
--
-- Counterexample. Let f swap k*k and k*k+k for every k and fix all other numbers. Then
-- |f(k*k) - k*k| = k tends to infinity, but f maps every initial segment {0..m*m-1} onto itself,
-- so the partial sums of the rearranged series and of the original series agree along N = m*m.
-- If both series converge, the two limits are equal.

namespace OMA.Mo385731

/-- Swap `k * k` and `k * k + k` for every `k`; all other numbers stay fixed. -/
def f (x : ℕ) : ℕ :=
  if x = Nat.sqrt x * Nat.sqrt x then x + Nat.sqrt x
  else if x = Nat.sqrt x * Nat.sqrt x + Nat.sqrt x then x - Nat.sqrt x else x

theorem sqrt_sq_add (s : ℕ) : Nat.sqrt (s * s + s) = s :=
  Nat.sqrt_add_eq s (Nat.le_add_right s s)

theorem f_sq (s : ℕ) : f (s * s) = s * s + s := by
  unfold f
  rw [Nat.sqrt_eq]
  simp

theorem f_sq_add (s : ℕ) : f (s * s + s) = s * s := by
  unfold f
  rw [sqrt_sq_add]
  by_cases hs : s = 0
  · subst hs
    simp
  · have h1 : ¬ (s * s + s = s * s) := by omega
    rw [if_neg h1, if_pos rfl]
    omega

theorem f_invol (x : ℕ) : f (f x) = x := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt x := ⟨_, rfl⟩
  by_cases h1 : x = s * s
  · rw [h1, f_sq, f_sq_add]
  · by_cases h2 : x = s * s + s
    · rw [h2, f_sq_add, f_sq]
    · have hx : f x = x := by
        unfold f
        rw [← hs, if_neg h1, if_neg h2]
      rw [hx, hx]

theorem f_lt (m x : ℕ) (hx : x < m * m) : f x < m * m := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt x := ⟨_, rfl⟩
  have hsm : s < m := by
    rw [hs]
    exact Nat.sqrt_lt.mpr hx
  have hle : s * s ≤ x := by
    rw [hs]
    exact Nat.sqrt_le x
  have hmm : (s + 1) * (s + 1) ≤ m * m := Nat.mul_le_mul hsm hsm
  have hexp : (s + 1) * (s + 1) = s * s + s + s + 1 := by ring
  by_cases h1 : x = s * s
  · rw [h1, f_sq]
    omega
  · by_cases h2 : x = s * s + s
    · rw [h2, f_sq_add]
      omega
    · have hfx : f x = x := by
        unfold f
        rw [← hs, if_neg h1, if_neg h2]
      rw [hfx]
      exact hx

def sigma : ℕ ≃ ℕ := ⟨f, f, f_invol, f_invol⟩

theorem sigma_apply (x : ℕ) : sigma x = f x := rfl

theorem sum_eq (a : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m * m), a (sigma i) = ∑ i ∈ Finset.range (m * m), a i := by
  refine Finset.sum_nbij' f f ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    exact f_lt m x hx
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    exact f_lt m x hx
  · intro x _
    exact f_invol x
  · intro x _
    exact f_invol x
  · intro x _
    rfl

theorem tendsto_sq : Filter.Tendsto (fun m : ℕ => m * m) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun m => Nat.le_mul_self m) Filter.tendsto_id

theorem displacement :
    Filter.Tendsto (fun k : ℕ => |((sigma (k * k) : ℤ) - ((k * k : ℕ) : ℤ))|)
      Filter.atTop Filter.atTop := by
  have h : (fun k : ℕ => |((sigma (k * k) : ℤ) - ((k * k : ℕ) : ℤ))|) = fun k : ℕ => (k : ℤ) := by
    funext k
    rw [sigma_apply, f_sq]
    push_cast
    rw [add_sub_cancel_left]
    exact abs_of_nonneg (Int.natCast_nonneg k)
  rw [h]
  exact tendsto_natCast_atTop_atTop

end OMA.Mo385731

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385731.main) := by
  intro h
  obtain ⟨a, L, L', h1, h2, hne⟩ :=
    h OMA.Mo385731.sigma (fun k => k * k) OMA.Mo385731.displacement
  apply hne
  have t1 := h1.comp OMA.Mo385731.tendsto_sq
  have t2 := h2.comp OMA.Mo385731.tendsto_sq
  have heq : ((fun N => ∑ i ∈ Finset.range N, a (OMA.Mo385731.sigma i)) ∘ fun m : ℕ => m * m)
      = ((fun N => ∑ i ∈ Finset.range N, a i) ∘ fun m : ℕ => m * m) := by
    funext m
    exact OMA.Mo385731.sum_eq a m
  rw [heq] at t2
  exact tendsto_nhds_unique t1 t2

