import OMAReductions.R_opg_the_large_sets_conjecture_R1

-- Credit: @Oceanswave

/-!
# Sets containing all positive multiples of `d₀` are large

Given `d₀ > 0` with `k * d₀ ∈ L` for all `k > 0`, applying `Combinatorics.exists_mono_homothetic_copy`
to `x ↦ f (1 + d₀ * x)` on `Finset.range (m + 1)` yields `k > 0` and `b` such that `a := 1 + d₀ * b`
and `d := k * d₀ ∈ L` give an `f`-monochromatic arithmetic progression of length `m`.
-/

theorem OMA.solution : OMA.R_opg_the_large_sets_conjecture_R1.H1 := by
  intro L _ ⟨d₀, _, hmul⟩ _ r _ f m
  obtain ⟨k, hk, b, c, hmono⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range (m + 1)) fun x : ℕ => f (1 + d₀ * x)
  refine ⟨1 + d₀ * b, k * d₀, by omega, hmul k hk, fun i hi => ?_⟩
  have h0 : f (1 + d₀ * b) = c := by
    simpa using hmono 0 ((Finset.mem_range).mpr (Nat.succ_pos m))
  have h1 := hmono i ((Finset.mem_range).mpr (Nat.lt_succ_of_lt hi))
  rw [smul_eq_mul] at h1
  rw [show 1 + d₀ * b + i * (k * d₀) = 1 + d₀ * (k * i + b) by ring, h1, h0]
