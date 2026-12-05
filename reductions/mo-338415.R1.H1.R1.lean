import OMAReductions.R_mo_338415_R1

-- Reduction mo-338415.R1.H1.R1 of step mo-338415.R1.H1
-- Credit: @Alewawa

namespace OMA.R_mo_338415_R1_H1_R1

open OMA.S_mo_338415 (a)

private def longBlocker (n : ℕ) : Prop :=
  ∃ i j : ℕ, i + 3 ≤ j ∧ n + i = 2 * j ∧ 1 < a j ∧ a i + 1 = 2 * a j

/-- The sequence returns below some fixed height arbitrarily late. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a n ≤ K

/-- At each fixed height, a late blocked return has a recent return below
 the same height. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ D M : ℕ, ∀ n : ℕ, M ≤ n → a n ≤ K →
    (∃ i j : ℕ, i + 3 ≤ j ∧ n + i = 2 * j ∧ 1 < a j ∧ a i + 1 = 2 * a j) →
    ∃ m : ℕ, m < n ∧ n ≤ m + D ∧ a m ≤ K

private theorem low_values_not_syndetic (K D M : ℕ)
    (h : ∀ t : ℕ, ∃ d ≤ D, a (M + t + d) ≤ K) : False := by
  classical
  choose d hd ha using h
  let color (t : ℕ) : Fin (D + 1) × Fin (K + 1) :=
    (⟨d t, Nat.lt_succ_of_le (hd t)⟩, ⟨a (M + t + d t), Nat.lt_succ_of_le (ha t)⟩)
  obtain ⟨q, hq, b, c, hc⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range 3) color
  have hcolor (x : ℕ) (hx : x < 3) : color (b + q * x) = c := by
    simpa only [nsmul_eq_mul, Nat.cast_id, add_comm] using
      hc x (Finset.mem_range.mpr hx)
  have hc₀ : color b = c := by simpa using hcolor 0 (by decide)
  have hc₁ : color (b + q) = c := by simpa using hcolor 1 (by decide)
  have hc₂ := hcolor 2 (by decide)
  have same (x y : ℕ) (hxy : color x = color y) :
      d x = d y ∧ a (M + x + d x) = a (M + y + d y) :=
    ⟨congrArg (fun z : Fin (D + 1) × Fin (K + 1) => z.1.val) hxy,
      congrArg (fun z : Fin (D + 1) × Fin (K + 1) => z.2.val) hxy⟩
  obtain ⟨hd₀₁, ha₀₁⟩ := same b (b + q) (hc₀.trans hc₁.symm)
  obtain ⟨hd₁₂, ha₁₂⟩ := same (b + q) (b + q * 2) (hc₁.trans hc₂.symm)
  have hi := Forest338.graph_three_free
    (M + b + d b) (M + (b + q) + d (b + q)) (M + (b + q * 2) + d (b + q * 2))
    (by omega) (by omega)
  omega

theorem main : H1 → H2 → OMA.R_mo_338415_R1.H1 := by
  rintro ⟨K, hK⟩ hLocal
  obtain ⟨D, M, hNear⟩ := hLocal K
  change ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬ longBlocker n
  intro N
  classical
  by_contra hMissing
  have cover (n : ℕ) (hn : N ≤ n) : longBlocker n := by
    by_contra hb
    exact hMissing ⟨n, hn, hb⟩
  apply low_values_not_syndetic K D (N + M)
  intro t
  let T := N + M + t
  have hex := hK T
  let n := Nat.find hex
  have hn : T ≤ n ∧ a n ≤ K := Nat.find_spec hex
  have hnD : n ≤ T + D := by
    by_contra! hfar
    have hN : N ≤ n := by dsimp [T] at hn; omega
    have hM : M ≤ n := by dsimp [T] at hn; omega
    obtain ⟨m, hmn, hnm, hmK⟩ := hNear n hM hn.2 (cover n hN)
    have hmin : n ≤ m := Nat.find_min' hex ⟨by omega, hmK⟩
    omega
  refine ⟨n - T, by omega, ?_⟩
  change a (T + (n - T)) ≤ K
  rw [show T + (n - T) = n by omega]
  exact hn.2

end OMA.R_mo_338415_R1_H1_R1
