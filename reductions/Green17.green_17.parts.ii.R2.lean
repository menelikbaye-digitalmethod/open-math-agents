import FormalConjectures.GreensOpenProblems.«17»

/-!
Green Problem 17(ii) reduces to forcing a single progression with a balanced
Boolean difference in some finite dimension. In dimension 2k the permutation
parametrizes all directions with exactly k ones. The auxiliary sampling step
allows repeated coordinate labels and also accounts for trivial ambient triples.
-/

namespace OMA.R_Green17_green_17_parts_ii_R2

open Green17 Filter

/-- The finite extremal question. Does the least density bound on sets avoiding
all middle-layer directions become arbitrarily small along the even dimensions? -/
def H1 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ k : ℕ, 0 < k ∧
    ∀ B : Finset ((Bool × Fin k) → ZMod 3),
      (∀ (v : (Bool × Fin k) → ZMod 3) (e : Equiv.Perm (Bool × Fin k)),
        let d : (Bool × Fin k) → ZMod 3 := fun i => if (e i).1 then 1 else 0
        ¬ (v ∈ B ∧ v + d ∈ B ∧ v + 2 • d ∈ B)) →
      (B.card : ℝ) / 3^(2*k) ≤ β

/-- The sampling inequality. A dense set with few progressions supplies
a nearly as dense middle-layer-free set at every fixed template size. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < k → ∀ A : Finset (𝔽₃ n),
    ∃ B : Finset ((Bool × Fin k) → ZMod 3),
      (∀ (v : (Bool × Fin k) → ZMod 3) (e : Equiv.Perm (Bool × Fin k)),
        let d : (Bool × Fin k) → ZMod 3 := fun i => if (e i).1 then 1 else 0
        ¬ (v ∈ B ∧ v + d ∈ B ∧ v + 2 • d ∈ B)) ∧
      (A.card : ℝ) / 3^n ≤ (B.card : ℝ) / 3^(2*k) +
        (Fintype.card (Equiv.Perm (Bool × Fin k)) : ℝ) *
          (((numRestrictedAPs A : ℝ) + A.card) / 6^n)

theorem main : H1 → H2 → type_of% @Green17.green_17.parts.ii := by
  intro hfree hsample α hα
  obtain ⟨k, hk, bound⟩ := hfree (α/2) (by positivity)
  let K : ℝ := Fintype.card (Equiv.Perm (Bool × Fin k))
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Bool × Fin k)))
  let c := α / (4*K)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  have growth : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [growth.eventually_ge_atTop (1/c)] with n hn A hA
  obtain ⟨B, hb, transfer⟩ := hsample n k hk A
  have hs := bound B hb
  have αle : α ≤ (A.card : ℝ)/3^n := (le_div_iff₀ (by positivity)).mpr hA
  have key : α/2 ≤ K*(((numRestrictedAPs A : ℝ)+A.card)/6^n) := by
    change _ ≤ _ + K*_ at transfer
    linarith
  have raw : α/(2*K) ≤ ((numRestrictedAPs A : ℝ)+A.card)/6^n := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have total := (le_div_iff₀ (by positivity)).mp raw
  have one : 1 ≤ c*(2:ℝ)^n := by
    rw [div_le_iff₀ hc] at hn
    linarith
  have card : (A.card : ℝ) ≤ 3^n := by
    exact_mod_cast (by simpa using A.card_le_univ : A.card ≤ 3^n)
  have small : (A.card : ℝ) ≤ c*6^n := by
    have scaled := mul_le_mul_of_nonneg_right one (show (0:ℝ) ≤ 3^n by positivity)
    rw [one_mul, mul_assoc, ← mul_pow] at scaled
    norm_num1 at scaled
    exact card.trans scaled
  have hc2 : α/(2*K) = c+c := by dsimp [c]; ring
  rw [hc2, add_mul] at total
  linarith

end OMA.R_Green17_green_17_parts_ii_R2
