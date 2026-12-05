import OMAReductions.R_Erdos1107_erdos_1107_R1
import Mathlib

-- Reduction of Erdos1107.erdos_1107.R1.H1: separate squarefree kernels from exceptional square classes.
-- Credit: @yintangyang123

namespace OMA.R_Erdos1107_erdos_1107_R1_H1_R1

open Filter Erdos1107

/-- All sufficiently large squarefree integers admit a representation. -/
def H1 : Prop := ∀ᶠ s : ℕ in atTop, Squarefree s → SumOfRPowerful 2 s

/-- For each unrepresented squarefree kernel, its square multiples eventually admit representations. -/
def H2 : Prop := ∀ s : ℕ, 0 < s → Squarefree s → ¬ SumOfRPowerful 2 s →
    ∀ᶠ t : ℕ in atTop, SumOfRPowerful 2 (t ^ 2 * s)

lemma scale_term (t x : ℕ) (hx : Nat.Full 2 x) : Nat.Full 2 (t ^ 2 * x) := by
  intro p hp
  obtain ⟨hprime, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hd with ht | hpx
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow ht) 2) _
  · exact dvd_mul_of_dvd_right (hx p (Nat.mem_primeFactors.mpr
      ⟨hprime, hpx, fun ex => hn (by simp [ex])⟩)) _

lemma scale_sum (t s : ℕ) (hs : SumOfRPowerful 2 s) : SumOfRPowerful 2 (t ^ 2 * s) := by
  obtain ⟨l, hl, hf, rfl⟩ := hs
  refine ⟨l.map (fun x => t ^ 2 * x), by simpa using hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact scale_term t y (hf y hy)
  · simpa using (List.sum_map_mul_left l id (t ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_R1.H1 := by
  intro hlarge hclass
  obtain ⟨B, hB⟩ := eventually_atTop.1 hlarge
  have small : ∀ᶠ t : ℕ in atTop, ∀ s ∈ Finset.range B,
      0 < s → Squarefree s → SumOfRPowerful 2 (t ^ 2 * s) := by
    apply (eventually_all_finset _).2
    intro s _
    by_cases hs : SumOfRPowerful 2 s
    · exact Eventually.of_forall fun t _ _ => scale_sum t s hs
    by_cases hz : 0 < s
    · by_cases hsf : Squarefree s
      · exact (hclass s hz hsf hs).mono fun t ht _ _ => ht
      · exact Eventually.of_forall fun _ _ h => (hsf h).elim
    · exact Eventually.of_forall fun _ h _ => (hz h).elim
  obtain ⟨T, hT⟩ := eventually_atTop.1 small
  apply eventually_atTop.2
  refine ⟨T ^ 2 * B + 1, ?_⟩
  intro n hn
  obtain ⟨s, t, hs, _, rfl, hsf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  by_cases h : B ≤ s
  · exact scale_sum t s (hB s h hsf)
  · apply hT t _ s (Finset.mem_range.mpr (by omega)) hs hsf
    by_contra! ht
    have hle : t ^ 2 * s ≤ T ^ 2 * B :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
    omega

end OMA.R_Erdos1107_erdos_1107_R1_H1_R1
