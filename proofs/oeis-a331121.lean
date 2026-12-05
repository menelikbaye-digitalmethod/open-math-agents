import OMAStatements.S_oeis_a331121
import Mathlib

namespace OMA.OeisA331121

lemma sigma_117649 : OMA.S_oeis_a331121.sigma 117649 = 137257 := by
  have hp : Nat.Prime 7 := by decide
  have h117 : (117649 : ℕ) = 7 ^ 6 := by norm_num
  have hdiv : Nat.divisors (7 ^ 6) = (Finset.range 7).map ⟨(7 ^ ·), Nat.pow_right_injective (by decide)⟩ :=
    Nat.divisors_prime_pow hp 6
  dsimp [OMA.S_oeis_a331121.sigma]
  rw [h117, hdiv, Finset.sum_map]
  decide

lemma tau_2 : OMA.S_oeis_a331121.tau 2 = 2 := by decide

theorem disproof : ¬ (type_of% @OMA.S_oeis_a331121.main) := by
  intro h
  have hmem : (117649 : ℕ) ∈
      (OMA.S_oeis_a331121.A024614 \ OMA.S_oeis_a331121.A088535) \ OMA.S_oeis_a331121.A074384 := by
    refine ⟨⟨⟨37, 323, by norm_num, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · rintro ⟨_, _, h3⟩
      rw [sigma_117649] at h3
      omega
    · rintro ⟨_, h6⟩
      rw [sigma_117649] at h6
      omega
  rw [← h] at hmem
  have ha4 : OMA.S_oeis_a331121.a 117649 = 4 := hmem.2
  have hle : OMA.S_oeis_a331121.a 117649 ≤ 2 := by
    refine Nat.sInf_le ⟨by norm_num, ?_⟩
    rw [tau_2, sigma_117649]
    omega
  omega

end OMA.OeisA331121

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331121.main) :=
  OMA.OeisA331121.disproof
