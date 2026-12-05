import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2

/-! Group the digit costs by the integer logarithm of the cutoff. -/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H1_R1

open Finset

/-- Each logarithmic layer lies between x and x squared, where the
reciprocal primes have uniformly bounded sum by the Chebyshev estimate. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ T a : ℕ, 1 ≤ a → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ Nat.log p T = a) →
    (∑ p ∈ S, T / p) ≤ C * T

/-- A uniform mass bound on the layers suffices even for composite bases.
Use one fewer digit than the logarithm, so the rounding term costs at
most a factor two and the digit factor decays at least as (2/3)^r. -/
def H2 : Prop :=
  ∀ C K : ℕ, ∃ m ≥ 2, ∀ Y ≥ 2, ∀ S : Finset ℕ,
    (∀ p ∈ S, 3 ≤ p ∧ p ≤ Y) →
    (∀ a ≥ 1, (∑ p ∈ S.filter (fun p => Nat.log p (Y ^ m) = a),
      Y ^ m / p) ≤ C * Y ^ m) →
    K * (∑ p ∈ S,
      (Y ^ m / p ^ ((Nat.log p (Y ^ m) - 1) + 1) + 1) *
        ((p + 1) / 2) ^ (Nat.log p (Y ^ m) - 1)) ≤ Y ^ m

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2.H1 := by
  rintro ⟨C, layers⟩ tail B M D hB
  obtain ⟨m, hm, bound⟩ := tail C (2 * D)
  refine ⟨m, 16 * (D+1)^2 * (M+1) + 2, hm, ?_⟩
  intro Y hY
  dsimp only
  let S := (Ioc B Y).filter Nat.Prime
  have mem {p : ℕ} (hp : p ∈ S) := mem_filter.mp hp
  have hb := bound Y (by omega) S (by
    intro p hp
    have h := mem_Ioc.mp (mem hp).1
    omega) (by
    intro a ha
    apply layers _ _ ha
    intro p hp
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    exact ⟨(mem hs).2, he⟩)
  refine ⟨fun p => Nat.log p (Y ^ m) - 1, ?_⟩
  have hy : Y ≤ Y ^ m := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < Y) (by omega : 1 ≤ m))
  let T := Y ^ m
  let s := Nat.sqrt (M*T)
  have hs : s*s ≤ M*T := Nat.sqrt_le _
  have hT : 16*(D+1)^2*(M+1)+2 ≤ T := le_trans hY hy
  have ht : 16*(D+1)^2*(M+1)*T + 2*T ≤ T*T := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right T hT
  have hsmall : 2*D*(s+1) ≤ T := by
    by_contra! bad
    have h := Nat.mul_le_mul (show T+1 ≤ 2*D*(s+1) by omega)
      (show T+1 ≤ 2*D*(s+1) by omega)
    by_cases hz : s = 0
    · rw [hz] at bad
      nlinarith only [hT, bad, hz]
    · have hx : (s+1)*(s+1) ≤ 4*(s*s) := by
        have := Nat.mul_le_mul (by omega : s+1 ≤ 2*s) (by omega : s+1 ≤ 2*s)
        nlinarith
      have hxx := Nat.mul_le_mul_left (4*D^2) hx
      have hss := Nat.mul_le_mul_left (16*D^2) hs
      have hc : 16*D^2*M*T ≤ 16*(D+1)^2*(M+1)*T := by gcongr <;> omega
      nlinarith only [ht, h, hxx, hss, hc, Nat.zero_le T]
  change D * (s + 1 + _) ≤ T
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at hb
  rw [Nat.mul_assoc] at hsmall
  dsimp [T, S] at *
  omega

end OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H1_R1
