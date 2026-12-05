import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2
import Mathlib.Data.Nat.Choose.Lucas

/-! A density comparison along fixed progressions and a Lucas congruence. -/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H1_R1

open Finset

-- Positive lower density in the unrestricted Ford–Konyagin theorem.
def H1 : Prop :=
  ∃ C > 0, ∃ M : ℕ, ∀ N ≥ M,
    N ≤ C * ((range N).filter fun n => n ∣ n.centralBinom).card

-- In each fixed progression the lower discrepancy is sublinear.
-- The threshold is shared over the finitely many offsets up to b.
def H2 : Prop :=
  ∀ q b E : ℕ, 0 < q → 0 < E → ∃ L : ℕ, ∀ N ≥ L, ∀ i ≤ b,
    E * ((range N).filter fun n => n ∣ n.centralBinom).card ≤
      E * ((range N).filter fun t =>
        let s := q * (t + 1) - 1 - i
        s ∣ s.centralBinom).card + N

lemma prime_dvd_cofactor_binom {s p : ℕ} (hp : p ∈ s.primeFactors)
    (hs : s ∣ s.centralBinom) : p ∣ (s / p).centralBinom := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hp'⟩
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hz := Nat.modEq_zero_iff_dvd.mpr (hd.trans hs)
  obtain ⟨a, rfl⟩ := hd
  have hc := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := 2 * a) (b := a)
  have he : (p * a).centralBinom ≡ a.centralBinom [MOD p] := by
    simpa only [Nat.centralBinom, mul_left_comm] using hc
  simpa [hp'.pos] using Nat.modEq_zero_iff_dvd.mp (he.symm.trans hz)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2.H1 := by
  rintro ⟨C, hC, M, hM⟩ transfer
  refine ⟨2 * C, by omega, ?_⟩
  intro k B m _ _ hm
  let q := B.factorial ^ ((k + 1) ^ 2)
  obtain ⟨L, hL⟩ := transfer q k (2 * C) (pow_pos (Nat.factorial_pos _) _) (by omega)
  refine ⟨max 1 (max M L), ?_⟩
  intro Y hY i hi
  let N := Y ^ m
  have hYN : Y ≤ N := le_self_pow (by omega) (by omega)
  have hcount := Nat.mul_le_mul_left 2 (hM N (by omega))
  have htransfer := hL N (by omega) i hi
  rw [← Nat.mul_assoc] at hcount
  let s := fun t => q * (t + 1) - 1 - i
  have hsub : ((range N).filter fun t => s t ∣ (s t).centralBinom) ⊆
      ((range N).filter fun t => ∀ p ∈ (s t).primeFactors, Y < p →
        p ∣ (s t / p).centralBinom) := by
    intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, fun p hp _ => prime_dvd_cofactor_binom hp hs⟩
  have hbound : N ≤ (2 * C) * ((range N).filter fun t => s t ∣ (s t).centralBinom).card := by
    dsimp only [s] at *
    omega
  exact hbound.trans (Nat.mul_le_mul_left _ (card_le_card hsub))

end OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H1_R1
