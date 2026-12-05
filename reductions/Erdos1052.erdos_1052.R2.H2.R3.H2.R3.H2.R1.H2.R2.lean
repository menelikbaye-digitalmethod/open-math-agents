import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1
import Mathlib

/-!
H1 is the general modular obstruction for a prime q and a smaller modulus
with a supplied period for powers of two. H2 retains the stationary
223 modulo 480 chain-length core with two necessary edge exclusions,
modulo 17 and 31. Main derives these exclusions for every edge: the
high-jump condition and successor membership in S imply 32*r <= 1+q
and r >= 3, so both moduli are below q. The chain bound remains open.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R2

def H1 : Prop :=
  ∀ q m t : ℕ, q.Prime → 1 < m → m < q → Nat.ModEq m (2 ^ t) 1 →
    (2 ^ ((1 + q).factorization 2 % t) * ordCompl[2] (1 + q)) % m ≠ 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) → (∀ i < L, f i % 480 = 223 ∧ f (i+1)%480 = 223 ∧ (1+f i).factorization 2%4 = 3) →
      (∀ i < L,
        (2 ^ ((1 + f i).factorization 2 % 8) * f (i + 1)) % 17 ≠ 1 ∧
        (2 ^ ((1 + f i).factorization 2 % 5) * f (i + 1)) % 31 ≠ 1) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1.H2 := by
  intro obstruction core c hc hpower
  obtain ⟨L, hL⟩ := core c hc hpower
  refine ⟨L, ?_⟩
  intro a S b u ha hsize hinter support balance f members edges stationary
  apply hL a S ha hsize hinter support balance f members edges stationary
  intro i hi
  have hqi := members i (by omega)
  have hri := members (i + 1) (by omega)
  have hr3 : 3 ≤ f (i + 1) := (Finset.mem_Icc.mp (hinter hri)).1
  obtain ⟨h32, hord⟩ := edges i hi
  have hv : 5 ≤ (1 + f i).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + f i ≠ 0)).mp h32
  have hpow : 32 ≤ 2 ^ (1 + f i).factorization 2 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hsplit : 2 ^ (1 + f i).factorization 2 * f (i + 1) = 1 + f i := by
    rw [← hord]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hmul : 32 * f (i + 1) ≤ 1 + f i := by
    rw [← hsplit]
    exact Nat.mul_le_mul_right _ hpow
  have h17 := obstruction (f i) 17 8 (support _ hqi).1 (by omega) (by omega) (by decide)
  have h31 := obstruction (f i) 31 5 (support _ hqi).1 (by omega) (by omega) (by decide)
  rw [hord] at h17 h31
  exact ⟨h17, h31⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R2
