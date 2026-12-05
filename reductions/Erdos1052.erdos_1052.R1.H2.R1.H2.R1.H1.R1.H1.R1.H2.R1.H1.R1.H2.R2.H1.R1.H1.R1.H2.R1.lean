import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1

/-!
# A finite cutoff for repeated primes in the 19423 branch

The normalized product over the binary component, repeated components and extra
simple primes has exact value 140740892133313 / 2^47. In the large-repeat case
the finite census at 10^12 and its reciprocal tail estimates bound this product
from both sides. H1 states the resulting cutoff without the terminal-count
hypothesis. H2 concerns one specified repeated prime at a time. The proof takes
the maximum of the finitely many bounds. The cutoff also bounds the number of
repeated odd primes because their admissibility condition gives |S|+3 ≤ z.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-- At least one repeated odd prime lies below the finite cutoff. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    48 ≤ padicValNat 2 n →
    (∀ q ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), q ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 41348 →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    (∀ q : ℕ, 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n → 126943 ≤ q) →
    ∃ z ∈ S, z < 10^20

/-- For a specified repeated odd prime, bound the number of eligible terminals. -/
def H2 : Prop := ∀ z₀ : ℕ, 25000 ≤ z₀ → z₀ < 10^20 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    z₀ ∈ S → (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    (terminals.filter (fun q => ∃ z ∈ S, z ∣ q + 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  intro bounded pointwise
  let b (z : ℕ) : ℕ := if hz : 25000 ≤ z ∧ z < 10^20 then
    (pointwise z hz.1 hz.2).choose else 0
  refine ⟨(Finset.range (10^20)).sup b, ?_⟩
  intro n perfect nonfree S repeated admissible budget d4 d3 d5 d7 d19 inert
    d16 mod64 d31 d223 d607 d3967 a48 mass floor d8191 n7933 n16381 d19423 small extra extraFloor
  have fixed (q : ℕ) (hq : q ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) : q ∣ n := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have cover (q : ℕ) (pr : q.Prime) (qn : q ∣ n) (sq : ¬q^2 ∣ n) (ql : q < 41348) :
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using small q pr qn sq ql
  obtain ⟨z,hz,lt⟩ := bounded n perfect S repeated (fun p hp => (admissible p hp).2)
    budget a48 fixed cover extraFloor
  have hzr := floor z hz
  have ez : 25000 ≤ z ∧ z < 10^20 := ⟨hzr,lt⟩
  have estimate := (pointwise z hzr lt).choose_spec n perfect nonfree S repeated hz admissible
    budget d4 d3 d5 d7 d19 inert d16 mod64 d31 d223 d607 d3967 a48 mass floor d8191 n7933 n16381
    d19423 small extraFloor
  have chosen : b z = (pointwise z hzr lt).choose := dif_pos ez
  exact estimate.trans (chosen ▸ (Finset.le_sup (f:=b) (Finset.mem_range.mpr lt)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
