import OMAStatements.S_oeis_a229110
import Mathlib

/-!
Reduction oeis-a229110.R1 of A229110: the sum of the non-divisors of `n` is divisible by `n`
exactly for `n = 1` and for the hemiperfect `n`.

Proved here: the statement for every even `n` (there `n (n + 1) / 2` is `n / 2` modulo `n`, so
the condition is `2 sigma(n) = (2 k + 1) n`), and for odd `n` the equivalence with
`n = 1 ∨ n ∣ sigma(n)`, together with the fact that an odd hemiperfect number does not exist
unless `n ∣ sigma(n)`.  What is left is exactly the nonexistence of odd multiply perfect numbers
greater than `1`: `H1` is the nonexistence of odd perfect numbers, `H2` the nonexistence of odd
`k`-perfect numbers with `k ≥ 3`.
-/

namespace OMA.R_oeis_a229110_R1

/-- There is no odd perfect number. -/
def H1 : Prop := ∀ n : ℕ, Odd n → OMA.S_oeis_a229110.sigmaFun n ≠ 2 * n

/-- There is no odd `k`-perfect number with `k ≥ 3`. -/
def H2 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ k → OMA.S_oeis_a229110.sigmaFun n ≠ k * n

lemma sum_Icc_two (n : ℕ) : 2 * (Finset.Icc 1 n).sum (fun k => k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

lemma sigma_le (n : ℕ) :
    OMA.S_oeis_a229110.sigmaFun n ≤ (Finset.Icc 1 n).sum (fun k => k) := by
  unfold OMA.S_oeis_a229110.sigmaFun
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma sigma_big (n : ℕ) (hn : 1 < n) : n + 1 ≤ OMA.S_oeis_a229110.sigmaFun n := by
  unfold OMA.S_oeis_a229110.sigmaFun
  have hsub : ({1, n} : Finset ℕ) ⊆ (Finset.Icc 1 n).filter (fun d => n % d = 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp; omega
    · simp; omega
  have h := Finset.sum_le_sum_of_subset (f := fun k : ℕ => k) hsub
  rw [Finset.sum_pair (by omega)] at h
  omega

lemma arith (n S σ : ℕ) (hn : 1 ≤ n) (hS : 2 * S = n * (n + 1)) (hle : σ ≤ S)
    (hodd : Odd n → 1 < n → ¬ n ∣ σ) :
    (S - σ) % n = 0 ↔ n = 1 ∨ ∃ k : ℕ, 2 * σ = (2 * k + 1) * n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := he
    have hj2 : n = 2 * j := by omega
    subst hj2
    have hS' : S = j * (2 * j + 1) := by nlinarith
    constructor
    · intro h
      right
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have hq' : S = 2 * j * q + σ := by omega
      have hqj : q ≤ j := by
        by_contra hc
        have : j + 1 ≤ q := by omega
        have h1 : 2 * j * (j + 1) ≤ 2 * j * q := Nat.mul_le_mul_left _ this
        nlinarith
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqj
      refine ⟨d, ?_⟩
      nlinarith
    · rintro (h | ⟨k, hk⟩)
      · omega
      · rcases le_total j k with hjk | hkj
        · have : S ≤ σ := by nlinarith
          have : S - σ = 0 := by omega
          rw [this]; simp
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
          have : S - σ = 2 * (k + d) * d := by
            apply Nat.sub_eq_of_eq_add
            nlinarith
          rw [this, Nat.mul_mod_right]
  · by_cases h1 : n = 1
    · subst h1
      constructor
      · intro _
        left
        rfl
      · intro _
        exact Nat.mod_one _
    · have hgt : 1 < n := by omega
      have hnd := hodd ho hgt
      obtain ⟨j, hj⟩ := ho
      have hSd : n ∣ S := by
        refine ⟨j + 1, ?_⟩
        subst hj
        nlinarith
      constructor
      · intro h
        exfalso
        apply hnd
        have hd : n ∣ S - σ := Nat.dvd_of_mod_eq_zero h
        have h3 : n ∣ (S - σ) + σ := by rwa [Nat.sub_add_cancel hle]
        exact (Nat.dvd_add_right hd).mp h3
      · rintro (h | ⟨k, hk⟩)
        · exact absurd h h1
        · exfalso
          apply hnd
          have hd : n ∣ 2 * σ := ⟨2 * k + 1, by rw [hk]; ring⟩
          have hc : Nat.Coprime n 2 := by
            rw [Nat.coprime_comm]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
          exact hc.dvd_of_dvd_mul_left hd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229110.main := by
  intro h1 h2 n hn
  unfold OMA.S_oeis_a229110.a229110 OMA.S_oeis_a229110.antisigmaFun
    OMA.S_oeis_a229110.Hemiperfect
  refine arith n _ _ hn (sum_Icc_two n) (sigma_le n) ?_
  intro ho hgt hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hb := sigma_big n hgt
  rcases Nat.lt_or_ge c 3 with hc3 | hc3
  · interval_cases c
    · omega
    · omega
    · exact h1 n ho (by rw [hc]; ring)
  · exact h2 n c ho hc3 (by rw [hc]; ring)

end OMA.R_oeis_a229110_R1
