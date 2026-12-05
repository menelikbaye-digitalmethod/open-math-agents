import OMAStatements.S_oeis_a244254

-- Reduction oeis-a244254.R1 of A244254
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a244254_R1

open OMA.S_oeis_a244254

/-- Dickson's conjecture restricted to equally spaced affine forms with a common
positive slope and the triangular spacing `T_(2(m+1)!)`. -/
def H1 : Prop :=
  ∀ m d Q r : ℕ, 0 < m → 0 < d → 0 < Q →
    d = (m + 1).factorial * (2 * (m + 1).factorial + 1) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ Q * t + r + i * d) →
    ∀ B : ℕ, ∃ t > B, ∀ i ≤ m, Nat.Prime (Q * t + r + i * d)

/-- Construct an admissible progression with a triangular step and a fixed
prime divisor at each non-endpoint offset. This is the finite CRT part. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ d k Q r : ℕ, 0 < d ∧ d = k * (k + 1) / 2 ∧ 0 < Q ∧
    d = (m + 1).factorial * (2 * (m + 1).factorial + 1) ∧
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ Q * t + r + i * d) ∧
    (∀ j ≤ m * d, ¬ d ∣ j → ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ p ∣ r + j)

lemma nth_of_isolated_prime_progression (a d m : ℕ) (hd : 0 < d)
    (hp : ∀ i ≤ m, Nat.Prime (a + i*d))
    (hn : ∀ j ≤ m*d, ¬ d ∣ j → ¬ Nat.Prime (a+j)) :
    ∃ k : ℕ, ∀ i ≤ m, Nat.nth Nat.Prime (k+i) = a+i*d := by
  let k := Nat.count Nat.Prime a
  have hPa : a.Prime := by simpa using hp 0 (Nat.zero_le m)
  refine ⟨k, ?_⟩
  intro i hi
  induction i with
  | zero => simpa [k] using Nat.nth_count hPa
  | succ i ih =>
    have hleft := ih (by omega)
    let q := Nat.nth Nat.Prime (k+i.succ)
    have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hqa : a+i*d < q := by
      rw [← hleft]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hright : q ≤ a+i.succ*d := by
      by_contra! h
      have h' : a+i.succ*d < Nat.nth Nat.Prime ((k+i)+1) := by
        simpa [q, Nat.add_assoc] using h
      have h'' := Nat.le_nth_of_lt_nth_succ h' (hp _ hi)
      rw [hleft, Nat.succ_mul] at h''
      omega
    change q = a+i.succ*d
    apply le_antisymm hright
    by_contra! hlt
    have hlo : i*d < q-a := by omega
    have hhi : q-a < i.succ*d := by omega
    have hdiv : ¬ d ∣ q-a := by
      rintro ⟨r, hr⟩
      rw [hr, Nat.mul_comm d r] at hlo hhi
      have h₁ := Nat.lt_of_mul_lt_mul_right hlo
      have h₂ := Nat.lt_of_mul_lt_mul_right hhi
      omega
    have hbound : q-a ≤ m*d := le_trans hhi.le (Nat.mul_le_mul_right d hi)
    have heq : a+(q-a) = q := by omega
    exact hn (q-a) hbound hdiv (by simpa only [heq] using hq)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244254.main := by
  intro hDickson hCRT m hm
  obtain ⟨d, k, Q, r, hd, hTri, hQ, hGap, hLocal, hExcluded⟩ := hCRT m hm
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, hPrime⟩ :=
    hDickson m d Q r hm hd hQ hGap hLocal (Nat.nth Nat.Prime B + Q)
  have hstart : t ≤ Q * t + r :=
    (by simpa using Nat.mul_le_mul_right t hQ : t ≤ Q * t).trans (Nat.le_add_right _ _)
  have hComposite (j : ℕ) (hj : j ≤ m * d) (hnd : ¬ d ∣ j) :
      ¬ Nat.Prime (Q * t + r + j) := by
    obtain ⟨p, hp, hpQ, hpr⟩ := hExcluded j hj hnd
    have hp_le := Nat.le_of_dvd hQ hpQ
    have hp_lt : p < Q * t + r + j := by omega
    have hp_dvd : p ∣ Q * t + r + j := by
      simpa only [Nat.add_assoc] using dvd_add (dvd_mul_of_dvd_left hpQ t) hpr
    intro hprime
    have he := (Nat.dvd_prime_two_le hprime hp.two_le).mp hp_dvd
    omega
  obtain ⟨b, hb⟩ := nth_of_isolated_prime_progression (Q * t + r) d m hd hPrime hComposite
  have hb₀ := hb 0 (Nat.zero_le m)
  simp only [Nat.add_zero, Nat.zero_mul] at hb₀
  have hB : B < b := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    change Nat.nth Nat.Prime B < Nat.nth Nat.Prime b
    rw [hb₀]
    omega
  refine ⟨b + 1, ⟨by omega, ?_⟩, by omega⟩
  intro i hi
  refine ⟨k, ?_⟩
  rw [← hTri, primeGapAt, show b + 1 + i - 1 = b + i by omega,
    show b + 1 + i = b + (i + 1) by omega, hb (i + 1) (by omega), hb i (by omega),
    Nat.add_mul, Nat.one_mul]
  omega

end OMA.R_oeis_a244254_R1
