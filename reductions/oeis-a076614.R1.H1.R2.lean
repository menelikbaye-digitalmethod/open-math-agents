import OMAReductions.R_oeis_a076614_R1

/-!
# A prime-power sieve for collisions of two initial prime power sums

Write the exponents as k and k+e and the lengths as m and m+d. If φ(qᵃ) divides e,
all head terms agree modulo qᵃ as soon as a ≤ k, including the prime q itself.
If φ(qᵃ) also divides k, the tail counts primes other than q modulo qᵃ.
-/

namespace OMA.R_oeis_a076614_R1_H1_R2

open OMA.S_oeis_a076614

private theorem head_increase (k e m : ℕ) :
    S (k + e) m = S k m +
      ∑ i ∈ Finset.range m, Nat.nth Nat.Prime i ^ k * (Nat.nth Nat.Prime i ^ e - 1) := by
  rw [S, S, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let p := Nat.nth Nat.Prime i
  change p ^ (k + e) = p ^ k + p ^ k * (p ^ e - 1)
  have hp : 0 < p ^ e := Nat.pow_pos (Nat.prime_nth_prime i).pos
  calc
    _ = p ^ k * (1 + (p ^ e - 1)) := by rw [pow_add]; congr 1; omega
    _ = _ := by ring

/-- Local divisibility and the length bound hold for every collision, irrespective of parity. -/
def H1 : Prop :=
  ∀ k e m d q a : ℕ, 2 ≤ d → q.Prime → 0 < a → a ≤ k → (q ^ a).totient ∣ e →
    S k (m + d) = S (k + e) m →
    q ^ a ∣ (∑ i ∈ Finset.Ico m (m + d), Nat.nth Nat.Prime i ^ k) ∧
      ((q ^ a).totient ∣ k → (q ^ a ∣ d ∨ q ^ a ∣ d - 1) ∧ q ^ a ≤ d)

/-- On the surviving even exponent and length gaps, the tail cannot equal the increase of the head. -/
def H2 : Prop :=
  ∀ k e m d : ℕ, 0 < k → 0 < e → 0 < m → 0 < d → Even k → Even e → 4 ∣ d →
    let T := ∑ i ∈ Finset.Ico m (m + d), Nat.nth Nat.Prime i ^ k
    (∀ q a : ℕ, q.Prime → 0 < a → a ≤ k → (q ^ a).totient ∣ e →
      q ^ a ∣ T ∧ ((q ^ a).totient ∣ k → (q ^ a ∣ d ∨ q ^ a ∣ d - 1) ∧ q ^ a ≤ d)) →
    T ≠ ∑ i ∈ Finset.range m, Nat.nth Nat.Prime i ^ k * (Nat.nth Nat.Prime i ^ e - 1)

/-- The exceptional value from the odd exponents never occurs at a positive even exponent. -/
theorem even_sum_ne_160 {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (he : Even k) :
    S k n ≠ 160 := by
  have gap (j b : ℕ) (lo : S j b < 160) (hi : 160 < S j (b + 1)) : S j n ≠ 160 := by
    by_cases h : n ≤ b
    · exact ne_of_lt (((OMA.R_oeis_a076614_R1.sum_strict_length j).monotone h).trans_lt lo)
    · exact ne_of_gt (hi.trans_le ((OMA.R_oeis_a076614_R1.sum_strict_length j).monotone (by omega)))
  by_cases h8 : 8 ≤ k
  · have hkn : S 8 1 ≤ S k n :=
      ((OMA.R_oeis_a076614_R1.sum_strict_exponent (by decide : 1 ≤ 1)).monotone h8).trans
        ((OMA.R_oeis_a076614_R1.sum_strict_length k).monotone hn)
    exact ne_of_gt (lt_of_lt_of_le (by norm_num [S, Finset.sum_range_succ] : 160 < S 8 1) hkn)
  obtain ⟨u, hu⟩ := he
  have : k = 2 ∨ k = 4 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl
  · apply gap 2 4 <;> norm_num [S, Finset.sum_range_succ]
  · apply gap 4 2 <;> norm_num [S, Finset.sum_range_succ]
  · apply gap 6 1 <;> norm_num [S, Finset.sum_range_succ]

/-- The remaining inequality is also necessary for the original even-exponent case. -/
theorem residual_of_even_collisions (original : OMA.R_oeis_a076614_R1.H1) : H2 := by
  intro k e m d hk he hm hd hek hee hfour
  dsimp only
  intro _ balance
  have split : S k m + (∑ i ∈ Finset.Ico m (m + d), Nat.nth Nat.Prime i ^ k) =
      S k (m + d) := Finset.sum_range_add_sum_Ico _ (by omega)
  have hEq : S k (m + d) = S (k + e) m := by rw [← split, balance, head_increase]
  have mod : m + d ≡ m [MOD 4] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hfour).add_left m
  exact even_sum_ne_160 hk (by omega)
    hek (original k (m + d) (k + e) m hk hm (by omega) (by omega) hek (hek.add hee) mod hEq)

theorem main : H1 → H2 → OMA.R_oeis_a076614_R1.H1 := by
  intro sieve residual k n l m hk hm hkl hmn hek hel hmod hEq
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hkl.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  have hd : 4 ∣ d := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' m
    (show m + d ≡ m + 0 [MOD 4] by simpa using hmod))
  have hd2 : 2 ≤ d := by omega
  have he : Even e := by
    obtain ⟨u, hu⟩ := hek
    obtain ⟨v, hv⟩ := hel
    exact ⟨v - u, by omega⟩
  have hne := residual k e m d hk (by omega) hm (by omega) hek he hd
    (fun q a hq ha hak hφ => sieve k e m d q a hd2 hq ha hak hφ hEq)
  exfalso
  apply hne
  have split : S k m + (∑ i ∈ Finset.Ico m (m + d), Nat.nth Nat.Prime i ^ k) =
      S k (m + d) := Finset.sum_range_add_sum_Ico _ (by omega)
  rw [hEq, head_increase] at split
  exact Nat.add_left_cancel split

end OMA.R_oeis_a076614_R1_H1_R2
