import FormalConjectures.OEIS.«227923»

-- Credit: @perturbedmuffin

/-!
Write the four linear forms in x, with y=n-x, and sift each one at its
cube root. The survivors are primes and semiprimes. Give these signs
+1 and -1, respectively. The product of three factors 1+s₀sᵢ uses
only even-degree products of signs, and identifies tuples with all
four signs equal. Multiplying by s₀ changes the product to odd degree
and distinguishes all-prime from all-semiprime tuples.
-/

namespace OMA.R_OeisA227923_conjecture_3_R2

private def form (n x : ℕ) : Fin 4 → ℕ
  | 0 => 6 * x - 1
  | 1 => 12 * x - 1
  | 2 => 6 * (n - x) + 1
  | 3 => 6 * (n - x) + 5

private def rough (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun x =>
    ∀ i : Fin 4, 1 < form n x i ∧ form n x i < (form n x i).minFac ^ 3

private def paritySign (m : ℕ) : ℤ := if (m / m.minFac).Prime then -1 else 1

private def sign (n x : ℕ) (i : Fin 4) : ℤ := paritySign (form n x i)

private def evenWeight (n x : ℕ) : ℤ :=
  (1 + sign n x 0 * sign n x 1) *
  (1 + sign n x 0 * sign n x 2) *
  (1 + sign n x 0 * sign n x 3)

private def evenContribution (n : ℕ) : ℤ :=
  ∑ x ∈ rough n, evenWeight n x

private def oddContribution (n : ℕ) : ℤ :=
  ∑ x ∈ rough n, sign n x 0 * evenWeight n x

-- The least-factor argument is also used in OeisA238568.conjecture_1.R2.
private theorem cofactor_prime_of_rough_composite {m : ℕ} (hm : 1 < m)
    (hrough : m < m.minFac ^ 3) (hnp : ¬m.Prime) : (m / m.minFac).Prime := by
  let r := m.minFac
  let v := m / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hprod : r * v = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hv : 1 < v := by
    by_contra hv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt hv) with hzero | hone
    · rw [hzero, mul_zero] at hprod
      omega
    · rw [hone, mul_one] at hprod
      exact hnp (hprod ▸ hr)
  change v.Prime
  by_contra hnv
  have hvd : v.minFac ∣ m :=
    (Nat.minFac_dvd v).trans (hprod ▸ dvd_mul_left v r)
  have hsmall : r ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hv.ne').two_le hvd
  have hsq : r ^ 2 ≤ v := (Nat.pow_le_pow_left hsmall 2).trans
    (Nat.minFac_sq_le_self (by omega) hnv)
  have hcube : r ^ 3 ≤ m := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * v := Nat.mul_le_mul_left r hsq
      _ = m := hprod
  exact (not_le_of_gt hrough) hcube

private theorem positive_sign {n x : ℕ} {i : Fin 4}
    (h : 1 + sign n x i ≠ 0) : sign n x i = 1 := by
  unfold sign paritySign at *
  split_ifs at h ⊢ with hp
  · norm_num at h
  · rfl

private theorem all_positive {n x : ℕ} (h : (1 + sign n x 0) * evenWeight n x ≠ 0) :
    ∀ i : Fin 4, sign n x i = 1 := by
  obtain ⟨hfirst, hrest⟩ := mul_ne_zero_iff.mp h
  have h0 := positive_sign hfirst
  simp only [evenWeight, h0, one_mul] at hrest
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp hrest
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
  intro i
  fin_cases i
  · exact h0
  · exact positive_sign h1
  · exact positive_sign h2
  · exact positive_sign h3

private theorem prime_of_positive_sign {m : ℕ} (hm : 1 < m)
    (hrough : m < m.minFac ^ 3) (h : paritySign m = 1) : m.Prime := by
  by_contra hn
  have hc := cofactor_prime_of_rough_composite hm hrough hn
  simp [paritySign, hc] at h

/-- Supply after sifting small prime factors from all four forms. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, 1 < n →
  n ≤ C * (n.log2 + 1) ^ 4 * (rough n).card

/-- The even sign correlations retain a positive fraction of the sifted
tuples, without distinguishing all-prime and all-semiprime tuples. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, 1 < n →
  ((rough n).card : ℤ) ≤ (K : ℤ) * evenContribution n

/-- The negative part of the odd correlations is bounded away from
complete cancellation of the even contribution. -/
def H3 : Prop := ∃ D : ℕ, ∀ n : ℕ, 1 < n →
  -(D : ℤ) * evenContribution n ≤ ((D : ℤ) + 1) * oddContribution n

theorem main : H1 → H2 → H3 → type_of% @OeisA227923.conjecture_3 := by
  intro hSieve hEven hOdd n hn
  obtain ⟨C, hC⟩ := hSieve
  obtain ⟨K, hK⟩ := hEven
  obtain ⟨D, hD⟩ := hOdd
  have hsize : 0 < (rough n).card := by
    by_contra! hzero
    have hz : (rough n).card = 0 := by omega
    have hbound := hC n hn
    rw [hz, Nat.mul_zero] at hbound
    omega
  have hsize' : 0 < ((rough n).card : ℤ) := by exact_mod_cast hsize
  have hpos : 0 < evenContribution n := by
    by_contra! hnon
    exact (not_le_of_gt hsize')
      ((hK n hn).trans (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg K) hnon))
  have ho := hD n hn
  have htotal : 0 < evenContribution n + oddContribution n := by nlinarith
  have hsum : ∑ x ∈ rough n, (1 + sign n x 0) * evenWeight n x =
      evenContribution n + oddContribution n := by
    simp only [add_mul, one_mul, Finset.sum_add_distrib, evenContribution, oddContribution]
  have hex : ∃ x ∈ rough n, (1 + sign n x 0) * evenWeight n x ≠ 0 := by
    by_contra! hall
    apply (ne_of_gt htotal)
    rw [← hsum]
    exact Finset.sum_eq_zero hall
  obtain ⟨x, hx, hnonzero⟩ := hex
  obtain ⟨hxi, hr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx₁, hxn⟩ := Finset.mem_Ico.mp hxi
  have hsign := all_positive hnonzero
  have hp (i : Fin 4) : (form n x i).Prime :=
    prime_of_positive_sign (hr i).1 (hr i).2 (hsign i)
  exact ⟨x, n - x, hx₁, by omega, by omega, hp 0, hp 1, hp 2, hp 3⟩

end OMA.R_OeisA227923_conjecture_3_R2
