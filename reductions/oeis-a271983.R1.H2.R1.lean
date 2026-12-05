import OMAReductions.R_oeis_a271983_R1

/-!
For a positive even t, switching a factor of 2 to a previously absent 3
preserves the totient. The analogous switch between 4 and 5 preserves it as
well. At most two members of a totient fiber allow both switches only in the
two regimes below.

Source: OEIS A271983 and A007366. Credit: @lozeio.
-/

namespace OMA.R_oeis_a271983_R1_H2_R1

/-- In the first residual family the two candidate preimages have ratio 3/2. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ¬3 ∣ t →
    ∃ k : ℕ, k.totient = (200*t).totient ∧ k ≠ 200*t ∧ k ≠ 300*t

/-- In the second residual family both preimages are multiples of 36. -/
def H2 : Prop := ∀ a b : ℕ, a < b → 36 ∣ a → 36 ∣ b → a.totient = b.totient →
    ∃ k : ℕ, k.totient = a.totient ∧ k ≠ a ∧ k ≠ b

lemma exchange_three {t : ℕ} (he : 2 ∣ t) (h3 : ¬3 ∣ t) :
    (3*t).totient = (2*t).totient := by
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two he]

lemma exchange_five {t : ℕ} (he : 2 ∣ t) (h5 : ¬5 ∣ t) :
    (5*t).totient = (4*t).totient := by
  have h2 : 2 ∣ 2*t := dvd_mul_right _ _
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) h5,
    show 4*t = 2*(2*t) by omega, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two he]
  omega

/-- Exchanging factors 2 and 3 fixes the partner, then exchanging factors
4 and 5 excludes 5-adic valuations zero and one. -/
lemma omit_three {a b : ℕ} (ha : 4 ∣ a) (hb : 4 ∣ b) (h3 : ¬3 ∣ a)
    (pair : ∀ k, k.totient = a.totient → k = a ∨ k = b) :
    200 ∣ a ∧ 2*b = 3*a := by
  obtain ⟨s, rfl⟩ := ha
  have hpos : 0 < s := by omega
  have ht3 : ¬3 ∣ 2*s := by omega
  have hfirst := exchange_three (dvd_mul_right 2 s) ht3
  rw [show 2*(2*s) = 4*s by omega] at hfirst
  have hp := pair _ hfirst
  have hb' : b = 6*s := by omega
  have he : 2 ∣ s := by omega
  have h5 : 5 ∣ s := by
    by_contra h
    have bad := pair (5*s) (exchange_five he h)
    omega
  obtain ⟨v, rfl⟩ := h5
  have h55 : 5 ∣ v := by
    by_contra h
    have hv : 2 ∣ 4*v := by omega
    have h' : ¬5 ∣ 4*v := by omega
    have hnext := (exchange_five hv h').symm
    rw [show 5*(4*v) = 4*(5*v) by omega] at hnext
    have bad := pair _ hnext
    omega
  omega

/-- If both preimages are divisible by 3, neither can have 3-adic valuation one. -/
lemma both_three {a b : ℕ} (ha : 4 ∣ a) (h3a : 3 ∣ a) (h3b : 3 ∣ b)
    (pair : ∀ k, k.totient = a.totient → k = a ∨ k = b) :
    36 ∣ a := by
  obtain ⟨s, rfl⟩ := h3a
  by_contra h
  have h3 : ¬3 ∣ s := by omega
  have bad := pair _ (exchange_three (by omega : 2 ∣ s) h3).symm
  omega

lemma impossible_pair {a b : ℕ} (small : H1) (large : H2)
    (hlt : a < b) (ha : 4 ∣ a) (hb : 4 ∣ b) (hφ : a.totient = b.totient)
    (ab : ∀ k, k.totient = a.totient → k = a ∨ k = b) : False := by
  have ba (k : ℕ) (h : k.totient = b.totient) := (ab k (h.trans hφ.symm)).symm
  by_cases ha3 : 3 ∣ a
  · by_cases hb3 : 3 ∣ b
    · obtain ⟨k,hk,ha',hb'⟩ := large a b hlt (both_three ha ha3 hb3 ab)
        (both_three hb hb3 ha3 ba) hφ
      exact (ab _ hk).elim ha' hb'
    · have h := (omit_three hb ha hb3 ba).2
      omega
  · obtain ⟨⟨t,rfl⟩,hrel⟩ := omit_three ha hb ha3 ab
    have ht : 0 < t := by omega
    have h3t : ¬3 ∣ t := by omega
    obtain ⟨k,hk,ha',hb'⟩ := small t ht h3t
    have bad := ab _ hk
    omega

theorem main : H1 → H2 → OMA.R_oeis_a271983_R1.H2 := by
  intro small large n m hne hφ pair hn hm
  have hn4 := Nat.dvd_of_mod_eq_zero hn
  have hm4 := Nat.dvd_of_mod_eq_zero hm
  exfalso
  rcases lt_or_gt_of_ne hne with h | h
  · exact impossible_pair small large h hn4 hm4 hφ pair
  · exact impossible_pair small large h hm4 hn4 hφ.symm
      (fun k hk => (pair k (hk.trans hφ.symm)).symm)

end OMA.R_oeis_a271983_R1_H2_R1
