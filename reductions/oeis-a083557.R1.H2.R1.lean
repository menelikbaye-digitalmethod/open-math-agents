import OMAReductions.R_oeis_a083557_R1

/-!
One-step descent holds for odd m whenever 3m+2 is composite: its proper
factors are at least 4. For even m, if half of 3m+2 is composite, its proper
factors are also smaller than m. When m is 2 modulo 4 this half is even and
greater than 2, so that residue class always descends. The remaining cases
are the two prime first steps.
-/

namespace OMA.R_oeis_a083557_R1_H2_R1

open OMA.S_oeis_a083557

private theorem gpf_pos {N : ℕ} (hN : 2 ≤ N) : 0 < gpf N := by
  have hprime : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : N.minFac ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime, Nat.minFac_dvd N, by omega⟩
  exact hprime.pos.trans_le (Finset.le_sup (f := id) hmem)

private theorem gpf_lt {N m : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ N → p < m)
    (hm : 0 < m) : gpf N < m := by
  unfold gpf
  have hsup : N.primeFactors.sup id ≤ m-1 := by
    apply Finset.sup_le
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.le_sub_one_of_lt (h p hp hd)
  omega

private theorem composite_factors {N : ℕ} (hN : 2 ≤ N) (h : ¬ N.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ N = a*b := by
  obtain ⟨a, ha, ha2, haN⟩ := Nat.exists_dvd_of_not_prime2 hN h
  obtain ⟨b, hb⟩ := ha
  have hb2 : 2 ≤ b := by
    by_contra! hj
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl
    · simp at hb
      omega
    · simp at hb
      omega
  exact ⟨a,b,ha2,hb2,hb⟩

private theorem divisors_small {N m a b : ℕ} (he : N = a*b)
    (ha : a < m) (hb : b < m) (ha0 : 0 < a) (hb0 : 0 < b) :
    ∀ p : ℕ, p.Prime → p ∣ N → p < m := by
  intro p hp hd
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact (Nat.le_of_dvd ha0 hd).trans_lt ha
  · exact (Nat.le_of_dvd hb0 hd).trans_lt hb

private theorem odd_composite {m : ℕ} (hm : 10000 ≤ m) (hodd : m % 2 = 1)
    (hnp : ¬ (3*m+2).Prime) : gpf (3*m+2) < m := by
  obtain ⟨a,b,ha2,hb2,he⟩ := composite_factors (by omega) hnp
  have hmin (c : ℕ) (hc : 2 ≤ c) (hd : c ∣ 3*m+2) : 4 ≤ c := by
    by_contra! hs
    have hs : c=2 ∨ c=3 := by omega
    rcases hs with rfl | rfl <;> omega
  have ha4 := hmin a ha2 ⟨b,he⟩
  have hb4 := hmin b hb2 ⟨a,he.trans (mul_comm _ _)⟩
  have hla : a*4 ≤ a*b := Nat.mul_le_mul_left a hb4
  have hlb : 4*b ≤ a*b := Nat.mul_le_mul_right b ha4
  exact gpf_lt (divisors_small he (by omega) (by omega) (by omega) (by omega)) (by omega)

private theorem even_composite {m : ℕ} (hm : 10000 ≤ m) (heven : m % 2 = 0)
    (hnp : ¬ (3*(m/2)+1).Prime) : gpf (3*m+2) < m := by
  let u := 3*(m/2)+1
  have hu : 3*m+2 = 2*u := by dsimp [u]; omega
  have hlt : u < 2*m := by dsimp [u]; omega
  obtain ⟨a,b,ha2,hb2,he⟩ := composite_factors (by omega) hnp
  have he : u = a*b := he
  have hla : a*2 ≤ a*b := Nat.mul_le_mul_left a hb2
  have hlb : 2*b ≤ a*b := Nat.mul_le_mul_right b ha2
  apply gpf_lt _ (by omega)
  intro p hp hd
  rw [hu] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans_lt (by omega)
  · exact divisors_small he (by omega) (by omega) (by omega) (by omega) p hp h

def H1 : Prop := ∀ m : ℕ, 10000 ≤ m → m % 2 = 1 → (3*m+2).Prime →
  ∃ n : ℕ, 0 < orbit m n ∧ orbit m n < m

def H2 : Prop := ∀ m : ℕ, 10000 ≤ m → m % 4 = 0 → (3*(m/2)+1).Prime →
  ∃ n : ℕ, 0 < orbit m n ∧ orbit m n < m

theorem main : H1 → H2 → OMA.R_oeis_a083557_R1.H2 := by
  intro h1 h2 m hm
  suffices h : gpf (3*m+2) < m ∨ (∃ n : ℕ, 0 < orbit m n ∧ orbit m n < m) by
    rcases h with h | h
    · exact ⟨1, gpf_pos (by omega), h⟩
    · exact h
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · by_cases hp : (3*(m/2)+1).Prime
    · right
      apply h2 m hm _ hp
      have hu2 : 2 < 3*(m/2)+1 := by omega
      have huOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega
    · exact Or.inl (even_composite hm h hp)
  · by_cases hp : (3*m+2).Prime
    · exact Or.inr (h1 m hm h hp)
    · exact Or.inl (odd_composite hm h hp)

end OMA.R_oeis_a083557_R1_H2_R1
