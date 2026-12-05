import OMAReductions.R_oeis_a007366_R1

-- Reduction oeis-a007366.R1.H1.R1 of step oeis-a007366.R1.H1
-- Credit: @xJayyman

/-!
# Reduction of A007366, step H1 (4 | x, 4 | y, 3 | x)

Let {m | phi(m) = k} = {x, y} with x < y, 4 | x, 4 | y and 3 | x. Then phi(2x) = 2 phi(x) = 2k,
so y = 2x would force k = 0. The step therefore says that this configuration never occurs.
Elementary totient identities exclude these cases. In each one they give a third solution.
* 3 exactly divides x: x = 3c and phi(2c) = phi(3c), with 2c < x.
* 7 exactly divides x: x = 7c and phi(6c) = phi(7c), with 6c < x.
* 4 exactly divides x and 7 does not divide x: x = 12d with d odd and 3 | d, and
  phi(7d) = phi(12d), with 7d < x.
* 8 | x and 7 does not divide x: x = 6c and phi(7c) = phi(6c), so y = 7c. Then
  5 exactly dividing x gives phi(4f) = phi(5f) with x = 5f and 4f < x. If 5 does not divide x,
  phi(5e) = phi(4e) with x = 4e, a third solution 5e different from x and from 7c.
What remains is 9 | x together with 49 | x (when 4 exactly divides x), or with 25 | x or
49 | x (when 8 | x).
-/

namespace OMA.R_oeis_a007366_R1_H1_R1

/-- The case 4 exactly dividing x, with 9 | x and 49 | x: such a pair never occurs. -/
def H1 : Prop := ∀ k x y : ℕ, x < y → 4 ∣ x → ¬ 8 ∣ x → 4 ∣ y → 9 ∣ x → 49 ∣ x →
  { m : ℕ | Nat.totient m = k } ≠ {x, y}

/-- The case 8 | x, with 9 | x and 25 | x or 49 | x: such a pair never occurs. -/
def H2 : Prop := ∀ k x y : ℕ, x < y → 8 ∣ x → 4 ∣ y → 9 ∣ x → (25 ∣ x ∨ 49 ∣ x) →
  { m : ℕ | Nat.totient m = k } ≠ {x, y}

lemma tot_dvd {p n : ℕ} (hp : p.Prime) (h : p ∣ n) :
    Nat.totient (p * n) = p * Nat.totient n :=
  Nat.totient_mul_of_prime_of_dvd hp h

lemma tot_ndvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    Nat.totient (p * n) = (p - 1) * Nat.totient n :=
  Nat.totient_mul_of_prime_of_not_dvd hp h

/-- If 7 | x (with 6 | x) and two values only, then 49 | x. -/
lemma sq_seven {k x y : ℕ} (other : ∀ z, Nat.totient z = k → z ≠ x → z ≠ y → False)
    (hx : Nat.totient x = k) (hxy : x < y) (h2 : 2 ∣ x) (h3 : 3 ∣ x) (h7 : 7 ∣ x) :
    49 ∣ x := by
  by_contra h49
  obtain ⟨c, hc⟩ := h7
  have c7 : ¬ 7 ∣ c := fun h => h49 (by omega)
  have c2 : 2 ∣ c := by omega
  have c3 : 3 ∣ c := by omega
  have e1 : Nat.totient x = 6 * Nat.totient c := by rw [hc, tot_ndvd (by norm_num) c7]
  have e2 : Nat.totient (6 * c) = 6 * Nat.totient c := by
    rw [show 6 * c = 2 * (3 * c) by ring, tot_dvd Nat.prime_two (by omega),
      tot_dvd Nat.prime_three c3]
    ring
  have c0 : 0 < c := by omega
  exact other (6 * c) (by rw [e2, ← e1, hx]) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a007366_R1.H1 := by
  intro hA hB k x y hxy hS h4x h4y h3x
  exfalso
  have mem : ∀ m, Nat.totient m = k ↔ m = x ∨ m = y := fun m => by
    simpa using Set.ext_iff.1 hS m
  have hx : Nat.totient x = k := (mem x).2 (Or.inl rfl)
  have hy : Nat.totient y = k := (mem y).2 (Or.inr rfl)
  have other : ∀ z, Nat.totient z = k → z ≠ x → z ≠ y → False := fun z hz h1 h2 =>
    ((mem z).1 hz).elim h1 h2
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, Nat.totient_zero] at hx
      rw [← hx, Nat.totient_eq_zero] at hy
      omega
    · exact h
  -- 3 exactly dividing x
  have h9 : 9 ∣ x := by
    by_contra h9
    obtain ⟨c, hc⟩ := h3x
    have c3 : ¬ 3 ∣ c := fun h => h9 (by omega)
    have c2 : 2 ∣ c := by omega
    have e1 : Nat.totient x = 2 * Nat.totient c := by rw [hc, tot_ndvd Nat.prime_three c3]
    have e2 : Nat.totient (2 * c) = 2 * Nat.totient c := tot_dvd Nat.prime_two c2
    exact other (2 * c) (by rw [e2, ← e1, hx]) (by omega) (by omega)
  have s7 := sq_seven other hx hxy (by omega) (by omega)
  by_cases h8 : 8 ∣ x
  · -- 8 | x
    apply hB k x y hxy h8 h4y h9 _ hS
    by_cases h7 : 7 ∣ x
    · exact Or.inr (s7 h7)
    left
    obtain ⟨c, hc⟩ : 6 ∣ x := by omega
    have c7 : ¬ 7 ∣ c := fun h => h7 (by omega)
    have c3 : 3 ∣ c := by omega
    have e1 : Nat.totient x = 6 * Nat.totient c := by
      rw [hc, show 6 * c = 2 * (3 * c) by ring, tot_dvd Nat.prime_two (by omega),
        tot_dvd Nat.prime_three c3]
      ring
    have e2 : Nat.totient (7 * c) = 6 * Nat.totient c := by rw [tot_ndvd (by norm_num) c7]
    have y7 : y = 7 * c := by
      rcases (mem (7 * c)).1 (by rw [e2, ← e1, hx]) with h | h <;> omega
    by_contra h25
    by_cases h5 : 5 ∣ x
    · obtain ⟨f, hf⟩ := h5
      have f5 : ¬ 5 ∣ f := fun h => h25 (by omega)
      have f2 : 2 ∣ f := by omega
      have e3 : Nat.totient x = 4 * Nat.totient f := by rw [hf, tot_ndvd (by norm_num) f5]
      have e4 : Nat.totient (4 * f) = 4 * Nat.totient f := by
        rw [show 4 * f = 2 * (2 * f) by ring, tot_dvd Nat.prime_two (by omega),
          tot_dvd Nat.prime_two f2]
        ring
      exact other (4 * f) (by rw [e4, ← e3, hx]) (by omega) (by omega)
    · obtain ⟨e, he⟩ := h4x
      have e5 : ¬ 5 ∣ e := fun h => h5 (by omega)
      have e3 : Nat.totient x = 4 * Nat.totient e := by
        rw [he, show 4 * e = 2 * (2 * e) by ring, tot_dvd Nat.prime_two (by omega),
          tot_dvd Nat.prime_two (by omega)]
        ring
      have e4 : Nat.totient (5 * e) = 4 * Nat.totient e := by rw [tot_ndvd (by norm_num) e5]
      exact other (5 * e) (by rw [e4, ← e3, hx]) (by omega) (by omega)
  · -- 4 exactly dividing x
    apply hA k x y hxy h4x h8 h4y h9 _ hS
    by_cases h7 : 7 ∣ x
    · exact s7 h7
    exfalso
    obtain ⟨d, hd⟩ : 12 ∣ x := by omega
    have d7 : ¬ 7 ∣ d := fun h => h7 (by omega)
    have d2 : ¬ 2 ∣ (3 * d) := by omega
    have d3 : 3 ∣ d := by omega
    have e1 : Nat.totient x = 6 * Nat.totient d := by
      rw [hd, show 12 * d = 2 * (2 * (3 * d)) by ring, tot_dvd Nat.prime_two (by omega),
        tot_ndvd Nat.prime_two d2, tot_dvd Nat.prime_three d3]
      ring
    have e2 : Nat.totient (7 * d) = 6 * Nat.totient d := by rw [tot_ndvd (by norm_num) d7]
    exact other (7 * d) (by rw [e2, ← e1, hx]) (by omega) (by omega)

end OMA.R_oeis_a007366_R1_H1_R1
