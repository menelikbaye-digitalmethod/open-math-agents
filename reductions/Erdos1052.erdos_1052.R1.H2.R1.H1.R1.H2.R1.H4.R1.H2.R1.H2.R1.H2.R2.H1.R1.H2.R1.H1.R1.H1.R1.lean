import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
For s = 2k + 1, the plus factor A = 2(2^k)^2 + 2·2^k + 1 divides 4^s + 1.
If A is prime it belongs to the support, and A + 1 is twice Φ₃(2^k).
When d divides k and 3 does not divide k, Φ₃(2^d) divides Φ₃(2^k).
For d in {5, 7, 11, 13, 17, 19, 29}, an explicit prime of Φ₃(2^d)
therefore starts a chain reaching either 13 or a prime whose successor
is divisible by 5. Both outcomes contradict the support conditions.

The remaining composite-factor case and the sifted prime-factor case
are stated as assertions that a finite chain from 7 or a seed prime
exhibits one of the four obstructions. They involve only s and its
prime-divisor chains. Induction along each chain puts its endpoint in
every admissible support.
-/

-- Credit: @drobison00

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

private theorem cyclo_dvd {p d k : ℕ} (hd : d ∣ k) (hk : k % 3 ≠ 0)
    (h : p ∣ (2 ^ d)^2 + 2 ^ d + 1) :
    p ∣ (2 ^ k)^2 + 2 ^ k + 1 := by
  obtain ⟨t, rfl⟩ := hd
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  let x : ZMod p := 2 ^ d
  change x^2 + x + 1 = 0 at h
  rw [pow_mul]
  change (x^t)^2 + x^t + 1 = 0
  have hc : x^3 = 1 := by linear_combination (x - 1) * h
  have ht : t % 3 = 1 ∨ t % 3 = 2 := by
    by_contra! hn
    have hz : t % 3 = 0 := by omega
    simp [Nat.mul_mod, hz] at hk
  have ht' : t = 3 * (t/3) + t % 3 := by omega
  conv_lhs => rw [ht']
  rw [pow_add, pow_mul, hc, one_pow, one_mul]
  rcases ht with h1 | h2
  · simpa [h1] using h
  · rw [h2]
    linear_combination (x^2 - x + 1) * h

private theorem sieve {k : ℕ} {S : Finset ℕ} (hk : k % 3 ≠ 0)
    (hA : 2 * (2 ^ k)^2 + 2 * 2^k + 1 ∈ S)
    (close : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q+1 → c ∈ S)
    (h13 : 13 ∉ S) (h5 : ∀ q ∈ S, ¬ 5 ∣ q + 1) :
    ∀ d ∈ ([5, 7, 11, 13, 17, 19, 29] : List ℕ), ¬ d ∣ k := by
  have seed : ∀ d p : ℕ, d ∣ k → p.Prime → p ≠ 2 → p ≠ 11 →
      p ∣ (2 ^ d)^2 + 2 ^ d + 1 → p ∈ S := by
    intro d p hd hp h2 h11 h
    apply close _ hA p hp h2 h11
    rw [show 2 * (2^k)^2 + 2 * 2^k + 1 + 1 = 2 * ((2^k)^2 + 2^k + 1) by ring]
    exact (cyclo_dvd hd hk h).trans (dvd_mul_left _ _)
  intro d hd hdk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := seed 5 151 hdk (by norm_num) (by decide) (by decide) (by decide)
    have ht := close _ h 19 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ ht (by decide)
  · have h := seed 7 337 hdk (by norm_num) (by decide) (by decide) (by decide)
    have ht := close _ h 13 (by norm_num) (by decide) (by decide) (by decide)
    exact h13 ht
  · have h := seed 11 599479 hdk (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h (by decide)
  · have h := seed 13 79 hdk (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h (by decide)
  · have h := seed 17 103 hdk (by norm_num) (by decide) (by decide) (by decide)
    have ht := close _ h 13 (by norm_num) (by decide) (by decide) (by decide)
    exact h13 ht
  · have h := seed 19 32377 hdk (by norm_num) (by decide) (by decide) (by decide)
    have ht := close _ h 16189 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ ht (by decide)
  · have h := seed 29 4177 hdk (by norm_num) (by decide) (by decide) (by decide)
    have ht := close _ h 2089 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ ht (by decide)

/-- The composite plus-factor case, expressed entirely by prime-divisor chains. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 → s % 3 = 2 → B < s →
    let k := s / 2
    ¬ (2 * (2^k)^2 + 2 * 2^k + 1).Prime →
    let edge := fun q c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ q + 1
    let root := fun c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ 4^s + 1
    let reach := fun q : ℕ => ∃ a : ℕ, (a = 7 ∨ root a) ∧ Relation.ReflTransGen edge a q
    reach 13 ∨
      (∃ p c : ℕ, reach p ∧ edge p c ∧ c*c ∣ p+1) ∨
      (∃ p c : ℕ, reach p ∧ edge p c ∧ root c) ∨
      ∃ p q c : ℕ, reach p ∧ reach q ∧ p ≠ q ∧ edge p c ∧ edge q c

/-- In the prime plus-factor case the index avoids the cyclotomic obstructions above. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 → s % 3 = 2 → B < s →
    let k := s / 2
    (2 * (2^k)^2 + 2 * 2^k + 1).Prime →
    (∀ d ∈ ([5, 7, 11, 13, 17, 19, 29] : List ℕ), ¬ d ∣ k) →
    let edge := fun q c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ q + 1
    let root := fun c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ 4^s + 1
    let reach := fun q : ℕ => ∃ a : ℕ, (a = 7 ∨ root a) ∧ Relation.ReflTransGen edge a q
    reach 13 ∨
      (∃ p c : ℕ, reach p ∧ edge p c ∧ c*c ∣ p+1) ∨
      (∃ p c : ℕ, reach p ∧ edge p c ∧ root c) ∨
      ∃ p q c : ℕ, reach p ∧ reach q ∧ p ≠ q ∧ edge p c ∧ edge q c

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro s hs h151 h8 h3 S _ h7 h13 hseed hclose huniq hexcl hsq
  by_contra! hlarge
  let k := s / 2
  have hsk : s = 2 * k + 1 := by dsimp [k]; omega
  have hk3 : k % 3 ≠ 0 := by omega
  let A := 2 * (2 ^ k)^2 + 2 * 2^k + 1
  let edge := fun q c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ q + 1
  let root := fun c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ 4^s + 1
  let reach := fun q : ℕ => ∃ a : ℕ, (a = 7 ∨ root a) ∧ Relation.ReflTransGen edge a q
  have inside : ∀ q, reach q → q ∈ S := by
    rintro q ⟨a, ha, path⟩
    have has : a ∈ S := by
      rcases ha with rfl | ⟨hp, h2, h11, hd⟩
      · exact h7
      · exact hseed a hp h2 h11 hd
    induction path with
    | refl => exact has
    | tail _ h ih => exact hclose _ ih _ h.1 h.2.1 h.2.2.1 h.2.2.2
  have bad : reach 13 ∨
      (∃ p c : ℕ, reach p ∧ edge p c ∧ c*c ∣ p+1) ∨
      (∃ p c : ℕ, reach p ∧ edge p c ∧ root c) ∨
      ∃ p q c : ℕ, reach p ∧ reach q ∧ p ≠ q ∧ edge p c ∧ edge q c := by
    by_cases hA : A.Prime
    · apply hC s hs h151 h8 h3 (by omega) hA
      have hApos : 0 < 2 ^ k := by positivity
      have h11 : 11 ≠ A := by
        have hh : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        dsimp [A]; nlinarith
      have h2 : 2 ≠ A := by dsimp [A]; nlinarith
      have hAd : A ∣ 4^s + 1 := by
        obtain ⟨v, hv⟩ : ∃ v : ℕ, 2^k = v + 1 := ⟨2^k - 1, by omega⟩
        refine ⟨2*v^2 + 2*v + 1, ?_⟩
        rw [hsk, pow_succ, pow_mul, show (4:ℕ)^2 = 2^4 by decide]
        rw [← pow_mul, mul_comm 4 k, pow_mul]
        dsimp only [A]
        rw [hv]
        ring
      apply sieve hk3 (hseed A hA h2.symm h11.symm hAd) hclose h13
      apply hexcl 5 (by decide) (by decide) (by decide)
      rw [hsk, pow_succ, pow_mul, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [show (16 : ZMod 5) = 1 by decide, one_pow]
      decide
    · exact hB s hs h151 h8 h3 (by omega) hA
  rcases bad with hh | ⟨p, c, hp, he, hd⟩ | ⟨p, c, hp, he, hr⟩ |
      ⟨p, q, c, hp, hq, hn, he, he'⟩
  · exact h13 (inside _ hh)
  · exact hsq c he.1 he.2.1 he.2.2.1 p (inside _ hp) hd
  · exact hexcl c hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 p (inside _ hp) he.2.2.2
  · exact hn (huniq c he.1 he.2.1 he.2.2.1 p (inside _ hp) q (inside _ hq) he.2.2.2 he'.2.2.2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
