import OMAStatements.S_oeis_a135627

/-! Use the order of two modulo the test prime to recognize divisors of
Euclid's perfect numbers. The exponent can contribute through either
factor of the predecessor. -/

namespace OMA.R_oeis_a135627_R2
open ArithmeticFunction

/-- Coverage of the remaining odd orders by Mersenne exponents in the progression 1 mod d. -/
def H1 : Prop := ∀ d : ℕ, Odd d → ¬ d ∣ 12 → ¬ d ∣ 18 →
    ∃ k : ℕ, (mersenne (k+1)).Prime ∧ d ∣ k

/-- For even orders, twice a Mersenne exponent is already covered through the second factor. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → Even d → ¬ d ∣ 12 → ¬ d ∣ 18 →
    (∀ k : ℕ, (mersenne (k+1)).Prime → d ≠ 2*(k+1)) →
    ∃ k : ℕ, (mersenne (k+1)).Prime ∧ d ∣ k

/-- Euclid's divisor-sum computation, as in the Mathlib Archive proof by Aaron Anderson. -/
lemma euclid (k : ℕ) (pr : (mersenne (k+1)).Prime) :
    (2^k * mersenne (k+1)).Perfect := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ',
    ← sigma_one_apply, mul_comm, isMultiplicative_sigma.map_mul_of_coprime
      ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide)]
  · simp [pr, sigma_one_apply]
    rfl
  · positivity

lemma criterion {q : ℕ} [Fact q.Prime] (htwo : (2 : ZMod q) ≠ 0) (k : ℕ) :
    q ∣ 2^k * mersenne (k+1) - 1 ↔
      orderOf (2 : ZMod q) ∣ k ∨
      (orderOf (2 : ZMod q) ∣ 2*(k+1) ∧ ¬ orderOf (2 : ZMod q) ∣ k+1) := by
  have hm : 1 ≤ mersenne (k+1) := mersenne_pos.mpr (by omega)
  have hp : 1 ≤ 2^k * mersenne (k+1) := Nat.mul_pos (by positivity) hm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_two, Nat.cast_one]
  have hmcast : (mersenne (k+1) : ZMod q) = 2^(k+1)-1 := by
    rw [mersenne, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_two, Nat.cast_one]
  rw [hmcast]
  have factor : (2 : ZMod q)^k * (2^(k+1)-1) - 1 =
      (2^k-1)*(2^(k+1)+1) := by rw [pow_succ]; ring
  rw [factor, mul_eq_zero, sub_eq_zero, orderOf_dvd_iff_pow_eq_one,
    orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
  apply or_congr_right
  rw [Nat.mul_comm 2, pow_mul, sq_eq_one_iff]
  constructor
  · intro e
    have hn : (2 : ZMod q)^(k+1) = -1 := by linear_combination e
    exact ⟨Or.inr hn, fun he => htwo (by linear_combination hn - he)⟩
  · rintro ⟨hs,hn⟩
    rw [hs.resolve_left hn]
    simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135627.main := by
  classical
  intro oddOrder evenOrder q hq hodd
  let _ : Fact q.Prime := ⟨hq⟩
  have ht : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hq.two_le
    obtain ⟨a,ha⟩ := hodd
    omega
  let d := orderOf (2 : ZMod q)
  have pos : 0 < d := (isUnit_iff_ne_zero.mpr ht).isOfFinOrder.orderOf_pos
  have build (k : ℕ) (pr : (mersenne (k+1)).Prime)
      (hc : d ∣ k ∨ (d ∣ 2*(k+1) ∧ ¬ d ∣ k+1)) :
      ∃ m : ℕ, m.Perfect ∧ q ∣ m-1 :=
    ⟨_,euclid k pr,(criterion ht k).mpr hc⟩
  by_cases h₁ : d ∣ 12
  · exact build 12 (by norm_num [mersenne]) (Or.inl h₁)
  by_cases h₂ : d ∣ 18
  · exact build 18 (by norm_num [mersenne]) (Or.inl h₂)
  by_cases special : ∃ k : ℕ, (mersenne (k+1)).Prime ∧ d=2*(k+1)
  · obtain ⟨k,pr,e⟩ := special
    apply build k pr
    right
    rw [e]
    exact ⟨dvd_refl _,fun hd => by have := Nat.le_of_dvd (Nat.succ_pos k) hd; omega⟩
  have ex : ∃ k : ℕ, (mersenne (k+1)).Prime ∧ d ∣ k := by
    rcases Nat.even_or_odd d with ev | od
    · exact evenOrder d pos ev h₁ h₂ (fun k pr e => special ⟨k,pr,e⟩)
    · exact oddOrder d od h₁ h₂
  obtain ⟨k,pr,hk⟩ := ex
  exact build k pr (Or.inl hk)

end OMA.R_oeis_a135627_R2
