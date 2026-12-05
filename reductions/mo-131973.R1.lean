import OMAStatements.S_mo_131973

namespace OMA.R_mo_131973_R1

/- Pair k with p-k. Fermat's identity replaces the complementary power by
k divided by the original self-power, up to its sign. -/
private theorem paired (p : ℕ) [Fact p.Prime] (odd : p%2=1) :
    (∑ k ∈ Finset.Ico 1 p, (k : ZMod p)^k) =
    ∑ k ∈ Finset.Ico 1 (p/2+1),
      ((k : ZMod p)^k + (-1 : ZMod p)^(p-k)*(k : ZMod p)/(k : ZMod p)^k) := by

  let f := fun k : ℕ => (k : ZMod p)^k
  change (∑ k ∈ Finset.Ico 1 p, f k) = _
  have reflectSum := Finset.sum_Ico_reflect f 1 (m := p/2+1) (n := p) (by omega)
  rw [show p+1-(p/2+1)=p/2+1 by omega, show p+1-1=p by omega] at reflectSum
  rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ p/2+1) (by omega : p/2+1 ≤ p),
    ← reflectSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  have lt : k < p := by omega
  have nz : (k : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) lt
  have neg : ((p-k : ℕ) : ZMod p) = - (k : ZMod p) := by
    rw [Nat.cast_sub lt.le]
    simp
  change (k : ZMod p)^k + ((p-k : ℕ) : ZMod p)^(p-k) = _
  congr 1
  apply (eq_div_iff (pow_ne_zero k nz)).2
  rw [neg, ← neg_one_mul (k : ZMod p), mul_pow, mul_assoc, ← pow_add,
    show p-k+k=p by omega, ZMod.pow_card]

/-- Nonvanishing of the half-length sum at larger primes congruent to one modulo four. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], 128 ≤ p → p%4=1 →
  (∑ k ∈ Finset.Ico 1 (p/2+1),
    ((k : ZMod p)^k + (-1 : ZMod p)^(p-k)*(k : ZMod p)/(k : ZMod p)^k)) ≠ 0

/-- Nonvanishing of the half-length sum at larger primes congruent to three modulo four. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 128 ≤ p → p%4=3 →
  (∑ k ∈ Finset.Ico 1 (p/2+1),
    ((k : ZMod p)^k + (-1 : ZMod p)^(p-k)*(k : ZMod p)/(k : ZMod p)^k)) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_131973.main := by
  intro h1 h2 p hp
  by_cases small : p < 128
  · have cert : ∀ j : Fin 128, j.val.Prime →
        (j.val ∣ ∑ k ∈ Finset.Ico 1 j.val, k^k ↔ j.val=17 ∨ j.val=19) := by decide +kernel
    exact cert ⟨p,small⟩ hp
  letI : Fact p.Prime := ⟨hp⟩
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [paired p odd]
  rcases (by omega : p%4=1 ∨ p%4=3) with r|r
  · specialize h1 p (by omega) r
    simp [h1,show p≠17 by omega,show p≠19 by omega]
  · specialize h2 p (by omega) r
    simp [h2,show p≠17 by omega,show p≠19 by omega]

end OMA.R_mo_131973_R1
