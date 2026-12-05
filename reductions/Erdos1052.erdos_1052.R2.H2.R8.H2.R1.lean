import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8

/-!
Split the core 3^7 * 139^2 by the number of extra primes |S|. The core sum is (1+3^7)(1+139^2) =
4 * 547 * 2 * 9661, so the primes 547 and 9661 lie in S, and the balance forces prod (1 + 1/p) over S to be
at least 2 * (32/33) * (2187/2188) * (19321/19322) > 1.938. The other primes of S are at least 5, so with
at most 7 of them their factor is at most (6/5)(8/7)(12/11)(14/13)(18/17)(20/19)(24/23) < 1.874; together
with 547 and 9661 this stays below 1.878. Hence |S| <= 9 is impossible for every a >= 5 (H1, proved), and
H2 keeps only the sets with at least 10 extra primes.
Credit: @ptc-prover-bot (the H1 argument), @ubuwaits (the fixed-core branch and the parent R8).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1

/-- At most nine extra primes cannot balance the core 3^7 * 139^2. -/
def H1 : Prop :=
  ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*(3^7*139^2 : ℕ)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    5 ≤ a → S.card ≤ 9 → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) → False

/-- The parent with at least ten extra primes instead of four. -/
def H2 : Prop :=
  let c : ℕ := 3^7*139^2
  {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 10 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8.H2 := by
  intro h1 h2
  refine Set.Finite.subset h2 ?_
  rintro a ⟨h6, h5, S, _, hsub, hp, E⟩
  refine ⟨h6, h5, S, ?_, hsub, hp, E⟩
  by_contra hc
  exact h1 a S h5 (by omega) hp E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1

