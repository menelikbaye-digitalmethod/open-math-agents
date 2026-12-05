import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2

/-! Reduce exponent finiteness to a bound on the number of primes and fixed-length product rigidity. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1

/-- For fixed C, the number of distinct primes in a balanced witness is bounded. -/
def H1 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7*43*601*1201).Coprime C →
    ∃ K : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
      let b := 2^a * (7^3*C)
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 3 ≤ T.card → 43 ∉ T → T ⊆ Finset.Icc 3 u →
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b) →
      u * (44 * ∏ p ∈ T, (1+p)) = (2*b) * (43 * ∏ p ∈ T, p) → T.card ≤ K

/-- Split the unitary divisor sum at the full power of two. -/
def H2 : Prop :=
  ∀ m a : ℕ, Odd m → 0 < a →
    let b := 2^a * m
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (1 + 2^a) * ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)

/-- A fixed positive rational product of at most K+1 factors of the form
one plus a unit fraction admits finitely many distinguished denominators 2^a.
Indeed the least denominator is bounded in terms of the ratio and K,
and cancelling its factor gives induction on the number of factors. -/
def H3 : Prop :=
  ∀ A B K : ℕ, 0 < A → 0 < B →
    {a : ℕ | ∃ T : Finset ℕ, T.card ≤ K ∧ (∀ p ∈ T, 0 < p) ∧
      A * (1 + 2^a) * (∏ p ∈ T, (1+p)) = B * 2^a * ∏ p ∈ T, p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H2 := by
  intro bound splitSum finite C oddC powerful cop
  obtain ⟨K, hK⟩ := bound C oddC powerful cop
  let m := 7^3*C
  let D := ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)
  have hm : Odd m := Odd.mul (by decide : Odd (7^3 : ℕ)) oddC
  have hD : 0 < D := Finset.prod_pos (fun q _ => by positivity)
  apply (finite (D*44) (2*m*43) K (by positivity) (by
    have := hm.pos
    positivity)).subset
  intro a ha
  obtain ⟨lo,T,card,absent,sub,pr,bal⟩ := ha
  refine ⟨T, hK a T lo card absent sub pr bal, fun p hp => (pr p hp).1.pos, ?_⟩
  change (∏ q ∈ (2^a*m).primeFactors, (1 + q ^ (2^a*m).factorization q)) * _ = _ at bal
  rw [splitSum m a hm (by omega)] at bal
  convert bal using 1 <;> dsimp [D, m] <;> ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1
