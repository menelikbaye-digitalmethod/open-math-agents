import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H4.R2.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H4.R2.H3.R1.H1
-- Credit: @betaww

/-! Bound the largest prime divisor of the odd half-exponent and the exponents
in the four exceptional classes modulo forty. The remaining exponents are
controlled by valuations of the binary seed and the exact contribution at three. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1

open Finset
open scoped Classical

private theorem uncovered {l : ℕ} (hl : l.Prime) (ol : Odd l)
    (nf : ¬(l%5=2 ∨ l%5=3)) (ne : ¬(l%8=5 ∨ l%8=7)) :
    l%40=1 ∨ l%40=9 ∨ l%40=11 ∨ l%40=19 := by
  have od := Nat.odd_iff.mp ol
  have mod5 : l%5≠0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hl).mp (Nat.dvd_of_mod_eq_zero h)
    subst l
    exact ne (Or.inl rfl)
  have h5 := Nat.mod_mod_of_dvd l (by decide : 5∣40)
  have h8 := Nat.mod_mod_of_dvd l (by decide : 8∣40)
  have h2 := Nat.mod_mod_of_dvd l (by decide : 2∣40)
  have r := Nat.mod_lt l (by decide : 0<40)
  have classes : ∀ i : Fin 40, i.val%2=1 → i.val%5≠0 →
      ¬(i.val%5=2 ∨ i.val%5=3) → ¬(i.val%8=5 ∨ i.val%8=7) →
      i.val=1 ∨ i.val=9 ∨ i.val=11 ∨ i.val=19 := by decide +kernel
  apply classes ⟨l%40,r⟩ (h2.trans od)
  · change (l%40)%5≠0
    rwa [h5]
  · change ¬((l%40)%5=2 ∨ (l%40)%5=3)
    rwa [h5]
  · change ¬((l%40)%8=5 ∨ (l%40)%8=7)
    rwa [h8]

private theorem factor_bound {t B C : ℕ} (ht : t≠0)
    (sizes : ∀ p∈t.primeFactors,p≤B) (exponents : ∀ p∈t.primeFactors,t.factorization p≤C) :
    t≤(B+1)^(C*(B+1)) := by
  have sub : t.primeFactors ⊆ range (B+1) := fun p h => mem_range.mpr (by have := sizes p h; omega)
  have card : t.primeFactors.card ≤ B+1 := (card_le_card sub).trans_eq (card_range _)
  calc
    t = ∏ p∈t.primeFactors,p^t.factorization p := Nat.prod_primeFactors_pow_factorization ht
    _ ≤ ∏ _p∈t.primeFactors,(B+1)^C := by
      apply prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.le_succ_of_le (sizes p hp)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) (exponents p hp))
    _ = ((B+1)^C)^t.primeFactors.card := prod_const _
    _ ≤ ((B+1)^C)^(B+1) := Nat.pow_le_pow_right (pow_pos (Nat.succ_pos B) C) card
    _ = (B+1)^(C*(B+1)) := (pow_mul _ _ _).symm

/-- Prime powers at nonsquares modulo five yield different primitive factors.
One extra factor is forced because the smallest eligible base cannot be a successor. -/
def H1 : Prop :=
  ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2=2*t →
    Odd t → Odd (n.factorization 5) →
  let P := t.primeFactors.filter (fun l => l%5=2 ∨ l%5=3)
  let G := n.primeFactors.filter (fun p =>
    (p%20=13 ∨ p%20=17) ∧ p∣4^t+1 ∧ (Odd (n.factorization p) ∨
      ∃ r ∈ n.primeFactors, r≠2 ∧ r≠5 ∧ r≠p ∧
        Odd ((1+r^n.factorization r).factorization p)))
  P.Nonempty → (∑ l∈P, t.factorization l)+1 ≤ P.card+G.card

/-- The two signed Aurifeuillian quotients give separate factors in each prime-power
layer. At five the old factor can absorb one. Odd exponents spend the three-valuation. -/
def H2 : Prop :=
  ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2=2*t →
    Odd t → Odd (n.factorization 5) →
  ∀ l∈t.primeFactors, (l%8=5 ∨ l%8=7) →
    (if l=5 then 1 else 2)*t.factorization l + 1 + (n.factorization 5).factorization 3 ≤
      ((4^t+1).primeFactors.filter (fun q =>
    q%12=5 ∧ q≠5 ∧ Even (n.factorization q))).card+n.factorization 3

/-- Bound the sizes of the primes in t, and their multiplicities only in the
four classes missed by both arithmetic arguments. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2^padicValNat 2 n) → n.factorization 2=2*t →
    3≤t → Odd t → Odd (n.factorization 5) →
    ∀ l∈t.primeFactors, l≤B ∧
      ((l%40=1 ∨ l%40=9 ∨ l%40=11 ∨ l%40=19) → t.factorization l≤B)

/-- For fixed prime sizes and exceptional exponents, bound the number of binary
primes of nonsquare residue having odd multiplicity
or an independent odd source, and the even signed witnesses plus the residual
three-valuation after the contribution from five is removed. -/
def H4 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2^padicValNat 2 n) → n.factorization 2=2*t →
    3≤t → Odd t → Odd (n.factorization 5) →
    (∀ l∈t.primeFactors, l≤B ∧
      ((l%40=1 ∨ l%40=9 ∨ l%40=11 ∨ l%40=19) → t.factorization l≤B)) →
  let G := n.primeFactors.filter (fun p =>
    (p%20=13 ∨ p%20=17) ∧ p∣4^t+1 ∧ (Odd (n.factorization p) ∨
      ∃ r ∈ n.primeFactors, r≠2 ∧ r≠5 ∧ r≠p ∧
        Odd ((1+r^n.factorization r).factorization p)))
  let E := (4^t+1).primeFactors.filter (fun q =>
    q%12=5 ∧ q≠5 ∧ Even (n.factorization q))
  G.card≤C ∧ E.card+n.factorization 3≤C+1+(n.factorization 5).factorization 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1.H1 := by
  rintro checksFive checksEight ⟨B,sizes⟩ conditional
  obtain ⟨C,budgets⟩ := conditional B
  refine ⟨2*(B+1)^((B+C+1)*(B+1)),?_⟩
  intro n hn mixed phase lower _ _ _ o5 _ _
  dsimp only
  intro _ _ _ _ _ _ _ _
  let t := padicValNat 2 n / 2
  have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have ht3 : 3≤t := by dsimp [t]; omega
  have a : n.factorization 2=2*t := by
    rw [Nat.factorization_def _ Nat.prime_two]
    dsimp [t]
    omega
  let P := t.primeFactors.filter (fun l => l%5=2 ∨ l%5=3)
  let G := n.primeFactors.filter (fun p =>
    (p%20=13 ∨ p%20=17) ∧ p∣4^t+1 ∧ (Odd (n.factorization p) ∨
      ∃ r ∈ n.primeFactors, r≠2 ∧ r≠5 ∧ r≠p ∧
        Odd ((1+r^n.factorization r).factorization p)))
  let E := (4^t+1).primeFactors.filter (fun q =>
    q%12=5 ∧ q≠5 ∧ Even (n.factorization q))
  have bounded := sizes n t hn mixed a ht3 ht o5
  have limits : G.card≤C ∧ E.card+n.factorization 3≤C+1+(n.factorization 5).factorization 3 :=
    budgets n t hn mixed a ht3 ht o5 bounded
  have psub : P ⊆ range (B+1) := by
    intro l h
    have le := (bounded l (mem_filter.mp h).1).1
    exact mem_range.mpr (by omega)
  have pcard : P.card≤B+1 := (card_le_card psub).trans_eq (card_range _)
  have boundpower (l : ℕ) (hl : l∈t.primeFactors) : t.factorization l≤B+C+1 := by
    by_cases five : l%5=2 ∨ l%5=3
    · have lm : l∈P := mem_filter.mpr ⟨hl,five⟩
      have all : (∑ r∈P,t.factorization r)+1≤P.card+G.card :=
        checksFive n t hn a ht o5 ⟨l,lm⟩
      have le : t.factorization l ≤ ∑ r∈P,t.factorization r := single_le_sum
        (f:=fun r => t.factorization r) (fun _ _ => Nat.zero_le _) lm
      omega
    by_cases eight : l%8=5 ∨ l%8=7
    · have all : (if l=5 then 1 else 2)*t.factorization l + 1 + (n.factorization 5).factorization 3 ≤
          E.card+n.factorization 3 := checksEight n t hn a ht o5 l hl eight
      split at all <;> omega
    have ol := ht.of_dvd_nat (Nat.dvd_of_mem_primeFactors hl)
    exact (bounded l hl).2 (uncovered (Nat.prime_of_mem_primeFactors hl) ol five eight) |>.trans (by omega)
  have bt := factor_bound ht.pos.ne' (fun p h => (bounded p h).1) boundpower
  have half : padicValNat 2 n=2*t := by rwa [Nat.factorization_def _ Nat.prime_two] at a
  rw [half]
  exact Nat.mul_le_mul_left 2 bt

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1

