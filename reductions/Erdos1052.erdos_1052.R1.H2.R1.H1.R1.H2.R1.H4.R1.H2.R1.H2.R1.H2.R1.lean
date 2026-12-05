import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Terminals have no large simple divisor in their successor.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let L := P.filter fun q => ∀ r ∈ P, ¬r ∣ 1+q
    L.card ≤ B

-- A bounded path from a terminal suffices, even when other paths are longer.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let L := P.filter fun q => ∀ r ∈ P, ¬r ∣ 1+q
    ∀ q ∈ P, ∃ d ≤ B, ∃ f : ℕ → ℕ, f 0 ∈ L ∧ f d = q ∧
      ∀ i < d, f i ∈ P ∧ f (i+1) ∈ P ∧ f i ∣ 1+f (i+1)

-- Two distinct simple shifts cannot supply the same odd simple prime.
def H3 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    ∀ r ∈ P, ∀ q ∈ P, ∀ s ∈ P, r ∣ 1+q → r ∣ 1+s → q = s

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨K,hK⟩ ⟨D,hD⟩ huniq
  refine ⟨(D+1)*K, ?_⟩
  intro n hn hs h6 he ha h20 h28 h7 h13 hdiv
  let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
  let L := P.filter fun q => ∀ r ∈ P, ¬r ∣ 1+q
  have hl : L.card ≤ K := hK n hn hs h6 he ha h20 h28 h7 h13 hdiv
  have paths (q : P) : ∃ d ≤ D, ∃ f : ℕ → ℕ, f 0 ∈ L ∧ f d = q.val ∧
      ∀ i < d, f i ∈ P ∧ f (i+1) ∈ P ∧ f i ∣ 1+f (i+1) :=
    hD n hn hs h6 he ha h20 h28 h7 h13 hdiv q.val q.property
  choose d hd f hstart hend hstep using paths
  let key (q : P) : Fin (D+1) × L := (⟨d q, by have := hd q; omega⟩, ⟨f q 0, hstart q⟩)
  have inj : Function.Injective key := by
    intro x y h
    have de : d x = d y := congrArg (fun t : Fin (D+1) × L => t.1.val) h
    have st : f x 0 = f y 0 := congrArg (fun t : Fin (D+1) × L => t.2.val) h
    have eq : ∀ i ≤ d x, f x i = f y i := by
      intro i
      induction i with
      | zero => exact fun _ => st
      | succ i ih =>
        intro hi
        have hx := hstep x i (by omega)
        have hy := hstep y i (by omega)
        exact huniq n hn _ hx.1 _ hx.2.1 _ hy.2.1 hx.2.2 (ih (by omega) ▸ hy.2.2)
    apply Subtype.ext
    rw [← hend x, ← hend y, ← de]
    exact eq _ le_rfl
  have count := Fintype.card_le_of_injective key inj
  change P.card ≤ (D+1)*K
  exact (show P.card ≤ (D+1)*L.card by simpa using count).trans (Nat.mul_le_mul_left _ hl)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
