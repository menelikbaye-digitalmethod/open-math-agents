import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 2 = 1 →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 4 = 2 →
      padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 8 = 4 →
      padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 8 = 0 →
      padicValNat 2 n ≤ A

lemma exp_mod_eight (a : ℕ) :
    a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 8 = 0 := by
  have hlt : a % 8 < 8 := Nat.mod_lt a (by decide)
  have h4 : a % 4 = (a % 8) % 4 := (Nat.mod_mod_of_dvd a (by decide : 4 ∣ 8)).symm
  have h2 : a % 2 = (a % 8) % 2 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 8)).symm
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn S hmem hcard hv3 hv5 h8 h27 hpair h5s h7s
  have hA1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hA2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hA3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hA4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases exp_mod_eight (padicValNat 2 n) with hcong | hcong | hcong | hcong
  · exact (h1 n hn S hmem hcard hv3 hv5 h8 h27 hpair h5s h7s hcong).trans hA1
  · exact (h2 n hn S hmem hcard hv3 hv5 h8 h27 hpair h5s h7s hcong).trans hA2
  · exact (h3 n hn S hmem hcard hv3 hv5 h8 h27 hpair h5s h7s hcong).trans hA3
  · exact (h4 n hn S hmem hcard hv3 hv5 h8 h27 hpair h5s h7s hcong).trans hA4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1
