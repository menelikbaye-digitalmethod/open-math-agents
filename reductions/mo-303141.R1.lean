import OMAStatements.S_mo_303141
import Mathlib.NumberTheory.FLT.Three

/-!
If A, B, C are positive with A + B = C and gcd(A, B, C) = 1, they are pairwise
coprime, so the exponents in ABC are the p-adic valuations of A, B and C
separately. The claimed bound is that these numbers are not all 6-full.

The case in which A, B and C are all sixth powers is Fermat last theorem for
exponent 6, which follows from the exponent-3 theorem in mathlib. The other
6-full configurations, classified by the number of sixth powers among A, B, C,
are left as hypotheses.
-/

namespace OMA.R_mo_303141_R1

/-- Exactly one of A, B, C is a sixth power, and all three are 6-full. -/
def H1 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → Nat.gcd (Nat.gcd A B) C = 1 →
    (∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) → (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) → (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p) →
    ((∃ x : ℕ, A = x ^ 6) ∧ ¬ (∃ x : ℕ, B = x ^ 6) ∧ ¬ (∃ x : ℕ, C = x ^ 6)) ∨
      (¬ (∃ x : ℕ, A = x ^ 6) ∧ (∃ x : ℕ, B = x ^ 6) ∧ ¬ (∃ x : ℕ, C = x ^ 6)) ∨
      (¬ (∃ x : ℕ, A = x ^ 6) ∧ ¬ (∃ x : ℕ, B = x ^ 6) ∧ (∃ x : ℕ, C = x ^ 6)) →
    False

/-- Exactly two of A, B, C are sixth powers, and all three are 6-full. -/
def H2 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → Nat.gcd (Nat.gcd A B) C = 1 →
    (∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) → (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) → (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p) →
    ((∃ x : ℕ, A = x ^ 6) ∧ (∃ x : ℕ, B = x ^ 6) ∧ ¬ (∃ x : ℕ, C = x ^ 6)) ∨
      ((∃ x : ℕ, A = x ^ 6) ∧ ¬ (∃ x : ℕ, B = x ^ 6) ∧ (∃ x : ℕ, C = x ^ 6)) ∨
      (¬ (∃ x : ℕ, A = x ^ 6) ∧ (∃ x : ℕ, B = x ^ 6) ∧ (∃ x : ℕ, C = x ^ 6)) →
    False

/-- None of A, B, C is a sixth power, and all three are 6-full. -/
def H3 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → Nat.gcd (Nat.gcd A B) C = 1 →
    (∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) → (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) → (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p) →
    ¬ (∃ x : ℕ, A = x ^ 6) → ¬ (∃ x : ℕ, B = x ^ 6) → ¬ (∃ x : ℕ, C = x ^ 6) →
    False

lemma pairwise_coprime {A B C : ℕ}
    (hC : A + B = C) (hg : Nat.gcd (Nat.gcd A B) C = 1) :
    Nat.gcd A B = 1 ∧ Nat.gcd A C = 1 ∧ Nat.gcd B C = 1 := by
  have hAB : Nat.gcd A B ∣ C := by
    rw [← hC]
    exact Nat.dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
  have hAB1 : Nat.gcd A B = 1 := by
    have : Nat.gcd (Nat.gcd A B) C = Nat.gcd A B := Nat.gcd_eq_left hAB
    exact this.symm.trans hg
  have hAC : Nat.gcd A C = 1 := by
    have : Nat.gcd A C = Nat.gcd A (A + B) := by rw [hC]
    rw [this, add_comm A B, Nat.gcd_add_self_right, hAB1]
  have hBC : Nat.gcd B C = 1 := by
    have : Nat.gcd B C = Nat.gcd B (A + B) := by rw [hC]
    rw [this, Nat.gcd_add_self_right, Nat.gcd_comm, hAB1]
  exact ⟨hAB1, hAC, hBC⟩

lemma exists_small_factor {n : ℕ} (h : ¬ (∀ p ∈ n.primeFactors, 6 ≤ n.factorization p)) :
    ∃ p ∈ n.primeFactors, n.factorization p ≤ 5 := by
  push Not at h
  obtain ⟨p, hp, hlt⟩ := h
  exact ⟨p, hp, Nat.lt_succ_iff.mp hlt⟩

lemma not_dvd_of_coprime {a b p : ℕ} (hp : p.Prime) (ha : p ∣ a) (hg : Nat.gcd a b = 1) :
    ¬ p ∣ b := by
  intro hb
  have : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [hg] at this
  exact hp.not_dvd_one this

lemma val_coprime_mul {A B C p : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : Nat.gcd A B = 1) (hAC : Nat.gcd A C = 1)
    (hp : p ∈ A.primeFactors) :
    (A * B * C).factorization p = A.factorization p := by
  have pprime := Nat.prime_of_mem_primeFactors hp
  have p_dvd_A : p ∣ A := Nat.dvd_of_mem_primeFactors hp
  have npB : ¬ p ∣ B := not_dvd_of_coprime pprime p_dvd_A hAB
  have npC : ¬ p ∣ C := not_dvd_of_coprime pprime p_dvd_A hAC
  rw [Nat.factorization_mul (Nat.mul_pos hA hB).ne' hC.ne',
    Nat.factorization_mul hA.ne' hB.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd npB,
    Nat.factorization_eq_zero_of_not_dvd npC]
  omega

lemma mem_primeFactors_mul_of_left {A B C p : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hp : p ∈ A.primeFactors) :
    p ∈ (A * B * C).primeFactors := by
  have pprime := Nat.prime_of_mem_primeFactors hp
  have pdvd := Nat.dvd_of_mem_primeFactors hp
  have hABC : 0 < A * B * C := by positivity
  exact Nat.mem_primeFactors.2
    ⟨pprime, pdvd.trans (dvd_mul_of_dvd_left (dvd_mul_right A B) C), hABC.ne'⟩

lemma not_all_six_full {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hSum : A + B = C) (hg : Nat.gcd (Nat.gcd A B) C = 1)
    (hnot : ¬ ((∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) ∧ (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) ∧ (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p))) :
    ∃ p ∈ (A * B * C).primeFactors, padicValNat p (A * B * C) ≤ 5 := by
  have hC : 0 < C := by omega
  have ⟨hAB, hAC, hBC⟩ := pairwise_coprime hSum hg
  have hdis : ¬ (∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) ∨ ¬ (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) ∨ ¬ (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p) := by tauto
  rcases hdis with h | h | h
  · obtain ⟨p, hp, hle⟩ := exists_small_factor h
    refine ⟨p, mem_primeFactors_mul_of_left hA hB hC hp, ?_⟩
    have hv := val_coprime_mul hA hB hC hAB hAC hp
    have heq := Nat.factorization_def (A * B * C) (Nat.prime_of_mem_primeFactors hp)
    omega
  · obtain ⟨p, hp, hle⟩ := exists_small_factor h
    have hp' : p ∈ (B * A * C).primeFactors :=
      mem_primeFactors_mul_of_left hB hA hC hp
    have : B * A * C = A * B * C := by ring
    rw [this] at hp'
    refine ⟨p, hp', ?_⟩
    have hv := val_coprime_mul hB hA hC (Nat.gcd_comm A B ▸ hAB) hBC hp
    have hmul : B * A * C = A * B * C := by ring
    rw [hmul] at hv
    have heq := Nat.factorization_def (A * B * C) (Nat.prime_of_mem_primeFactors hp)
    omega
  · obtain ⟨p, hp, hle⟩ := exists_small_factor h
    have hp' : p ∈ (C * A * B).primeFactors :=
      mem_primeFactors_mul_of_left hC hA hB hp
    have : C * A * B = A * B * C := by ring
    rw [this] at hp'
    refine ⟨p, hp', ?_⟩
    have hCA : Nat.gcd C A = 1 := by rwa [Nat.gcd_comm]
    have hCB : Nat.gcd C B = 1 := by rwa [Nat.gcd_comm]
    have hv := val_coprime_mul hC hA hB hCA hCB hp
    have hmul : C * A * B = A * B * C := by ring
    rw [hmul] at hv
    have heq := Nat.factorization_def (A * B * C) (Nat.prime_of_mem_primeFactors hp)
    omega

lemma all_sixth_powers {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hSum : A + B = C)
    (hAs : (∃ x : ℕ, A = x ^ 6)) (hBs : (∃ x : ℕ, B = x ^ 6)) (hCs : (∃ x : ℕ, C = x ^ 6)) :
    False := by
  obtain ⟨a, rfl⟩ := hAs
  obtain ⟨b, rfl⟩ := hBs
  obtain ⟨c, rfl⟩ := hCs
  have ha : a ≠ 0 := fun h => (Nat.ne_of_gt hA) (by simp [h])
  have hb : b ≠ 0 := fun h => (Nat.ne_of_gt hB) (by simp [h])
  have hCpos : 0 < c ^ 6 := by
    have : 0 < a ^ 6 + b ^ 6 := Nat.add_pos_left hA (b ^ 6)
    rwa [hSum] at this
  have hc : c ≠ 0 := fun h => (Nat.ne_of_gt hCpos) (by simp [h])
  have hFLT6 : FermatLastTheoremFor 6 :=
    FermatLastTheoremFor.mono (by decide : 3 ∣ 6) fermatLastTheoremThree
  exact hFLT6 a b c ha hb hc hSum

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_303141.main := by
  intro h1 h2 h3 A B C hA hB hSum hg
  by_cases hfull : (∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) ∧ (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) ∧ (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p)
  · rcases hfull with ⟨hfA, hfB, hfC⟩
    by_cases sA : (∃ x : ℕ, A = x ^ 6)
    · by_cases sB : (∃ x : ℕ, B = x ^ 6)
      · by_cases sC : (∃ x : ℕ, C = x ^ 6)
        · exact (all_sixth_powers hA hB hSum sA sB sC).elim
        · exact (h2 A B C hA hB hSum hg hfA hfB hfC (Or.inl ⟨sA, sB, sC⟩)).elim
      · by_cases sC : (∃ x : ℕ, C = x ^ 6)
        · exact (h2 A B C hA hB hSum hg hfA hfB hfC (Or.inr (Or.inl ⟨sA, sB, sC⟩))).elim
        · exact (h1 A B C hA hB hSum hg hfA hfB hfC (Or.inl ⟨sA, sB, sC⟩)).elim
    · by_cases sB : (∃ x : ℕ, B = x ^ 6)
      · by_cases sC : (∃ x : ℕ, C = x ^ 6)
        · exact (h2 A B C hA hB hSum hg hfA hfB hfC (Or.inr (Or.inr ⟨sA, sB, sC⟩))).elim
        · exact (h1 A B C hA hB hSum hg hfA hfB hfC (Or.inr (Or.inl ⟨sA, sB, sC⟩))).elim
      · by_cases sC : (∃ x : ℕ, C = x ^ 6)
        · exact (h1 A B C hA hB hSum hg hfA hfB hfC (Or.inr (Or.inr ⟨sA, sB, sC⟩))).elim
        · exact (h3 A B C hA hB hSum hg hfA hfB hfC sA sB sC).elim
  · exact not_all_six_full hA hB hSum hg hfull

end OMA.R_mo_303141_R1
