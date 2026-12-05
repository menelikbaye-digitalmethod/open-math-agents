import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-! A forced packet of repeated primes excludes binary indices and component
phases. In the branch where 149 divides the binary exponent, 47681 consumes
enough of the product budget that every new repeated prime is at least 737915.
The two branches in PR #77789 and the four binary residues in PR #95372 do
not enter this calculation. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3

/-- Arithmetic restrictions from the three anchors and the additional 149 component. -/
def H1 : Prop := ∀ (n : ℕ) (S : Finset ℕ),
  let a := padicValNat 2 n
  let e := n.factorization 414721
  let f := n.factorization 44479210368001
  Erdos1052.IsUnitaryPerfect n →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
  ({65537,414721,44479210368001} : Finset ℕ) ⊆ S →
  (∏ q ∈ S, (1 + 5 / (q:ℚ))) ≤ 5001 / 5000 →
  (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 → q ∈ ({2,3,5,7,19,31,223,607,3967} : Finset ℕ)) →
  (∀ p ∈ ({3,5,7,19,31,223,607,3967,8191} : Finset ℕ), p ∣ n) →
  80 ≤ a → a % 32 = 16 → 5 ∣ a →
  f % 16 ≠ 8 → f % 32 ≠ 16 → f % 256 ≠ 128 →
  (∀ q ∈ S, 25000 ≤ q) → Even f →
  (∀ q ∈ S, 44787 ≤ q) ∧
  (∀ d ∈ ({17,19,31,41,83,109,113,229,347,439,463,577,667,757,1937,7003,7897,10579} : Finset ℕ), ¬d ∣ a) ∧
  (∀ d ∈ ({1280,2048,3072,4352,5376,5888,9472,12800,19968} : Finset ℕ), e % (2*d) ≠ d) ∧
  4 ∣ f ∧ f % 128 ≠ 64 ∧
  (149 ∣ a → 47681 ∈ S ∧
    (∀ q ∈ S, q ∉ ({47681,65537,414721,44479210368001} : Finset ℕ) → 737915 ≤ q) ∧
    256 ∣ f ∧ e % 8192 ≠ 4096)

/-- Bound the surviving binary exponents using the new restrictions. -/
def H2 : Prop := ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
  let a := padicValNat 2 n
  let e := n.factorization 414721
  let f := n.factorization 44479210368001
  Erdos1052.IsUnitaryPerfect n →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
  ({65537,414721,44479210368001} : Finset ℕ) ⊆ S →
  (∏ q ∈ S, (1 + 5 / (q:ℚ))) ≤ 5001 / 5000 →
  (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 → q ∈ ({2,3,5,7,19,31,223,607,3967} : Finset ℕ)) →
  (∀ p ∈ ({3,5,7,19,31,223,607,3967,8191} : Finset ℕ), p ∣ n) →
  80 ≤ a → a % 32 = 16 → 5 ∣ a →
  f % 16 ≠ 8 → f % 32 ≠ 16 → f % 256 ≠ 128 →
  ¬Squarefree (n / 2^a) →
  (∀ q ∈ S, S.card + 3 ≤ q) →
  (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101 / 2097 →
  (∀ d ∈ ({3,7,43,73} : Finset ℕ), ¬d ∣ a) →
  16 ∣ n.factorization 65537 →
  n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
  256 ∣ e →
  ((∀ q ∈ S, 44787 ≤ q) ∧
  (∀ d ∈ ({17,19,31,41,83,109,113,229,347,439,463,577,667,757,1937,7003,7897,10579} : Finset ℕ), ¬d ∣ a) ∧
  (∀ d ∈ ({1280,2048,3072,4352,5376,5888,9472,12800,19968} : Finset ℕ), e % (2*d) ≠ d) ∧
  4 ∣ f ∧ f % 128 ≠ 64 ∧
  (149 ∣ a → 47681 ∈ S ∧
    (∀ q ∈ S, q ∉ ({47681,65537,414721,44479210368001} : Finset ℕ) → 737915 ≤ q) ∧
    256 ∣ f ∧ e % 8192 ≠ 4096)) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  rintro hp ⟨A,ha⟩
  refine ⟨A, ?_⟩
  intro n hn nonsq S hS dom atom _ h3 h5 h7 h19 _ _ _ h31 low h223 h607 h3967
    eighty cap floor h8191 _ m32 excl f655 e16 neF64 neF128 five f414 _ _ _ _ _
    fBig evenBig neB16 neB32 _ neB256 e256
  have inc : ({65537,414721,44479210368001} : Finset ℕ) ⊆ S := by
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact f655
    · exact f414
    · exact fBig
  have allowed : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q ∈ ({2,3,5,7,19,31,223,607,3967} : Finset ℕ) := by
    intro q h d l
    simpa only [Finset.mem_insert, Finset.mem_singleton] using low q h d l
  have fixed : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191} : Finset ℕ), p ∣ n := by
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
  have result := hp n S hn hS inc cap allowed fixed eighty m32 five neB16 neB32 neB256 floor evenBig
  exact ha n S hn hS inc cap allowed fixed eighty m32 five neB16 neB32 neB256 nonsq
    (fun p h => (dom p h).2) atom excl e16 neF64 neF128 e256 result

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3
