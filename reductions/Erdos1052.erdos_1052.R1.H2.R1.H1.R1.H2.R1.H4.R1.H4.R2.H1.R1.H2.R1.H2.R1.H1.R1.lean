import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1

/-!
Split the binary-seed supplier bound by the repeated prime z.
The thirteen listed bases are partitioned into the residual z = 13 case,
seven intermediate bases, and five large bases.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1_H1_R1

/-- Bound the dyadic exponent when z = 13 and the large supplier lies on the binary seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 127 ∣ n →
    (∀ s : List ℕ,
      (13, s) ∈ ([(17, [271, 577]), (17, [271, 1087, 2311]), (19, [151]), (23, [367]), (41, [163]),
        (53, [211]), (71, [283]), (79, [157]), (83, [331]), (97, [193]), (139, [277]),
        (157, [313]), (157, [5023])] : List (ℕ × List ℕ)) → ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13) → n.factorization 13 % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    ∀ q : ℕ, q.Prime → q ≠ 13 → q ∣ n → 127 ∣ q + 1 → 1777 ≤ q → q % 3 = 1 →
    q % 4 = 1 → q ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n ≤ A

/-- Same bound for z in {11, 17, 19, 23, 41, 53, 71} with the 39877 supplier cutoff. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ([11, 17, 19, 23, 41, 53, 71] : List ℕ) → 127 ∣ n →
    (∀ s : List ℕ, (z, s) ∈ ([(17, [271, 577]), (17, [271, 1087, 2311]), (19, [151]), (23, [367]),
      (41, [163]), (53, [211]), (71, [283]), (79, [157]), (83, [331]), (97, [193]), (139, [277]),
      (157, [313]), (157, [5023])] : List (ℕ × List ℕ)) → ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    ∀ q : ℕ, q.Prime → q ≠ z → q ∣ n → 127 ∣ q + 1 → 1777 ≤ q → q % 3 = 1 →
    q % 4 = 1 → 39877 ≤ q → q ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n ≤ A

/-- Same bound for the five largest listed bases. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ([79, 83, 97, 139, 157] : List ℕ) → 127 ∣ n →
    (∀ s : List ℕ, (z, s) ∈ ([(17, [271, 577]), (17, [271, 1087, 2311]), (19, [151]), (23, [367]),
      (41, [163]), (53, [211]), (71, [283]), (79, [157]), (83, [331]), (97, [193]), (139, [277]),
      (157, [313]), (157, [5023])] : List (ℕ × List ℕ)) → ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    ∀ q : ℕ, q.Prime → q ≠ z → q ∣ n → 127 ∣ q + 1 → 1777 ≤ q → q % 3 = 1 →
    q % 4 = 1 → 39877 ≤ q → q ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n ≤ A

theorem z_cases {z : ℕ}
    (h : z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ)) :
    z = 13 ∨ z ∈ ([11, 17, 19, 23, 41, 53, 71] : List ℕ) ∨
      z ∈ ([79, 83, 97, 139, 157] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inr (by simp))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3c⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn z hz hzlist h127 shift uniq he ha h20 h28 hdiv3 h5 h7 h13d u hu hau huprime hn13
    q hqprime hqz hqn hq127 hqmin hqmod3 hqmod4 hlarge hseed
  have hle1 : A1 ≤ max A1 (max A2 A3) := le_max_left _ _
  have hle2 : A2 ≤ max A1 (max A2 A3) := (le_max_left _ _).trans (le_max_right _ _)
  have hle3 : A3 ≤ max A1 (max A2 A3) := (le_max_right _ _).trans (le_max_right _ _)
  have h28' : padicValNat 2 n % 28 ≠ 14 := by
    by_cases hz29 : z = 29
    · subst hz29
      have hb :
          (29 : ℕ) ∉ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ) := by decide
      exact (hb hzlist).elim
    · exact h28 hz29
  rcases z_cases hzlist with hz13 | hzmid | hzlrg
  · subst hz13
    exact (h1 n hn h127 (fun s hs => shift s hs) uniq he ha h20 h28' hdiv3 h5 h7 h13d u hu hau huprime
        q hqprime hqz hqn hq127 hqmin hqmod3 hqmod4 hseed).trans hle1
  · rcases hzmid with hzmid
    have hzne : z ≠ 13 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzmid
      rcases hzmid with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (h2 n hn z hz hzmid h127 (fun s hs => shift s hs) uniq he ha h20 h28' hdiv3 h5 h7 h13d u hu
        hau huprime (fun p hp => hn13 hzne p hp) q hqprime hqz hqn hq127 hqmin hqmod3 hqmod4 (hlarge hzne)
        hseed).trans hle2
  · rcases hzlrg with hzlrg
    have hzne : z ≠ 13 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzlrg
      rcases hzlrg with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (h3c n hn z hz hzlrg h127 (fun s hs => shift s hs) uniq he ha h20 h28' hdiv3 h5 h7 h13d u hu
        hau huprime (fun p hp => hn13 hzne p hp) q hqprime hqz hqn hq127 hqmin hqmod3 hqmod4 (hlarge hzne)
        hseed).trans hle3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1_H1_R1