import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1

/-- Quantitative cyclic progression bound at density greater than one third
of the dyadic density. Distinctness excludes short-period progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ q : ℕ,
    2 ^ (j ^ C) ≤ q → ∀ B : Finset (ZMod q), q < 3 * B.card * 2 ^ j →
    ∃ a d : ZMod q, Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod q) * d) ∧
      ∀ i : Fin k, a + (i.val : ZMod q) * d ∈ B

/-- Reduction modulo three times the interval length preserves cardinality
and reflects progressions, since consecutive second differences cannot wrap. -/
def H2 : Prop :=
  ∀ N k : ℕ, 0 < N → 3 ≤ k → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ∃ B : Finset (ZMod (3 * N)), B.card = A.card ∧
      ∀ a d : ZMod (3 * N),
        Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod (3 * N)) * d) →
        (∀ i : Fin k, a + (i.val : ZMod (3 * N)) * d ∈ B) →
        ¬ (A : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2.H1 := by
  intro hcyc hlift k hk hd
  obtain ⟨C, J, h⟩ := hcyc k hk hd
  refine ⟨C, J, ?_⟩
  intro j hj N hN A hA hcard
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨B, hsize, back⟩ := hlift N k hpos hk A hA
  have hdense : 3 * N < 3 * B.card * 2 ^ j := by
    rw [hsize, Nat.mul_assoc]
    omega
  obtain ⟨a, d, hinj, hmem⟩ := h j hj (3 * N) (by omega) B hdense
  exact back a d hinj hmem

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1
