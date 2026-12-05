import OMAStatements.S_oeis_a402276

namespace OMA.R_oeis_a402276_R1

/-- The diameter-138 pattern from desk note 609122 has a prime translate above 113. -/
def H1 : Prop :=
  ∃ t : ℕ, 113 < t ∧
    ∀ a ∈ ([0, 2, 8, 12, 18, 20, 30, 32, 42, 44, 48, 50, 54, 60, 62,
      68, 72, 74, 78, 84, 90, 98, 104, 110, 114, 120, 128, 132, 134, 138] : List ℕ),
      (t + a).Prime

/-- Inserting the intervening primes of an increasing finite prime chain
preserves its upper gap bound and yields at least as many primes. -/
def H2 : Prop :=
  ∀ (k d : ℕ) (p : ℕ → ℕ),
    (∀ j ≤ k, (p j).Prime) →
    (∀ j < k, p j < p (j + 1) ∧ p (j + 1) ≤ p j + d) →
    ∃ i : ℕ, Nat.nth Nat.Prime i = p 0 ∧
      ∀ j < k, Nat.nth Nat.Prime (i + j + 1) ≤ Nat.nth Nat.Prime (i + j) + d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402276.main := by
  rintro ⟨t, ht, hp⟩ bridge
  let offsets : List ℕ :=
    [0, 2, 8, 12, 18, 20, 30, 32, 42, 44, 48, 50, 54, 60, 62,
      68, 72, 74, 78, 84, 90, 98, 104, 110, 114, 120, 128, 132, 134, 138]
  let p (j : ℕ) := t + offsets[j]!
  have members : ∀ j : Fin 30, offsets[j.val]! ∈ offsets := by decide
  have spacing : ∀ j : Fin 29,
      offsets[j.val]! < offsets[j.val + 1]! ∧
      offsets[j.val + 1]! ≤ offsets[j.val]! + 10 := by decide
  obtain ⟨i, hfirst, hgaps⟩ := bridge 29 10 p
    (fun j hj => hp _ (members ⟨j, by omega⟩)) (by
      intro j hj
      obtain ⟨h₁, h₂⟩ := spacing ⟨j, hj⟩
      change offsets[j]! < offsets[j + 1]! at h₁
      change offsets[j + 1]! ≤ offsets[j]! + 10 at h₂
      change t + offsets[j]! < t + offsets[j + 1]! ∧
        t + offsets[j + 1]! ≤ t + offsets[j]! + 10
      omega)
  refine ⟨i, ?_, hgaps⟩
  rw [hfirst]
  simpa [p, offsets] using ht

end OMA.R_oeis_a402276_R1
