import OMAReductions.R_oeis_a373350_R1

/-! Projection `H2` of the merged root proof of `oeis-a373350`.
Guarded: the root file contains no `OMA.disproof`, and the reduction's `main` is a genuine
pair `by intro h1 h2; exact ⟨h1, h2⟩`, so its conclusion is exactly `H1 ∧ H2`. -/

section

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# Scott Shannon's permutation conjecture for A373350

Powers of 2, 6 and 30 supply arbitrarily large candidates of three different
prime-factor counts. This makes every greedy step well-defined and fresh.
For a missing positive integer, one of every three successive selection steps
has both forbidden counts different from its count. The least available term
is then bounded by that missing integer. Injectivity makes infinitely many
such selections impossible.
-/

open OMA.S_oeis_a373350

namespace ShannonPermutation

/-- Candidates for the term at position n + 2 in zero-based indexing. -/
def eligible (n k : ℕ) : Prop :=
  0 < k ∧ (∀ i : Fin (n + 2), k ≠ a i.val) ∧
    primeCount k ≠ primeCount (a (n + 1)) ∧ primeCount k ≠ primeCount (a n)

private theorem rec_eq (n : ℕ) : a (n + 2) = sInf {k | eligible n k} := by
  rw [a]
  simp [eligible]

/-- One of 2, 6 and 30 has a prime-divisor count distinct from both forbidden counts. -/
private theorem fresh_base (c d : ℕ) :
    ∃ b : ℕ, 1 < b ∧ primeCount b ≠ c ∧ primeCount b ≠ d := by
  have h2 : primeCount 2 = 1 := by norm_num [primeCount]
  have h6 : primeCount 6 = 2 := by
    unfold primeCount
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    decide
  have h30 : primeCount 30 = 3 := by
    unfold primeCount
    rw [show (30 : ℕ) = 2 * (3 * 5) by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors, (show Nat.Prime 5 by decide).primeFactors]
    decide
  rcases (show (1 ≠ c ∧ 1 ≠ d) ∨ (2 ≠ c ∧ 2 ≠ d) ∨ (3 ≠ c ∧ 3 ≠ d) by omega) with h | h | h
  · exact ⟨2, by decide, h2 ▸ h⟩
  · exact ⟨6, by decide, h6 ▸ h⟩
  · exact ⟨30, by decide, h30 ▸ h⟩

private theorem step (n : ℕ) : IsLeast {k | eligible n k} (a (n + 2)) := by
  obtain ⟨b, hb, hc, hd⟩ := fresh_base (primeCount (a (n + 1))) (primeCount (a n))
  let e := (Finset.range (n + 2)).sup a + 1
  have he : e ≠ 0 := by simp [e]
  have hbig : e < b ^ e := Nat.lt_pow_self hb
  have hfactors : primeCount (b ^ e) = primeCount b := by
    simp [primeCount, Nat.primeFactors_pow b he]
  have h : eligible n (b ^ e) := by
    refine ⟨by omega, ?_, hfactors ▸ hc, hfactors ▸ hd⟩
    intro i
    have hle : a i.val ≤ (Finset.range (n + 2)).sup a :=
      Finset.le_sup (Finset.mem_range.mpr i.isLt)
    exact (hle.trans_lt ((Nat.lt_succ_self _).trans hbig)).ne'
  rw [rec_eq]
  exact ⟨Nat.sInf_mem ⟨_, h⟩, fun _ hx => Nat.sInf_le hx⟩

private theorem initial₀ : a 0 = 1 := by rw [a]; decide
private theorem initial₁ : a 1 = 2 := by rw [a]; decide

private theorem distinct {i j : ℕ} (h : i < j) : a j ≠ a i := by
  rcases j with _ | j
  · omega
  rcases j with _ | n
  · have hi : i = 0 := by omega
    simp [hi, initial₀, initial₁]
  · exact (step n).1.2.1 ⟨i, h⟩

theorem injective : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (distinct hlt h.symm)
  · exact heq
  · exact False.elim (distinct hgt h)

private theorem positive (n : ℕ) : 0 < a n := by
  rcases n with _ | (_ | n)
  · simp [initial₀]
  · simp [initial₁]
  · exact (step n).1.1

theorem range_eq : Set.range a = Set.Ici 1 := by
  apply Set.Subset.antisymm
  · rintro k ⟨n, rfl⟩
    exact positive n
  intro k hk
  by_contra hmiss
  have havail (j : ℕ) : k ≠ a j := fun h => hmiss ⟨j, h.symm⟩
  have hfin : (a ⁻¹' Set.Iic k).Finite :=
    (Set.finite_Iic k).preimage injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have cannot (j : ℕ) (hj : N ≤ j)
      (h₁ : primeCount k ≠ primeCount (a (j + 1)))
      (h₀ : primeCount k ≠ primeCount (a j)) : False := by
    have helig : eligible j k := ⟨hk, fun i => havail i.val, h₁, h₀⟩
    have hle : a (j + 2) ≤ k := (step j).2 helig
    have := hN (show j + 2 ∈ a ⁻¹' Set.Iic k from hle)
    omega
  by_cases h₀ : primeCount k = primeCount (a N)
  · apply cannot (N + 1) (by omega) <;> rw [h₀]
    · exact (step N).1.2.2.2.symm
    · by_cases hN0 : N = 0
      · subst N
        rw [initial₀, initial₁]; norm_num [primeCount]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        exact (step j).1.2.2.1.symm
  by_cases h₁ : primeCount k = primeCount (a (N + 1))
  · apply cannot (N + 2) (by omega) <;> rw [h₁]
    · exact (step (N+1)).1.2.2.2.symm
    · exact (step N).1.2.2.1.symm
  exact cannot N le_rfl h₁ h₀

end ShannonPermutation

theorem rootProof : type_of% @OMA.S_oeis_a373350.main :=
  ⟨ShannonPermutation.injective, ShannonPermutation.range_eq⟩

end

theorem OMA.solution : OMA.R_oeis_a373350_R1.H2 := rootProof.2
