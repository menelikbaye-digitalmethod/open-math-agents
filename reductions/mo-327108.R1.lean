import OMAStatements.S_mo_327108

-- Reduction mo-327108.R1 of Newman's conjecture on the partition function modulo `M`
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Newman's conjecture: "infinitely often" from "at least once" for every modulus

Write `p(n)` for the number of partitions of `n`.

* `H1`: for every prime power `M` and every `r < M` there is at least one `n` with
  `p(n) ≡ r (mod M)`. (The statement file reports the prime power case of the conjecture as
  proved; `H1` asks only for one `n`.)
* `H2`: the same for every `M > 1` that is not a prime power. This is the open part, again in
  the weak form with a single `n`.

The reduction proves the rest:
* `M = 1` is trivial, so every residue modulo every `M ≥ 1` is attained at least once;
* from this, every residue is attained infinitely often (`inf_of_surj`): if only finitely many
  `n`, say `c` of them, had `p(n) ≡ r (mod M)`, put `K = c + 1`; the `K` residues
  `r, r + M, …, r + (K - 1) M` modulo `M K` are each attained by some `n_j`, the `n_j` are pairwise
  distinct because the residues are, and each satisfies `p(n_j) ≡ r (mod M)`; that is `c + 1`
  solutions.
-/

namespace OMA.R_mo_327108_R1

open OMA.S_mo_327108

/-- Every residue modulo a prime power is a value of the partition function. -/
def H1 : Prop :=
  ∀ M : ℕ, IsPrimePow M → ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

/-- Every residue modulo a number `M > 1` that is not a prime power is a value of the partition
function. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 < M → ¬ IsPrimePow M →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

/-- If every residue modulo every modulus is attained at least once, then every residue is
attained infinitely often. -/
lemma inf_of_surj
    (surj : ∀ M : ℕ, 0 < M → ∀ r : ℕ, r < M →
      ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r)
    (M : ℕ) (hM : 0 < M) (r : ℕ) (hr : r < M) :
    {n : ℕ | Fintype.card (Nat.Partition n) % M = r}.Infinite := by
  intro hfin
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = hfin.toFinset.card + 1 := ⟨_, rfl⟩
  have hMK : 0 < M * K := Nat.mul_pos hM (by omega)
  have hres : ∀ j : ℕ, j < K → r + j * M < M * K := by
    intro j hj
    have h1 : (j + 1) * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
    nlinarith
  have hex : ∀ j : ℕ, ∃ n : ℕ, j < K →
      Fintype.card (Nat.Partition n) % (M * K) = r + j * M := by
    intro j
    by_cases hj : j < K
    · obtain ⟨n, hn⟩ := surj (M * K) hMK (r + j * M) (hres j hj)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose f hf using hex
  have hmem : ∀ j ∈ Finset.range K, f j ∈ hfin.toFinset := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    have h1 := hf j hj
    have h2 : Fintype.card (Nat.Partition (f j)) % (M * K) % M =
        Fintype.card (Nat.Partition (f j)) % M := Nat.mod_mul_right_mod _ _ _
    rw [← h2, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hinj : Set.InjOn f (Finset.range K : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have h1 := hf i hi
    have h2 := hf j hj
    rw [hij] at h1
    have h3 : r + i * M = r + j * M := h1.symm.trans h2
    have h4 : i * M = j * M := by omega
    exact Nat.eq_of_mul_eq_mul_right hM h4
  have hcard := Finset.card_le_card_of_injOn f hmem hinj
  rw [Finset.card_range] at hcard
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_327108.main := by
  intro h1 h2
  have surj : ∀ M : ℕ, 0 < M → ∀ r : ℕ, r < M →
      ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r := by
    intro M hM r hr
    by_cases hpp : IsPrimePow M
    · exact h1 M hpp r hr
    · rcases Nat.lt_or_ge 1 M with h | h
      · exact h2 M h hpp r hr
      · have hM1 : M = 1 := by omega
        subst hM1
        refine ⟨0, ?_⟩
        rw [Nat.mod_one]
        omega
  intro M hM r hr
  exact inf_of_surj surj M hM r hr

end OMA.R_mo_327108_R1
