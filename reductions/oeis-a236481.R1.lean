import OMAStatements.S_oeis_a236481

-- Reduction oeis-a236481.R1 of A236481: Primes p with p + 2, prime(p) + 2 and prime(prime(p)) + 2 all prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a236481_R1
open OMA.S_oeis_a236481

/-- Excess separation of two prime-index orbits grows by at least a factor of two per step. -/
def H1 : Prop := ∀ a b k : ℕ, 2 ≤ a → a + 2 ≤ b →
    (prime^[k]) a + 2 + 2^k * (b-a-2) ≤ ((fun y => prime (y-1))^[k]) b

/-- Arbitrarily long pairs of orbits have endpoint separation below this exponential threshold. -/
def H2 : Prop := ∀ M : ℕ, 0 < M → ∃ a : ℕ, 2 ≤ a ∧
    ((fun y => prime (y-1))^[2*M]) (a+2) < (prime^[2*M]) a + 2 + 2^M

lemma runs (h1 : H1) (h2 : H2) :
    ∀ M : ℕ, 0 < M → ∃ a : ℕ, 2 ≤ a ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ M → ((prime^[j]) a + 2).Prime := by
  intro M hM
  obtain ⟨a, ha, ht⟩ := h2 M hM
  refine ⟨a, ha, ?_⟩
  intro j hj hjM
  let G : ℕ → ℕ := fun y => prime (y-1)
  let x := (prime^[j]) a
  let y := (G^[j]) (a+2)
  have hx : 2 ≤ x := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    change 2 ≤ (prime^[i.succ]) a
    rw [Function.iterate_succ_apply']
    exact (Nat.prime_nth_prime _).two_le
  have hprime : y.Prime := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    change ((G^[i.succ]) (a+2)).Prime
    rw [Function.iterate_succ_apply']
    exact Nat.prime_nth_prime _
  have hxy : x+2 ≤ y := by
    simpa [x, y, G] using h1 a (a+2) j ha le_rfl
  suffices x+2 = y by change (x+2).Prime; rwa [this]
  by_contra hne
  have hd : 1 ≤ y-x-2 := by omega
  let r := 2*M-j
  have hr : r+j = 2*M := by dsimp [r]; omega
  have hsep := h1 x y r hx hxy
  change (prime^[r]) ((prime^[j]) a) + 2 + 2^r*(y-x-2) ≤ (G^[r]) ((G^[j]) (a+2)) at hsep
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, hr] at hsep
  have hpow : 2^M ≤ 2^r := Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
  have hmul : 2^r ≤ 2^r * (y-x-2) := by simpa using Nat.mul_le_mul_left (2^r) hd
  change (G^[2*M]) (a+2) < (prime^[2*M]) a + 2 + 2^M at ht
  omega

lemma index_lt_prime (n : ℕ) : n < prime n := by
  unfold prime
  have := Nat.add_two_le_nth_prime (n-1)
  omega

lemma infinite_chains_of_long_runs (hruns : ∀ M : ℕ, 0 < M → ∃ a : ℕ, 2 ≤ a ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ M → ((prime^[j]) a + 2).Prime) :
    type_of% @OMA.S_oeis_a236481.main := by
  intro m hm
  let first : (Fin m → ℕ) → ℕ := fun p => p ⟨0,hm⟩
  apply Set.Infinite.of_image first
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨a, _, hrun⟩ := hruns (B+m) (by omega)
  let seq : ℕ → ℕ := fun j => prime^[j] a
  have hstep (j : ℕ) : seq (j+1) = prime (seq j) :=
    Function.iterate_succ_apply' _ _ _
  have hinc : StrictMono seq := strictMono_nat_of_lt_succ
    (fun j => (index_lt_prime (seq j)).trans_eq (hstep j).symm)
  let chain : Fin m → ℕ := fun k => seq (B+k.val+1)
  refine ⟨first chain, ⟨chain, ?_, rfl⟩, ?_⟩
  · refine ⟨fun i j hij => hinc (show B+i.val+1 < B+j.val+1 by omega), ?_, ?_⟩
    · intro k
      refine ⟨?_, hrun _ (by omega) (by have := k.isLt; omega)⟩
      change (seq (B+k.val+1)).Prime
      rw [hstep]
      exact Nat.prime_nth_prime _
    · intro k hk
      change seq (B+(k.val+1)+1) = prime (seq (B+k.val+1))
      simpa only [Nat.add_assoc] using hstep (B+k.val+1)
  · change B < seq (B+0+1)
    simpa using (Nat.lt_succ_self B).trans_le (hinc.id_le (B+1))


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236481.main :=
  fun h1 h2 => infinite_chains_of_long_runs (runs h1 h2)

end OMA.R_oeis_a236481_R1
