import OMAStatements.S_oeis_a181715

-- Reduction oeis-a181715.R1 of A181715: Length of the complete Cunningham chain of the second kind starting with prime(n).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a181715_R1

/-- The open core: Cunningham chains of the second kind of every length exist. For every `L` there is
a start `p` with `2 ^ i * (p - 1) + 1` prime for every `i < L` (these are the terms `p, 2p - 1, 4p - 3, ...`).
It follows from Dickson's conjecture; explicit chains are known only for small `L`. Unlike the target, it
asks for neither infinitely many starts nor an exact length. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ p : ℕ, ∀ i < L, (2 ^ i * (p - 1) + 1).Prime

/-- Fermat bound: a chain of the second kind starting at an odd prime `p` breaks at the latest at the
term of index `p - 1`, because `2 ^ (p - 1) * (p - 1) + 1 ≡ 1 * (-1) + 1 = 0 (mod p)` and it exceeds `p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ (2 ^ (p - 1) * (p - 1) + 1).Prime

/-- Closed form of the iterates of `x ↦ 2 * x - 1` from a positive start. -/
lemma cunn2_iterate (x : ℕ) (hx : 1 ≤ x) (i : ℕ) :
    OMA.S_oeis_a181715.cunn2^[i] x = 2 ^ i * (x - 1) + 1 := by
  induction i with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]; omega
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    simp only [OMA.S_oeis_a181715.cunn2]
    have h : 2 ^ i * 2 * (x - 1) = 2 * (2 ^ i * (x - 1)) := by ring
    rw [h]
    omega

/-- A long chain from `p` completes (by `H2`) to a chain of some exact length `M ≥ L`; its last `r` primes
start a chain of exact length `r` whose first term is at least `2 ^ (M - r)`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a181715.main := by
  intro h1 h2 r hr
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨p, hp⟩ := h1 (r + N + 4)
  have hpp : p.Prime := by
    have h0 := hp 0 (by omega)
    rw [pow_zero, one_mul] at h0
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      exact absurd h0 (by norm_num)
    · rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt h)] at h0
  have hp3 : 3 ≤ p := by
    have h2le := hpp.two_le
    rcases Nat.lt_or_ge p 3 with h | h
    · have hp2 : p = 2 := by omega
      subst hp2
      have h9 := hp 3 (by omega)
      norm_num at h9
    · exact h
  have hex : ∃ i, ¬ (2 ^ i * (p - 1) + 1).Prime := ⟨p - 1, h2 p hpp hp3⟩
  classical
  obtain ⟨M, hMspec, hMmin⟩ : ∃ M, ¬ (2 ^ M * (p - 1) + 1).Prime ∧
      ∀ i < M, (2 ^ i * (p - 1) + 1).Prime :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hLM : r + N + 4 ≤ M := by
    by_contra hcon
    exact hMspec (hp M (by omega))
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (M - r) * (p - 1) + 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have key : ∀ i, OMA.S_oeis_a181715.cunn2^[i] q = 2 ^ (i + (M - r)) * (p - 1) + 1 := by
    intro i
    rw [cunn2_iterate q hq1 i, hq, Nat.add_sub_cancel, pow_add, mul_assoc]
  have hpref : ∀ i < r, (OMA.S_oeis_a181715.cunn2^[i] q).Prime := by
    intro i hi
    rw [key]
    exact hMmin _ (by omega)
  have hbreak : ¬ (OMA.S_oeis_a181715.cunn2^[r] q).Prime := by
    rw [key]
    have hrM : r + (M - r) = M := by omega
    rw [hrM]
    exact hMspec
  have hqN : q ≤ N := hN (show q ∈ {p : ℕ | (∀ i < r, (OMA.S_oeis_a181715.cunn2^[i] p).Prime) ∧
      ¬ (OMA.S_oeis_a181715.cunn2^[r] p).Prime} from ⟨hpref, hbreak⟩)
  have h2N : N < 2 ^ N := Nat.lt_two_pow_self
  have hmono : 2 ^ N ≤ 2 ^ (M - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : 2 ^ (M - r) ≤ 2 ^ (M - r) * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end OMA.R_oeis_a181715_R1
