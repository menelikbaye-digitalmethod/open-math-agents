import OMAStatements.S_oeis_a072669

-- Reduction oeis-a072669.R1 of A072669: Primes of the form prime(x) + prime(x+1) - 1.
-- Credit: @hafidh561
--
-- The OEIS entry records that A072669 is infinite on Dickson's conjecture.  The concrete
-- Dickson instance behind that remark is the three linear forms n, n + 2, 2 n + 1 (admissible:
-- n odd avoids 2, n = 2 mod 3 avoids 3), which predicts infinitely many primes n with n + 2
-- and 2 n + 1 also prime.  Such an n and n + 2 are consecutive primes, so
-- 2 n + 1 = n + (n + 2) - 1 is a term of A072669.
--
-- `H1` is that Dickson instance; `H2` is the elementary bridge that a prime n with n + 2 prime
-- occupies two consecutive positions of the prime sequence (no prime lies strictly between).
-- `main` maps the infinite set of candidates into the target set.

namespace OMA.R_oeis_a072669_R1

/-- Dickson for the forms `n`, `n + 2`, `2 n + 1`: infinitely many `n` with all three prime. -/
def H1 : Prop :=
  {n : ℕ | n.Prime ∧ (n + 2).Prime ∧ (2 * n + 1).Prime}.Infinite

/-- Twin primes are consecutive primes: `n` and `n + 2` are adjacent entries of `Nat.nth Prime`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Prime → (n + 2).Prime →
    ∃ k : ℕ, Nat.nth Nat.Prime k = n ∧ Nat.nth Nat.Prime (k + 1) = n + 2

/-- A prime `n` with `n + 2` prime has no prime strictly between, hence the two are consecutive
members of `Nat.nth Nat.Prime`. -/
private lemma nth_twin (n : ℕ) (hn : n.Prime) (hn2 : (n + 2).Prime) :
    ∃ k : ℕ, Nat.nth Nat.Prime k = n ∧ Nat.nth Nat.Prime (k + 1) = n + 2 := by
  have hnne : n ≠ 2 := by
    rintro rfl
    norm_num at hn2
  have hodd : Odd n := by
    rcases hn.eq_two_or_odd with h | h
    · exact absurd h hnne
    · exact Nat.odd_iff.mpr h
  have hn1 : ¬ (n + 1).Prime := by
    intro h
    have hle := h.two_le
    have hnle := hn.two_le
    obtain ⟨a, ha⟩ := hodd
    have hev : Even (n + 1) := ⟨a + 1, by omega⟩
    obtain ⟨b, hb⟩ := hev
    rcases h.eq_two_or_odd with h2 | ho
    · omega
    · have ho' : Odd (n + 1) := Nat.odd_iff.mpr ho
      obtain ⟨c, hc⟩ := ho'
      omega
  have hcount : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime n + 1 := by
    have h1 : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hn
    have h2 : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime (n + 1) := by
      have := Nat.count_succ_eq_count_iff.mpr hn1
      rwa [show n + 1 + 1 = n + 2 by omega] at this
    omega
  refine ⟨Nat.count Nat.Prime n, Nat.nth_count hn, ?_⟩
  rw [← hcount]
  exact Nat.nth_count hn2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072669.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hnT, hnB⟩ := h1.exists_gt B
  obtain ⟨hnp, hn2p, h2np⟩ := hnT
  obtain ⟨k, hk1, hk2⟩ := h2 n hnp hn2p
  refine ⟨2 * n + 1, ⟨h2np, k, ?_⟩, by omega⟩
  rw [hk1, hk2]
  omega

end OMA.R_oeis_a072669_R1
