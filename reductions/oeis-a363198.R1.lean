import OMAStatements.S_oeis_a363198
import Mathlib

-- Reduction oeis-a363198.R1 of A363198: a(n) shares a factor with a(n-1) + a(n-2) + a(n-3).
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- MapsTo and InjOn follow from the rule. Surjectivity: if every value below u appears and u does
-- not, then at any step n past all their indices with p ∣ s(n) := a(n-1) + a(n-2) + a(n-3) for a
-- prime p ∣ u, u is admissible and everything smaller is used, so a(n) = u: contradiction.
-- So it suffices that every prime divides infinitely many three-term sums s(n):
-- H1 is the case p = 2 (s(n) even infinitely often), H2 the odd primes.

namespace OMA.R_oeis_a363198_R1

open OMA.S_oeis_a363198

/-- The three-term sums are even infinitely often. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsA363198 f → ∀ N : ℕ, ∃ n, N ≤ n ∧ 2 ∣ f (n - 1) + f (n - 2) + f (n - 3)

/-- Every odd prime divides infinitely many of the three-term sums. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsA363198 f → ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ N : ℕ,
    ∃ n, N ≤ n ∧ p ∣ f (n - 1) + f (n - 2) + f (n - 3)

lemma pos (f : ℕ → ℕ) (hf : IsA363198 f) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ f n := by
  by_cases h : n ≤ 3
  · rw [hf.1 n hn h]
    exact hn
  · exact (hf.2 n (by omega)).1.1

lemma inj (f : ℕ → ℕ) (hf : IsA363198 f) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : f i ≠ f j := by
  by_cases h : j ≤ 3
  · rw [hf.1 i hi (by omega), hf.1 j (by omega) h]
    omega
  · exact (hf.2 j (by omega)).1.2.1 i hi hij

lemma covers (f : ℕ → ℕ) (hf : IsA363198 f)
    (hp : ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n, N ≤ n ∧ p ∣ f (n - 1) + f (n - 2) + f (n - 3)) :
    ∀ u : ℕ, ∃ M : ℕ, ∀ v, 1 ≤ v → v ≤ u → ∃ j, 1 ≤ j ∧ j < M ∧ f j = v := by
  intro u
  induction u with
  | zero => exact ⟨0, fun v h1 h2 => by omega⟩
  | succ u ih =>
    obtain ⟨M, hM⟩ := ih
    -- find an index for u + 1
    have hex : ∃ j, 1 ≤ j ∧ f j = u + 1 := by
      by_cases hu : u = 0
      · subst hu
        exact ⟨1, le_rfl, hf.1 1 le_rfl (by norm_num)⟩
      by_contra hne
      push Not at hne
      have hpr : (u + 1).minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨n, hn, hdvd⟩ := hp _ hpr (M + 4)
      have hmem : u + 1 ∈ {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n → f j ≠ m) ∧
          1 < Nat.gcd m (f (n - 1) + f (n - 2) + f (n - 3))} := by
        refine ⟨by omega, fun j hj _ => hne j hj, ?_⟩
        have h1 : (u + 1).minFac ∣ Nat.gcd (u + 1) (f (n - 1) + f (n - 2) + f (n - 3)) :=
          Nat.dvd_gcd (Nat.minFac_dvd _) hdvd
        have h2 : 0 < Nat.gcd (u + 1) (f (n - 1) + f (n - 2) + f (n - 3)) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        have := Nat.le_of_dvd h2 h1
        have := hpr.two_le
        omega
      have hle : f n ≤ u + 1 := (hf.2 n (by omega)).2 hmem
      have hfn := (hf.2 n (by omega)).1
      have hge : u + 1 ≤ f n := by
        by_contra hlt
        push Not at hlt
        obtain ⟨j, hj1, hjM, hjv⟩ := hM (f n) hfn.1 (by omega)
        exact hfn.2.1 j hj1 (by omega) hjv
      exact hne n (by omega) (by omega)
    obtain ⟨j0, hj0, hfj0⟩ := hex
    refine ⟨max M (j0 + 1), fun v hv1 hv2 => ?_⟩
    rcases Nat.lt_or_ge v (u + 1) with h | h
    · obtain ⟨j, hj1, hjM, hjv⟩ := hM v hv1 (by omega)
      exact ⟨j, hj1, by omega, hjv⟩
    · exact ⟨j0, hj0, by omega, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363198.main := by
  intro h1 h2 f hf
  have hp : ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n, N ≤ n ∧ p ∣ f (n - 1) + f (n - 2) + f (n - 3) := by
    intro p hp N
    by_cases h : p = 2
    · subst h
      exact h1 f hf N
    · exact h2 f hf p hp h N
  refine ⟨fun n hn => pos f hf n hn, fun i hi j hj hij => ?_, fun u hu => ?_⟩
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact inj f hf i j hi h hij
    · exact inj f hf j i hj h hij.symm
  · obtain ⟨M, hM⟩ := covers f hf hp u
    obtain ⟨j, hj1, -, hjv⟩ := hM u hu le_rfl
    exact ⟨j, hj1, hjv⟩

end OMA.R_oeis_a363198_R1
