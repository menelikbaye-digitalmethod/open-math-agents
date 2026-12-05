import Mathlib

namespace OMA.S_arxiv_1901_03785

open Filter

/-- The offsets in H omit at least one residue class modulo every prime
after negating the offsets. Thus divisibility does not prohibit repetitions. -/
private def admissible (H : Finset ℕ) : Prop :=
  ∀ ell : ℕ, ell.Prime → ∃ a : Fin ell, ∀ h ∈ H, ¬ ell ∣ a.val + h

/-- Starting primes of consecutive prime tuples with offsets H in the
residue class r modulo q. The offset set contains zero. -/
private def starts (H : Finset ℕ) (q r p : ℕ) : Prop :=
  p % q = r ∧
    (∀ h ∈ H, (p + h).Prime) ∧
    (∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H)

private def consecutive (S : ℕ → Prop) (a b : ℕ) : Prop :=
  a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c

/-- Count upper endpoints of successive gaps that strictly exceed
every earlier gap. -/
private noncomputable def recordCount (S : ℕ → Prop) (x : ℝ) : ℕ :=
  {b : ℕ | (b : ℝ) ≤ x ∧ ∃ a : ℕ, consecutive S a b ∧
    ∀ u v : ℕ, v < b → consecutive S u v → v - u < b - a}.ncard

/-- The record-count conjecture in Section 4 of https://arxiv.org/abs/1901.03785.
For admissible patterns of size k, the number of strict record gaps below
x in an allowed residue class is O_k(log x). -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, (k : ℝ) + 1 < C ∧
      ∀ H : Finset ℕ, H.card = k → 0 ∈ H → admissible H →
        ∀ q r : ℕ, 1 ≤ r → r < q → r.Coprime q →
          (∀ h ∈ H, (r + h).Coprime q) →
          ∀ᶠ x : ℝ in atTop, (recordCount (starts H q r) x : ℝ) < C * Real.log x := by
  sorry

end OMA.S_arxiv_1901_03785
