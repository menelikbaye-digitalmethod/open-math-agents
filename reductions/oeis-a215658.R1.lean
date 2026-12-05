import OMAStatements.S_oeis_a215658

/-!
A215658 reduces to a new pronic primorial and the quadratic-residue
exclusion proved by A. Gica, Quadratic residues of certain types (2006).
The known primes of the two sequences agree through 17.
-/

namespace OMA.R_oeis_a215658_R1

open OMA.S_oeis_a215658

/-- A primorial after 17 is the product of two consecutive naturals. -/
def H1 : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 17 < p ∧ primorial p = k * (k + 1)

/-- The quadratic-residue exclusion for primes beyond the known prefix. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q < p ∧ IsSquare (q : ZMod p)

private theorem leastK_of_pronic {p k : ℕ} (hk : primorial p = k * (k + 1)) :
    leastK p = k + 1 := by
  let S : Set ℕ := {d | 0 < d ∧ IsSquare (primorial p + d)}
  have hmem : k + 1 ∈ S := by
    refine ⟨Nat.succ_pos _, k + 1, ?_⟩
    rw [hk]
    ring
  change sInf S = k + 1
  apply le_antisymm (Nat.sInf_le hmem)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨k + 1, hmem⟩
  obtain ⟨hdpos, y, hy⟩ := hs
  by_contra! hdlt
  have hyle : y ≤ k := by
    by_contra! hygt
    have hyy := Nat.mul_le_mul (show k + 1 ≤ y by omega) (show k + 1 ≤ y by omega)
    rw [hk] at hy
    nlinarith
  have hyk := Nat.mul_le_mul hyle hyle
  rw [hk] at hy
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215658.main := by
  rintro ⟨p, k, hp, hp17, hk⟩ h2 he
  have hp1 : p ∈ A215658 := by
    refine ⟨hp, ?_⟩
    rw [leastK_of_pronic hk, hk]
    ring
  rw [he] at hp1
  obtain ⟨q, hq, hq3, hqp, hsq⟩ := h2 p hp hp17
  exact hp1.2 q hq hq3 hqp hsq

end OMA.R_oeis_a215658_R1
