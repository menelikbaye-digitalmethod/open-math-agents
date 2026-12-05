import OMAReductions.R_oeis_a000009_R10

/-!
Extend the parent reduction's verified divisibility range using its
packed generating functions. Each of the three offsets is checked.
-/

namespace OMA.R_oeis_a000009_R10_H2_R1

open OMA.S_oeis_a000009 OMA.R_oeis_a000009_R10

/-- The middle offset beyond the finite certificate. -/
def H1 : Prop := ∀ n : ℕ, 1200 < n → ∀ k : Fin 3, k = 1 →
    let q := strictPartitionCount n
    let y := partitionCount n - 1 + k.val
    let d := (q % 9338866572734899200).gcd 9338866572734899200
    d ∣ y % 9338866572734899200 → ¬ q / d ∣ y / d

/-- The two neighboring offsets beyond the finite certificate. -/
def H2 : Prop := ∀ n : ℕ, 1200 < n → ∀ k : Fin 3, k ≠ 1 →
    let q := strictPartitionCount n
    let y := partitionCount n - 1 + k.val
    let d := (q % 9338866572734899200).gcd 9338866572734899200
    d ∣ y % 9338866572734899200 → ¬ q / d ∣ y / d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem extended_nondiv (n : ℕ) (h7 : 7 < n) (hn : n ≤ 1200) :
    ¬ strictPartitionCount n ∣ partitionCount n ∧
    ¬ strictPartitionCount n ∣ partitionCount n - 1 ∧
    ¬ strictPartitionCount n ∣ partitionCount n + 1 :=
  nondiv_of_check 1201 1200 (by decide) (by decide +kernel) n h7 hn

theorem main : H1 → H2 → OMA.R_oeis_a000009_R10.H2 := by
  intro hmid hneighbor n hn
  by_cases hsmall : n ≤ 1200
  · exact (triple_iff _ _ _ (partitionCount_pos n) (by decide : 0 < 9338866572734899200)).mp
      (extended_nondiv n (by omega) hsmall)
  · intro k
    by_cases hk : k = 1
    · exact hmid n (by omega) k hk
    · exact hneighbor n (by omega) k hk

end OMA.R_oeis_a000009_R10_H2_R1
