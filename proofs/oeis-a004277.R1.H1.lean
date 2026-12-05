import OMAReductions.R_oeis_a004277_R1

/-!
Finite substep H1 only: every positive even gap at most 100 occurs.
The witness table is retained verbatim from the existing certificate
`proofs/oeis-a004277.R1.H1.lean` in open-math-agents; its original
certificate authors retain credit. Statement: @unserus. Reduction: @PieLord757.
The independent compression removes the Boolean primeTest and its bridge:
endpoints and every interior point are certified directly as propositions.
The local decidability instance uses the square-root primality criterion.
-/

private def gapStart (i : Fin 50) : ℕ :=
  (#[3, 7, 23, 89, 139, 199, 113, 1831, 523, 887,
     1129, 1669, 2477, 2971, 4297, 5591, 1327, 9551, 30593, 19333,
     16141, 15683, 81463, 28229, 31907, 19609, 35617, 82073, 44293, 43331,
     34061, 89689, 162143, 134513, 173359, 31397, 404597, 212701, 188029, 542603,
     265621, 461717, 155921, 544279, 404851, 927869, 1100977, 360653, 604073, 396733] : Array ℕ)[i.val]!

local instance (n : ℕ) : Decidable (Nat.Prime n) :=
  decidable_of_iff' _ Nat.prime_def_le_sqrt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma certificates (i : Fin 50) :
    (gapStart i).Prime ∧ (gapStart i + (2 * i.val + 2)).Prime ∧
      ∀ j : Fin (2 * i.val + 1), ¬ (gapStart i + j.val + 1).Prime := by
  fin_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a004277_R1.H1 := by
  intro k hpos heven hle
  obtain ⟨j, hj⟩ := heven
  let i : Fin 50 := ⟨j - 1, by omega⟩
  have hk : 2 * i.val + 2 = k := by dsimp [i]; omega
  obtain ⟨hp, hq, hbetween⟩ := certificates i
  rw [hk] at hq
  have hleast : IsLeast {t : ℕ | t.Prime ∧ gapStart i + 1 ≤ t} (gapStart i + k) := by
    refine ⟨⟨hq, by omega⟩, ?_⟩
    intro t ⟨htPrime, htLower⟩
    apply le_of_not_gt
    intro hlt
    let r : Fin (2 * i.val + 1) := ⟨t - gapStart i - 1, by omega⟩
    have hr : gapStart i + r.val + 1 = t := by dsimp [r]; omega
    exact hbetween r (hr.symm ▸ htPrime)
  refine ⟨Nat.count Nat.Prime (gapStart i), ?_⟩
  change Nat.nth Nat.Prime (_ + 1) - Nat.nth Nat.Prime _ = k
  rw [Nat.nth_count hp, ← Nat.count_succ_eq_succ_count hp,
    Nat.nth_count_eq_sInf, hleast.csInf_eq, Nat.add_sub_cancel_left]
