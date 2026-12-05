import OMAReductions.R_oeis_a210642_R1_H2_R1

-- An entry for every odd composite in the interval, indexed by n.
private def moduli : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0,
  0, 31, 0, 0, 0, 31, 0, 31, 0, 0, 0, 0, 0, 41, 0, 59, 0, 0, 0, 43,
  0, 0, 0, 0, 0, 53, 0, 0, 0, 67, 0, 61, 0, 0, 0, 59, 0, 67, 0, 0,
  0, 0, 0, 79, 0, 79, 0, 0, 0, 79, 0, 0, 0, 0, 0, 83, 0, 83, 0, 0,
  0, 89, 0, 0, 0, 97, 0, 101, 0, 0, 0, 97, 0, 97, 0, 139, 0, 0, 0, 113,
  0, 0, 0, 0, 0, 109, 0, 0, 0, 0, 0, 131, 0, 0, 0, 127, 0, 137, 0, 131,
  0, 157, 0, 157, 0, 131, 0, 0, 0, 137, 0, 0, 0, 137, 0, 139, 0, 0, 0, 0,
  0, 167, 0, 149, 0, 167, 0, 157, 0, 0, 0, 0, 0, 157, 0, 179, 0, 0, 0, 163,
  0, 173, 0, 0, 0, 181, 0, 0, 0, 193, 0, 181, 0, 0, 0, 179, 0, 199, 0, 0,
  0, 0, 0, 197, 0, 191, 0, 199, 0, 193, 0, 0, 0, 0, 0, 211, 0, 0, 0, 0,
  0, 229, 0, 211, 0, 211, 0, 211, 0, 229, 0, 0, 0, 227, 0, 229, 0, 223, 0, 227,
  0, 227, 0, 0, 0, 233, 0, 0, 0, 0, 0, 239, 0, 0, 0, 257, 0, 241, 0, 0,
  0, 0, 0, 257, 0, 269, 0, 251, 0, 271, 0, 0, 0, 257, 0, 281, 0, 0, 0, 271,
  0, 271, 0, 0, 0, 269, 0, 271, 0, 0, 0, 0, 0, 277, 0, 307, 0, 0, 0, 293,
  0, 0, 0, 0, 0, 313, 0, 311, 0, 293, 0, 313, 0, 0, 0, 307, 0, 353, 0, 311,
  0, 307]

private def testModulus (n : ℕ) : Bool :=
  let m := moduli[n]?.getD 0
  decide (7 ≤ n → n ≤ 301 → n % 2 = 1 → ¬ n.Prime →
    1 < m ∧ m < 2 * n ∧ ∀ k : Fin n, 0 < k.val →
      k.val.factorial % m ≠ n.factorial % m)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem checked (j : Fin 11) :
    ∀ i : Fin 28, testModulus (28 * j.val + i.val) = true := by
  fin_cases j <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a210642_R1_H2_R1.H1 := by
  intro n hlo hhi ho hp
  let j : Fin 11 := ⟨n / 28, by omega⟩
  let i : Fin 28 := ⟨n % 28, Nat.mod_lt _ (by decide)⟩
  have h := checked j i
  have he : 28 * j.val + i.val = n := by dsimp [j, i]; omega
  rw [he] at h
  have htest := of_decide_eq_true h hlo hhi (Nat.odd_iff.mp ho) hp
  exact ⟨_, htest.1, htest.2.1, fun k hk hkn => htest.2.2 ⟨k, hkn⟩ hk⟩
