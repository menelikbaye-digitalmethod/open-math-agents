import OMAStatements.S_oeis_a327978

namespace OMA.A327978

/-- Check every possible divisor through the square root. -/
private theorem primeOfCheck (p : ℕ) (hp : 2 ≤ p)
    (test : (List.range' 2 p.sqrt).all (fun d => p % d != 0)) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, fun d hd hds hdiv => ?_⟩
  have hm : d ∈ List.range' 2 p.sqrt := List.mem_range'_1.mpr (by omega)
  have hn := List.all_eq_true.mp test d hm
  simp [Nat.mod_eq_zero_of_dvd hdiv] at hn

open OMA.S_oeis_a327978

-- The counterexample was recorded in open-math-agents PR #1536.
-- For n = 9pq the derivative is 3(2pq + 3p + 3q). Thus (2p+3)(2q+3)
-- must equal 2(47#/3)+9. The factors 86108177 and 4760599237 give this n.
set_option maxRecDepth 100000 in
private theorem derivative : arithmeticDerivative 922334641167462111 = primorial 47 := by
  let factors : List ℕ := [3, 3, 43054087, 2380299617]
  have hp : Nat.Prime 43054087 := primeOfCheck _ (by decide) (by decide +kernel)
  have hq : Nat.Prime 2380299617 := primeOfCheck _ (by decide) (by decide +kernel)
  have hfac := Nat.primeFactorsList_unique (show factors.prod = 922334641167462111 by decide)
    (show ∀ p ∈ factors, p.Prime by simp [factors, hp, hq, Nat.prime_three])
  unfold arithmeticDerivative
  rw [← (hfac.map (fun p => 922334641167462111 / p)).sum_eq]
  decide +kernel

end OMA.A327978

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327978.main) := by
  intro h
  have hn := h 922334641167462111 (by rw [OMA.A327978.derivative]; decide)
    ⟨47, OMA.A327978.derivative⟩
  exact (by decide : 922334641167462111 ≠ 9) (hn.2 (by decide))
