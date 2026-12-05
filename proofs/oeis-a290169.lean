import OMAStatements.S_oeis_a290169

open OMA.S_oeis_a290169

/- Lagneau's counterexample uses the superperfect number 4096. The two sums agree
only when all thirteen divisors are used, and 800 already qualifies at that index. -/
set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290169.main) := by
  intro h
  have hσ : ArithmeticFunction.sigma 1 4096 = 8191 := by
    simp only [ArithmeticFunction.sigma_one_apply, Nat.divisors_ofNat]
    rfl
  obtain ⟨n, hn, ⟨hgood, hleast⟩, heq⟩ := h 4096 (by decide) (by
    rw [hσ, ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors (by norm_num : Nat.Prime 8191)])
  have bound := hgood.1
  have card : (Nat.divisors 4096).card = 13 := by
    simp only [Nat.divisors_ofNat]
    rfl
  have onlyLast : ∀ j : Fin 14, 2 ≤ j.val → sumFirst j 4096 = sumLast j 4096 → j.val = 13 := by
    unfold sumFirst sumLast divList
    simp (disch := decide) only [Nat.divisors_ofNat, Finset.sort_insert, Finset.sort_singleton]
    decide
  have eqThirteen : n = 13 := onlyLast ⟨n, by omega⟩ hn heq
  subst n
  have smaller : Good 13 800 := by
    unfold Good sumFirst sumLast divList
    simp (disch := decide) only [Nat.divisors_ofNat, Finset.sort_insert, Finset.sort_singleton]
    exact ⟨by decide, (by norm_num : Nat.Prime 293), (by norm_num : Nat.Prime 1933)⟩
  exact (by decide : ¬ 4096 ≤ 800) (hleast smaller)
