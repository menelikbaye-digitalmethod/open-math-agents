import OMAReductions.R_oeis_a233793_R1

private def candidates : List (ℕ × ℕ) :=
  [(1, 1), (32, 63), (128, 255), (4, 7), (18, 39), (9, 13), (441, 741),
     (81, 121), (49, 57), (121, 133), (289, 307), (784, 1767), (64, 127), (8, 15),
     (1089, 1729), (1352, 2745), (361, 381), (16, 31), (729, 1093), (338, 549), (2, 3),
     (72, 195), (1024, 2047)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem divisorSums : candidates.Forall (fun x =>
    0 < x.1 ∧ ArithmeticFunction.sigma 1 x.1 = x.2) := by
  decide +kernel

private def accepts (n : ℕ) (x : ℕ × ℕ) : Bool :=
  let p := 2 * n - x.2
  decide (x.2 + 3 ≤ 2 * n ∧ p.minFac = p)

private def covered (n : ℕ) : Bool := candidates.any (accepts n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blockCovered (b : Fin 60) :
    ∀ i : Fin 50, covered (50 * b.val + i.val + 2) = true := by
  fin_cases b <;> decide +kernel

private theorem coveredOfBounds (n : ℕ) (hl : 1 < n) (hu : n ≤ 3000) :
    covered n = true := by
  let b : Fin 60 := ⟨(n - 2) / 50, by omega⟩
  let i : Fin 50 := ⟨(n - 2) % 50, by omega⟩
  have hindex : 50 * b.val + i.val + 2 = n := by dsimp [b, i]; omega
  rw [← hindex]
  exact blockCovered b i

theorem OMA.solution : OMA.R_oeis_a233793_R1.H1 := by
  intro n hl hu
  obtain ⟨⟨k, s⟩, hk, h⟩ := List.any_eq_true.mp (coveredOfBounds n hl hu)
  have hnum : s + 3 ≤ 2 * n ∧ (2 * n - s).minFac = 2 * n - s :=
    of_decide_eq_true h
  have hbound := hnum.1
  obtain ⟨hkpos, hs⟩ := List.forall_iff_forall_mem.mp divisorSums (k, s) hk
  change ArithmeticFunction.sigma 1 k = s at hs
  refine ⟨2 * n - s, k, Nat.prime_def_minFac.mpr ⟨by omega, hnum.2⟩,
    by omega, hkpos, ?_⟩
  rw [hs]
  omega
