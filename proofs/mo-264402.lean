import OMAStatements.S_mo_264402

-- Problem: Solutions of a general diophantine equation, MathOverflow 264402
-- Credit: @hkvst
-- The four - entry starting example is from https://mathoverflow.net/a/264406.
-- If two equal entries have normalized weight t, replace them by u, u, 2t - 2u
-- with u = t/(3 - t). Both the mass and the sum of the fractions are preserved.

namespace OMA.Mo264402

private def term (s x : ℕ) : ℚ := (x : ℚ) / ((s : ℚ) - x)

private theorem scaled (d s x : ℕ) (hd : 0 < d) :
    term (d * s) (d * x) = term s x := by
  have hd' : (d : ℚ) ≠ 0 := by positivity
  unfold term
  push_cast
  rw [← mul_sub, mul_div_mul_left _ _ hd']

private theorem splitFractions (s x : ℚ) (hx : 0 < x) (hxs : x < s) :
    2 * (x * s / ((3 * s - x) * s - x * s)) +
      (2 * x * (2 * s - x)) / ((3 * s - x) * s - 2 * x * (2 * s - x)) = 2 * (x / (s - x)) := by
  have hs := lt_trans hx hxs
  let t := 3 * s - 2 * x
  have ht : 0 < t := by dsimp [t]; linarith
  rw [show (3 * s - x) * s - x * s = s * t by dsimp [t]; ring,
    show (3 * s - x) * s - 2 * x * (2 * s - x) = (s - x) * t by dsimp [t]; ring]
  field_simp [ne_of_gt hs, ne_of_gt ht, ne_of_gt (sub_pos.mpr hxs)]
  dsimp [t]
  ring

private def prepend {k : ℕ} (a : ℕ) (v : Fin k → ℕ) : Fin (k + 1) → ℕ := Fin.cons a v

private theorem sumCons {k : ℕ} {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (a : ℕ) (v : Fin k → ℕ) :
    (∑ i, f (prepend a v i)) = f a + ∑ i, f (v i) := by
  rw [Fin.sum_univ_succ]
  rfl

private theorem positiveCons {k a : ℕ} {v : Fin k → ℕ} (ha : 0 < a)
    (hv : ∀ i, 0 < v i) : ∀ i, 0 < prepend a v i := by
  exact Fin.cases (motive := fun i => 0 < prepend a v i) ha (fun j => hv j)

private theorem configuration (k : ℕ) :
    ∃ (x s : ℕ) (v : Fin (k + 2) → ℕ), 0 < x ∧ x < s ∧ (∀ i, 0 < v i) ∧
      2 * x + ∑ i, v i = s ∧ 2 * term s x + ∑ i, term s (v i) = 2 := by
  induction k with
  | zero =>
    refine ⟨5, 70, ![18,42], by decide, by decide, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · decide
    · change 2 * term 70 5 + (∑ i : Fin 2, term 70 (![18,42] i)) = 2
      norm_num [Fin.sum_univ_two, term]
  | succ k ih =>
    obtain ⟨x, s, v, hx, hxs, hv, hmass, hfrac⟩ := ih
    let d := 3 * s - x
    let y := x * s
    let z := 2 * x * (2 * s - x)
    have hs : 0 < s := lt_trans hx hxs
    have h₂ : x ≤ 2 * s := by omega
    have h₃ : x ≤ 3 * s := by omega
    have hxd : x < d := by dsimp [d]; omega
    have hd : 0 < d := lt_trans hx hxd
    have hy : 0 < y := Nat.mul_pos hx hs
    have hz : 0 < z := by
      have : 0 < 2 * s - x := by omega
      dsimp [z]
      positivity
    have massSplit : 2 * y + z = d * (2 * x) := by
      apply Nat.cast_injective (R := ℚ)
      dsimp [d,y,z]
      push_cast [Nat.cast_sub h₂, Nat.cast_sub h₃]
      ring
    have fracSplit : 2 * term (d * s) y + term (d * s) z = 2 * term s x := by
      unfold term
      dsimp [d,y,z]
      push_cast [Nat.cast_sub h₂, Nat.cast_sub h₃]
      exact splitFractions s x (by exact_mod_cast hx) (by exact_mod_cast hxs)
    refine ⟨y, d * s, prepend z (fun i => d * v i), hy,
      Nat.mul_lt_mul_of_pos_right hxd hs, positiveCons hz (fun i => Nat.mul_pos hd (hv i)), ?_, ?_⟩
    · rw [sumCons (fun a => a), ← add_assoc, massSplit, ← Finset.mul_sum, ← Nat.mul_add, hmass]
    · rw [sumCons (term (d * s)), ← add_assoc, fracSplit]
      simpa only [scaled d s _ hd] using hfrac

theorem solve (k : ℕ) : ∃ a : Fin (k + 4) → ℕ, (∀ i, 0 < a i) ∧
    ∃ n : ℕ, S_mo_264402.lhs a = n := by
  obtain ⟨x,s,v,hx,_,hv,hmass,hfrac⟩ := configuration k
  let a : Fin (k + 4) → ℕ := prepend x (prepend x v)
  have total : ∑ i, a i = s := by
    change (∑ i, (fun j : ℕ => j) (prepend x (prepend x v) i)) = s
    rw [sumCons (fun j : ℕ => j) x (prepend x v), sumCons (fun j : ℕ => j) x v]
    simpa only [two_mul, add_assoc] using hmass
  refine ⟨a, positiveCons hx (positiveCons hx hv), 2, ?_⟩
  unfold S_mo_264402.lhs
  rw [← Nat.cast_sum, total]
  change (∑ i, term s (prepend x (prepend x v) i)) = 2
  rw [sumCons, sumCons]
  simpa only [two_mul, add_assoc] using hfrac

end OMA.Mo264402

theorem OMA.solution : type_of% @OMA.S_mo_264402.main := by
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 4 k]
  exact OMA.Mo264402.solve k
