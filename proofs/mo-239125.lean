import OMAStatements.S_mo_239125

open OMA.S_mo_239125

namespace QueueWasteProof

private noncomputable def lifted {L : ℕ} (f : ℕ → ℝ) (q : State L) : ℝ :=
  average (fun i => f (q i))

private noncomputable def marginal (a : ℝ) (u : ℕ → ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (1 - a) * f x + a * f (u x)

private def emptyIndicator (x : ℕ) : ℝ := if x = 0 then 1 else 0

private theorem update_lifted {L : ℕ} (hL : (L : ℝ) ≠ 0)
    (p : ℝ) (u : ℕ → ℕ) (f : ℕ → ℝ) (q : State L) :
    updateExpectation p u (lifted f) q = lifted (marginal (p / (L : ℝ)) u f) q := by
  have hsum (i : Fin L) : (∑ j : Fin L, f (Function.update q j (u (q j)) i)) =
      (L : ℝ) * f (q i) + (f (u (q i)) - f (q i)) := by
    calc
      _ = ∑ j : Fin L, (f (q i) + if j = i then f (u (q i)) - f (q i) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i
        · subst j
          simp
        · have hij : i ≠ j := fun h => hji h.symm
          simp [hij, hji]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']
  have hdouble : (∑ j : Fin L, (∑ i : Fin L, f (Function.update q j (u (q j)) i))) =
      (L : ℝ) * (∑ i : Fin L, f (q i)) +
        ((∑ i : Fin L, f (u (q i))) - (∑ i : Fin L, f (q i))) := by
    rw [Finset.sum_comm]
    simp only [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [lifted, updateExpectation, average, marginal, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, hdouble]
  field_simp
  ring

private theorem lifted_add {L : ℕ} (f g : ℕ → ℝ) (q : State L) :
    lifted (fun x => f x + g x) q = lifted f q + lifted g q := by
  simp [lifted, average, Finset.sum_add_distrib, add_div]

private theorem recurrence (a b : ℝ) (n x : ℕ) :
    marginal a (· + 1)
      (fun y => emptyIndicator y + marginal b (· - 1) (singleCount a b n) y) x =
        singleCount a b (n + 1) x := by
  simp only [marginal, emptyIndicator, Nat.add_one_ne_zero, if_false, zero_add,
    Nat.add_sub_cancel, singleCount]
  split <;> ring

private theorem joint_eq {L : ℕ} (hL : (L : ℝ) ≠ 0) (arrival service : ℝ)
    (n : ℕ) (q : State L) :
    jointCount arrival service n q =
      lifted (singleCount (arrival / (L : ℝ)) (service / (L : ℝ)) n) q := by
  let a := arrival / (L : ℝ)
  let b := service / (L : ℝ)
  change jointCount arrival service n q = lifted (singleCount a b n) q
  induction n generalizing q with
  | zero => simp [jointCount, lifted, singleCount, average]
  | succ n ih =>
    have ih' : jointCount (L := L) arrival service n = lifted (singleCount a b n) := funext ih
    simp only [jointCount, ih']
    simp only [update_lifted hL]
    change updateExpectation arrival (· + 1) (fun v =>
      lifted emptyIndicator v + lifted (marginal b (· - 1) (singleCount a b n)) v) q = _
    simp only [← lifted_add, update_lifted hL]
    exact congrArg (fun f => lifted f q) (funext (recurrence a b n))

private theorem update_mul {L : ℕ} (p c : ℝ) (u : ℕ → ℕ) (f : State L → ℝ)
    (q : State L) :
    updateExpectation p u (fun v => c * f v) q = c * updateExpectation p u f q := by
  simp only [updateExpectation, average, ← Finset.mul_sum, mul_div_assoc]
  ring

private theorem attempted_eq {L : ℕ} (arrival service : ℝ) (n : ℕ) (q : State L) :
    attemptedCount arrival service n q = service * jointCount arrival service n q := by
  induction n generalizing q with
  | zero => simp [attemptedCount, jointCount]
  | succ n ih =>
    have ih' : attemptedCount (L := L) arrival service n =
        fun v => service * jointCount arrival service n v := funext ih
    simp only [attemptedCount, jointCount, ih', update_mul, ← mul_add]

theorem solution : type_of% @OMA.S_mo_239125.main := by
  intro L n arrival service hL hn ha0 ha1 hb0 hb1
  have hnL : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hv := joint_eq hnL arrival service n (fun _ => 0)
  simp [lifted, average, hnL] at hv
  constructor
  · rw [hv]
  · rw [attempted_eq, hv, mul_div_assoc]

end QueueWasteProof

theorem OMA.solution : type_of% @OMA.S_mo_239125.main := QueueWasteProof.solution

