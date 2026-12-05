import OMAStatements.S_oeis_a383246
import Mathlib

/-! Repunits are always eligible, so the greedy sequence is defined, injective, hits every repunit, and a late repunit forces every admissible value to occur. -/

open OMA.S_oeis_a383246

def r (k : ℕ) := Nat.ofDigits 10 (List.replicate (k + 1) 1)

lemma rd (k : ℕ) : Nat.digits 10 (r k) = List.replicate (k + 1) 1 :=
  Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)

lemma ri : (Set.range r).Infinite :=
  Set.infinite_range_of_injective fun i j h => by
    simpa [rd] using congrArg (fun x => (Nat.digits 10 x).length) h

lemma ra (k : ℕ) : admissible (r k) :=
  ⟨Nat.pos_of_ne_zero fun h => by simpa [h] using rd k, by simp [rd], by
    rw [rd, List.reverse_replicate]
    exact List.isChain_replicate_of_rel _ (by simp [digitStep])⟩

lemma l0 {m} (hm : admissible m) : lastDigit m ≠ 0 := by
  rcases e : Nat.digits 10 m <;> simp_all [lastDigit, admissible]
  omega

lemma br (p k : ℕ) (hp : lastDigit p ≠ 0) : follows p (r k) := by
  simp [follows, firstDigit, rd, digitStep, List.replicate_succ']
  omega

lemma ss (n : ℕ) : state (n + 1) = (insert (a n) (state n).1, a n) := rfl

lemma ns (u : Finset ℕ) (p : ℕ) (hp : lastDigit p ≠ 0) :
    admissible (next u p) ∧ next u p ∉ u ∧ follows p (next u p) := by
  obtain ⟨_, ⟨k, rfl⟩, h⟩ := ri.exists_notMem_finset u
  exact Nat.sInf_mem (s := {v | admissible v ∧ v ∉ u ∧ follows p v}) ⟨r k, ra k, h, br _ k hp⟩

lemma sl (n : ℕ) : lastDigit (state n).2 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => exact l0 (ns _ _ ih).1

lemma um : Monotone fun n => (state n).1 :=
  monotone_nat_of_le_succ fun _ _ => Finset.mem_insert_of_mem

lemma uo {m : ℕ} (n : ℕ) (hm : m ∈ (state n).1) : ∃ i, a i = m := by
  induction n with
  | zero => simp [state] at hm
  | succ n ih =>
    rw [ss, Finset.mem_insert] at hm
    exact hm.elim (fun h => ⟨n, h.symm⟩) ih

lemma ia : Function.Injective a :=
.of_lt_imp_ne fun i j h e =>
    (ns _ _ (sl j)).2.1 (e ▸ um h (by simp [ss]) : a j ∈ _)

theorem OMA.solution : type_of% @OMA.S_oeis_a383246.main := by
  refine ⟨ia, fun m => ⟨fun ⟨n, e⟩ => e ▸ (ns _ _ (sl n)).1, fun hm => ?_⟩⟩
  by_contra h
  obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage ia.injOn).bddAbove
  obtain ⟨_, ⟨k, rfl⟩, f⟩ := ri.exists_notMem_finset (state (N + 1)).1
  have ⟨i, hi⟩ : ∃ i, a i = r k := by
    by_contra h
    exact Set.infinite_range_of_injective ia ((Set.finite_Iic (r k)).subset
      fun _ ⟨n, e⟩ => e ▸ Nat.sInf_le ⟨ra k, fun g => h (uo n g), br _ k (sl n)⟩)
  have : a (i + 1) ≤ m := Nat.sInf_le ⟨hm, fun g => h (uo _ g), by
    simp [ss, hi, follows, lastDigit, rd, List.replicate_succ, digitStep]⟩
  have := hN this
  exact f (hi ▸ um (by omega : i + 1 ≤ N + 1) (by simp [ss]))
