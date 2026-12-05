import OMAStatements.S_oeis_a337742

/-!
# Exact period doubling in the rotating XOR process

On a doubled ring, encode a smaller state (u,v) at positions 2j and 2j+1
as (0,v[j]) and (u[j],u[j]), respectively. Two updates preserve this
encoding and implement one update of the smaller ring. The encoding is
injective. On odd updates the current bit at position zero is off, whereas
the seed has it on. Thus the positive return times double exactly.
-/

namespace N0

open Function OMA.S_oeis_a337742

/-- Read both cyclic words as periodic words indexed by the integers. -/
def Q0 {n : ℕ} (s : State (ZMod n)) : State ℤ :=
  (fun i => s.1 i, fun i => s.2 i)

lemma Q5 (n : ℕ) : Injective (@Q0 n) := by
  intro s t h
  apply Prod.ext <;> funext j <;> obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
  · exact congrArg (fun s : State ℤ => s.1 i) h
  · exact congrArg (fun s : State ℤ => s.2 i) h

lemma Q8 (n : ℕ) : Semiconj (@Q0 n) step step := by
  intro s
  apply Prod.ext
  · rfl
  · funext i
    simp [step, Q0]

private def stretch (s : State ℤ) : State ℤ :=
  (fun i => if i % 2 = 0 then false else s.1 (i/2),
   fun i => if i % 2 = 0 then s.2 (i/2) else s.1 (i/2))

lemma Q1 (s : State ℤ) (j : ℤ) :
    (stretch s).1 (2*j) = false ∧ (stretch s).2 (2*j) = s.2 j := by
  simp [stretch]

lemma Q2 (s : State ℤ) (j : ℤ) :
    (stretch s).1 (2*j+1) = s.1 j ∧ (stretch s).2 (2*j+1) = s.1 j := by
  have q : (2*j+1) / 2 = j := by omega
  simp [stretch, q]

lemma Q6 (i : ℤ) : (∃ j, i = 2*j) ∨ (∃ j, i = 2*j+1) := by
  by_cases h : i % 2 = 0
  · exact Or.inl ⟨i/2, by omega⟩
  · exact Or.inr ⟨i/2, by omega⟩

lemma Q7 : Injective stretch := by
  intro s t h
  apply Prod.ext <;> funext j
  · simpa only [(Q2 _ _).1] using congrArg (fun v : State ℤ => v.1 (2*j+1)) h
  · simpa only [(Q1 _ _).2] using congrArg (fun v : State ℤ => v.2 (2*j)) h

lemma Q3 (s : State ℤ) (j : ℤ) :
    (step (stretch s)).1 (2*j) = s.2 j ∧ (step (stretch s)).2 (2*j) = false := by
  change _ ∧ ((stretch s).1 (2*j-1) ^^ (stretch s).2 (2*j-1)) = false
  rw [show 2*j-1 = 2*(j-1)+1 by ring]
  simp only [(Q2 _ _).1, (Q2 _ _).2,
    Bool.xor_self, and_true]
  exact (Q1 s j).2

lemma Q4 (s : State ℤ) (j : ℤ) :
    (step (stretch s)).1 (2*j+1) = s.1 j ∧ (step (stretch s)).2 (2*j+1) = s.2 j := by
  simp only [step, add_sub_cancel_right, (Q2 _ _).2, (Q1 _ _).1,
    (Q1 _ _).2, Bool.false_xor, and_self]

lemma Q14 : Semiconj stretch step (step^[2]) := by
  intro s
  change stretch (step s) = step (step (stretch s))
  apply Prod.ext <;> funext i <;> rcases Q6 i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (Q1 _ _).1.trans (Q3 _ _).2.symm
  · exact (Q2 _ _).1.trans (Q4 _ _).2.symm
  · change (stretch (step s)).2 (2*j) =
      ((step (stretch s)).1 (2*j-1) ^^ (step (stretch s)).2 (2*j-1))
    rw [show 2*j-1 = 2*(j-1)+1 by ring, (Q1 _ _).2,
      (Q4 _ _).1, (Q4 _ _).2]
    rfl
  · change (stretch (step s)).2 (2*j+1) =
      ((step (stretch s)).1 (2*j+1-1) ^^ (step (stretch s)).2 (2*j+1-1))
    rw [add_sub_cancel_right, (Q2 _ _).2, (Q3 _ _).1,
      (Q3 _ _).2, Bool.xor_false]
    rfl

lemma Q9 (n : ℕ) :
    Q0 (seed (2*n)) = stretch (Q0 (seed n)) := by
  apply Prod.ext <;> funext i <;> rcases Q6 i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (Q1 _ _).1.symm
  · exact (Q2 (Q0 (seed n)) j).1.symm
  · rw [(Q1 _ _).2]
    simp only [Q0, seed, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, Nat.cast_ofNat,
      Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)]
  · rw [(Q2 _ _).2]
    have h : ¬ (2*(n:ℤ)) ∣ 2*j+1 := by
      intro hd
      have : (2 : ℤ) ∣ 2*j+1 := dvd_trans (dvd_mul_right _ _) hd
      omega
    simp [Q0, seed, ZMod.intCast_zmod_eq_zero_iff_dvd, h]

lemma Q11 (n t : ℕ) :
    Q0 (step^[2*t] (seed (2*n))) = stretch (Q0 (step^[t] (seed n))) := by
  rw [(Q8 _).iterate_right (2*t) _, Q9, Function.iterate_mul,
    ← Q14.iterate_right t _, ← (Q8 n).iterate_right t _]

lemma Q10 (n t : ℕ) :
    IsPeriodicPt step (2*t) (seed (2*n)) ↔ IsPeriodicPt step t (seed n) := by
  change step^[2*t] (seed (2*n)) = seed (2*n) ↔ step^[t] (seed n) = seed n
  rw [← (Q5 (2*n)).eq_iff, Q11, Q9, Q7.eq_iff,
    (Q5 n).eq_iff]

lemma Q13 (n t : ℕ) : ¬ IsPeriodicPt step (2*t+1) (seed (2*n)) := by
  intro h
  change step^[2*t+1] (seed (2*n)) = seed (2*n) at h
  have hh := congrArg (@Q0 (2*n)) h
  rw [Function.iterate_succ_apply', Q8 _ _, Q11] at hh
  have bit := congrArg (fun s : State ℤ => s.2 (2*0)) hh
  change (step (stretch _)).2 (2*0) = _ at bit
  rw [(Q3 _ _).2] at bit
  simp [Q0, seed] at bit

lemma Q12 (n : ℕ) : Injective (step (ι := ZMod n)) := by
  intro s t h
  have curr : s.2 = t.2 := congrArg Prod.fst h
  apply Prod.ext _ curr
  funext i
  have bit := congrArg (fun st : State (ZMod n) => st.2 (i+1)) h
  simp only [step, add_sub_cancel_right, curr] at bit
  cases hbit : t.2 i <;> simpa [hbit] using bit

private lemma positive (n : ℕ) (hn : 0 < n) : 0 < period n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact minimalPeriod_pos_of_mem_periodicPts ((Q12 n).mem_periodicPts _)

private lemma doubling (n : ℕ) : period (2*n) = 2 * period n := by
  apply Nat.dvd_antisymm
  · exact ((Q10 n _).mpr (isPeriodicPt_minimalPeriod step _)).minimalPeriod_dvd
  · have ret : IsPeriodicPt step (period (2*n)) (seed (2*n)) := isPeriodicPt_minimalPeriod step _
    let t := period (2*n) / 2
    have e : period (2*n) = 2*t := by
      by_contra hn
      have o : period (2*n) = 2*t+1 := by dsimp [t] at *; omega
      exact Q13 n t (o ▸ ret)
    have small := (Q10 n t).mp (e ▸ ret)
    rw [e]
    exact Nat.mul_dvd_mul_left 2 small.minimalPeriod_dvd

end N0

theorem OMA.solution : type_of% @OMA.S_oeis_a337742.main := by
  intro n hn
  exact ⟨N0.positive n hn, N0.doubling n⟩
