import OMAStatements.S_oeis_a336744

namespace OMA.R_oeis_a336744_R1
open OMA.S_oeis_a336744

/-- All positive numbers reach the fixed point 1 in each of bases 2 and 4. -/
def H1 : Prop := ∀ b : ℕ, b = 2 ∨ b = 4 → Ssq b 1 = 1 ∧
  ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, (Ssq b)^[t] m = 1

/-- Every other base has some periodic point different from 1. -/
def H2 : Prop := ∀ b : ℕ, 2 ≤ b → b ≠ 2 → b ≠ 4 → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336744.main := by
  intro h1 h2
  apply Set.ext
  intro b
  change (2 ≤ b ∧ Cycles b = {({1} : Set ℕ)}) ↔ b = 2 ∨ b = 4
  constructor
  · rintro ⟨hb,hc⟩
    by_contra hn
    obtain ⟨m,hm,hper⟩ := h2 b hb (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
    have hmem : Orb b m ∈ Cycles b := ⟨m,hper,rfl⟩
    rw [hc] at hmem
    have he : Orb b m = {1} := hmem
    have hs : m ∈ Orb b m := ⟨0,rfl⟩
    rw [he] at hs
    exact hm hs
  · intro hb
    obtain ⟨hfix,hreach⟩ := h1 b hb
    refine ⟨by rcases hb with rfl | rfl <;> decide, Set.ext (fun O => ?_)⟩
    have horb : Orb b 1 = {1} := by
      ext x
      constructor
      · rintro ⟨t,ht⟩
        exact ht.symm.trans (Function.iterate_fixed hfix t)
      · intro h
        exact ⟨0, h.symm⟩
    constructor
    · rintro ⟨m,⟨hm,t,ht,hper⟩,rfl⟩
      obtain ⟨j,hj⟩ := hreach m hm
      have hall (k : ℕ) : (Ssq b)^[t*k] m = m := by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hper]
      have hle : j ≤ t*j := by simpa using Nat.mul_le_mul_right j ht
      have ha : t*j-j+j = t*j := by omega
      have he := hall j
      rw [← ha,Function.iterate_add_apply,hj,Function.iterate_fixed hfix] at he
      exact Set.mem_singleton_iff.mpr ((congrArg (Orb b) he.symm).trans horb)
    · intro h
      exact ⟨1,⟨by decide,1,by decide,hfix⟩,h.trans horb.symm⟩

end OMA.R_oeis_a336744_R1
