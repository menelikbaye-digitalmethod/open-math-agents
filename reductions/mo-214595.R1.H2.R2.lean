import OMAReductions.R_mo_214595_R1
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Finite.Basic

/-!
The earlier reduction by @RoaringRagnar (PR #86214) excludes twenty periodic
classes. We use its table and replay those exclusions here. Eight further
classes use the pairwise coprime coordinate moduli 17, 23, 37, 41, 53 and 73,
all coprime to the earlier period 15120. Within every one of the 430 earlier
surviving classes they remove 459473263 out of 2294885743 lifts per period.
The simultaneous-primality conjecture remains open on the complement.
-/

namespace OMA.R_mo_214595_R1_H2_R2

private theorem squaring (p x j : ℕ) :
    ((fun y : ℕ => y^2%p)^[j]) (x%p)=x^(2^j)%p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ 2 j,pow_mul]
    exact (Nat.mod_modEq _ _).pow 2

private theorem periodic_obstruction (p k s m r : ℕ) (hp : 1<p) (size : p<10^(2^r)+k)
    (hs : s≤r) (res : r%m=s%m)
    (cycle : ((fun y : ℕ => y^2%p)^[s+m]) (10%p)=((fun y : ℕ => y^2%p)^[s]) (10%p))
    (hit : (((fun y : ℕ => y^2%p)^[s]) (10%p)+k)%p=0) : ¬(10^(2^r)+k).Prime := by
  let f := fun y : ℕ => y^2%p
  obtain ⟨j,h⟩ := (Nat.modEq_iff_dvd' hs).mp (show s ≡ r [MOD m] from res.symm)
  have rr : r=s+m*j := by omega
  have fixed : f^[m] (f^[s] (10%p))=f^[s] (10%p) := by
    rw [←Function.iterate_add_apply,Nat.add_comm]; exact cycle
  have e : f^[r] (10%p)=f^[s] (10%p) := by
    rw [rr,Nat.add_comm,Function.iterate_add_apply,Function.iterate_mul]
    exact Function.iterate_fixed fixed j
  have bad : p∣10^(2^r)+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_add_mod,←squaring,e,hit]
  exact Nat.not_prime_of_dvd_of_lt bad hp size

private theorem prior (r : ℕ) (hr : 600≤r) (old : r%10=5 ∨ r%8=1 ∨ r%36=3 ∨ r%54=21 ∨ r%21=18 ∨ r%180=159 ∨ r%54=3 ∨ r%140=41 ∨ r%135=54 ∨ r%84=33 ∨ r%36=33 ∨ r%420=129 ∨ r%45=39 ∨ r%420=297 ∨ r%105=66 ∨ r%540=369 ∨ r%84=63 ∨ r%378=141 ∨ r%504=405 ∨ r%140=47) :
    ∃ k∈({1,3,7,9} : Finset ℕ), ¬(10^2^r+k).Prime := by
  have a : 2^3≤2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have large : 1000000≤10^2^r :=
    (by decide : 1000000 ≤ 10^6).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rcases old with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨7, by decide, periodic_obstruction 23 7 35 10 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 103 3 33 8 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨9, by decide, periodic_obstruction 149 9 39 36 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 163 3 75 54 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, periodic_obstruction 197 7 39 21 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 1087 3 159 180 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 1297 3 57 54 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 4261 3 41 140 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, periodic_obstruction 4337 7 54 135 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨9, by decide, periodic_obstruction 5717 9 33 84 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 6571 3 33 36 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, periodic_obstruction 10973 7 129 420 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, periodic_obstruction 17669 7 39 45 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨9, by decide, periodic_obstruction 22153 9 297 420 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨9, by decide, periodic_obstruction 36457 9 66 105 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 38953 3 369 540 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨9, by decide, periodic_obstruction 76441 9 63 84 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, periodic_obstruction 245593 3 141 378 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, periodic_obstruction 781999 7 405 504 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, periodic_obstruction 799801 7 47 140 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩

/-- Simultaneous primality fails on eight independent new residue classes. -/
def H1 : Prop := ∀ r : ℕ, 600 ≤ r → r%6=3 →
    (r%17=12 ∨ r%23=19 ∨ r%37=17 ∨ r%41=22 ∨ r%53=3 ∨ r%53=29 ∨ r%73=66 ∨ r%73=24) →
    ∃ k∈({1,3,7,9} : Finset ℕ), ¬(10^2^r+k).Prime

/-- Finiteness after passing both the earlier and new congruence tests. -/
def H2 : Prop := Set.Finite {r : ℕ | r%6=3 ∧
    ¬(r%10=5 ∨ r%8=1 ∨ r%36=3 ∨ r%54=21 ∨ r%21=18 ∨ r%180=159 ∨ r%54=3 ∨ r%140=41 ∨ r%135=54 ∨ r%84=33 ∨ r%36=33 ∨ r%420=129 ∨ r%45=39 ∨ r%420=297 ∨ r%105=66 ∨ r%540=369 ∨ r%84=63 ∨ r%378=141 ∨ r%504=405 ∨ r%140=47) ∧ ¬(r%17=12 ∨ r%23=19 ∨ r%37=17 ∨ r%41=22 ∨ r%53=3 ∨ r%53=29 ∨ r%73=66 ∨ r%73=24) ∧
    ∀ k∈({1,3,7,9} : Finset ℕ), (10^2^r+k).Prime}

theorem main : H1 → H2 → OMA.R_mo_214595_R1.H2 := by
  intro newExclusions remaining
  apply ((Set.finite_lt_nat 600).union remaining).subset
  intro r hr
  obtain ⟨base,primes⟩ := hr
  by_cases small : r<600
  · exact Or.inl small
  right
  refine ⟨base,?_,?_,primes⟩
  · intro old
    obtain ⟨k,hk,composite⟩ := prior r (by omega) old
    exact composite (primes k hk)
  · intro newHit
    obtain ⟨k,hk,composite⟩ := newExclusions r (by omega) base newHit
    exact composite (primes k hk)

end OMA.R_mo_214595_R1_H2_R2
