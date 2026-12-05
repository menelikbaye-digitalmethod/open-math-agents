import OMAStatements.S_mo_106408
import Mathlib

open OMA.S_mo_106408

private theorem obstruction {K : Type*} [Field K] {s : Set K}
    (h : {x : K | x ≠ 0 ∧ x ∈ s}.Infinite) {y : K} (hy : y ≠ 0) (hn : y ∉ s) : ¬ ClosedTrace s := by
  rintro ⟨I, hI⟩
  apply hn
  apply (hI y hy).2
  intro f hf
  by_cases hz : f = 0
  · simp [hz]
  · exfalso
    apply h
    apply (Polynomial.finite_setOfPred_isRoot hz).subset
    intro x hx
    exact (hI x hx.1).1 hx.2 f hf

theorem OMA.solution : type_of% @OMA.S_mo_106408.main := by
  intro p inst
  have hp := Fact.out (p := p.Prime)
  have pos := hp.pos
  let a (n : ℕ) := p*n+1
  let b (n : ℕ) := p*(n+1)
  have ha (n : ℕ) : WALine (a n : ℚ_[p]) := by
    apply Padic.norm_natCast_eq_one_iff.mpr
    simp [a]
  have hb (n : ℕ) : ¬ WALine (b n : ℚ_[p]) := by
    intro h
    exact (hp.dvd_iff_not_coprime.mp (dvd_mul_right p (n+1))) (Padic.norm_natCast_eq_one_iff.mp h)
  have an (n : ℕ) : (a n : ℚ_[p]) ≠ 0 := by exact_mod_cast (by simp [a] : a n ≠ 0)
  have bn (n : ℕ) : (b n : ℚ_[p]) ≠ 0 := by exact_mod_cast (by simp [b,hp.ne_zero] : b n ≠ 0)
  have ai : Function.Injective (fun n : ℕ => (a n : ℚ_[p])) := by
    intro n m h
    have e : p*n+1=p*m+1 := (Nat.cast_injective (R := ℚ_[p]) h : a n = a m)
    exact Nat.eq_of_mul_eq_mul_left pos (by omega)
  have bi : Function.Injective (fun n : ℕ => (b n : ℚ_[p])) := by
    intro n m h
    have e : p*(n+1)=p*(m+1) := (Nat.cast_injective (R := ℚ_[p]) h : b n = b m)
    have := Nat.eq_of_mul_eq_mul_left pos e
    omega
  constructor
  · exact obstruction (Set.infinite_of_injective_forall_mem ai (fun n => ⟨an n, ha n⟩)) (bn 0) (hb 0)
  · exact obstruction (Set.infinite_of_injective_forall_mem bi (fun n => ⟨bn n, hb n⟩)) (an 0) (fun h => h (ha 0))
