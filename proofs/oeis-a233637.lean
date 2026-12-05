import OMAStatements.S_oeis_a233637
import Mathlib

namespace LTS_A233637

open Finset OMA.S_oeis_a233637

abbrev Row := Fin 2 → Fin 3

abbrev Path (n : ℕ) (r : Row) :=
  {A : Fin (n+1) → Row // A 0 = r ∧ ∀ i : Fin n, BlockOK (A i.castSucc) (A i.succ)}

abbrev Next (r : Row) := {s : Row // BlockOK r s}

def count (n : ℕ) (r : Row) : ℕ := Fintype.card (Path n r)

def step (f : Row → ℕ) (r : Row) : ℕ := ∑ s : Next r, f s.1

def split (n : ℕ) (r : Row) : Path (n+1) r ≃ Σ s : Next r, Path n s.1 where
  toFun p := by
    have h : BlockOK r (Fin.tail p.1 0) := by
      have hp := p.2.2 (0 : Fin (n+1))
      change BlockOK (p.1 0) (Fin.tail p.1 0) at hp
      rwa [p.2.1] at hp
    refine ⟨⟨Fin.tail p.1 0, h⟩, ⟨Fin.tail p.1, rfl, ?_⟩⟩
    intro i
    exact p.2.2 i.succ
  invFun p := by
    refine ⟨Fin.cons r p.2.1, by simp, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [p.2.2.1] using p.1.2
    · simpa using p.2.2.2 j
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using p.2.1.symm
    · rfl
  right_inv p := by
    rcases p with ⟨⟨s,hs⟩,⟨A,hA,hV⟩⟩
    change A 0=s at hA
    subst s
    rfl

def headSplit (n : ℕ) :
    {A : Fin (n+1) → Row // ∀ i : Fin n, BlockOK (A i.castSucc) (A i.succ)} ≃
      Σ r : Row, Path n r where
  toFun p := ⟨p.1 0, ⟨p.1, rfl, p.2⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨r,⟨A,hA,hV⟩⟩
    subst r
    rfl

theorem count_zero : count 0 = fun _ => 1 := by
  funext r
  let e : Path 0 r ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨fun _ => r, rfl, fun i => Fin.elim0 i⟩
    left_inv := by
      intro p
      apply Subtype.ext
      funext i
      have hi : i=0 := Fin.ext (by have := i.isLt; omega)
      rw [hi]
      exact p.2.1.symm
    right_inv := fun _ => rfl }
  simp [count, Fintype.card_congr e]

theorem count_step (n : ℕ) : count (n+1) = step (count n) := by
  funext r
  unfold count step
  rw [Fintype.card_congr (split n r), Fintype.card_sigma]

theorem total (n : ℕ) : a n = ∑ r : Row, count n r := by
  unfold a count
  rw [Fintype.card_congr (headSplit n), Fintype.card_sigma]

def degree : Row → ℕ := step (fun _ => 1)

def active (r : Row) : ℕ := if degree r=0 then 0 else 1

theorem quadratic : ∀ r : Row, step degree r = 2*degree r+6*active r := by
  decide +kernel

theorem active_step : ∀ r : Row, step active r = degree r := by
  decide +kernel

theorem step_linear (f g : Row → ℕ) :
    step (fun r => 2*f r+6*g r) = fun r => 2*step f r+6*step g r := by
  funext r
  simp only [step, sum_add_distrib, mul_sum]

theorem path_recurrence (n : ℕ) :
    count (n+3) = fun r => 2*count (n+2) r + 6*count (n+1) r := by
  induction n with
  | zero =>
      rw [count_step 2, count_step 1, count_step 0, count_zero]
      change step (step degree) = fun r => 2*step degree r + 6*degree r
      calc
        _ = step (fun r => 2*degree r+6*active r) := congrArg step (funext quadratic)
        _ = _ := by rw [step_linear, funext active_step]
  | succ n ih =>
      rw [count_step (n+3), ih, step_linear, ← count_step (n+2), ← count_step (n+1)]
      change (fun r => 2*count (n+3) r + 6*count (n+2) r) = _
      rw [ih]

theorem total_step (n : ℕ) : a (n+3) = 2*a (n+2) + 6*a (n+1) := by
  rw [total (n+3), total (n+2), total (n+1), path_recurrence n, sum_add_distrib, mul_sum, mul_sum]

theorem one : a 1 = 24 := by
  rw [total, count_step 0, count_zero]
  change (∑ r : Row, degree r)=24
  decide +kernel

theorem two : a 2 = 90 := by
  rw [total, count_step 1, count_step 0, count_zero]
  change (∑ r : Row, step degree r)=90
  decide +kernel

end LTS_A233637

open OMA.S_oeis_a233637 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233637.main := by
  refine ⟨LTS_A233637.one, LTS_A233637.two, ?_⟩
  intro n hn
  have h := LTS_A233637.total_step (n-3)
  rwa [show n-3+3=n by omega, show n-3+2=n-1 by omega, show n-3+1=n-2 by omega] at h
