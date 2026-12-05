import OMAStatements.S_oeis_a219961

/-!
White's consecutive admissible pair conjecture (A219961).
The two trajectories above x^2+x+2 and x^2+x+3 return to x and x+1.
The starting pair and its two positive cycles are recorded in White's A219960.
-/

namespace WhiteAdjacent
open OMA.S_oeis_a219961

private theorem step_formula {r d n : ℕ} (lo : r*r < n) (eq : n+d = (r+1)^2) :
    step n = (r+1)*d := by
  have pos : n ≠ 0 := by omega
  have lo' : r ≤ (n-1).sqrt := Nat.le_sqrt.mpr (by omega)
  have hi' : (n-1).sqrt < r+1 := Nat.sqrt_lt.mpr (by rw [←pow_two,←eq]; omega)
  have root : csqrt n = r+1 := by simp [csqrt,pos,show (n-1).sqrt=r by omega]
  rw [step,root,←eq,Nat.add_sub_cancel_left]

def lift (x : ℕ) : ℕ := x^2+x+2

private theorem prev {x : ℕ} (h : NeverZero (step x)) : NeverZero x := by
  intro k
  cases k with
  | zero =>
    change x ≠ 0
    intro hx
    subst x
    exact h 0 rfl
  | succ k => exact h k

theorem lift_preserves {x : ℕ} (hx : 5 ≤ x) (a : NeverZero x) (b : NeverZero (x+1)) :
    NeverZero (lift x) ∧ NeverZero (lift x+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  let u := 5+t
  have hA : step (lift u) = (u+1)*(t+4) :=
    step_formula (r:=u) (by dsimp [lift,u]; nlinarith) (by dsimp [lift,u]; ring)
  have hB : step (lift u+1) = (u+1)*(t+3) :=
    step_formula (r:=u) (by dsimp [lift,u]; nlinarith) (by dsimp [lift,u]; ring)
  have hC : step ((u+1)*(t+4)) = u := by
    have q := step_formula (r:=t+4) (d:=1) (n:=(u+1)*(t+4))
      (by dsimp [u]; nlinarith) (by dsimp [u]; ring)
    simpa [u,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using q
  have hD : step ((u+1)*(t+3)) = u*(t+7) := by
    have q := step_formula (r:=t+4) (d:=t+7) (n:=(u+1)*(t+3))
      (by dsimp [u]; nlinarith) (by dsimp [u]; ring)
    simpa [u,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using q
  have hE : step (u*(t+7)) = u+1 := by
    simpa using (step_formula (r:=u) (d:=1) (n:=u*(t+7))
      (by dsimp [u]; nlinarith) (by dsimp [u]; ring))
  constructor
  · apply prev
    rw [hA]
    apply prev
    rwa [hC]
  · apply prev
    rw [hB]
    apply prev
    rw [hD]
    apply prev
    rwa [hE]

/-- A finite forward-invariant set containing the seed pair and both positive cycles. -/
private def certified : List ℕ :=
  [2222,3936,2079,1702,2604,5200,9417,18326,23120,44217,64144,
   94488,115808,161293,125022,104076,81719,22022,26671,36900,67357,
   63180,81648,42328,22248,37800,43875,47250,59732,71785,10452,16171,
   27264,48472,81549,70642,30324,52675,51750,53352,
   2223,3888,5103,5832,7469,8700,12784,24168,26208]

private theorem certified_nonzero {x : ℕ} (hx : x ∈ certified) : NeverZero x := by
  have closed : ∀ n ∈ certified, step n ∈ certified := by decide +kernel
  have nozero : 0 ∉ certified := by decide
  intro k
  have stay : step^[k] x ∈ certified := by
    induction k with
    | zero => exact hx
    | succ i ih => simpa only [Function.iterate_succ_apply'] using closed _ ih
  intro h
  exact nozero (h ▸ stay)

def pair : ℕ → ℕ
  | 0 => 2222
  | n+1 => lift (pair n)

private theorem small (i : ℕ) : 5 ≤ pair i := by
  induction i with
  | zero => decide
  | succ i ih => change 5 ≤ (pair i)^2 + pair i + 2; omega

theorem admissible (i : ℕ) : NeverZero (pair i) ∧ NeverZero (pair i + 1) := by
  induction i with
  | zero => exact ⟨certified_nonzero (by decide),certified_nonzero (by decide)⟩
  | succ i ih => exact lift_preserves (small i) ih.1 ih.2

theorem main : {n : ℕ | 1 ≤ n ∧ a (n+1)-a n=1}.Infinite := by
  classical
  have mono : StrictMono pair := strictMono_nat_of_lt_succ fun i => by
    change pair i < (pair i)^2 + pair i + 2
    omega
  let idx (i : ℕ) := Nat.count NeverZero (pair i) + 1
  have atIdx (i : ℕ) : a (idx i) = pair i := by
    simpa [a,idx] using Nat.nth_count (admissible i).1
  have next (i : ℕ) : a (idx i+1) = pair i+1 := by
    have h := Nat.nth_count (admissible i).2
    rw [Nat.count_succ,if_pos (admissible i).1] at h
    simpa [a,idx] using h
  have inj : Function.Injective idx := by
    intro i j e
    apply mono.injective
    rw [←atIdx i,←atIdx j,e]
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨by dsimp [idx]; omega,by rw [next,atIdx]; omega⟩

end WhiteAdjacent

theorem OMA.solution : type_of% @OMA.S_oeis_a219961.main := WhiteAdjacent.main

