import Mathlib
/-! # Higher or lower? (#2)
https://mathoverflow.net/questions/480978

Histories are newest first. Each record gives the live players who said higher and the set who survived. The strategy replays the public transcript on candidate deals with the observed coordinate pinned; its scores are unnormalised volumes in the original unit cube, not posterior probabilities supplied as inputs.
-/
namespace OMA.S_mo_480978
open MeasureTheory Set
abbrev P (n : ℕ) := Fin n
abbrev Deal (n : ℕ) := P n → ℝ
abbrev Rec (n : ℕ) := Finset (P n) × Finset (P n)
abbrev Hist (n : ℕ) := List (Rec n)
def live {n} (h : Hist n) : Finset (P n) := match h with | [] => Finset.univ | r :: _ => r.2
noncomputable def win {n} (h : Hist n) (d : Deal n) (i : P n) (b : Bool) : Prop := let s := (live h).erase i; let m := (∑ j ∈ s, d j) / s.card; if b then m < d i else d i < m
noncomputable def record {n} (h : Hist n) (d : Deal n) (a : P n → Bool) : Rec n := by
 classical
 exact ((live h).filter (fun i => a i = true), (live h).filter (fun i => win h d i (a i)))
noncomputable def prior (n : ℕ) : Measure (Deal n) := Measure.pi (fun _ => volume.restrict (Icc (0:ℝ) 1))
noncomputable def mass {n} (i : P n) (x : ℝ) (E : Set (Deal n)) := prior n {z | Function.update z i x ∈ E}
noncomputable def vote {n} (E : Set (Deal n)) (h : Hist n) (i : P n) (x : ℝ) : Bool := by
 classical
 exact decide (mass i x (E ∩ {d | win h d i false}) ≤ mass i x (E ∩ {d | win h d i true}))
noncomputable def candidates {n} : Hist n → Set (Deal n)
 | [] => univ
 | r :: h => {d | d ∈ candidates h ∧ record h d (fun i => vote (candidates h) h i (d i)) = r}
noncomputable def strategy {n} (h : Hist n) (i : P n) (x : ℝ) := vote (candidates h) h i x
/-- Actual public transcript generated forward for k rounds (only prefixes before termination are needed). -/
noncomputable def play {n} (d : Deal n) : ℕ → Hist n
 | 0 => []
 | k+1 => let h := play d k; record h d (fun i => strategy h i (d i)) :: h
noncomputable def survival {n} (h : Hist n) (i : P n) (x : ℝ) (b : Bool) := mass i x {d | play d h.length = h ∧ win h d i b} / mass i x {d | play d h.length = h}
theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (h : Hist n) (i : P n) (x : ℝ), i ∈ live h → 2 ≤ (live h).card → x ∈ Icc 0 1 → ∀ b : Bool, survival h i x b ≤ survival h i x (strategy h i x) := by sorry
end OMA.S_mo_480978
