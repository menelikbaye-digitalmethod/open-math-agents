import OMAReductions.R_oeis_a253202_R1

/-!
# Reduction oeis-a253202.R1.H1.R1: even half-length by residue modulo 4

The parent treats exceptional even orders `n > 3`. That family splits into
`n ≡ 0 (mod 4)` (H1) and `n ≡ 2 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a253202_R1_H1_R1

open ArithmeticFunction

/-- Exceptional even orders `n ≡ 0 (mod 4)`. -/
def H1 : Prop := ∀ n : ℕ, 3<n → n%2=0 → n%4=0 → (
  let r:=2*n%6
  let B:=18+r
  let group (x : ℕ) : Fin 3 := if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let path (g : Fin 3) (a b : ℕ) := ∃ s : List ℕ,
    s.Perm ((List.range' (1+B) (2*n-B)).filter (fun x=>group x=g)) ∧
    (a::(s++[b])).IsChain (fun x y=>3∣x+y ∧ ((x+y)/3).Prime)
  ¬(B≤2*n ∧ path 0 (if r=0 then 8 else 20) 1 ∧
    path 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    path 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4))) →
  ∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n),
    cardFactors (((f i).val+1)+((f (finRotate (2*n) i)).val+1))=2

/-- Exceptional even orders `n ≡ 2 (mod 4)`. -/
def H2 : Prop := ∀ n : ℕ, 3<n → n%2=0 → n%4=2 → (
  let r:=2*n%6
  let B:=18+r
  let group (x : ℕ) : Fin 3 := if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let path (g : Fin 3) (a b : ℕ) := ∃ s : List ℕ,
    s.Perm ((List.range' (1+B) (2*n-B)).filter (fun x=>group x=g)) ∧
    (a::(s++[b])).IsChain (fun x y=>3∣x+y ∧ ((x+y)/3).Prime)
  ¬(B≤2*n ∧ path 0 (if r=0 then 8 else 20) 1 ∧
    path 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    path 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4))) →
  ∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n),
    cardFactors (((f i).val+1)+((f (finRotate (2*n) i)).val+1))=2

theorem main : H1 → H2 → OMA.R_oeis_a253202_R1.H1 := by
  intro h0 h2 n hn heven
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h
  · exact h0 n hn heven h
  · exact h2 n hn heven h

end OMA.R_oeis_a253202_R1_H1_R1
