import OMAStatements.S_oeis_a117339

/-! A117339. Reduce periodicity to pairs whose sum is 7-smooth.
Outside these states a weighted maximum decreases strictly. Its weights
depend only on the two residues modulo six. -/
namespace OMA.R_oeis_a117339_R2
open OMA.S_oeis_a117339

/-- Every positive pair reaches a 7-smooth sum in a bounded number of updates. -/
def H1 : Prop := ∀ a b : ℕ, 0<a → 0<b → ∃ i : ℕ, i ≤ 3751 * max a b ∧
    let x := term a b i
    let y := term a b (i+1)
    0<x ∧ 0<y ∧ ∀ p ∈ (x+y).primeFactorsList, p≤7

/-- Periodicity starting from a pair with a 7-smooth sum. -/
def H2 : Prop := ∀ a b : ℕ, 0<a → 0<b → (∀ p ∈ (a+b).primeFactorsList, p≤7) →
    ∃ s d : ℕ, 0<d ∧ ∀ n ≥ s, term a b (n+d)=term a b n

theorem shift (a b i n : ℕ) : term (term a b i) (term a b (i+1)) n = term a b (i+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_ + _) = reduceSum (_ + _)
    rw [h₀,h₁]
    simp [Nat.add_assoc]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117339.main := by
  intro enter fromSmooth a b ha hb
  obtain ⟨i,_,hi⟩ := enter a b ha hb
  obtain ⟨hx,hy,hs⟩ := hi
  obtain ⟨s,d,hd,hp⟩ := fromSmooth _ _ hx hy hs
  refine ⟨i+s,d,hd,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=i+k := ⟨n-i,by omega⟩
  simpa only [shift,Nat.add_assoc] using hp k (by omega)
end OMA.R_oeis_a117339_R2
