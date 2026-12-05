import OMAStatements.S_oeis_a117339

/-! A117339. A composite sum is divided by a prime of size at least two.
On two consecutive composite steps the pair maximum drops strictly,
unless the pair is already fixed. This bounds the time to a fixed point
or to a state with a new prime larger than its predecessor. -/
namespace OMA.R_oeis_a117339_R1
open OMA.S_oeis_a117339

/-- Quantitative entry into a fixed power-of-two pair or a rising prime pair. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → ∃ i : ℕ, i ≤ 2 * max a b ∧
    let x := term a b i
    let y := term a b (i+1)
    (x=y ∧ reduceSum (x+y)=x ∧ ∃ e : ℕ, 0 < e ∧ x=2^e) ∨
    (0 < x ∧ x < y ∧ y.Prime)

/-- Periodicity from a state immediately after a rising prime. -/
def H2 : Prop := ∀ a p : ℕ, 0 < a → a < p → p.Prime →
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a p (n+period) = term a p n

theorem shift (a b i n : ℕ) : term (term a b i) (term a b (i+1)) n = term a b (i+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_ + _) = reduceSum (_ + _)
    rw [h₀,h₁]
    simp [Nat.add_assoc,Nat.add]

private theorem fixed (x : ℕ) (h : reduceSum (x+x) = x) (n : ℕ) : term x x n = x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => simpa only [term,h₀,h₁] using h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117339.main := by
  intro entry primeCase a b ha hb
  obtain ⟨i,_,h⟩ := entry a b ha hb
  dsimp only at h
  have lift (s d : ℕ) (hd : 0 < d) (hper : ∀ n ≥ s,
      term (term a b i) (term a b (i+1)) (n+d) =
        term (term a b i) (term a b (i+1)) n) :
      ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, term a b (n+period) = term a b n := by
    refine ⟨i+s,d,hd,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=i+k := ⟨n-i,by omega⟩
    simpa only [shift,Nat.add_assoc] using hper k (by omega)
  rcases h with ⟨he,hf,_⟩ | ⟨hx,hxy,hp⟩
  · apply lift 0 1 (by decide)
    intro n _
    rw [← he] at hf ⊢
    simp only [fixed _ hf]
  · obtain ⟨s,d,hd,hper⟩ := primeCase _ _ hx hxy hp
    exact lift s d hd hper
end OMA.R_oeis_a117339_R1
