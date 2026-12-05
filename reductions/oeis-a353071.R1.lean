import OMAStatements.S_oeis_a353071

/-! The size of a square board, reflection of its nullspace, and the covering
radii of six finite binary codes determine the five small-nullity formulas.
See William Boyles, Most Clicks Problem in Lights Out, for the nullity-two case. -/

namespace OMA.R_oeis_a353071_R1

open OMA.S_oeis_a353071

/-- Size classification from the Fibonacci-polynomial nullity formula. -/
def H1 : Prop := ∀ n, 0 < n →
  (nullity n = 2 → ∃ k, Odd k ∧ n+1=6*k) ∧
  (nullity n = 4 → ∃ k, Odd k ∧ n+1=5*k) ∧
  (nullity n = 6 → ∃ k, Odd k ∧ n+1=12*k) ∧
  (nullity n = 8 → (∃ k, Odd k ∧ n+1=10*k ∧ ¬17 ∣ n+1) ∨
    (∃ k, Odd k ∧ n+1=17*k ∧ ¬10 ∣ n+1)) ∧
  (nullity n = 10 → ∃ k, Odd k ∧ n+1=30*k)

/-- Reflecting a base code repeats each of its nonzero columns k² times.
Here u counts the cells carrying a nonzero column on the base board. -/
def H2 : Prop := ∀ L d u k n : ℕ,
  (L,d,u) ∈ [(6,2,20),(5,4,16),(12,6,112),(10,8,80),(17,8,256),(30,10,788)] →
  Odd k → n+1=L*k → nullity n=d →
  2*worstCost n + k^2*u + 2*(L-1)^2 = 2*n^2 + 2*worstCost (L-1) + u

/-- The radii of the six finite base codes. -/
def H3 : Prop := worstCost 5=15 ∧ worstCost 4=7 ∧ worstCost 11=65 ∧
  worstCost 9=37 ∧ worstCost 16=124 ∧ worstCost 29=443

theorem eval6 (rep : H2) (base : worstCost 5=15) (n k : ℕ)
    (odd : Odd k) (size : n+1=6*k) (dim : nullity n=2) :
    worstCost n = 26*k^2-12*k + 1 := by
  have formula := rep 6 2 20 k n (by decide) odd size dim
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul,base] at formula
  have pos : 1 ≤ k := by omega
  have sq : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k pos]
  have big : 12*k ≤ 26*k^2 := by omega
  have squares := congrArg (fun m : ℕ => m^2) size
  zify [big] at formula squares ⊢
  push_cast at *
  nlinarith

theorem eval5 (rep : H2) (base : worstCost 4=7) (n k : ℕ)
    (odd : Odd k) (size : n+1=5*k) (dim : nullity n=4) :
    worstCost n = 17*k^2-10*k := by
  have formula := rep 5 4 16 k n (by decide) odd size dim
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul,base] at formula
  have pos : 1 ≤ k := by omega
  have sq : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k pos]
  have big : 10*k ≤ 17*k^2 := by omega
  have squares := congrArg (fun m : ℕ => m^2) size
  zify [big] at formula squares ⊢
  push_cast at *
  nlinarith

theorem eval12 (rep : H2) (base : worstCost 11=65) (n k : ℕ)
    (odd : Odd k) (size : n+1=12*k) (dim : nullity n=6) :
    worstCost n = 88*k^2-24*k + 1 := by
  have formula := rep 12 6 112 k n (by decide) odd size dim
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul,base] at formula
  have pos : 1 ≤ k := by omega
  have sq : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k pos]
  have big : 24*k ≤ 88*k^2 := by omega
  have squares := congrArg (fun m : ℕ => m^2) size
  zify [big] at formula squares ⊢
  push_cast at *
  nlinarith

theorem eval10 (rep : H2) (base : worstCost 9=37) (n k : ℕ)
    (odd : Odd k) (size : n+1=10*k) (dim : nullity n=8) :
    worstCost n = 60*k^2-20*k - 3 := by
  have formula := rep 10 8 80 k n (by decide) odd size dim
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul,base] at formula
  have pos : 1 ≤ k := by omega
  have sq : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k pos]
  have big : 20*k ≤ 60*k^2 := by omega
  have squares := congrArg (fun m : ℕ => m^2) size
  have tail : 3 ≤ 60*k^2-20*k := by omega
  zify [big,tail] at formula squares ⊢
  push_cast at *
  nlinarith

theorem eval17 (rep : H2) (base : worstCost 16=124) (n k : ℕ)
    (odd : Odd k) (size : n+1=17*k) (dim : nullity n=8) :
    worstCost n = 161*k^2-34*k - 3 := by
  have formula := rep 17 8 256 k n (by decide) odd size dim
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul,base] at formula
  have pos : 1 ≤ k := by omega
  have sq : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k pos]
  have big : 34*k ≤ 161*k^2 := by omega
  have squares := congrArg (fun m : ℕ => m^2) size
  have tail : 3 ≤ 161*k^2-34*k := by omega
  zify [big,tail] at formula squares ⊢
  push_cast at *
  nlinarith

theorem eval30 (rep : H2) (base : worstCost 29=443) (n k : ℕ)
    (odd : Odd k) (size : n+1=30*k) (dim : nullity n=10) :
    worstCost n = 506*k^2-60*k - 3 := by
  have formula := rep 30 10 788 k n (by decide) odd size dim
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul,base] at formula
  have pos : 1 ≤ k := by omega
  have sq : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k pos]
  have big : 60*k ≤ 506*k^2 := by omega
  have squares := congrArg (fun m : ℕ => m^2) size
  have tail : 3 ≤ 506*k^2-60*k := by omega
  zify [big,tail] at formula squares ⊢
  push_cast at *
  nlinarith


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a353071.main := by
  rintro classify rep ⟨base6,base5,base12,base10,base17,base30⟩ n hn
  obtain ⟨h2,h4,h6,h8,h10⟩ := classify n hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hd
    obtain ⟨k,odd,size⟩ := h2 hd
    exact ⟨k,size,eval6 rep base6 n k odd size hd⟩
  · intro hd
    obtain ⟨k,odd,size⟩ := h4 hd
    exact ⟨k,size,eval5 rep base5 n k odd size hd⟩
  · intro hd
    obtain ⟨k,odd,size⟩ := h6 hd
    exact ⟨k,size,eval12 rep base12 n k odd size hd⟩
  · intro hd
    rcases h8 hd with ⟨k,odd,size,other⟩ | ⟨k,odd,size,other⟩
    · refine ⟨Or.inl ⟨k,size⟩,?_,?_⟩
      · intro j hj
        have : j=k := by omega
        subst j
        exact eval10 rep base10 n k odd size hd
      · intro j hj
        exact False.elim (other ⟨j,hj⟩)
    · refine ⟨Or.inr ⟨k,size⟩,?_,?_⟩
      · intro j hj
        exact False.elim (other ⟨j,hj⟩)
      · intro j hj
        have : j=k := by omega
        subst j
        exact eval17 rep base17 n k odd size hd
  · intro hd
    obtain ⟨k,odd,size⟩ := h10 hd
    exact ⟨k,size,eval30 rep base30 n k odd size hd⟩

end OMA.R_oeis_a353071_R1
