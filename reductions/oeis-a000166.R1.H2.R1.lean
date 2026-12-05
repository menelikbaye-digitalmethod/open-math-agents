import OMAReductions.R_oeis_a000166_R1
import Mathlib.Data.Nat.Squarefree

/-!
# Square derangements at even indices

The signed period and inherited factorization in the parent are due to
@Heart-galaxy (PR #8815), following Piotr Miska, arXiv:1508.01987.
The paired shift and ramification sieves below constrain the remaining indices.
-/

namespace OMA.R_oeis_a000166_R1_H2_R1

/-- Square-index candidates obey three simultaneous divisor tests and two
ramification tests. The index minus one and its complementary factor have the
same squarefree part, supported on exceptional primes. -/
def H1 : Prop := ∀ n a : ℕ, 10000<n → Even n → numDerangements n=a^2 →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) ∧
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) ∧
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) ∧
  (n%103=7 → n%8=4 ∧ n%10609=4642) ∧
  (11 ∣ a → n%121 ∈ ({31,38}:Finset ℕ)) ∧
  (¬11 ∣ a → n%11 ∈ ({3,6,8,10}:Finset ℕ)) ∧
  ∃ u v w : ℕ, Squarefree u ∧ n-1=u*v^2 ∧ a=u*v*w ∧
    numDerangements (n-2)+numDerangements (n-1)=u*w^2 ∧
    (11 ∣ a ↔ 11 ∣ w) ∧ (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)])

/-- The cofactor cannot have its prescribed squarefree part on the four
unramified classes. -/
def H2 : Prop := ∀ n u v w : ℕ,
  10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) →
  (∀ p : ℕ, p ≤ 71 → p.Prime →
    p ∣ numDerangements (n % p) → p^2 ∣ numDerangements (n % p^2)) →
  (∀ p : ℕ, (p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29) →
    p ∣ n-1 → p^2 ∣ n-1) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) →
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) →
  (n%103=7 → n%8=4 ∧ n%10609=4642) →
  Squarefree u → n-1=u*v^2 → (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) →
  n%11 ∈ ({3,6,8,10}:Finset ℕ) → ¬11 ∣ w → 1<u*v*w →
  numDerangements (n-2)+numDerangements (n-1) ≠ u*w^2

/-- On the two lifted classes the complementary factor must contain 121,
leaving a square times the same exceptional squarefree part. -/
def H3 : Prop := ∀ n u v w : ℕ,
  10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) →
  (∀ p : ℕ, p ≤ 71 → p.Prime →
    p ∣ numDerangements (n % p) → p^2 ∣ numDerangements (n % p^2)) →
  (∀ p : ℕ, (p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29) →
    p ∣ n-1 → p^2 ∣ n-1) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) →
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) →
  (n%103=7 → n%8=4 ∧ n%10609=4642) →
  Squarefree u → n-1=u*v^2 → (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) →
  n%121 ∈ ({31,38}:Finset ℕ) → 1<u*v*(11*w) →
  numDerangements (n-2)+numDerangements (n-1) ≠ 121*u*w^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000166_R1.H2 := by
  intro structural unramified ramified n a hn he bits big small linear eq
  obtain ⟨three,five,seven,at103,at121,at11,u,v,w,sf,shape,root,co,branch,exceptional⟩ :=
    structural n a hn he eq
  by_cases div : 11 ∣ a
  · obtain ⟨t,ht⟩ := branch.mp div
    apply ramified n u v t hn he bits small linear three five seven at103 sf shape exceptional (at121 div)
    · rwa [← ht,← root]
    · rw [co,ht]; ring
  · apply unramified n u v w hn he bits small linear three five seven at103 sf shape exceptional (at11 div)
    · exact fun h => div (branch.mpr h)
    · rwa [←root]
    · exact co

/-- Reconstruction also shows that the two remaining cofactor conditions
follow from the original target without any strengthening. -/
theorem recover {n u v w : ℕ} (hn : 2≤n) (shape : n-1=u*v^2)
    (co : numDerangements (n-2)+numDerangements (n-1)=u*w^2) :
    numDerangements n=(u*v*w)^2 := by
  have h := numDerangements_add_two (n-2)
  rw [show n-2+2=n by omega,show n-2+1=n-1 by omega,co,shape] at h
  rw [h]; ring

theorem converse (h : OMA.R_oeis_a000166_R1.H2) : H2 ∧ H3 := by
  constructor
  · intro n u v w hn he bits small linear _ _ _ _ _ shape _ _ _ big co
    exact h n _ hn he bits big small linear (recover (by omega) shape co)
  · intro n u v w hn he bits small linear _ _ _ _ _ shape _ _ big co
    apply h n _ hn he bits big small linear
    apply recover (by omega) shape
    rw [co]; ring

end OMA.R_oeis_a000166_R1_H2_R1
