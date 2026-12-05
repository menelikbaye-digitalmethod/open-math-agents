import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-! # The three possibilities for ordinary odd prime divisors below 50000

The dyadic valuation of the binary exponent is seven. The first step records a
local classification, restrictions on the second Fermat cofactor, obstructions
on the odd part of the binary exponent, and the interval for the remaining
ordinary-prime product. The three bound problems distinguish no additional
small ordinary divisor, 16381 alone, and 19423 alone.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1

/-- The local consequences of the nine prescribed ordinary primes and the thin kernel. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z) → (∀p∈F, p∣n) →
    (∀p : ℕ, p.Prime → p∣n → p<5057 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 → a%256=128 →
    ((∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<50000 → r∈insert 16381 (insert 19423 F)) ∧ ¬(16381∣n ∧ 19423∣n)) ∧
    Q∈S ∧ 8∣e Q ∧ (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) ∧ (∀k∈I, ¬k∣a/128) ∧
    1000075670/1000000000 ≤ W ∧ W ≤ 4398379319617/4398046511104

/-- Uniform bound when there are no additional ordinary odd prime divisors below 50000. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    1000075670/1000000000 ≤ W → W ≤ 4398379319617/4398046511104 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<50000 → r∈F) → ¬16381∣n → ¬19423∣n → a≤A

/-- Uniform bound when the additional small ordinary prime divisor is 16381. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    1000075670/1000000000 ≤ W → W ≤ 4398379319617/4398046511104 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<50000 → r∈insert 16381 F) → 16381∣n → ¬19423∣n → a≤A

/-- Uniform bound when the additional small ordinary prime divisor is 19423. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    1000075670/1000000000 ≤ W → W ≤ 4398379319617/4398046511104 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<50000 → r∈insert 19423 F) → ¬16381∣n → 19423∣n → a≤A

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A2, b2⟩ := h2
  obtain ⟨A3, b3⟩ := h3
  obtain ⟨A4, b4⟩ := h4
  refine ⟨max A2 (max A3 A4), ?_⟩
  intro n hn _ S hS size cap _ d3 d5 d7 d19 adm _ _ d31 small d223 d607 d3967 _ thin floor
    d8191 _ res7 pS p16 p64 p128
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  have fd : ∀p∈F, p∣n := by
    intro p mp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at mp
    rcases mp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact d3
    · exact d5
    · exact d7
    · exact d19
    · exact d31
    · exact d223
    · exact d607
    · exact d3967
    · exact d8191
  have bound (z : ℕ) (m : z∈S) := And.intro (floor z m) (size z m).2
  obtain ⟨⟨low, distinct⟩, qS,q8,cases,idx,wl,wu⟩ := h1 n S hn hS floor fd small thin res7
  by_cases x : 16381∣n
  · have y : ¬19423∣n := fun h => distinct ⟨x,h⟩
    apply le_trans (b3 n S hn hS bound fd res7 cap adm thin pS p16 p64 p128 qS q8 cases idx wl wu ?_ x y)
      (le_trans (le_max_left _ _) (le_max_right _ _))
    intro r pr ne dv e lt
    rcases Finset.mem_insert.mp (low r pr ne dv e lt) with eq | rest
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · rcases Finset.mem_insert.mp rest with eq | rf
      · exact (y (eq ▸ dv)).elim
      · exact Finset.mem_insert.mpr (Or.inr rf)
  · by_cases y : 19423∣n
    · apply le_trans (b4 n S hn hS bound fd res7 cap adm thin pS p16 p64 p128 qS q8 cases idx wl wu ?_ x y)
        (le_trans (le_max_right _ _) (le_max_right _ _))
      intro r pr ne dv e lt
      rcases Finset.mem_insert.mp (low r pr ne dv e lt) with eq | rest
      · exact (x (eq ▸ dv)).elim
      · exact rest
    · apply le_trans (b2 n S hn hS bound fd res7 cap adm thin pS p16 p64 p128 qS q8 cases idx wl wu ?_ x y)
        (le_max_left _ _)
      intro r pr ne dv e lt
      rcases Finset.mem_insert.mp (low r pr ne dv e lt) with eq | rest
      · exact (x (eq ▸ dv)).elim
      · rcases Finset.mem_insert.mp rest with eq | rf
        · exact (y (eq ▸ dv)).elim
        · exact rf

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1
