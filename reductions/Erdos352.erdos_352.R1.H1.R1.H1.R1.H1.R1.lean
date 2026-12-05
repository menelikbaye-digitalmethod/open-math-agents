import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R1
import Mathlib

/-! Erdős 352. An unbounded ratio would force large cross determinants between
subsets, large above-target subsets through each pin, and rich collinear
subsets with a common high apex. The cutoff K can be chosen by the solver. -/
namespace OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  let covered := fun (S : Finset (ℤ × ℤ)) =>
    ∃ (o u v : ℤ × ℤ) (w h : ℤ), 0 < w ∧ 0 < h ∧ u.1*v.2-u.2*v.1 ≠ 0 ∧
      let G := Finset.Icc (0 : ℤ × ℤ) (w-1,h-1)
      let P := G.filter fun z => (o.1+z.1*u.1+z.2*v.1,o.2+z.1*u.2+z.2*v.2) ∈ S
      3*G.card ≤ 4*P.card ∧ S.card ≤ 2*P.card
  ∃ K : ℕ, 0 < K ∧ ∃ B : ℕ, ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, 2*(m:ℤ)^2 < det p q r) →
    (∀ (lo hi u v : ℤ × ℤ), |u.1*v.2-u.2*v.1-2*(m:ℤ)^2| ≤ span u →
      let W := Finset.Icc lo hi
      (W.filter (fun x => x+u ∈ W ∧ x+v ∈ W)).card ≤ 3*(W \ S).card) →
    ¬ covered S → 
    (∀ E ⊆ S, ∀ F ⊆ S, S.card^2 ≤ K^2*E.card*F.card →
      ∃ p ∈ E, ∃ q ∈ E, ∃ r ∈ F, ∃ s ∈ F,
        4*(m:ℤ)^2 < |(q.1-p.1)*(s.2-r.2)-(q.2-p.2)*(s.1-r.1)|) →
    (∀ E ⊆ S, S.card ≤ 2*E.card → ∀ a ∈ S,
      ∃ U ⊆ insert a E, a ∈ U ∧ K ≤ U.card ∧
        ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, p ≠ q → p ≠ r → q ≠ r →
          2*(m:ℤ)^2 < |det p q r|) →
    (∀ E ⊆ S, S.card ≤ 2*E.card → ∀ vertical : Bool,
      ∃ a ∈ E, ∃ U ⊆ E, K ≤ U.card ∧
        (∀ p ∈ U, ∀ q ∈ U, if vertical then p.1 = q.1 else p.2 = q.2) ∧
        ∀ p ∈ U, ∀ q ∈ U, p ≠ q → 2*(m:ℤ)^2 < |det p q a|) → S.card ≤ B*m^2

def H2 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    ∀ E ⊆ S, ∀ F ⊆ S,
      (∀ p ∈ E, ∀ q ∈ E, ∀ r ∈ F, ∀ s ∈ F,
        |(q.1-p.1)*(s.2-r.2)-(q.2-p.2)*(s.1-r.1)| ≤ 4*(m:ℤ)^2) →
      E.card*F.card ≤ 64*m^4

def H3 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    ∀ K : ℕ, 1024*(K+1)^2*m^2 < S.card → (∀ E ⊆ S, S.card ≤ 2*E.card → ∀ a ∈ S,
      ∃ U ⊆ insert a E, a ∈ U ∧ K ≤ U.card ∧
        ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, p ≠ q → p ≠ r → q ≠ r →
          2*(m:ℤ)^2 < |det p q r|)

def H4 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    ∀ K : ℕ, 1024*(K+1)^2*m^2 < S.card → (∀ E ⊆ S, S.card ≤ 2*E.card → ∀ vertical : Bool,
      ∃ a ∈ E, ∃ U ⊆ E, K ≤ U.card ∧
        (∀ p ∈ U, ∀ q ∈ U, if vertical then p.1 = q.1 else p.2 = q.2) ∧
        ∀ p ∈ U, ∀ q ∈ U, p ≠ q → 2*(m:ℤ)^2 < |det p q a|)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1.H1 := by
  classical
  intro residual product rich rays
  obtain ⟨K,_,B,close⟩ := residual
  let A := 1024*(K+1)^2
  refine ⟨max A B,?_⟩
  intro m hm S gap high holes uncovered
  by_cases small : S.card ≤ A*m^2
  · exact small.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have big := lt_of_not_ge small
  have scale : 8*K ≤ A := by dsimp [A]; nlinarith [Nat.zero_le (K^2)]
  have size : (8*K)*m^2 < S.card := lt_of_le_of_lt (Nat.mul_le_mul_right _ scale) big
  have sqsize : 64*K^2*m^4 < S.card^2 := by
    nlinarith only [Nat.mul_self_lt_mul_self size]
  apply (Nat.mul_le_mul_right _ (le_max_right A B)).trans'
  apply close m hm S gap high holes uncovered
  · intro E he F hf many
    by_contra! allLow
    have cap := product m hm S gap E he F hf allLow
    have cmp := Nat.mul_le_mul_left (K^2) cap
    nlinarith only [cmp,many,sqsize]
  · exact rich m hm S gap K big
  · exact rays m hm S gap K big

end OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1
