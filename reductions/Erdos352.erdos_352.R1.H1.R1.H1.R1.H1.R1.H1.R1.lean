import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A common row width and a controlled mesh restrict the differences
between occupied heights, even when the row point sets differ. -/
namespace OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  let rows := fun (S : Finset (ℤ × ℤ)) =>
    ∃ (flip : Bool) (o w g L : ℤ) (Y : Finset ℤ),
      let site := fun (i y : ℤ) => if flip then (y,o+i) else (o+i,y)
      0 < w ∧ 0 < g ∧ 0 < L ∧ g*L ≤ w ∧
      (∀ y ∈ Y, ∀ z ∈ Y, |y-z| ≤ w) ∧
      (∀ y ∈ Y, site w y ∈ S ∧ ∀ j ∈ Set.Icc 0 w, ∃ i ∈ Set.Icc 0 w,
        i ≤ j ∧ j < i+g ∧ site i y ∈ S) ∧
      (S.card:ℤ) ≤ 2*(L+1)*(Y.card:ℤ)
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
        ∀ p ∈ U, ∀ q ∈ U, p ≠ q → 2*(m:ℤ)^2 < |det p q a|) → ¬ rows S → S.card ≤ B*m^2

def H2 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  let rows := fun (S : Finset (ℤ × ℤ)) =>
    ∃ (flip : Bool) (o w g L : ℤ) (Y : Finset ℤ),
      let site := fun (i y : ℤ) => if flip then (y,o+i) else (o+i,y)
      0 < w ∧ 0 < g ∧ 0 < L ∧ g*L ≤ w ∧
      (∀ y ∈ Y, ∀ z ∈ Y, |y-z| ≤ w) ∧
      (∀ y ∈ Y, site w y ∈ S ∧ ∀ j ∈ Set.Icc 0 w, ∃ i ∈ Set.Icc 0 w,
        i ≤ j ∧ j < i+g ∧ site i y ∈ S) ∧
      (S.card:ℤ) ≤ 2*(L+1)*(Y.card:ℤ)
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    rows S → S.card ≤ 32*m^2

theorem main : H1 → H2 → OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  obtain ⟨K,hK,B,rest⟩ := h1
  refine ⟨K,hK,max B 32,?_⟩
  intro m hm S gap high holes uncovered mixed rich fans
  have one := rest m hm S gap high holes uncovered mixed rich fans
  have two := h2 m hm S gap
  by_contra! large
  have no := fun h => large.not_ge ((two h).trans (Nat.mul_le_mul_right _ (le_max_right B 32)))
  exact large.not_ge ((one no).trans (Nat.mul_le_mul_right _ (le_max_left B 32)))

end OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1_H1_R1
