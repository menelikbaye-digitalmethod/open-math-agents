import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1
import Mathlib

/-! Split the mixed-area problem according to whether a three-quarters-full
affine rectangle contains at least half the sites of the cloud. -/
namespace OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1

def H1 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  let covered := fun (S : Finset (ℤ × ℤ)) =>
    ∃ (o u v : ℤ × ℤ) (w h : ℤ), 0 < w ∧ 0 < h ∧ u.1*v.2-u.2*v.1 ≠ 0 ∧
      let G := Finset.Icc (0 : ℤ × ℤ) (w-1,h-1)
      let P := G.filter fun z => (o.1+z.1*u.1+z.2*v.1,o.2+z.1*u.2+z.2*v.2) ∈ S
      3*G.card ≤ 4*P.card ∧ S.card ≤ 2*P.card
  ∃ B : ℕ, ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, 2*(m:ℤ)^2 < det p q r) →
    (∀ (lo hi u v : ℤ × ℤ), |u.1*v.2-u.2*v.1-2*(m:ℤ)^2| ≤ span u →
      let W := Finset.Icc lo hi
      (W.filter (fun x => x+u ∈ W ∧ x+v ∈ W)).card ≤ 3*(W \ S).card) →
    ¬ covered S → S.card ≤ B*m^2

def H2 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  let covered := fun (S : Finset (ℤ × ℤ)) =>
    ∃ (o u v : ℤ × ℤ) (w h : ℤ), 0 < w ∧ 0 < h ∧ u.1*v.2-u.2*v.1 ≠ 0 ∧
      let G := Finset.Icc (0 : ℤ × ℤ) (w-1,h-1)
      let P := G.filter fun z => (o.1+z.1*u.1+z.2*v.1,o.2+z.1*u.2+z.2*v.2) ∈ S
      3*G.card ≤ 4*P.card ∧ S.card ≤ 2*P.card
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    covered S → S.card ≤ 3072*m^2

theorem main : H1 → H2 → OMA.R_Erdos352_erdos_352_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  obtain ⟨B,residual⟩ := h1
  refine ⟨max B 3072,?_⟩
  intro m hm S avoid high holes
  have rest := residual m hm S avoid high holes
  have hit := h2 m hm S avoid
  by_contra! large
  have no := fun cov => large.not_ge ((hit cov).trans (Nat.mul_le_mul_right _ (le_max_right B 3072)))
  exact large.not_ge ((rest no).trans (Nat.mul_le_mul_right _ (le_max_left B 3072)))

end OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1
