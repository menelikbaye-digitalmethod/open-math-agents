import Mathlib
/-! # Finitely generated groups non-embeddable into L₁(0,1)
https://mathoverflow.net/questions/179005

Taking any known obstruction (in particular the integral Heisenberg group) as input, take its direct product with any finitely generated group. Alphabets are finite symmetric generating sets padded with the identity. -/
namespace OMA.S_mo_179005
noncomputable section
structure Alphabet (G : Type*) [Group G] where
  letters : Set G
  finite : letters.Finite
  unit : 1 ∈ letters
  inverse : ∀ g ∈ letters, g⁻¹ ∈ letters
  generates : ∀ g : G, ∃ w : List G, (∀ a ∈ w, a ∈ letters) ∧ w.prod = g

def wd {G : Type*} [Group G] (S : Set G) (x y : G) : ℕ :=
  sInf {n | ∃ w : List G, (∀ a ∈ w, a ∈ S) ∧ w.prod = x⁻¹ * y ∧ w.length = n}

abbrev LOne := MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
def Embeds {G : Type*} [Group G] (S : Set G) : Prop := ∃ (f : G → LOne) (C : ℝ), 0 < C ∧ ∀ x y, (wd S x y : ℝ) ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * wd S x y

theorem main : ∀ (G H : Type*) [Group G] [Group H] (A : Alphabet G) (B : Alphabet H), ¬ Embeds A.letters → ∃ P : Alphabet (G × H), P.letters = (fun g : G => (g,(1:H))) '' A.letters ∪ (fun h : H => ((1:G),h)) '' B.letters ∧ ¬ Embeds P.letters := by sorry
end
end OMA.S_mo_179005
