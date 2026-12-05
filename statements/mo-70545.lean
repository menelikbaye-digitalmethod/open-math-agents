import Mathlib
/-! # How to make Reidemeister type moves via singularity theory
https://mathoverflow.net/questions/70545

A precise abstract form of the Cerf-theoretic recipe is recorded here. A
critical diagram is assigned a singularity type, and a classification theorem
supplies a local resolution (normal form) for that type. Excision says that,
near a critical time, the movie is the fixed exterior with that resolution
inserted. The theorem then constructs the corresponding move and chains all
moves. Thus the singularity-to-resolution hypothesis is explicit: a list of
singularities alone is not being mistaken for a proof of the local normal-form
classification. -/
namespace OMA.S_mo_70545

theorem main : ∀ {D P E M : Type} (plug : E → P → D) (model : M → ℝ → P)
    (critical : D → M) (movie : ℝ → D) (n : ℕ) (t : ℕ → ℝ)
    (ht : StrictMono t) (outside : ℕ → E),
    (∀ i ≤ n, IsLocallyConstant (fun s : Set.Ioo (t i) (t (i+1)) => movie s)) →
    (∀ i < n, ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, |u| < r → u ≠ 0 →
      movie (t (i+1) + u) =
        plug (outside i) (model (critical (movie (t (i+1)))) u)) →
    ∀ (s : ℕ → ℝ), (∀ i ≤ n, s i ∈ Set.Ioo (t i) (t (i+1))) →
    ∀ ε : ℝ, 0 < ε →
    Relation.ReflTransGen (fun a b : D => ∃ (e : E) (k : M) (δ : ℝ),
      0 < δ ∧ δ < ε ∧
      a = plug e (model k (-δ)) ∧ b = plug e (model k δ))
      (movie (s 0)) (movie (s n)) := by sorry
end OMA.S_mo_70545
