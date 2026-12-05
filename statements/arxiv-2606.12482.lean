import Mathlib

/-!
# Pushforward of a crossed-module cocycle

Ali Khalili Samani, *Categorical Hopf map*, Lemma 5.2 and Definition 2.16.
https://arxiv.org/abs/2606.12482

A principal categorical bundle is presented by its crossed-module cocycle
on an open cover. The induced homomorphisms on objects and kernel arrows
send its two transition maps to a cocycle on the same cover. This uses
continuous transition maps and homomorphisms in the topological setting.
-/

namespace OMA.S_arxiv_2606_12482

structure CrossedModule (G H : Type*) [Group G] [Group H] where
  boundary : H →* G
  action : G →* MulAut H
  equivariance : ∀ g h, boundary (action g h) = g * boundary h * g⁻¹
  peiffer : ∀ h k, action (boundary h) k = h * k * h⁻¹

def IsCocycle {X I G H : Type*} [Group G] [Group H]
    (M : CrossedModule G H) (W : I → Set X)
    (g : ∀ i j, ↥(W i ∩ W j) → G)
    (h : ∀ i j k, ↥(W i ∩ W j ∩ W k) → H) : Prop :=
  (∀ i x (hi : x ∈ W i), g i i ⟨x, hi, hi⟩ = 1) ∧
  (∀ i j k x (hi : x ∈ W i) (hj : x ∈ W j) (hk : x ∈ W k),
    M.boundary (h i j k ⟨x, ⟨hi, hj⟩, hk⟩) * g i j ⟨x, hi, hj⟩ *
      g j k ⟨x, hj, hk⟩ = g i k ⟨x, hi, hk⟩) ∧
  (∀ i j x (hi : x ∈ W i) (hj : x ∈ W j),
    h i j j ⟨x, ⟨hi, hj⟩, hj⟩ = 1 ∧ h j j i ⟨x, ⟨hj, hj⟩, hi⟩ = 1) ∧
  (∀ i j k l x (hi : x ∈ W i) (hj : x ∈ W j) (hk : x ∈ W k) (hl : x ∈ W l),
    h i j k ⟨x, ⟨hi, hj⟩, hk⟩ * h i k l ⟨x, ⟨hi, hk⟩, hl⟩ =
      h i j l ⟨x, ⟨hi, hj⟩, hl⟩ * M.action (g i j ⟨x, hi, hj⟩) (h j k l ⟨x, ⟨hj, hk⟩, hl⟩))

theorem main :
    ∀ {X I G H G' H' : Type} [TopologicalSpace X]
      [Group G] [Group H] [Group G'] [Group H']
      [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace G'] [TopologicalSpace H']
      (M : CrossedModule G H) (M' : CrossedModule G' H')
      (W : I → Set X), (∀ i, IsOpen (W i)) → (⋃ i, W i) = Set.univ →
      ∀ (g : ∀ i j, C(↥(W i ∩ W j), G)) (h : ∀ i j k, C(↥(W i ∩ W j ∩ W k), H))
        (F₀ : G →* G') (F₁ : H →* H') (c₀ : Continuous F₀) (c₁ : Continuous F₁),
        (∀ v, F₀ (M.boundary v) = M'.boundary (F₁ v)) →
        (∀ a v, F₁ (M.action a v) = M'.action (F₀ a) (F₁ v)) →
        IsCocycle M W (fun i j => g i j) (fun i j k => h i j k) →
        IsCocycle M' W
          (fun i j => (ContinuousMap.comp ⟨F₀, c₀⟩ (g i j) : C(_, G')))
          (fun i j k => (ContinuousMap.comp ⟨F₁, c₁⟩ (h i j k) : C(_, H'))) := by
  sorry

end OMA.S_arxiv_2606_12482
