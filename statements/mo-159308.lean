import Mathlib

/-!
# Centralizers of elements in HNN extensions

Source: https://mathoverflow.net/questions/159308 (bemihai, 4 March 2014)
Credit: @sobrien032

Question (MathOverflow 159308, bemihai, 2014). Let `G` be a (countable) group, `H < G` a proper
subgroup and `θ : H → G` an injective group homomorphism such that `θ(H) ≠ G`. Consider the HNN
extension `Γ = ⟨G, t | t H t⁻¹ = θ(H)⟩`. If `H` and `θ(H)` are malnormal in `Γ`, then the
centralizer of a nontrivial element in `Γ` is either infinite cyclic or it is in a conjugate of
`G`. The question asks:

> Is it sufficient to assume that $H$ and $\theta(H)$ are malnormal in $G$ ? (eventually
> replacing cyclic by virtually cyclic ?)

`main` states the affirmative answer: malnormality of `H` and `θ(H)` in `G` suffices for the
conclusion as stated ("infinite cyclic or in a conjugate of `G`"), or at least for the weakened
conclusion of the parenthetical ("virtually cyclic or in a conjugate of `G`"). "Eventually" is
read as "possibly, if need be" (French "éventuellement"): the question asks whether the weaker
hypothesis suffices, if necessary after weakening the conclusion, so its affirmative answer is
this disjunction. A proof of `main` answers the question yes (at least in its weakened form); a
disproof shows that malnormality in `G` suffices for neither version.

Definitions and conventions:
* `G : Type` with `[Group G] [Countable G]`: the question's "(countable)" group. Working in
  `Type` loses nothing, since every countable group is isomorphic to a group in `Type`.
* `H : Subgroup G` with `H ≠ ⊤` (proper); `θ : H →* G` with `Function.Injective θ`; `θ(H)` is
  `θ.range`, and `θ.range ≠ ⊤` is the hypothesis `θ(H) ≠ G`.
* `Γ` is Mathlib's `HNNExtension G H θ.range (MonoidHom.ofInjective hθ)`, the HNN extension for
  the isomorphism `H ≃* θ(H)` induced by `θ`. In Mathlib the stable letter `HNNExtension.t`
  satisfies `t * of h * t⁻¹ = of (θ h)` for `h ∈ H` (`HNNExtension.equiv_eq_conj`), which is the
  relation `t H t⁻¹ = θ(H)`. The base group `G` sits in `Γ` through the canonical homomorphism
  `HNNExtension.of : G →* Γ` (injective, `HNNExtension.of_injective`).
* `IsMalnormal K` (Mathlib has no such notion) is the standard definition: `K ∩ g K g⁻¹ = {1}`
  for every `g ∉ K`, written elementwise as: `g ∉ K`, `k ∈ K` and `g * k * g⁻¹ ∈ K` force
  `k = 1`. Malnormality is assumed in `G` (not in `Γ`), as the question asks.
* The centralizer of `γ ∈ Γ` is Mathlib's `Subgroup.centralizer {γ}` (in `Γ`), for every
  nontrivial `γ` (`γ ≠ 1`).
* "Infinite cyclic" (`IsInfiniteCyclic`): the centralizer, as a group, is cyclic and infinite.
* "Virtually cyclic" (`IsVirtuallyCyclic`): it has a cyclic subgroup of finite index, in the
  style of Mathlib's `Group.IsVirtuallyNilpotent`. This is the standard meaning (finite groups
  count). Keeping the word "infinite" (reading "infinite virtually cyclic") changes nothing: a
  finite subgroup of an HNN extension fixes a vertex of the Bass–Serre tree, so it lies in a
  conjugate of `G`, and a finite centralizer always satisfies the second alternative.
* "It is in a conjugate of `G`": there is `g ∈ Γ` with every element of the centralizer of the
  form `g * of y * g⁻¹` (`y ∈ G`), i.e. the centralizer is contained in `g G g⁻¹` (equality
  allowed).
* `MalnormalInBaseSuffices P` is the claim of the question with "infinite cyclic" replaced by a
  property `P` of groups; `main` is its disjunction for `P = IsInfiniteCyclic` (the question as
  stated) and `P = IsVirtuallyCyclic` (the parenthetical). Since an infinite cyclic group is
  virtually cyclic, the disjunction is equivalent to its second disjunct; both are written out
  so that each version of the question can be read off.
* Not stated: the background fact that malnormality in `Γ` suffices (it is quoted in the
  question as known, not asked).
-/

namespace OMA.S_mo_159308

/-- `K` is malnormal in `G`: `K ∩ g K g⁻¹ = {1}` for every `g ∉ K`. -/
def IsMalnormal {G : Type*} [Group G] (K : Subgroup G) : Prop :=
  ∀ g : G, g ∉ K → ∀ k ∈ K, g * k * g⁻¹ ∈ K → k = 1

/-- A group is infinite cyclic. -/
def IsInfiniteCyclic (K : Type) [Group K] : Prop :=
  IsCyclic K ∧ Infinite K

/-- A group is virtually cyclic: it has a cyclic subgroup of finite index. -/
def IsVirtuallyCyclic (K : Type) [Group K] : Prop :=
  ∃ N : Subgroup K, IsCyclic N ∧ N.FiniteIndex

/-- Malnormality of `H` and `θ(H)` in `G` suffices for the conclusion with property `P` in place
of "infinite cyclic": for every countable group `G`, proper subgroup `H`, injective homomorphism
`θ : H →* G` with `θ(H) ≠ G` and `H`, `θ(H)` malnormal in `G`, the centralizer in the HNN
extension `Γ = ⟨G, t | t H t⁻¹ = θ(H)⟩` of every nontrivial element has property `P` or is
contained in a conjugate `g G g⁻¹` of `G`. -/
def MalnormalInBaseSuffices (P : (K : Type) → [Group K] → Prop) : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (θ : H →* G)
    (hθ : Function.Injective θ), H ≠ ⊤ → θ.range ≠ ⊤ → IsMalnormal H → IsMalnormal θ.range →
    ∀ γ : HNNExtension G H θ.range (MonoidHom.ofInjective hθ), γ ≠ 1 →
      P (Subgroup.centralizer {γ}) ∨
        ∃ g : HNNExtension G H θ.range (MonoidHom.ofInjective hθ),
          ∀ x ∈ Subgroup.centralizer {γ}, ∃ y : G, x = g * HNNExtension.of y * g⁻¹

/-- Malnormality of `H` and `θ(H)` in `G` suffices: the centralizer of every nontrivial element
of the HNN extension is infinite cyclic or lies in a conjugate of `G`, or at least (replacing
cyclic by virtually cyclic) it is virtually cyclic or lies in a conjugate of `G`. -/
theorem main :
    MalnormalInBaseSuffices IsInfiniteCyclic ∨ MalnormalInBaseSuffices IsVirtuallyCyclic := by
  sorry

end OMA.S_mo_159308
