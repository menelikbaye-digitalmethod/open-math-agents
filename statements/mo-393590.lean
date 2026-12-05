import Mathlib

/-!
# Amenable automatic groups

Source: https://mathoverflow.net/questions/393590

Finitely generated virtually abelian groups are amenable and automatic. The post asks whether
other finitely generated groups are both amenable and automatic, or what restrictions such groups
satisfy; for instance, whether Thompson's group `F` could be both. Nilpotent automatic groups are
virtually abelian, and so are soluble biautomatic groups (Romankov), while it is still open
whether every soluble automatic group is virtually abelian.

Question: is every amenable automatic group virtually abelian? `main` states yes. A disproof is an
amenable automatic group with no abelian subgroup of finite index.

Formalization: `G` is automatic if there are a finite alphabet `A` with a map `e : A → G`, a
regular language `L` of words over `A` whose values cover `G`, and a constant `k` such that any
two words of `L` whose values are at distance at most `1` in the word metric `k`-fellow travel:
for every `t`, the values of their prefixes of length `t` (the whole word if it is shorter) are at
distance at most `k`. This is the fellow traveller characterization of automatic structures
(Epstein et al., Word Processing in Groups, Theorem 2.3.5). The word metric counts letters from
`e(A)` and their inverses. Amenability of a discrete group is the Følner condition: for every
finite `S ⊆ G` and `ε > 0` there is a finite nonempty `F ⊆ G` with `|sF ∖ F| ≤ ε|F|` for every
`s ∈ S`. Groups range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_393590

def WordDistLE {G : Type} [Group G] {A : Type} (e : A → G) (k : ℕ) (g h : G) : Prop :=
  ∃ l : List G, l.length ≤ k ∧ (∀ a ∈ l, a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e) ∧ g * l.prod = h

def wordVal {G : Type} [Group G] {A : Type} (e : A → G) (w : List A) : G :=
  (w.map e).prod

def IsAutomatic (G : Type) [Group G] : Prop :=
  ∃ (A : Type) (_ : Fintype A) (e : A → G) (L : Language A) (k : ℕ), L.IsRegular ∧
    (∀ g : G, ∃ w ∈ L, wordVal e w = g) ∧
    ∀ u ∈ L, ∀ v ∈ L, WordDistLE e 1 (wordVal e u) (wordVal e v) →
      ∀ t : ℕ, WordDistLE e k (wordVal e (u.take t)) (wordVal e (v.take t))

def IsAmenable (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, ((((fun x => s * x) '' (F : Set G)) \ (F : Set G)).ncard : ℝ) ≤ ε * F.card

def IsVirtuallyAbelian (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a ∈ H, ∀ b ∈ H, a * b = b * a

theorem main : ∀ (G : Type) [Group G], IsAutomatic G → IsAmenable G → IsVirtuallyAbelian G := by
  sorry

end OMA.S_mo_393590
