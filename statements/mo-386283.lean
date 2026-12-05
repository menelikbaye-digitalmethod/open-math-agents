import Mathlib

/-!
# Absolute center and autonilpotent $p$-groups

Source: https://mathoverflow.net/questions/386283
Credit: @FransDevelopment

Mandeep Singh asks whether there exists a finite $p$-group $G$ (with $|G| \ge p^5$)
of autonilpotency class $2$ such that $G' = L(G) = \Phi(G)$ is of order $p$, where:
- $G'$ is the commutator subgroup (`commutator G`),
- $\Phi(G)$ is the Frattini subgroup (`frattini G`),
- $L(G) = L_1(G) = \{ g \in G \mid \forall \alpha \in \operatorname{Aut}(G),\; \alpha(g) = g \}$
  is the absolute center,
- $[g, \alpha] = g^{-1} \alpha(g)$ is the autocommutator,
- $[g, \alpha_1, \dots, \alpha_n] = [[g, \alpha_1, \dots, \alpha_{n-1}], \alpha_n]$,
- $L_n(G) = \{ g \in G \mid \forall \alpha_1, \dots, \alpha_n \in \operatorname{Aut}(G),\; [g, \alpha_1, \dots, \alpha_n] = 1 \}$,
- $G$ is autonilpotent of class $n$ if $n$ is the smallest positive natural number with $L_n(G) = G$.

Note: The source defines $L_1(G) = L(G)$ and $L_n(G)$ for $n \ge 2$, so natural-number
class indexing starts at $1$; class $2$ means $L_2(G) = G$ and $L_1(G) \ne G$.
-/

namespace OMA.S_mo_386283

/-- The autocommutator `[g, α] = g⁻¹ * α g` of an element `g` and an automorphism `α`. -/
def autoComm {G : Type*} [Group G] (g : G) (α : MulAut G) : G :=
  g⁻¹ * α g

/-- The iterated autocommutator `[g, α₁, ..., αₙ]` defined left-associatively by
`[g, α₁, ..., αₙ] = [[g, α₁, ..., αₙ₋₁], αₙ]`. -/
def iterAutoComm {G : Type*} [Group G] : G → List (MulAut G) → G
  | g, [] => g
  | g, α :: l => iterAutoComm (autoComm g α) l

/-- The absolute center `L(G) = { g ∈ G | ∀ α ∈ Aut(G), α(g) = g }` as a subgroup of `G`. -/
def absCenter (G : Type*) [Group G] : Subgroup G where
  carrier := { g : G | ∀ α : MulAut G, α g = g }
  one_mem' α := map_one α
  mul_mem' ha hb α := by rw [map_mul, ha α, hb α]
  inv_mem' ha α := by rw [map_inv, ha α]

/-- The `n`-th term `Lₙ(G)` of the upper autocentral series:
elements `g ∈ G` with `[g, α₁, ..., αₙ] = 1` for all `α₁, ..., αₙ ∈ Aut(G)`. -/
def upperAutoCentralSet (G : Type*) [Group G] (n : ℕ) : Set G :=
  { g : G | ∀ l : List (MulAut G), l.length = n → iterAutoComm g l = 1 }

/-- A group `G` is autonilpotent of class `n` (`n ≥ 1`) if `n` is the smallest positive
natural number such that `Lₙ(G) = G`. -/
def IsAutonilpotentOfClass (G : Type*) [Group G] (n : ℕ) : Prop :=
  1 ≤ n ∧ upperAutoCentralSet G n = Set.univ ∧
    ∀ m : ℕ, 1 ≤ m → m < n → upperAutoCentralSet G m ≠ Set.univ

theorem main :
    ∃ (p : ℕ), p.Prime ∧ ∃ (G : Type) (_ : Group G), Finite G ∧
      IsPGroup p G ∧
      p ^ 5 ≤ Nat.card G ∧
      IsAutonilpotentOfClass G 2 ∧
      commutator G = absCenter G ∧
      absCenter G = frattini G ∧
      Nat.card (commutator G) = p := by
  sorry

end OMA.S_mo_386283
