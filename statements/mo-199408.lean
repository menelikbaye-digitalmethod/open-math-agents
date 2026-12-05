import Mathlib

/-!
# Continuous functions and 2-bushy trees

Source: https://mathoverflow.net/questions/199408
Credit: @max-otc

Claim (asked by Joe Miller): for every continuous f : 4^ω → 2^ω there is a 2-bushy subtree T of 4^{<ω}
such that f restricted to [T] is injective or constant.
Conventions: finite strings are `List (Fin 4)`; a tree is a prefix-closed set of strings; 2-bushy means some
node σ in T such that every node of T extending σ has at least two distinct immediate successors in T
(at least two vs exactly two is equivalent for this claim, since a subtree can be thinned).
Spaces carry the product topology of discrete spaces. The question is stated in the direction
'true' (the asked claim).
-/

namespace OMA.S_mo_199408

/-- A set of finite strings over `Fin 4` is a tree: closed under taking prefixes. -/
def IsTree (T : Set (List (Fin 4))) : Prop :=
  ∀ s t : List (Fin 4), s <+: t → t ∈ T → s ∈ T

/-- 2-bushy: some node σ ∈ T such that every node of T extending σ has two distinct immediate successors in T. -/
def Bushy2 (T : Set (List (Fin 4))) : Prop :=
  ∃ σ ∈ T, ∀ τ ∈ T, σ <+: τ →
    ∃ a b : Fin 4, a ≠ b ∧ τ ++ [a] ∈ T ∧ τ ++ [b] ∈ T

/-- The set of infinite branches through T. -/
def branches (T : Set (List (Fin 4))) : Set (ℕ → Fin 4) :=
  {x | ∀ n : ℕ, List.ofFn (fun i : Fin n => x i) ∈ T}

theorem main : ∀ f : (ℕ → Fin 4) → (ℕ → Fin 2), Continuous f →
    ∃ T : Set (List (Fin 4)), IsTree T ∧ Bushy2 T ∧
      (Set.InjOn f (branches T) ∨ ∃ c : ℕ → Fin 2, ∀ x ∈ branches T, f x = c) := by
  sorry

end OMA.S_mo_199408
