import Mathlib
/-! # Do presheaf toposes satisfy the full fan theorem?
https://mathoverflow.net/questions/450324

Use the site for the presheaf topos: the base category with the bottom Grothendieck topology. `LocalNat` is the covering-sieve clause for an existential over the natural numbers. Streams restrict unchanged: a stagewise element of the internal function object from constant ℕ to constant Bool specifies its function at the identity arrow, and naturality prescribes that same function at each incoming arrow. An arbitrary generalized subset of finite words at `c` specifies one sieve (its truth value) per word; there is no decidability assumption.
-/
namespace OMA.S_mo_450324
open CategoryTheory
universe u v
def LocalNat {C : Type u} [Category.{v} C] (c : C)
    (P : ∀ {d : C}, (d ⟶ c) → ℕ → Prop) : Prop :=
  ∃ S : Sieve c, S ∈ (⊥ : GrothendieckTopology C) c ∧
    ∀ {d : C} (f : d ⟶ c), S.arrows f → ∃ n, P f n

theorem main : ∀ (C : Type u) [Category.{v} C] (c : C)
    (B : (n : ℕ) → (Fin n → Bool) → Sieve c),
    (∀ {d : C} (f : d ⟶ c) (a : ℕ → Bool), LocalNat d
      (fun g n => (B n (fun i => a i)).arrows (g ≫ f))) →
    LocalNat c (fun f N => ∀ {e : C} (g : e ⟶ _) (a : ℕ → Bool),
      LocalNat e (fun h n => n ≤ N ∧ (B n (fun i => a i)).arrows (h ≫ g ≫ f))) := by sorry
end OMA.S_mo_450324
