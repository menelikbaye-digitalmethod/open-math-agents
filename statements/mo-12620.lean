import Mathlib

/-!
# Restricting Cayley graph symmetries to a ball

MathOverflow question 12620, https://mathoverflow.net/questions/12620, and answer 12637.
Generator-preserving group automorphisms restrict to isometries of each identity-centered
word-metric ball. For positive integral radius, the ball contains the generating set, so
the restriction is faithful. In particular, an asymmetric ball rules out any nonidentity
group automorphism preserving the generating set.
-/

namespace OMA.S_mo_12620

/-- A closed ball with the distance inherited from the full Cayley graph. -/
def CayleyBall {G : Type*} [Group G] (S : Set G) (n : ℕ) :=
  {g : G // (SimpleGraph.mulCayley S).edist 1 g ≤ n}

theorem main :
    ∀ (G : Type*) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    ∀ (n : ℕ), 0 < n →
      ∃ restrict : {φ : G ≃* G // ∀ g, φ g ∈ S ↔ g ∈ S} ↪ Equiv.Perm (CayleyBall S n),
        ∀ φ, (∀ x : CayleyBall S n, (restrict φ x).val = φ.val x.val) ∧
          ∀ x y : CayleyBall S n,
            (SimpleGraph.mulCayley S).edist (restrict φ x).val (restrict φ y).val =
              (SimpleGraph.mulCayley S).edist x.val y.val := by
  sorry

end OMA.S_mo_12620
