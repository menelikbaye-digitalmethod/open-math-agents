import Mathlib

/-!
# Finitely generated subtowers and the first two inverse limits

Sergey A. Melikhov, *Lim colim versus colim lim. I*, Proposition 3.17.
https://arxiv.org/abs/1809.00023

The inclusion of the union of finitely generated inverse-limit stages into the full limit
is bijective. For the first derived limit, we use the nonabelian orbit model: two
representatives from finite-generation stages in the same ambient orbit already lie in
the same orbit in a common larger finitely generated stage.
-/

namespace OMA.S_arxiv_1809_00023

variable {G : ℕ → Type*} [∀ i, Group (G i)]

structure FGTower (f : ∀ i, G (i + 1) →* G i) where
  sub : ∀ i, Subgroup (G i)
  fg : ∀ i, (sub i).FG
  map_mem : ∀ i {g}, g ∈ sub (i + 1) → f i g ∈ sub i

def Thread (f : ∀ i, G (i + 1) →* G i) :=
  {a : ∀ i, G i // ∀ i, f i (a (i + 1)) = a i}

def Supported {f : ∀ i, G (i + 1) →* G i} (H : FGTower f) (a : ∀ i, G i) : Prop :=
  ∀ i, a i ∈ H.sub i

def LimitFG (f : ∀ i, G (i + 1) →* G i) :=
  {a : Thread f // ∃ H : FGTower f, Supported H a.val}

def Relates (f : ∀ i, G (i + 1) →* G i) (a b x : ∀ i, G i) : Prop :=
  ∀ i, b i = x i * a i * (f i (x (i + 1)))⁻¹

theorem main :
    ∀ (G : ℕ → Type*) [∀ i, Group (G i)] (f : ∀ i, G (i + 1) →* G i),
      Function.Bijective (Subtype.val : LimitFG f → Thread f) ∧
      ∀ (H J : FGTower f) (a b : ∀ i, G i), Supported H a → Supported J b →
        (∃ x, Relates f a b x) →
        ∃ K : FGTower f, (∀ i, H.sub i ≤ K.sub i) ∧ (∀ i, J.sub i ≤ K.sub i) ∧
          ∃ x, Supported K x ∧ Relates f a b x := by
  sorry

end OMA.S_arxiv_1809_00023
