import Mathlib

/-!
# A rotor-routing realization of the bicycle action on spanning trees

Source: https://mathoverflow.net/questions/97282/bicycles-and-spanning-trees-of-graphs
The question requests an interpretation, suggesting groups of trees indexed by bicycles.
This statement specifies one such interpretation using rooted trees and rotor-routing.
Each edge has two distinct opposite darts, so parallel edges and loops are allowed.
Credit: @ihor-sokoliuk
-/

namespace OMA.S_mo_97282

variable {V A : Type*}

def parent (root : V) (src : A → V) (rev : A → A)
    (t : V → Option A) (v : V) : V :=
  (t v).elim root (fun a => src (rev a))

/-- The rotor at each nonroot points along the unique path to the root. -/
def Trees (root : V) (src : A → V) (rev : A → A) :=
  {t : V → Option A // t root = none ∧
    (∀ v, v ≠ root → ∃ a, t v = some a ∧ src a = v) ∧
    ∀ v, ∃ n : ℕ, (parent root src rev t)^[n] v = root}

/-- Rotate once, then move the chip along that dart. At the sink the state is fixed. -/
def step [DecidableEq V] (root : V) (src : A → V) (rev next : A → A)
    (p : V × (V → Option A)) : V × (V → Option A) :=
  if p.1 = root then p else
  match p.2 p.1 with
  | none => p
  | some a => (src (rev (next a)), Function.update p.2 p.1 (some (next a)))

def mark (b : Bool) : ℤ := if b then 1 else 0

/-- The cut degree is counted with positive sign inside the chosen side. -/
def signedCut [Fintype A] [DecidableEq V] (src : A → V) (rev : A → A)
    (s : V → Bool) (v : V) : ℤ :=
  ∑ a : A, if src a = v then mark (s v) - mark (s (src (rev a))) else 0

/-- Taking the side disjoint from the root gives a unique representative of each cut
on a connected graph. The even-degree condition makes it a bicycle. -/
def Bike [Fintype A] [DecidableEq V] (root : V) (src : A → V) (rev : A → A)
    (s : V → Bool) : Prop :=
  s root = false ∧ ∀ v, Even (signedCut src rev s v)

def halfCut [Fintype A] [DecidableEq V] (src : A → V) (rev : A → A)
    (s : V → Bool) : V → ℤ := fun v => signedCut src rev s v / 2

/-- Chip additions act by rotor permutations. Half of each signed bicycle cut acts
freely, with pointwise XOR of cuts acting as composition. Hence its orbits partition
the spanning trees into classes whose cardinality is the number of bicycles. -/
theorem main :
    ∀ (V A : Type*) [Fintype V] [Fintype A] [DecidableEq V]
    (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a) (hpair : ∀ a, rev a ≠ a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b),
    ∃ act : Multiplicative (V → ℤ) →* Equiv.Perm (Trees root src rev),
      (∀ (v : V) (t : Trees root src rev), ∃ n : ℕ,
        (step root src rev next)^[n] (v, t.val) =
          (root, (act (Multiplicative.ofAdd (fun w : V => if w = v then (1 : ℤ) else 0)) t).val)) ∧
      (∀ t u : Trees root src rev, ∃ d : V → ℤ, act (Multiplicative.ofAdd d) t = u) ∧
      (∀ d : V → ℤ, act (Multiplicative.ofAdd (d + d)) = 1 ↔
        ∃ s : V → Bool, Bike root src rev s ∧
          act (Multiplicative.ofAdd d) = act (Multiplicative.ofAdd (halfCut src rev s))) ∧
      (∀ (s : V → Bool), Bike root src rev s → ∀ t : Trees root src rev,
        act (Multiplicative.ofAdd (halfCut src rev s)) t = t ↔ ∀ v, s v = false) ∧
      (∀ (s u : V → Bool), Bike root src rev s → Bike root src rev u →
        Bike root src rev (fun v => xor (s v) (u v)) ∧
        act (Multiplicative.ofAdd (halfCut src rev (fun v => xor (s v) (u v)))) =
          act (Multiplicative.ofAdd (halfCut src rev s)) *
          act (Multiplicative.ofAdd (halfCut src rev u))) := by
  sorry

end OMA.S_mo_97282
