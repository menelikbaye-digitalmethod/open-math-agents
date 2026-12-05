import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat

namespace OMA.S_mo_249206

/-- A marking is a finite, symmetric generating set without the identity. -/
def IsMarking {G : Type} [Group G] (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = g

noncomputable def wordLength {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n | ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = g ∧ w.length = n}

def geodesics {G : Type} [Group G] (S : Finset G) (g : G) : Set (List G) :=
  {w | (∀ s ∈ w, s ∈ S) ∧ w.prod = g⁻¹ ∧ w.length = wordLength S g⁻¹}

noncomputable def proportion {G : Type} [Group G] (S : Finset G) (g s : G) : ℝ :=
  ↑({w ∈ geodesics S g | w.head? = some s}.ncard) / ↑((geodesics S g).ncard)

def InClassC {G : Type} [Group G] (S : Finset G) : Prop :=
  ∀ g : G, ∃ C : ℝ, 0 < C ∧
    ∀ s ∈ S, ∀ h : G, h ≠ 1 → h ≠ g⁻¹ →
      |proportion S (g * h) s - proportion S h s| ≤ C / ↑(wordLength S h)

/-- The synchronous fellow-traveller definition of an automatic group.
The regular expression is the language of representatives. -/
def Automatic {G : Type} [Group G] : Prop :=
  ∃ S : Finset G, IsMarking S ∧ ∃ L : RegularExpression G, ∃ K : ℕ,
    (∀ w ∈ L.matches', ∀ s ∈ w, s ∈ S) ∧
    (∀ g : G, ∃ w ∈ L.matches', (w : List G).prod = g) ∧
    ∀ u ∈ L.matches', ∀ v ∈ L.matches', ∀ s : G, (s = 1 ∨ s ∈ S) →
      u.prod * s = v.prod → ∀ n : ℕ,
        wordLength S ((u.take n).prod⁻¹ * (v.take n).prod) ≤ K

def PolynomialGrowth {G : Type} [Group G] (S : Finset G) : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, ({g | wordLength S g ≤ n} : Set G).encard ≤ ↑(C * (n + 1)^d)

/-- One automatic group of polynomial growth answers both universality questions
negatively, and two markings of that group give different answers for class C. -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      ∃ S T : Finset G, IsMarking S ∧ IsMarking T ∧ Automatic (G := G) ∧
        PolynomialGrowth S ∧ ¬ InClassC S ∧ InClassC T := by sorry

end OMA.S_mo_249206
