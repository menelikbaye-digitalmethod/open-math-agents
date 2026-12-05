import Mathlib

/-!
# A generating Bruhat path with a nonsimple root label
Source: https://mathoverflow.net/questions/370588
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Christoph Mark asks whether a path generating all saturated Bruhat chains
under the Woronowicz symmetrizer must come from a reduced word in simple roots.
Take the longest element of type A₂ and label the positive roots e₀-e₁,
e₁-e₂,e₀-e₂ by 0,1,2. A labeled path multiplies reflections from right
to left, increasing inversion number by one per step. The braid sends
xₐ⊗xᵦ to x_{sₐ(ᵦ)}⊗xₐ with the usual sign on negative roots.

The statement gives a generating path containing the nonsimple label 2.
The last two clauses compare the positive lifts of all permutations of three
tensor positions with all the chains in the complex tensor power. Bazlov's
broader existence conjecture is a separate question.
-/

namespace OMA.S_mo_370588

open scoped TensorProduct

abbrev I := Fin 3

abbrev W := Equiv.Perm I

abbrev Triple := I × I × I

abbrev Term := ℤ × Triple

def pair : I → I × I := ![(0,1),(1,2),(0,2)]

def vector (a k : I) : ℤ := (if k=(pair a).1 then 1 else 0) - (if k=(pair a).2 then 1 else 0)

def refl (a : I) : W := Equiv.swap (pair a).1 (pair a).2

def simple (a : I) : Prop := a=0 ∨ a=1

instance : DecidablePred simple := fun a => inferInstanceAs (Decidable (a=0 ∨ a=1))

def length (w : W) : ℕ := (Finset.univ.filter (fun p : I × I => p.1 < p.2 ∧ w p.2 < w p.1)).card

def target : W := Equiv.swap 0 2

def path (p : Triple) : Prop :=
  let x := refl p.2.2
  let y := refl p.2.1 * x
  let z := refl p.1 * y
  length x=1 ∧ length y=2 ∧ length z=3 ∧ z=target

instance (p : Triple) : Decidable (path p) := by unfold path; infer_instance

def action (a b : I) : ℤ × I :=
  let x := refl a (pair b).1
  let y := refl a (pair b).2
  let t : I := if min x y=0 then (if max x y=1 then 0 else 2) else 1
  (if x<y then 1 else -1,t)

def braid₁ (x : Term) : Term :=
  let r := action x.2.1 x.2.2.1
  (x.1*r.1,r.2,x.2.1,x.2.2.2)

def braid₂ (x : Term) : Term :=
  let r := action x.2.2.1 x.2.2.2
  (x.1*r.1,x.2.1,r.2,x.2.2.1)

def word (ws : List Bool) (p : Term) : Term :=
  ws.foldr (fun b v => if b then braid₂ v else braid₁ v) p

def lifts : List (List Bool) :=
  [[],[false],[true],[false,true],[true,false],[false,true,false]]

def perm (ws : List Bool) : W := (ws.map (fun b => if b then refl 1 else refl 0)).prod

def coefficient (p j : Triple) : ℤ :=
  ((lifts.map fun w =>
    let t := word w (1,p)
    if t.2 = j then t.1 else 0)).sum

def generating (p : Triple) : Prop :=
  path p ∧ ∀ j : Triple, coefficient p j = if path j then 1 else 0

instance (p : Triple) : Decidable (generating p) := by unfold generating; infer_instance

def witness : Triple := (0,2,1)

def chains : List Triple := [(0,2,1),(1,0,1),(1,2,0),(0,1,0)]

abbrev V := I → ℂ

abbrev T := V ⊗[ℂ] (V ⊗[ℂ] V)

noncomputable def rootBasis : Module.Basis I ℂ V := Pi.basisFun ℂ I

noncomputable def tensorBasis : Module.Basis Triple ℂ T :=
  rootBasis.tensorProduct (rootBasis.tensorProduct rootBasis)

noncomputable def value (t : Term) : T := (t.1 : ℂ) • tensorBasis t.2

noncomputable def braided (s : Bool) : T →ₗ[ℂ] T :=
  tensorBasis.constr ℂ (fun t => value (if s then braid₂ (1,t) else braid₁ (1,t)))

noncomputable def braidWord : List Bool → (T →ₗ[ℂ] T)
  | [] => LinearMap.id
  | s :: ss => (braided s).comp (braidWord ss)

theorem main :
    (∃ p : Triple, generating p ∧ ¬ (simple p.1 ∧ simple p.2.1 ∧ simple p.2.2)) ∧
    (lifts.map (fun w => braidWord w (tensorBasis witness))).sum =
      (chains.map (fun t => tensorBasis t)).sum ∧
    (∀ p : Triple, path p ↔ p ∈ chains) := by
  sorry

end OMA.S_mo_370588
