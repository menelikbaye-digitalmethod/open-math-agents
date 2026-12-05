import Mathlib

namespace OMA.S_mo_474695

universe u v w

/-- Truth functions on propositions represent Boolean operations by propositional extensionality. -/
abbrev Connectives := (n : ℕ) → Set ((Fin n → Prop) → Prop)

structure Clone where
  ops : Connectives
  proj : ∀ {n} (i : Fin n), (fun p => p i) ∈ ops n
  comp : ∀ {m n} {f : (Fin m → Prop) → Prop} {g : Fin m → (Fin n → Prop) → Prop},
    f ∈ ops m → (∀ i, g i ∈ ops n) → (fun p => f (fun i => g i p)) ∈ ops n

/-- Relations realized by first-order formulas with the given connectives. The right-hand
summand of the term variables supplies named parameters from the structure. -/
inductive Definable (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M]
    (ops : Connectives) : (ι : Type) → ((ι → M) → Prop) → Prop
  | equal {ι} (s t : L.Term (ι ⊕ M)) :
      Definable L M ops ι (fun x => s.realize (Sum.elim x id) = t.realize (Sum.elim x id))
  | rel {ι n} (r : L.Relations n) (ts : Fin n → L.Term (ι ⊕ M)) :
      Definable L M ops ι
        (fun x => FirstOrder.Language.Structure.RelMap r (fun i => (ts i).realize (Sum.elim x id)))
  | connective {ι n} (f : (Fin n → Prop) → Prop) (hf : f ∈ ops n)
      (r : Fin n → (ι → M) → Prop) (hr : ∀ i, Definable L M ops ι (r i)) :
      Definable L M ops ι (fun x => f (fun i => r i x))
  | ex {ι} {r : (Option ι → M) → Prop} (hr : Definable L M ops (Option ι) r) :
      Definable L M ops ι (fun x => ∃ a : M, r (fun i => i.elim a x))
  | all {ι} {r : (Option ι → M) → Prop} (hr : Definable L M ops (Option ι) r) :
      Definable L M ops ι (fun x => ∀ a : M, r (fun i => i.elim a x))

def IsStrong (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] (ops : Connectives) : Prop :=
  ∀ (n : ℕ) (r : (Fin n → M) → Prop),
    Definable L M (fun _ => Set.univ) (Fin n) r → Definable L M ops (Fin n) r

/-- The operations common to every strong clone for the structure. -/
def common (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] : Connectives :=
  fun n => {f | ∀ C : Clone, IsStrong L M C.ops → f ∈ C.ops n}

/-- Source: https://mathoverflow.net/questions/474695 (Noah Schweber).
Need the intersection of all M-strong Boolean clones always be M-strong? -/
theorem main : ∀ (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M],
    IsStrong L M (common L M) := by
  sorry

end OMA.S_mo_474695
