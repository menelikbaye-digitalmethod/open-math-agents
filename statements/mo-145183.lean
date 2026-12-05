import Mathlib

/-! # Cycle classes that are killed by pushing forward from normalization
Source: https://mathoverflow.net/questions/145183

`A` and `B` index the integral k-dimensional subvarieties upstairs and downstairs.
`image a = none` means dimension drop; otherwise `degree a` is the function-field
extension degree. There is no dimension drop for a finite normalization.
`U` and `V` index the principal-divisor data (integral (k+1)-dimensional
subvarieties with a nonzero rational function). The `div` maps give their
principal cycles, and `compat` is the proper pushforward compatibility.
Every downstairs (k+1)-dimensional subvariety having a birational lift
implies the principal-divisor lifting hypothesis by the proper pushforward
formula (the norm is the identity in degree one). Subintegral normalization
also induces a bijection on integral k-dimensional subvarieties with degree one.
-/

namespace OMA.S_mo_145183

noncomputable section

abbrev Cycles (A : Type*) := A →₀ ℤ

def basis {A : Type*} (a : A) : Cycles A := Finsupp.single a 1

def push {A B : Type*} (image : A → Option B) (degree : A → ℕ) :
    Cycles A →+ Cycles B :=
  Finsupp.liftAddHom fun a => match image a with
    | none => 0
    | some b => (Finsupp.singleAddHom b).comp (AddMonoidHom.mulLeft (degree a : ℤ))

def relations {A U : Type*} (div : U → Cycles A) : AddSubgroup (Cycles A) :=
  AddSubgroup.closure (Set.range div)

def geometric {A B : Type*} (image : A → Option B) : AddSubgroup (Cycles A) :=
  AddSubgroup.closure
    ({x | ∃ a, image a = none ∧ x = basis a} ∪
     {x | ∃ a a' b, image a = some b ∧ image a' = some b ∧ x = basis a - basis a'})

def chowPush {A B : Type*} (p : Cycles A →+ Cycles B)
    (R : AddSubgroup (Cycles A)) (S : AddSubgroup (Cycles B))
    (h : R.map p ≤ S) : Cycles A ⧸ R →+ Cycles B ⧸ S :=
  QuotientAddGroup.lift R ((QuotientAddGroup.mk' S).comp p) (by
    intro x hx
    change p x ∈ (QuotientAddGroup.mk' S).ker
    rw [QuotientAddGroup.ker_mk']
    exact h ⟨x, hx, rfl⟩)

theorem main :
    ∀ {A B U V : Type*} (image : A → Option B) (degree : A → ℕ)
      (divUp : U → Cycles A) (divDown : V → Cycles B)
      (compat : (relations divUp).map (push image degree) ≤ relations divDown),
    let p := push image degree
    let R := relations divUp
    let S := relations divDown
    let q := QuotientAddGroup.mk' R
    let F := chowPush p R S compat
    F.ker = (S.comap p).map q ∧
    (F.ker = p.ker.map q ↔ S ⊓ p.range = R.map p) ∧
    ((∀ a b, image a = some b → degree a = 1) →
      (∀ v, ∃ u, p (divUp u) = divDown v) →
      F.ker = (geometric image).map q) ∧
    ((∃ e : A ≃ B, ∀ a, image a = some (e a) ∧ degree a = 1) →
      (∀ v, ∃ u, p (divUp u) = divDown v) → Function.Injective F) := by sorry

end
end OMA.S_mo_145183
