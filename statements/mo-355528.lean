import Mathlib

/-! Group law in the universal central extension of Thompson's group T
https://mathoverflow.net/questions/355528 -/
namespace OMA.S_mo_355528

abbrev L := ℤ × ℤ

def Cohom {T K : Type*} [Group T] [AddCommGroup K] (v w : T → T → K) : Prop :=
  ∃ b : T → K, ∀ x y, v x y = w x y + (b x + b y - b (x*y))

def Coc {T K : Type*} [Group T] [AddCommGroup K] (v : T → T → K) : Prop :=
  ∀ x y z, v x y + v (x*y) z = v y z + v x (y*z)

def push {T K : Type*} [AddCommGroup K] (f : L →+ K) (v : T → T → L) := fun x y => f (v x y)

/-- T is used through the supplied cohomological facts: its universal class
with kernel H₂ identified with a rank-two lattice, and its integral basis eu, α.
The basis condition is expressed by unique integral linear combinations
(equivalently unique homomorphisms out of the coordinate lattice). -/
theorem main : ∀ (T : Type*) [Group T] (φ : T → T → L) (Eu A : T → T → ℤ),
    Coc φ → Coc Eu → Coc A →
    (∀ (v : T → T → ℤ), Coc v → ∃! f : L →+ ℤ, Cohom v (push f φ)) →
    (∀ (v : T → T → ℤ), Coc v → ∃! f : L →+ ℤ,
      Cohom v (push f (fun x y => (Eu x y, A x y)))) →
    ∃ e : L ≃+ L, Cohom (fun x y => (Eu x y, A x y)) (push e.toAddMonoidHom φ) := by sorry
end OMA.S_mo_355528
