import Mathlib

/-!
# Chord diagrams with the two shortest cyclic distances forbidden

Hauke Reddmann, MathOverflow 264320. For a circle with a positive even
number of vertices, each vertex is incident to one chord; crossings are
allowed. The boundary cycle is distinguished, so rotations and reflections
act on the chord set. The answer below is a coefficient of an explicit
finite product for each symmetry, averaged over the dihedral group.
-/

namespace OMA.S_mo_264320

open scoped Classical Pointwise
noncomputable section

abbrev size (n : ℕ) := 2 * (n + 1)
abbrev V (n : ℕ) := ZMod (size n)
abbrev G (n : ℕ) := DihedralGroup (size n)

def move {m : ℕ} (g : DihedralGroup m) (v : ZMod m) : ZMod m :=
  match g with
  | .r i => i + v
  | .sr i => -i - v

instance circleAction (m : ℕ) : MulAction (DihedralGroup m) (ZMod m) where
  smul := move
  one_smul v := by change (0 : ZMod m) + v = v; simp
  mul_smul g h v := by
    change move (g * h) v = move g (move h v)
    cases g <;> cases h <;> simp [move] <;> abel

/-- An undirected chord is a translate or reflection of {0,d}, where both
arcs between its endpoints have at least three boundary edges. -/
def chords (n : ℕ) : SubMulAction (G n) (Finset (V n)) where
  carrier := {e | ∃ d : V n, 3 ≤ d.val ∧ d.val + 3 ≤ size n ∧
    ∃ g : G n, e = g • ({0,d} : Finset (V n))}
  smul_mem' h := by
    rintro e ⟨d,hl,hr,g,rfl⟩
    exact ⟨d,hl,hr,h*g,(mul_smul h g _).symm⟩

abbrev Chord (n : ℕ) := ↥(chords n)

/-- Every vertex belongs to exactly one chord. -/
def diagrams (n : ℕ) : SubMulAction (G n) (Finset (Chord n)) where
  carrier := {D | ∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val}
  smul_mem' g := by
    have mem_moved {H X : Type} [Group H] [MulAction H X] [DecidableEq X] (g : H) (x : X) (s : Finset X) :
        x ∈ g • s ↔ g⁻¹ • x ∈ s := by
      constructor
      · intro w
        obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp w
        simpa using hy
      · intro w
        exact Finset.mem_smul_finset.mpr ⟨_,w,smul_inv_smul g x⟩
    intro D matchD v
    obtain ⟨e,he,unique⟩ := matchD (g⁻¹ • v)
    refine ⟨g • e, ⟨Finset.smul_mem_smul_finset he.1, (mem_moved g v e.val).mpr he.2⟩, ?_⟩
    intro f hf
    have h : g⁻¹ • f = e := unique _ ⟨(mem_moved g f D).mp hf.1, ?_⟩
    · simpa using congrArg (fun z : Chord n => g • z) h
    · change g⁻¹ • v ∈ g⁻¹ • f.val
      exact Finset.smul_mem_smul_finset hf.2

abbrev Diagram (n : ℕ) := ↥(diagrams n)

def allOnce (n : ℕ) : V n →₀ ℕ := ∑ v : V n, Finsupp.single v 1
def ends {n : ℕ} (e : Chord n) : V n →₀ ℕ := ∑ v ∈ e.val, Finsupp.single v 1

/-- Chords in a fixed diagram must be selected in entire orbits of the given symmetry. -/
def edgeOrbit {n : ℕ} (g : G n) (e : Chord n) : Finset (Chord n) :=
  (MulAction.orbit (Subgroup.zpowers g) e).toFinite.toFinset

def edgeOrbits {n : ℕ} (g : G n) : Finset (Finset (Chord n)) :=
  Finset.univ.image (edgeOrbit g)

/-- The two variables of each chord mark its endpoints; a factor chooses
whether to use its entire orbit. The square-free coefficient covers each
vertex exactly once. -/
def fixedCoefficient {n : ℕ} (g : G n) : ℕ :=
  MvPolynomial.coeff (allOnce n) (∏ O ∈ edgeOrbits g,
    (1 + MvPolynomial.monomial (∑ e ∈ O, ends e) (1 : ℕ)))

theorem main : ∀ n : ℕ, Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) =
    (∑ g : G n, fixedCoefficient g) / (2 * size n) := by
  sorry

end
end OMA.S_mo_264320
