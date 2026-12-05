import Mathlib

open scoped BigOperators
open Finset

namespace OMA.S_mo_10864

abbrev Index (a b : ℕ) := Option (Fin a ⊕ Fin b)
abbrev Coord (a b : ℕ) := Index a b × Bool
abbrev Point (a b : ℕ) := Coord a b → Fin (a+b+2)
abbrev Label (a b : ℕ) := Index a b → Bool

def budget (a b : ℕ) : ℕ := a+b+1

def mass {a b : ℕ} (x : Point a b) : ℕ := ∑ i, (x i).val

def support {a b : ℕ} (x : Point a b) : Finset (Coord a b) :=
  Finset.univ.filter (fun i ↦ 0 < (x i).val)

def lattice (a b : ℕ) : Finset (Point a b) :=
  Finset.univ.filter (fun x ↦ mass x ≤ budget a b)

def hidden {a b : ℕ} (s : Label a b) : Finset (Coord a b) :=
  Finset.univ.image (fun i ↦ (i,s i))

def exposed {a b : ℕ} (s : Label a b) (x : Point a b) : Prop :=
  mass x = budget a b ∧ support x ⊆ hidden s ∧ a+1 ≤ (support x).card

instance {a b : ℕ} (s : Label a b) (x : Point a b) : Decidable (exposed s x) := by
  unfold exposed
  infer_instance

def exposedSet {a b : ℕ} (s : Label a b) : Finset (Point a b) :=
  (lattice a b).filter (exposed s)

def fan {a b : ℕ} : Finset (Option (Finset (Coord a b))) :=
  insert none ((Finset.univ.filter (fun s : Finset (Coord a b) ↦ s.card < a+1)).image some)

noncomputable def affine {a b : ℕ} (ε : ℝ) (s : Option (Finset (Coord a b)))
    (x : Coord a b → ℝ) : ℝ :=
  match s with
  | none => ε
  | some S => (∑ i ∈ S, x i) - (budget a b : ℝ) + 1

noncomputable def baseExtension {a b : ℕ} (ε : ℝ) (x : Coord a b → ℝ) : ℝ :=
  (fan (a := a) (b := b)).sup' (Finset.insert_nonempty _ _) (fun s ↦ affine ε s x)

noncomputable def hiddenExtension {a b : ℕ} (ε : ℝ) (s : Label a b)
    (x : Coord a b → ℝ) : ℝ :=
  max (baseExtension ε x) (affine ε (some (hidden s)) x)

noncomputable def realPoint {a b : ℕ} (x : Point a b) (i : Coord a b) : ℝ := (x i).val

noncomputable def baseWeight {a b : ℕ} (ε : ℝ) (x : Point a b) : ℝ :=
  if x ∈ lattice a b then baseExtension ε (realPoint x) else ε

noncomputable def hiddenWeight {a b : ℕ} (ε : ℝ) (s : Label a b) (x : Point a b) : ℝ :=
  if x ∈ lattice a b then hiddenExtension ε s (realPoint x) else ε

noncomputable def targetMass {a b : ℕ} (ε : ℝ) (s : Label a b) : ℝ :=
  (∑ x ∈ exposedSet s, hiddenWeight ε s x) / ∑ x ∈ lattice a b, hiddenWeight ε s x

noncomputable def remainderBound (a b : ℕ) (ε : ℝ) : ℝ :=
  (1 + 2 * budget a b * (budget a b + 1) : ℝ)^(a+1) +
    ((budget a b + 1):ℝ)^(2 * budget a b) * ε

structure Sampler (X : Type) (Q : ℕ) where
  query : (n : ℕ) → (Fin n → ℝ) → X
  finish : (Fin Q → ℝ) → X

def transcript {X : Type} {Q : ℕ} (A : Sampler X Q) (w : X → ℝ) :
    (n : ℕ) → Fin n → ℝ
  | 0 => Fin.elim0
  | n+1 => Fin.snoc (transcript A w n) (w (A.query n (transcript A w n)))

def run {X : Type} {Q : ℕ} (A : Sampler X Q) (w : X → ℝ) : X :=
  A.finish (transcript A w Q)

noncomputable def success {a b Q : ℕ} {R : Type} [Fintype R]
    (p : R → ℝ) (A : R → Sampler (Point a b) Q) (ε : ℝ) (s : Label a b) : ℝ :=
  ∑ r, p r * (if exposed s (run (A r) (hiddenWeight ε s)) then 1 else 0)

theorem main : (∀ a b (ε : ℝ), 0 < ε → ε < 1 →
    ConvexOn ℝ Set.univ (baseExtension (a := a) (b := b) ε) ∧
    (∀ s : Label a b, ConvexOn ℝ Set.univ (hiddenExtension ε s)) ∧
    (∀ x y : Coord a b → ℝ,
      |baseExtension ε x - baseExtension ε y| ≤ ∑ i, |x i-y i| ∧
      ∀ s : Label a b, |hiddenExtension ε s x - hiddenExtension ε s y| ≤ ∑ i, |x i-y i|) ∧
    (∀ (s : Label a b) (x : Point a b),
      ε ≤ hiddenWeight ε s x ∧
      (exposed s x → hiddenWeight ε s x = 1) ∧
      (¬ exposed s x → hiddenWeight ε s x = baseWeight ε x)) ∧
    (∀ s : Label a b, (2:ℝ)^b / (2^b + remainderBound a b ε) ≤ targetMass ε s) ∧
    (∀ (Q : ℕ) {R : Type} [Fintype R]
      (p : R → ℝ) (A : R → Sampler (Point a b) Q),
      (∀ r, 0 ≤ p r) → (∑ r, p r) = 1 →
      ∃ s : Label a b, success p A ε s ≤ ((Q:ℝ)+1) / 2^(a+1))) ∧
    (∀ C d : ℕ, ∃ (a b : ℕ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      (∀ s : Label a b, (3/4:ℝ) ≤ targetMass ε s) ∧
      ∀ (Q : ℕ) {R : Type} [Fintype R]
        (p : R → ℝ) (A : R → Sampler (Point a b) Q),
        Q ≤ C * (2*budget a b+1)^d →
        (∀ r, 0 ≤ p r) → (∑ r, p r) = 1 →
        ∃ s : Label a b, success p A ε s ≤ 1/4) := by
  sorry

end OMA.S_mo_10864

