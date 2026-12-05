import Mathlib

/-!
# Is a Wick rotatable spacetime necessarily strongly causal?

Source: https://mathoverflow.net/questions/462304 (Bastam Tajik)
Credit: @aishiker

We state the 3+1 dimensional question for a standard Wick rotation to a
positive-definite slice, as in Helleland and Hervik, *Wick rotations and
real GIT* (https://arxiv.org/abs/1703.04576). In this case the Riemannian
tangent real form itself serves as the Euclidean member of the compatible triple.
-/

open scoped Manifold ContDiff

noncomputable section

namespace OMA.S_mo_462304

abbrev E (K : Type) (n : ℕ) := Fin n → K
abbrev I (K : Type) [NontriviallyNormedField K] (n : ℕ) := 𝓘(K, E K n)

structure Mfd (K : Type) [NontriviallyNormedField K] (n : ℕ) (k : ℕ∞ω) where
  X : Type
  [top : TopologicalSpace X]
  [charts : ChartedSpace (E K n) X]
  [reg : IsManifold (I K n) k X]
  [sep : T2Space X]
  [count : SecondCountableTopology X]
  [conn : ConnectedSpace X]

section
variable {K : Type} [NontriviallyNormedField K] {n : ℕ} {k : ℕ∞ω} (M : Mfd K n k)

instance : TopologicalSpace M.X := M.top
instance : ChartedSpace (E K n) M.X := M.charts
instance : IsManifold (I K n) k M.X := M.reg
instance : T2Space M.X := M.sep
instance : SecondCountableTopology M.X := M.count
instance : ConnectedSpace M.X := M.conn
end

structure Metric {K : Type} [NontriviallyNormedField K] {n : ℕ} {k : ℕ∞ω}
    (M : Mfd K n k) where
  g : (x : M.X) → TangentSpace (I K n) x →L[K] TangentSpace (I K n) x →L[K] K
  symm : ∀ x v w, g x v w = g x w v
  nd : ∀ x v, (∀ w, g x v w = 0) → v = 0
  regular : ∀ (p : M.X) (v w : E K n),
    let c := chartAt (E K n) p
    let D := mfderiv (I K n) (I K n) c.symm
    ContDiffOn K k (fun a => g (c.symm a) (D a v) (D a w)) c.target

abbrev R4 := Mfd ℝ 4 ∞

/-- A `(3+1)`-dimensional connected, Hausdorff, second-countable smooth time-oriented spacetime. -/
structure Space where
  P : R4
  m : Metric P
  T : (x : P.X) → TangentSpace (I ℝ 4) x
  smoothT : ContMDiff (I ℝ 4) ((I ℝ 4).prod (I ℝ 4)) ∞
    (fun x => (⟨x, T x⟩ : TangentBundle (I ℝ 4) P.X))
  timelike : ∀ x, m.g x (T x) (T x) < 0
  spaceLike : ∀ x v, v ≠ 0 → m.g x (T x) v = 0 → 0 < m.g x v v

def futureTimelike (S : Space) (c : ℝ → S.P.X) (s : ℝ) : Prop :=
  let v := mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) c s 1
  S.m.g (c s) v v < 0 ∧ S.m.g (c s) (S.T (c s)) v < 0

def chronoBefore (S : Space) (p q : S.P.X) : Prop :=
  ∃ c : ℝ → S.P.X, ContMDiff 𝓘(ℝ, ℝ) (I ℝ 4) ∞ c ∧
    c 0 = p ∧ c 1 = q ∧ ∀ s ∈ Set.Icc 0 1, futureTimelike S c s

/-- Strong causality characterized via the Alexandrov chronological-diamond neighborhood basis. -/
def StronglyCausal (S : Space) : Prop :=
  ∀ p, ∀ U : Set S.P.X, IsOpen U → p ∈ U → ∃ a b,
    chronoBefore S a p ∧ chronoBefore S p b ∧ {x | chronoBefore S a x ∧ chronoBefore S x b} ⊆ U

abbrev C4 := Mfd ℂ 4 ω
abbrev IR := 𝓘(ℝ, E ℂ 4)

/-- Real-slice embedding of a real 4-manifold `(P, m)` into a connected holomorphic
Riemannian 4-manifold `(A, h)`. -/
structure Slice (P : R4) (m : Metric P) (A : C4) (h : Metric A) where
  f : P.X → A.X
  emb : Topology.IsEmbedding f
  smooth : ContMDiff (I ℝ 4) IR ∞ f
  induced : ∀ x v w,
    let d := mfderiv (I ℝ 4) IR f x
    h.g (f x) (d v) (d w) = (m.g x v w : ℂ)

def ConjFor (W : Set (E ℂ 4)) (s : E ℂ 4 →ₗ[ℝ] E ℂ 4) : Prop :=
  Function.Involutive s ∧ (∀ v, s (Complex.I • v) = -Complex.I • s v) ∧
    ∀ v, s v = v ↔ v ∈ W

/-- Wick-related pair `(P, Q)` inside a connected holomorphic Riemannian 4-manifold `(A, h)`,
where `Q` has positive-definite Riemannian signature. -/
structure WickPair (S : Space) where
  A : C4
  [realSmoothA : IsManifold IR ∞ A.X]
  h : Metric A
  Q : R4
  mQ : Metric Q
  pos : ∀ y v, v ≠ 0 → 0 < mQ.g y v v
  l : Slice S.P S.m A h
  r : Slice Q mQ A h

/-- Helleland–Hervik `standard Wick-rotation` (`arXiv:1703.04576`, definition of standard Wick-rotation):
`P` and `Q` intersect at a point where their tangent spaces admit commuting complex conjugations
(forming a compatible triple with the Euclidean slice `T_q Q`). -/
def StandardWickRotation {S : Space} (B : WickPair S) : Prop :=
  ∃ p q, B.l.f p = B.r.f q ∧ ∃ s t,
    ConjFor (Set.range (mfderiv (I ℝ 4) IR B.l.f p)) s ∧
    ConjFor (Set.range (mfderiv (I ℝ 4) IR B.r.f q)) t ∧ Function.Commute s t

/-- MathOverflow 462304: Is every `(3+1)`-dimensional spacetime admitting a Helleland–Hervik
standard Wick-rotation to a Riemannian manifold necessarily strongly causal? -/
theorem main : ∀ S : Space, (∃ B : WickPair S, StandardWickRotation B) → StronglyCausal S := by
  sorry

end OMA.S_mo_462304
