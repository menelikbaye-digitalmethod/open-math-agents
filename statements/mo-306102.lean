import Mathlib

/-!
# Does a spectral gap lift to covering spaces?

Source: https://mathoverflow.net/questions/306102

Given a covering map `p : X̂ → X` (modeled via locally finite graphs with covering projections
`IsGraphCovering Gh G p`, where `p` restricts to a bijection between incident edges at every
vertex), we analyze when a spectral gap of the Laplacian lifts from the base `X` to the cover `X̂`
across the infinite-volume (`λ₀`), finite-volume (`λ₁`), and infinite-sheeted regimes:

1. **Universal Bottom-of-Spectrum Lifting Theorem (`λ₀(X̂) ≥ λ₀(X)`):**
   For EVERY covering `p : Gh → G` of locally finite graphs (finite-sheeted or infinite-sheeted,
   normal or non-normal), the `ℓ²`-fiber pushforward `g(x) = √(∑_{u ∈ p⁻¹(x)} f(u)²)` satisfies
   `‖g‖₂² = ‖f‖₂²` and `ℰ_G(g) ≤ ℰ_{Gh}(f)`, so any bottom-of-spectrum gap `λ₀(G) ≥ c` lifts
   without loss to `λ₀(Gh) ≥ c`.
2. **Finite-Sheeted Covering of Finite Connected Bases:**
   - Pullback preserves Rayleigh quotients and eigenvalues (`ℰ_{Gh}(h ∘ p) = k ℰ_G(h)`,
     `Δ_{Gh}(h ∘ p) = (Δ_G h) ∘ p`), so `λ₁(Gh) ≤ λ₁(G)`.
   - Every finite connected graph (hence every finite connected covering) has a strictly positive
     spectral gap with explicit diameter bound `λ₁(G) ≥ 1 / (|V| · D)`.
   - Yet the gap can shrink arbitrarily as sheet degree grows: for cycles `C_n` (`n ≥ 3`),
     `λ₁(C_n) = 2 (1 - cos(2π / n)) > 0`, and along the `k`-fold cyclic covers `C_{km} → C_m`,
     `λ₁(C_{km}) → 0` as `k → ∞`.
3. **Cyclic Cover Spectral Decomposition & Weighted Finite-Volume Lifting Theorem:**
   - For any `k`-fold cyclic voltage cover `Gh` of a finite graph `G`, the complex Laplacian
     decomposes into `k` twisted Hermitian Laplacians `Δ_G^{(r)}` (`r ∈ ℤ/kℤ`), yielding exact
     spectral union `σ(Δ_{Gh}) = ⋃_r σ(Δ_G^{(r)})` and exact gap characterization
     `λ₁(Gh) = min(λ₁(G), min_{r ≠ 0} λ₀(Δ_G^{(r)}))`.
   - For any infinite locally finite graph with finite total vertex measure `∑_v μ(v) < ∞` and
     symmetric positive edge weights whose end outside a finite core `K` has positive
     bottom-of-spectrum gap `c_end > 0`, every finite-sheeted connected covering `Gh → G` retains
     a strictly positive weighted spectral gap `λ₁(Gh) > 0`.
4. **Sharpness of the Finite-Sheeted Hypothesis (Brooks / Kesten Dichotomy):**
   - **Failure for infinite amenable covers:** `ℤ → C_m` (`m ≥ 3`) is an infinite-sheeted covering
     of a base with `λ₁(C_m) > 0`, yet `λ₀(ℤ) = 0`.
   - **Creation of bottom-of-spectrum gap for non-amenable covers (Kesten's theorem):**
     For every `d ≥ 3`, the infinite `d`-regular tree `T_d` covers `K_{d+1}` (where `λ₀(K_{d+1}) = 0`)
     and satisfies the exact Kesten spectral gap `ℰ_{T_d}(f) ≥ (d - 2 √(d - 1)) ‖f‖₂²` with
     `d - 2 √(d - 1) > 0`.
-/

namespace OMA.S_mo_306102

open scoped BigOperators

/-- A covering map `p : Vh → V` between graphs `Gh` and `G`: `p` preserves adjacency and
restricts to a bijection between neighbors of `u` in `Gh` and neighbors of `p u` in `G`. -/
structure IsGraphCovering {Vh V : Type*} (Gh : SimpleGraph Vh) (G : SimpleGraph V) (p : Vh → V) :
    Prop where
  map_adj : ∀ {u v : Vh}, Gh.Adj u v → G.Adj (p u) (p v)
  unique_lift : ∀ (u : Vh) (w : V), G.Adj (p u) w → ∃! v : Vh, Gh.Adj u v ∧ p v = w

/-- Every fiber `p⁻¹(x)` is finite of constant cardinality `k`. -/
def HasConstantFiberCard {Vh V : Type*} (p : Vh → V) (k : ℕ) : Prop :=
  ∀ x : V, ∃ F : Finset Vh, (∀ u : Vh, u ∈ F ↔ p u = x) ∧ F.card = k

/-- Squared `ℓ²` norm of a finitely-supported real function. -/
noncomputable def l2NormSq {V : Type*} (f : V →₀ ℝ) : ℝ :=
  ∑ v ∈ f.support, (f v) ^ 2

/-- Dirichlet energy `(1/2) ∑_{u ~ v} (f u - f v)²` on a locally finite graph. -/
noncomputable def dirichletEnergy {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (f : V →₀ ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' u : V, ∑ v ∈ G.neighborFinset u, (f u - f v) ^ 2

/-- Weighted Dirichlet energy `(1/2) ∑_{u ~ v} w u v (f u - f v)²` on a locally finite graph. -/
noncomputable def weightedDirichletEnergy {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' u : V, ∑ v ∈ G.neighborFinset u, w u v * (f u - f v) ^ 2

/-- A function `f : V → ℝ` is eventually constant if it takes a single value outside a finite set. -/
def IsEventuallyConst {V : Type*} (f : V → ℝ) : Prop :=
  ∃ (c : ℝ) (S : Finset V), ∀ v ∉ S, f v = c

/-- Dirichlet energy on a finite graph. -/
noncomputable def finDirichletEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, (h u - h v) ^ 2

/-- Combinatorial graph Laplacian `(Δ h)(u) = ∑_{v ~ u} (h u - h v)` on a finite graph. -/
noncomputable def finLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, (h u - h v)

/-- First nonzero (Rayleigh-quotient) spectral gap `λ₁(G)` of a finite graph on mean-zero functions. -/
noncomputable def spectralGap {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sInf {r : ℝ | ∃ h : V → ℝ, (∑ v : V, h v = 0) ∧ (∑ v : V, (h v) ^ 2 ≠ 0) ∧
    r = finDirichletEnergy G h / ∑ v : V, (h v) ^ 2}

/-- The cycle graph `C_n` on `Fin n`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun x y => inferInstanceAs
    (Decidable (x ≠ y ∧ ((x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val)))

/-- Projection `Fin (k * m) → Fin m` for the `k`-fold cyclic cover `C_{km} → C_m`. -/
def cycleProj (k m : ℕ) (hm : 0 < m) (x : Fin (k * m)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt x.val hm⟩

/-- The `k`-fold cyclic cover of `G` defined by a skew-symmetric voltage assignment
`α : V → V → ZMod k`. -/
def voltageCover {V : Type*} {k : ℕ} (G : SimpleGraph V) (α : V → V → ZMod k)
    (hskew : ∀ u v, α v u = -α u v) : SimpleGraph (V × ZMod k) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = x.2 + α x.1 y.1
  symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, by rw [h.2, hskew, add_assoc, neg_add_cancel, add_zero]⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

instance instDecidableRelVoltageCover {V : Type*} {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : V → V → ZMod k) (hskew : ∀ u v, α v u = -α u v) :
    DecidableRel (voltageCover G α hskew).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ y.2 = x.2 + α x.1 y.1))

/-- Complex graph Laplacian on a finite graph. -/
noncomputable def complexLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℂ) (u : V) : ℂ :=
  ∑ v ∈ G.neighborFinset u, (f u - f v)

/-- The `r`-th twisted Hermitian Laplacian `Δ_G^{(r)}` on a finite graph with voltage `α`. -/
noncomputable def twistedLaplacian {V : Type*} [Fintype V] {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : V → V → ZMod k) (r : ZMod k) (ψ : V → ℂ) (u : V) : ℂ :=
  ∑ v ∈ G.neighborFinset u,
    (ψ u - Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * ((α u v).val : ℂ) / (k : ℂ)) * ψ v)

/-- The infinite line graph on `ℤ`. -/
def lineGraph : SimpleGraph ℤ where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

noncomputable instance instFintypeLineGraphNeighborSet (a : ℤ) :
    Fintype (lineGraph.neighborSet a) :=
  Fintype.ofFinset ({a - 1, a + 1} : Finset ℤ) (fun b => by
    simp only [SimpleGraph.mem_neighborSet, lineGraph, Finset.mem_insert, Finset.mem_singleton]
    omega)

/-- Universal covering map `ℤ → Fin m` from `lineGraph` to `cycleGraph m`. -/
def lineToCycle (m : ℕ) (hm : 0 < m) (a : ℤ) : Fin m :=
  ⟨(a % (m : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos a (Int.natCast_pos.mpr hm)
    have h2 := Int.emod_nonneg a (Int.natCast_ne_zero.mpr hm.ne')
    omega⟩

/-- Non-backtracking words in `Fin (d + 1)` ending at `0`: vertices of the infinite `d`-regular
tree `T_d` realized as the universal cover of `K_{d+1}`. -/
def isTreeWord (d : ℕ) : List (Fin (d + 1)) → Prop
  | [] => False
  | [a] => a = 0
  | [a, b] => a ≠ b ∧ b = 0
  | a :: b :: c :: rest => a ≠ b ∧ a ≠ c ∧ isTreeWord d (b :: c :: rest)

/-- Vertex type of the infinite `d`-regular tree `T_d`. -/
abbrev TreeVert (d : ℕ) := {w : List (Fin (d + 1)) // isTreeWord d w}

/-- Projection from `T_d` to `K_{d+1}` given by the leading vertex of the non-backtracking word. -/
def treeProj (d : ℕ) (u : TreeVert d) : Fin (d + 1) :=
  match h : u.1 with
  | [] => False.elim (by simpa [h, isTreeWord] using u.2)
  | a :: _ => a

/-- The infinite `d`-regular tree `T_d` on `TreeVert d`. -/
def regTreeGraph (d : ℕ) : SimpleGraph (TreeVert d) where
  Adj u v := (∃ a, v.1 = a :: u.1) ∨ (∃ a, u.1 = a :: v.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · have := congrArg List.length ha; simp at this
    · have := congrArg List.length ha; simp at this⟩

noncomputable instance instFintypeRegTreeNeighborSet (d : ℕ) (u : TreeVert d) :
    Fintype ((regTreeGraph d).neighborSet u) := by
  classical
  let children : Finset (TreeVert d) :=
    (Finset.univ : Finset (Fin (d + 1))).biUnion fun a =>
      if h : isTreeWord d (a :: u.1) then {⟨a :: u.1, h⟩} else ∅
  let parents : Finset (TreeVert d) :=
    if h : isTreeWord d u.1.tail then {⟨u.1.tail, h⟩} else ∅
  refine Fintype.ofFinset (parents ∪ children) fun v => ?_
  simp only [SimpleGraph.mem_neighborSet, regTreeGraph, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, parents, children]
  constructor
  · rintro (hp | ⟨a, ha⟩)
    · split_ifs at hp with htail
      · simp only [Finset.mem_singleton] at hp
        right
        rcases hu : u.1 with _ | ⟨a, rest⟩
        · exact False.elim (by simpa [hu, isTreeWord] using u.2)
        · refine ⟨a, ?_⟩
          have hv : v.1 = u.1.tail := congrArg Subtype.val hp
          rw [hv, hu]
          rfl
      · simp at hp
    · split_ifs at ha with hchild
      · simp only [Finset.mem_singleton] at ha
        left
        exact ⟨a, congrArg Subtype.val ha⟩
      · simp at ha
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · right
      refine ⟨a, ?_⟩
      have hchild : isTreeWord d (a :: u.1) := ha ▸ v.2
      simp only [hchild, ↓reduceDIte, Finset.mem_singleton]
      exact Subtype.ext ha
    · left
      have htail_eq : u.1.tail = v.1 := by rw [ha]; rfl
      have htail : isTreeWord d u.1.tail := htail_eq.symm ▸ v.2
      simp only [htail, ↓reduceDIte, Finset.mem_singleton]
      exact Subtype.ext htail_eq.symm

theorem main :
    -- 1. Universal Bottom-of-Spectrum Lifting Theorem (any covering, finite or infinite)
    (∀ (Vh V : Type) (Gh : SimpleGraph Vh) (G : SimpleGraph V)
      [∀ u, Fintype (Gh.neighborSet u)] [∀ v, Fintype (G.neighborSet v)] (p : Vh → V),
      IsGraphCovering Gh G p →
        (∀ f : Vh →₀ ℝ, ∃ g : V →₀ ℝ,
          l2NormSq g = l2NormSq f ∧ dirichletEnergy G g ≤ dirichletEnergy Gh f) ∧
        (∀ c : ℝ,
          (∀ h : V →₀ ℝ, c * l2NormSq h ≤ dirichletEnergy G h) →
          (∀ f : Vh →₀ ℝ, c * l2NormSq f ≤ dirichletEnergy Gh f))) ∧
    -- 2a. Finite-sheeted covering of finite graphs: pullback, eigenvalue inclusion, λ₁(Gh) ≤ λ₁(G)
    (∀ (Vh V : Type) [Fintype Vh] [Fintype V] [DecidableEq Vh] [DecidableEq V]
      (Gh : SimpleGraph Vh) (G : SimpleGraph V) [DecidableRel Gh.Adj] [DecidableRel G.Adj]
      (p : Vh → V) (k : ℕ),
      0 < k → IsGraphCovering Gh G p → HasConstantFiberCard p k →
        (∀ h : V → ℝ,
          finDirichletEnergy Gh (h ∘ p) = (k : ℝ) * finDirichletEnergy G h ∧
          (∑ u : Vh, (h (p u)) ^ 2) = (k : ℝ) * ∑ x : V, (h x) ^ 2 ∧
          ∀ u : Vh, finLaplacian Gh (h ∘ p) u = finLaplacian G h (p u)) ∧
        (∀ μ : ℝ,
          (∃ h : V → ℝ, h ≠ 0 ∧ finLaplacian G h = μ • h) →
          (∃ f : Vh → ℝ, f ≠ 0 ∧ finLaplacian Gh f = μ • f)) ∧
        (2 ≤ Fintype.card V → spectralGap Gh ≤ spectralGap G)) ∧
    -- 2b. Positive gap on every finite connected graph with explicit diameter lower bound
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      G.Connected → 2 ≤ Fintype.card V → 1 ≤ D → (∀ u v : V, G.dist u v ≤ D) →
        1 / ((Fintype.card V : ℝ) * (D : ℝ)) ≤ spectralGap G ∧ 0 < spectralGap G) ∧
    -- 2c. Exact cycle spectral gap and unbounded shrinkage along k-fold cyclic covers C_{km} → C_m
    (∀ n : ℕ, 3 ≤ n →
      spectralGap (cycleGraph n) = 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) ∧
      0 < spectralGap (cycleGraph n)) ∧
    (∀ m : ℕ, (hm : 3 ≤ m) →
      (∀ k : ℕ, 1 ≤ k →
        IsGraphCovering (cycleGraph (k * m)) (cycleGraph m) (cycleProj k m (by omega)) ∧
        HasConstantFiberCard (cycleProj k m (by omega)) k ∧
        0 < spectralGap (cycleGraph (k * m))) ∧
      Filter.Tendsto (fun k : ℕ => spectralGap (cycleGraph (k * m))) Filter.atTop (nhds 0)) ∧
    -- 3a. Exact cyclic-cover block diagonalization into twisted Hermitian Laplacians
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ) [NeZero k] (α : V → V → ZMod k) (hskew : ∀ u v, α v u = -α u v),
      IsGraphCovering (voltageCover G α hskew) G Prod.fst ∧
      HasConstantFiberCard (Prod.fst : V × ZMod k → V) k ∧
      (∀ μ : ℂ,
        (∃ f : V × ZMod k → ℂ, f ≠ 0 ∧ complexLaplacian (voltageCover G α hskew) f = μ • f) ↔
        (∃ r : ZMod k, ∃ ψ : V → ℂ, ψ ≠ 0 ∧ twistedLaplacian G α r ψ = μ • ψ)) ∧
      (∀ c : ℝ,
        (∀ f : V × ZMod k → ℝ, (∑ x, f x = 0) →
          c * (∑ x, (f x) ^ 2) ≤ finDirichletEnergy (voltageCover G α hskew) f) ↔
        (∀ h : V → ℝ, (∑ u, h u = 0) → c * (∑ u, (h u) ^ 2) ≤ finDirichletEnergy G h) ∧
        (∀ r : ZMod k, r ≠ 0 → ∀ ψ : V → ℂ,
          c * (∑ u, ‖ψ u‖ ^ 2) ≤ (∑ u, star (ψ u) * twistedLaplacian G α r ψ u).re))) ∧
    -- 3b. Weighted finite-volume lifting theorem (finite total measure + positive end gap)
    (∀ (Vh V : Type) (Gh : SimpleGraph Vh) (G : SimpleGraph V)
      [∀ u, Fintype (Gh.neighborSet u)] [∀ v, Fintype (G.neighborSet v)]
      (p : Vh → V) (k : ℕ) (μ : V → ℝ) (w : V → V → ℝ) (K : Finset V) (c_end : ℝ),
      0 < k → IsGraphCovering Gh G p → HasConstantFiberCard p k → Gh.Connected →
      (∀ x, 0 < μ x) → Summable μ →
      (∀ x y, w x y = w y x) → (∀ x y, 0 ≤ w x y) → (∀ x y, G.Adj x y → 0 < w x y) →
      0 < c_end →
      (∀ h : V → ℝ, IsEventuallyConst h → (∀ x ∈ K, h x = 0) →
        c_end * (∑' x : V, μ x * (h x) ^ 2) ≤ weightedDirichletEnergy G w h) →
      ∃ ch : ℝ, 0 < ch ∧
        ∀ f : Vh → ℝ, IsEventuallyConst f → (∑' u : Vh, μ (p u) * f u = 0) →
          ch * (∑' u : Vh, μ (p u) * (f u) ^ 2) ≤
            weightedDirichletEnergy Gh (fun u v => w (p u) (p v)) f) ∧
    -- 4a. Failure for infinite amenable covers: ℤ → C_m (m ≥ 3)
    (∀ m : ℕ, (hm : 3 ≤ m) →
      IsGraphCovering lineGraph (cycleGraph m) (lineToCycle m (by omega)) ∧
      0 < spectralGap (cycleGraph m) ∧
      ∀ ε : ℝ, 0 < ε → ∃ f : ℤ →₀ ℝ, 0 < l2NormSq f ∧ dirichletEnergy lineGraph f < ε * l2NormSq f) ∧
    -- 4b. Creation of bottom-of-spectrum gap for non-amenable covers: T_d → K_{d+1} (Kesten's theorem)
    (∀ d : ℕ, 3 ≤ d →
      IsGraphCovering (regTreeGraph d) (⊤ : SimpleGraph (Fin (d + 1))) (treeProj d) ∧
      0 < (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) ∧
      (∀ f : TreeVert d →₀ ℝ,
        ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * l2NormSq f ≤ dirichletEnergy (regTreeGraph d) f) ∧
      (∃ h : Fin (d + 1) →₀ ℝ,
        0 < l2NormSq h ∧ dirichletEnergy (⊤ : SimpleGraph (Fin (d + 1))) h = 0)) := by
  sorry

end OMA.S_mo_306102
