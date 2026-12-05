import Mathlib

/-!
# Heterogeneous Hegselmann–Krause models: the proximity digraph need not freeze, and convergence need not be pseudo-stable

Source: https://arxiv.org/abs/2610.03229, the counterexamples of the paper (Peter Hegarty,
Edvin Ognissanti and Edvin Wedin, Non-freezing of the proximity digraph and non-pseudostable
convergence in heterogeneous Hegselmann–Krause models: Counterexamples to conjectures and results
of Mirtabatabaei and Bullo)

Mirtabatabaei and Bullo (SIAM J. Control Optim. 50 (2012); arXiv:1103.2829) study `n` agents with
real opinions and positive bounds `r₁, …, rₙ` that update synchronously, `x(t+1) = A(x(t)) x(t)`,
where row `i` of `A(y)` averages uniformly over the out-neighbourhood `N_i(y)`: in the SBC model
(synchronized bounded confidence) `N_i(y) = {j : |y_i − y_j| ≤ r_i}`, in the SBI model
(synchronized bounded influence) `N_i(y) = {j : |y_i − y_j| ≤ r_j}`. Their main conjecture (every
trajectory converges) is open. The abstract states that the paper gives counterexamples to two of
their auxiliary conjectures and to one of their theorems:

* Conjecture 2.2: the proximity digraph is constant after a finite time;
* Conjecture 2.3: every trajectory reaches a fixed state in finite time or is eventually
  pseudo-stable (their (2.2));
* Theorem 6.4(iv): if the proximity digraph is constant from `τ` on, then the trajectory is
  pseudo-stable (here in the weaker reading that also admits a fixed state) from some `t₂ ≥ τ` on.

This file states that all three fail, in the SBC model and in the SBI model. The definitions
follow the MIT-licensed formalization of J. D. Jones (github.com/JD-Jones-ASES/hk-heterogeneous-lean,
`HK/Defs.lean`), which restates those of Mirtabatabaei and Bullo.
-/

namespace OMA.S_arxiv_2610_03229

open Filter Topology


/-! ### The models (Mirtabatabaei–Bullo §2) -/

/-- The two models: synchronized bounded confidence and synchronized bounded influence. -/
inductive Model
  | sbc
  | sbi

/-- The bound deciding whether `j` is an out-neighbour of `i`: `r i` (SBC) or `r j` (SBI). -/
def Model.bound (m : Model) {n : ℕ} (r : Fin n → ℝ) (i j : Fin n) : ℝ :=
  match m with
  | .sbc => r i
  | .sbi => r j

/-- `N_i(y)`: the out-neighbours of `i` at the opinion vector `y`, `{j : |y_i − y_j| ≤ r_i}` in the
SBC model and `{j : |y_i − y_j| ≤ r_j}` in the SBI model. -/
noncomputable def neighbors (m : Model) {n : ℕ} (r y : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => |y i - y j| ≤ m.bound r i j)

/-- The proximity digraph `G_r(y)`: an arc from `i` to `j` iff `j ∈ N_i(y)`. -/
noncomputable def proximityDigraph (m : Model) {n : ℕ} (r y : Fin n → ℝ) : Digraph (Fin n) :=
  ⟨fun i j => j ∈ neighbors m r y i⟩

/-- The adjacency matrix `A(y)`: `a_ij = 1/|N_i(y)|` if `j ∈ N_i(y)`, else `0`. -/
noncomputable def adjMatrix (m : Model) {n : ℕ} (r y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ∈ neighbors m r y i then 1 / ((neighbors m r y i).card : ℝ) else 0

/-- One synchronous update, (2.1): `y ↦ A(y) y`. -/
noncomputable def step (m : Model) {n : ℕ} (r y : Fin n → ℝ) : Fin n → ℝ :=
  (adjMatrix m r y).mulVec y

/-- The trajectory from the initial opinion vector `x₀`: `x(t) = stepᵗ x₀`. -/
noncomputable def traj (m : Model) {n : ℕ} (r x₀ : Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  (step m r)^[t] x₀

/-- `x` is in a fixed state from `τ` on: `x(t) = x(τ)` for every `t ≥ τ`. -/
def FixedFrom {n : ℕ} (x : ℕ → Fin n → ℝ) (τ : ℕ) : Prop :=
  ∀ t, τ ≤ t → x t = x τ

/-- Pseudo-stable behaviour after `τ` towards `xinf` (Mirtabatabaei–Bullo (2.2)): `x` converges to
`xinf`, and the agents split into two non-empty classes `F` and `C` such that for every `t ≥ τ` the
agents of `F` sit at their limits and each agent of `C` moves strictly towards its limit from one
side: `x_i(t) < x_i(t+1) < xinf_i` or `x_i(t) > x_i(t+1) > xinf_i`. -/
def PseudoStableAfter {n : ℕ} (x : ℕ → Fin n → ℝ) (xinf : Fin n → ℝ) (τ : ℕ) : Prop :=
  Tendsto x atTop (𝓝 xinf) ∧
    ∃ F C : Finset (Fin n), F.Nonempty ∧ C.Nonempty ∧ Disjoint F C ∧ F ∪ C = Finset.univ ∧
      ∀ t, τ ≤ t →
        (∀ i ∈ F, x t i = xinf i) ∧
        ∀ i ∈ C, (x t i < x (t + 1) i ∧ x (t + 1) i < xinf i) ∨
          (x t i > x (t + 1) i ∧ x (t + 1) i > xinf i)

/-! ### The conjectures and the theorem, as statements about one model and about both -/

/-- Conjecture 2.2 (constant topology in finite time) for the model `m` and `n` agents: for every
positive bounds vector and every initial opinion vector there is a finite time after which the
proximity digraph is constant. -/
def Conjecture22ForAgents (m : Model) (n : ℕ) : Prop :=
  ∀ (r x₀ : Fin n → ℝ), (∀ i, 0 < r i) →
    ∃ τ, ∀ t, τ ≤ t →
      proximityDigraph m r (traj m r x₀ t) = proximityDigraph m r (traj m r x₀ τ)

/-- Conjecture 2.2 for the model `m` and every number of agents. -/
def Conjecture22For (m : Model) : Prop := ∀ n : ℕ, Conjecture22ForAgents m n


/-- Conjecture 2.3 (pseudo-stable behaviour) for the model `m` and `n` agents: every trajectory
reaches a fixed state in finite time or is pseudo-stable after some finite time. -/
def Conjecture23ForAgents (m : Model) (n : ℕ) : Prop :=
  ∀ (r x₀ : Fin n → ℝ), (∀ i, 0 < r i) →
    ∃ τ, FixedFrom (traj m r x₀) τ ∨ ∃ xinf, PseudoStableAfter (traj m r x₀) xinf τ

/-- Conjecture 2.3 for the model `m` and every number of agents. -/
def Conjecture23For (m : Model) : Prop := ∀ n : ℕ, Conjecture23ForAgents m n


/-- Theorem 6.4(iv) for the model `m` and `n` agents, the reading that also admits a trajectory in a
fixed state from `t₂` on. -/
def Theorem64ivForAgents (m : Model) (n : ℕ) : Prop :=
  ∀ (r x₀ : Fin n → ℝ), (∀ i, 0 < r i) →
    ∀ τ, (∀ t, τ ≤ t →
        proximityDigraph m r (traj m r x₀ t) = proximityDigraph m r (traj m r x₀ τ)) →
      ∃ t₂, τ ≤ t₂ ∧
        (FixedFrom (traj m r x₀) t₂ ∨ ∃ xinf, PseudoStableAfter (traj m r x₀) xinf t₂)

/-- Theorem 6.4(iv) for the model `m` and every number of agents, the reading admitting fixed states. -/
def Theorem64ivFor (m : Model) : Prop := ∀ n : ℕ, Theorem64ivForAgents m n



/-- **Counterexamples of Hegarty, Ognissanti and Wedin.** Conjecture 2.2, Conjecture 2.3 and
Theorem 6.4(iv) of Mirtabatabaei and Bullo all fail, in the SBC model and in the SBI model. -/
theorem main :
    ¬ Conjecture22For .sbc ∧ ¬ Conjecture22For .sbi ∧
      ¬ Conjecture23For .sbc ∧ ¬ Conjecture23For .sbi ∧
      ¬ Theorem64ivFor .sbc ∧ ¬ Theorem64ivFor .sbi := by
  sorry

end OMA.S_arxiv_2610_03229
