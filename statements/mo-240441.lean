import Mathlib

/-!
# Vertices outside the giant component of a uniform random graph

Source: https://mathoverflow.net/questions/240441
Credit: @romechenko

In G(n,m) with 2m/n tending to c, the fraction in components of
size at least k, after removing one largest component, converges
to the tail of the Poisson(c) branching-process total progeny law
on finite sizes. Any growing size cutoff makes this fraction tend
to zero. Away from criticality on the supercritical side a sufficiently
large logarithmic cutoff leaves no such vertices with high probability.
At the critical edge count the same cutoff leaves order n / sqrt(log n)
vertices, with a specified leading constant.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_240441

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def edge {n : ℕ} (v w : Fin n) : Fin n × Fin n := (min v w, max v w)

def available (n : ℕ) : Edges n :=
  Finset.univ.filter fun e => e.1 < e.2

def Reachable {n : ℕ} (G : Edges n) (v w : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => edge x y ∈ G) v w

noncomputable def componentSize {n : ℕ} (G : Edges n) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (Reachable G v)).card

noncomputable def outsideCount {n : ℕ} (G : Edges n) (k : ℕ) : ℕ := by
  classical
  let L := Finset.univ.sup (componentSize G)
  exact (Finset.univ.filter fun v => k ≤ componentSize G v).card -
    (if k ≤ L then L else 0)

noncomputable def probability (n m : ℕ) (P : Edges n → Prop) : ℝ := by
  classical
  let graphs := (available n).powersetCard m
  exact ((graphs.filter P).card : ℝ) / (graphs.card : ℝ)

noncomputable def finiteTreeTail (c : ℝ) (k : ℕ) : ℝ :=
  ∑' j : ℕ,
    if k ≤ j + 1 then
      Real.exp (-(c * (j + 1))) * (c * (j + 1)) ^ j / ((j + 1).factorial : ℝ)
    else 0

theorem main :
    (∀ (c : ℝ) (m : ℕ → ℕ), 0 ≤ c → (∀ n, m n ≤ n.choose 2) →
      Tendsto (fun n : ℕ => 2 * (m n : ℝ) / (n : ℝ)) atTop (𝓝 c) →
      (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => probability n (m n) fun G =>
          ε < |(outsideCount G k : ℝ) / (n : ℝ) - finiteTreeTail c k|) atTop (𝓝 0)) ∧
      (∀ f : ℕ → ℕ, Tendsto f atTop atTop → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => probability n (m n) fun G =>
          ε < (outsideCount G (f n) : ℝ) / (n : ℝ)) atTop (𝓝 0)) ∧
      (1 < c → ∃ D : ℝ, 0 < D ∧
        Tendsto (fun n => probability n (m n) fun G =>
          0 < outsideCount G ⌈D * Real.log (n : ℝ)⌉₊) atTop (𝓝 0))) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => probability n (n / 2) fun G =>
        ε < |(outsideCount G ⌈Real.log (n : ℝ)⌉₊ : ℝ) *
          Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) - Real.sqrt (2 / Real.pi)|) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_240441
