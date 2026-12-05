import Mathlib

/-!
# Exact slack penalty for model predictive control

Riccardo Zuliani, Efe C. Balta, and John Lygeros, *BP-MPC: Optimizing the Closed-Loop
Performance of MPC using BackPropagation*, Lemma 6 in Section VI-D.
https://arxiv.org/abs/2312.15521

Stack the predicted states and inputs into one decision vector, and collect the dynamics
and input constraints in the hard feasible set. The remaining affine residuals are the
state constraints, including the terminal constraints. If the hard problem has an optimizer
and associated state multipliers, a linear slack penalty exceeding their infinity norm
makes the minimizers of the relaxed problem exactly the original minimizers with zero slack.
-/

namespace OMA.S_arxiv_2312_15521

open scoped BigOperators Matrix

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def cost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (q x : Vec n) : ℝ :=
  dotProduct x (Q *ᵥ x) / 2 + dotProduct q x

def hardConstraints {n e i : ℕ} (F : Matrix (Fin e) (Fin n) ℝ) (φ : Vec e)
    (H : Matrix (Fin i) (Fin n) ℝ) (h : Vec i) : Set (Vec n) :=
  {x | F *ᵥ x = φ ∧ H *ᵥ x ≤ h}

def feasible {n m : ℕ} (hard : Set (Vec n))
    (G : Matrix (Fin m) (Fin n) ℝ) (g : Vec m) : Set (Vec n) :=
  {x ∈ hard | ∀ i, (G *ᵥ x) i ≤ g i}

def relaxed {n m : ℕ} (hard : Set (Vec n))
    (G : Matrix (Fin m) (Fin n) ℝ) (g : Vec m) : Set (Vec n × Vec m) :=
  {z | z.1 ∈ hard ∧ ∀ i, 0 ≤ z.2 i ∧ (G *ᵥ z.1) i ≤ g i + z.2 i}

noncomputable def penalty {m : ℕ} (c₁ c₂ : ℝ) (s : Vec m) : ℝ :=
  c₁ * (∑ i, (s i) ^ 2) + c₂ * (∑ i, |s i|)

theorem main : ∀ {n m e i : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (q : Vec n)
    (F : Matrix (Fin e) (Fin n) ℝ) (φ : Vec e) (H : Matrix (Fin i) (Fin n) ℝ) (h : Vec i)
    (G : Matrix (Fin m) (Fin n) ℝ) (g : Vec m),
    let hard := hardConstraints F φ H h
    ∀ (x₀ : Vec n) (lam : Vec m) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hbound : ∀ i, |lam i| < c₂)
    (hx₀ : x₀ ∈ feasible hard G g) (hlam : ∀ i, 0 ≤ lam i)
    (hdual : ∀ x ∈ hard, cost Q q x₀ ≤
      cost Q q x + ∑ i, lam i * ((G *ᵥ x) i - g i)),
    ∀ x s, (x, s) ∈ relaxed hard G g ∧
        IsMinOn (fun z => cost Q q z.1 + penalty c₁ c₂ z.2) (relaxed hard G g) (x, s) ↔
      x ∈ feasible hard G g ∧ IsMinOn (cost Q q) (feasible hard G g) x ∧ s = 0 := by
  sorry

end OMA.S_arxiv_2312_15521
