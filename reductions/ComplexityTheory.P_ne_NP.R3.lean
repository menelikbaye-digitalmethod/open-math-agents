import FormalConjectures.Millennium.PvsNP

-- Credit: @NotoriousPyro

/-!
# Gap-MCSP magnification and P versus NP

The model uses all binary Boolean gates, indexed input wires, arbitrary fan-out,
and a designated output wire. The gate list is in topological order. Its length
counts only internal gates.

The parameters are from Oliveira, Pich and Santhanam, Hardness Magnification
Near State-of-the-Art Lower Bounds, Theory of Computing 17 (11), 2021,
Definition 2.4 and the proof of Theorem 1.4 in Section 4.1. The reciprocal
exponent is 1/q, applied at arities n=q*m, and the input length is 2^n.
The integer gate cap g^10 ≤ 2^(11*n) expresses a size bound of N^(11/10).
The upper threshold has a strict NO condition. There is no requirement
on middle instances. The proof in Section 4.1 uses every sufficiently
small positive beta, so the upper bound can be restricted to reciprocal
exponents and their integer arities. Fixed overhead in the solver size
can be absorbed by first taking a smaller positive exponent.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3

open ComplexityTheory

/-- Uniform polynomial-time decision implies polynomial-size general circuits. -/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ L : DecisionProblem, L ∈ P →
    ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ A*(n+1)^d ∧
        ∀ x : List Bool, x.length = n → run c x = L x

/-- The parameter-exact upper bound supplied by the magnification argument
when all NP decision problems have polynomial-size circuits. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let small := fun (n bound : ℕ) (table : List Bool) =>
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
      ∀ x : List Bool, x.length = n →
        run c x = (table[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false
  let solver := fun (q m : ℕ) =>
    let n := q*m
    ∃ c : Circuit, valid (2^n) c ∧ c.1.length^10 ≤ 2^(11*n) ∧
      ∀ table : List Bool, table.length = 2^n →
        (small n (2^m / (10*n)) table → run c table = true) ∧
        (¬ small n (2^m) table → run c table = false)
  (∀ L : DecisionProblem, L ∈ NP →
    ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ A*(n+1)^d ∧
        ∀ x : List Bool, x.length = n → run c x = L x) →
  ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q ≥ q₀,
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, solver q m

/-- An infinitely-often lower bound for every sufficiently large denominator.
Both the promise cutoffs and the gate budget are concrete integer functions. -/
def H3 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let small := fun (n bound : ℕ) (table : List Bool) =>
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
      ∀ x : List Bool, x.length = n →
        run c x = (table[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false
  let solver := fun (q m : ℕ) =>
    let n := q*m
    ∃ c : Circuit, valid (2^n) c ∧ c.1.length^10 ≤ 2^(11*n) ∧
      ∀ table : List Bool, table.length = 2^n →
        (small n (2^m / (10*n)) table → run c table = true) ∧
        (¬ small n (2^m) table → run c table = false)
  ∃ q₁ : ℕ, 2 ≤ q₁ ∧ ∀ q ≥ q₁,
    ∀ m₁ ≥ 1, ∃ m ≥ m₁, ¬ solver q m

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  intro simulate magnify lower same
  have npCircuits : ∀ L : DecisionProblem, L ∈ NP →
      ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
        ∃ c : List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ,
          (c.2 < n+c.1.length ∧ ∀ i (hi : i < c.1.length),
            let g := c.1[i]
            g.2.1 < n+i ∧ g.2.2 < n+i) ∧
          c.1.length ≤ A*(n+1)^d ∧
          ∀ x : List Bool, x.length = n →
            (c.1.foldl (fun (w : List Bool) g =>
              w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false =
              L x := by
    intro L membership
    exact simulate L (same.symm ▸ membership)
  obtain ⟨q₀, _, upper⟩ := magnify npCircuits
  obtain ⟨q₁, _, lower⟩ := lower
  let q := max q₀ q₁
  obtain ⟨m₀, hm₀, every⟩ := upper q (le_max_left _ _)
  obtain ⟨m, hm, outside⟩ := lower q (le_max_right _ _) m₀ hm₀
  exact outside (every m hm)

end OMA.R_ComplexityTheory_P_ne_NP_R3
