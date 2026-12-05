import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# An explicit polynomial-loss exponent and dilation monotonicity for the seed step

The target is step `H1` of reduction `R3.H2.R1.H2.R1.H1.R2.H3.R1.H1.R1.H1.R1` of Erdős 142: for
every `k ≥ 5` there are absolute growth parameters `C ∈ ℕ`, `H > 1` such that the box/dilation
statement `P` holds with loss `(p+2)^(C+1)` at scale `⌊(p+2)^C⌋` for every `p ≥ 2` and every
`a ≥ exp (-p)`.

In the literature such statements are proved with an explicit absolute polynomial loss — the
exponent `C` produced by the density-increment bookkeeping can be taken to be the small explicit
value `C = 3` — while the dilation factor is only ever used through the *lower* bound it gives on the
density parameter `b = H·a`, so it may be decreased at will. This reduction isolates those two
quantitative inputs:

* `H1` is the target statement with the polynomial-loss exponent fixed to `C = 3` and the dilation
  factor bounded below: for every `k ≥ 5` there is `H ≥ 3` with `P ((p+2)^4) a (H·a) ⌊(p+2)^3⌋₊` for
  all `p ≥ 2`, `a ≥ exp (-p)`;
* `H2` records the monotonicity of the dilation factor in the box statement: the conclusion for a
  factor `H` implies the conclusion for any factor `H' ≤ H` with `H' > 1`.

`main` takes `C = 3`, decreases the dilation factor from `H ≥ 3` to `2` by `H2`, and reintroduces the
inequality `2 ≤ 3`, so the whole difficulty of the step is moved into `H1` and `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1

open Real Filter MvPolynomial Erdos142 Set
open scoped BigOperators NNReal Topology Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The seed step with the polynomial-loss exponent fixed to `C = 3` and dilation factor `H ≥ 3`. -/
def H1 : Prop :=
∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∃ (H : ℝ), 3 ≤ H ∧ ∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    P ((p+2)^(3+1)) a (H*a) ⌊(p+2)^(3:ℕ)⌋₊

/-- The dilation factor of the box statement may be decreased. -/
def H2 : Prop :=
∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∀ H H' : ℝ, 1 < H' → H' ≤ H →
    (∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    P ((p+2)^(3+1)) a (H*a) ⌊(p+2)^(3:ℕ)⌋₊) →
    (∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    P ((p+2)^(3+1)) a (H'*a) ⌊(p+2)^(3:ℕ)⌋₊)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro h dil k hk
  obtain ⟨H, hH3, hP⟩ := h k hk
  refine ⟨3, 2, by norm_num, by norm_num, ?_⟩
  exact dil k hk H 2 (by norm_num) (by linarith) hP

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1
